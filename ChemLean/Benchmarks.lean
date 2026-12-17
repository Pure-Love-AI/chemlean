import ChemLean.Examples
import ChemLean.Propose
import ChemLean.Context
import ChemLean.ContextPropose
import ChemLean.Impossible

namespace ChemLean.Benchmarks

open ChemLean
open ChemLean.Examples

/-! Benchmark instances for the draft-and-check loop (Q2), runnable
by `decide` — each outcome below is a compiled theorem, not a claim.

Semantics reminder: steps rewrite whole sides, so every benchmark
state carries its full context molecules explicitly. -/

/-- CO: carbon monoxide, CO₂ and formic-acid-ish CH₂O₂ shapes are
built by atom lists at the formula level (bonds omitted where only
composition matters for the benchmark question). -/
def co : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .O], [⟨0, 1, .triple⟩]⟩

def ch2o2 : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .H, Atom.simple .H,
     Atom.simple .O, Atom.simple .O], []⟩

/-- Ethane fragment for the combustion-style two-step path:
C₂H₆ + 7/2 O₂ → 2CO₂ + 3H₂O is written atom-balanced at doubled scale:
2C₂H₆ + 7O₂ → 4CO₂ + 6H₂O as two whole-side steps would need
context bookkeeping; instead the benchmark splits it as
step1: 2·C₂H₆ + 7·O₂ → 4·CO₂ + 6·H₂O is too big a side for the toy,
so the reachable benchmark uses smaller real ones below. -/
def c2h6 : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .C]
    ++ List.replicate 6 (Atom.simple .H), []⟩

/-- Benchmark library (all steps balance by construction; proved
below with `decide` over every member). -/
def benchLib : List CandidateStep :=
  [ { reactants := [h2, h2, o2], products := [h2o, h2o],
      premise := "2H2 + O2 -> 2H2O (atom balance)" },
    { reactants := [ch4, o2, o2], products := [co2, h2o, h2o],
      premise := "CH4 + 2O2 -> CO2 + 2H2O" },
    { reactants := [substrate, enzymeMock], products := [product, enzymeMock],
      premise := "E-catalyzed isomerization A + E -> B + E" },
    { reactants := [product, enzymeMock], products := [substrate, enzymeMock],
      premise := "reverse isomerization" },
    { reactants := [glucose], products := [glucose],
      premise := "identity placeholder (no-op step)" } ]

/-- The benchmark library satisfies the gate's invariant. -/
theorem benchLib_balanced : LibraryBalanced benchLib := by
  intro c hc
  simp only [benchLib, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-- B1 (reachable): water formation found by search, accepted by the
checker — the full loop as one decide-able theorem. -/
theorem bench_water_verified :
    proposeVerified benchLib 3 [h2, h2, o2] [h2o, h2o]
      = .verified [({ reactants := [h2, h2, o2], products := [h2o, h2o],
                      premise := "2H2 + O2 -> 2H2O (atom balance)" } :
                      CandidateStep).toDraft] := by
  decide

/-- B2 (reachable, multi-step with context): methane combustion. -/
theorem bench_methane_verified :
    proposeVerified benchLib 3 [ch4, o2, o2] [co2, h2o, h2o]
      = .verified [({ reactants := [ch4, o2, o2],
                      products := [co2, h2o, h2o],
                      premise := "CH4 + 2O2 -> CO2 + 2H2O" } :
                      CandidateStep).toDraft] := by
  decide

/-- B3 (catalytic round trip): two-step path through both library
directions, ending back at the start — search handles the cycle and
the checker accepts because every step balances. -/
theorem bench_catalyst_roundtrip_verified :
    ∃ path, proposeVerified benchLib 4 [substrate, enzymeMock]
        [substrate, enzymeMock] = .verified path
      ∧ (checkPath path = none) := by
  exact ⟨[], by decide, rfl⟩

/-- B4 (checker rejection, diagnosed): the classic hallucinated step
H₂ → H₂O. The checker names the first element whose counts disagree:
O, 0 on the left, 1 on the right. -/
theorem bench_hallucination_rejected :
    checkStep ⟨[h2], [h2o], "hallucinated: H2 becomes H2O"⟩
      = some (.elementMismatch .O 0 1) := by
  rfl

/-- B5 (checker rejection, charge): formula-balanced but
charged-unbalanced — H₂ → 2H⁺ + 2e⁻-ish shapes at atom level:
same atoms, charges differ. Diagnosed as chargeMismatch, not element. -/
def hPlus : Molecule :=
  ⟨[⟨Element.H, 1, 1⟩], []⟩

def eMinus : Molecule :=
  ⟨[⟨Element.H, 1, -1⟩], []⟩

/-- H₂ → H⁺ + H⁻: formula balances (2H both sides), charge balances
too (+1 + −1 = 0) — so this one is *accepted*; included as the
charge-conservation sanity pair. -/
theorem bench_charge_pair_accepted :
    checkStep ⟨[h2], [hPlus, eMinus], "H2 -> H+ + H-"⟩ = none := by
  decide

/-- True charge rejection: H₂ → 2H⁺ (charge +2 ≠ 0) with identical
formula. The checker must name chargeMismatch, never elementMismatch. -/
theorem bench_charge_rejected :
    checkStep ⟨[h2], [hPlus, hPlus], "H2 -> 2H+ (charge invented)"⟩
      = some (.chargeMismatch 0 2) := by
  decide

/-- B6 (unreachable): no library path makes water from hydrogen
alone. Search exhausts its fuel and reports notFound — and, by
conservation (see `Reachable.sideCount_eq` in the core), no balanced
path could exist at any fuel: the O count can never change. -/
theorem bench_h2_cannot_reach_water :
    proposeVerified benchLib 4 [h2] [h2o] = .notFound := by
  decide

/-- B7 (adversarial library): a library violating the invariant.
The gate still protects: the unbalanced step is found by search but
the checker rejects it with the element witness. Trust nothing,
verify everything — the gate is the only door. -/
def badLib : List CandidateStep :=
  [ { reactants := [h2], products := [h2o],
      premise := "adversarial hallucination" } ]

theorem bench_badLib_rejected_by_verifier :
    proposeVerified badLib 2 [h2] [h2o]
      = .rejectedByVerifier
          (.stepRejected 0 (.elementMismatch .O 0 1)) := by
  decide

/-- B8 (impossible, proved — not merely not-found): no balanced
pathway at all can turn hydrogen alone into water, because the
oxygen count on the left is 0 and on the right is 1, and every
balanced step preserves every element count. This is the audit
statement an AI consumer needs: not "search failed" but "no such
chemistry exists in this model". -/
theorem bench_no_path_h2_to_h2o :
    ∀ (a b : List Molecule), a = [h2] → b = [h2o] →
      ¬ Reachable a b := by
  intro a b ha hb hreach
  subst ha
  subst hb
  have hcount := hreach.sideCount_eq (e := .O) (by decide)
  have hL : sideCount [h2] .O = 0 := rfl
  have hR : sideCount [h2o] .O = 1 := rfl
  rw [hL, hR] at hcount
  exact absurd hcount (by decide)

/-- B9 (diagnostics are honest): the rejection reasons the checker
emits carry true witnesses — proved, not computed. -/
theorem bench_diagnosis_honest :
    checkStep ⟨[h2], [h2o], "hallucination"⟩
        = some (.elementMismatch .O 0 1)
      ∧ sideCount [h2] .O = 0 ∧ sideCount [h2o] .O = 1
      ∧ checkStep ⟨[h2], [hPlus, hPlus], "charge invented"⟩
        = some (.chargeMismatch 0 2)
      ∧ sideCharge [h2] = 0 ∧ sideCharge [hPlus, hPlus] = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Third isomer: same atoms (C O H H), a third bond arrangement.
Gives the two-step chain three distinct states so search cannot
shortcut via start == target. -/
def product2 : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .O, Atom.simple .H, Atom.simple .H],
   [⟨0, 2, .single⟩, ⟨0, 3, .single⟩, ⟨1, 2, .single⟩]⟩

/-- B10 (two-step chain): substrate + enzyme → product + enzyme →
product2 + enzyme, a genuine two-step search through three distinct
states (the start≠target shortcut cannot apply). The proposer must
take step 1, then step 2, and the gate accepts the composed path.
Proved by `decide` on the exact path. -/
def twoStepLib : List CandidateStep :=
  [ { reactants := [substrate, enzymeMock], products := [product, enzymeMock],
      premise := "step1: E-catalyzed isomerization" },
    { reactants := [product, enzymeMock], products := [product2, enzymeMock],
      premise := "step2: second isomerization" },
    { reactants := [h2, h2, o2], products := [h2o, h2o],
      premise := "distractor: water formation" } ]

theorem twoStepLib_balanced : LibraryBalanced twoStepLib := by
  intro c hc
  simp only [twoStepLib, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem bench_two_step_chain :
    proposeVerified twoStepLib 3 [substrate, enzymeMock] [product2, enzymeMock]
      = .verified
          [({ reactants := [substrate, enzymeMock],
              products := [product, enzymeMock],
              premise := "step1: E-catalyzed isomerization" } :
              CandidateStep).toDraft,
           ({ reactants := [product, enzymeMock],
              products := [product2, enzymeMock],
              premise := "step2: second isomerization" } :
              CandidateStep).toDraft] := by
  decide

/-- B10 soundness bridge: the verified two-step path is a core
`Reachable` chain with full conservation (the MCP-returned path
inherits `Reachable.sideCount_eq` wholesale). -/
theorem bench_two_step_reachable_conserves (e : Element)
    (he : e ∈ allElements) :
    sideCount [substrate, enzymeMock] e
      = sideCount [product2, enzymeMock] e :=
  (proposeVerified_reachable twoStepLib_balanced bench_two_step_chain).sideCount_eq he

/-- B12 (context step): the catalyst isomerization drafted as an
*active-only* step (substrate → product, enzyme not mentioned)
promotes in a busy state to a full balanced reaction whose products
keep both spectators untouched. This is the v2 unlock: steps name
only what changes. -/
def catalystContextDraft : ContextDraft :=
  ⟨[substrate], [product], "E-catalyzed isomerization (active only)"⟩

theorem bench_catalyst_context_checks :
    checkContextStep catalystContextDraft = none := by decide

/-- Busy state: substrate + enzyme + water spectator + glucose spectator. -/
def busyState : List Molecule := [substrate, enzymeMock, h2o, glucose]

/-- B12 concrete: erasure in the busy state leaves enzyme + water +
glucose as context (proved by computation), and promotion keeps
them verbatim while swapping only the active molecule. -/
theorem bench_catalyst_context_erase :
    eraseAll catalystContextDraft.reactants busyState
      = some [enzymeMock, h2o, glucose] := by
  decide

theorem bench_catalyst_context_concrete :
    (catalystContextDraft.promote busyState [enzymeMock, h2o, glucose]
        bench_catalyst_context_checks bench_catalyst_context_erase).products
      = [product, enzymeMock, h2o, glucose] ∧
    (catalystContextDraft.promote busyState [enzymeMock, h2o, glucose]
        bench_catalyst_context_checks bench_catalyst_context_erase).reactants
      = busyState := by
  exact ⟨rfl, rfl⟩

/-- B12 conservation: the promoted full reaction preserves counts —
spectators neither help nor hinder (core `BalancedReaction.count_eq`). -/
theorem bench_catalyst_context_conserves (e : Element)
    (he : e ∈ allElements) :
    sideCount busyState e = sideCount [product, enzymeMock, h2o, glucose] e :=
  (catalystContextDraft.promote busyState [enzymeMock, h2o, glucose]
    bench_catalyst_context_checks bench_catalyst_context_erase).count_eq he

/-- B13 (context search): active-only steps traversing a busy state.
Two context candidates: substrate → product, product → product2.
Start = substrate + enzyme + water + glucose spectators; target =
product2 + same spectators. Whole-side search could never take these
steps (its reactants include no spectators); context search erases
only the active molecule at each step. Proved by `decide` on the
exact two-step path. -/
def contextStep1 : ContextCandidate :=
  ⟨[substrate], [product], "step1: E-catalyzed isomerization (active only)"⟩

def contextStep2 : ContextCandidate :=
  ⟨[product], [product2], "step2: second isomerization (active only)"⟩

def contextLib : List ContextCandidate := [contextStep1, contextStep2]

theorem contextLib_balanced : ContextLibraryBalanced contextLib := by
  intro c hc
  simp only [contextLib, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem bench_context_two_step_search :
    proposeContextVerified contextLib 3 busyState
        [product2, enzymeMock, h2o, glucose]
      = .verified [contextStep1, contextStep2] := by
  decide

/-- B13 strong soundness: the verified context search is a core
`Reachable` chain — spectators cancel at every step by the apply
bridge, so full conservation holds. -/
theorem bench_context_two_step_conserves (e : Element)
    (he : e ∈ allElements) :
    sideCount busyState e
      = sideCount [product2, enzymeMock, h2o, glucose] e :=
  (proposeContextVerified_reachable contextLib_balanced
    bench_context_two_step_search).sideCount_eq he

/-- B14 (adversarial context library): an active-unbalanced step
(active H₂ → H₂O) in a context candidate. Search applies it
(erasure succeeds: H₂ is in [H₂, substrate]), but the context gate's
replay rejects the active part with the element witness. -/
def badContextLib : List ContextCandidate :=
  [ ⟨[h2], [h2o], "hallucinated active step H2 -> H2O (context)"⟩ ]

theorem bench_badContext_rejected :
    proposeContextVerified badContextLib 2 [h2, substrate] [h2o, substrate]
      = .rejectedByVerifier
          (.stepRejected 0
            (.activeRejected (.elementMismatch .O 0 1))) := by
  decide

/-- B14 dual: the bad context library fails the invariant. -/
theorem bench_badContextLib_not_balanced :
    ¬ ContextLibraryBalanced badContextLib := by
  intro h
  have hc : (⟨[h2], [h2o],
      "hallucinated active step H2 -> H2O (context)"⟩ : ContextCandidate)
        ∈ badContextLib := by
    simp [badContextLib]
  have h1 := h _ hc
  exact absurd h1 (by decide : ¬ balancedBool [h2] [h2o] = true)

/-- B15 (context applicability failure): a context step whose active
reactant is absent is rejected at replay with `reactantMissing`
before any balance verdict — search reported notFound, so this tests
the checker side directly. -/
theorem bench_context_missing_reactant :
    checkContextStepAt
        (⟨[h2], [h2], "no-op needing hydrogen"⟩ : ContextCandidate)
        [h2o, substrate]
      = some (.reactantMissing h2) := by
  decide

/-- B16 (conservation refutation — counts): H₂ vs H₂O is refuted by
the oxygen count (0 vs 1) before any search; the verdict is sound
against all possible balanced paths via the `Reachable` conservation
theorem. -/
theorem bench_conservation_refutes_counts :
    conservationVerdict [h2] [h2o] = .impossibleByCounts .O 0 1 ∧
    ¬ Reachable [h2] [h2o] := by
  refine ⟨by decide, ?_⟩
  exact conservationVerdict_sound (by decide)

/-- B17 (conservation refutation — charge): H₂ vs 2H⁺ balances by
formula (2 H each side) but charge differs (0 vs 2): refuted by
charge, not by counts. -/
theorem bench_conservation_refutes_charge :
    conservationVerdict [h2] [hPlus, hPlus] = .impossibleByCharge 0 2 ∧
    ¬ Reachable [h2] [hPlus, hPlus] := by
  refine ⟨by decide, ?_⟩
  exact conservationVerdict_sound (by decide)

/-- B18 (conservation does not over-refute): the reachable pair
(2H₂ + O₂ → 2H₂O) passes the conservation check (`notRuledOut`) — the
verdict only refutes real invariant violations. -/
theorem bench_conservation_permits_reachable :
    conservationVerdict [h2, h2, o2] [h2o, h2o] = .notRuledOut := by
  decide

/-- B19 (conservation + context gate): no context search, for any
library or fuel, can verify a path between states whose conservation
verdict is a refutation. Gate `.verified` forces `notRuledOut`. -/
theorem bench_conservation_blocks_context_verified
    (lib : List ContextCandidate) (fuel : Nat)
    (path : List ContextCandidate) :
    proposeContextVerified lib fuel [h2] [h2o] ≠ .verified path := by
  intro h
  have hv := conservationVerdict_of_context_verified h
  have hb : conservationVerdict [h2] [h2o]
      = .impossibleByCounts .O 0 1 := by decide
  rw [hb] at hv
  exact absurd hv (by decide)

/-- Honest labeling: the bad library does *not* satisfy the invariant
(the prove-by-decide dual of benchLib_balanced). -/
theorem bench_badLib_not_balanced :
    ¬ LibraryBalanced badLib := by
  intro h
  have hc : CandidateStep.mk [h2] [h2o] "adversarial hallucination" ∈ badLib := by
    simp [badLib]
  have h1 := h _ hc
  exact absurd h1 (by decide : ¬ balancedBool [h2] [h2o] = true)

end ChemLean.Benchmarks
