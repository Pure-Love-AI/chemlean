import ChemLean.ContextPropose
import ChemLean.Impossible
import ChemLean.Examples

namespace ChemLean.Glycolysis

open ChemLean

/-! Glycolysis-shaped toy network (Q3 agent-env showcase).

Upper glycolysis, formula-faithful: hexokinase, phosphoglucose
isomerase, phosphofructokinase, aldolase, triose-phosphate isomerase.
Every step is a *context* candidate (active molecules only): the
adenylate and water spectators ride along by erasure, never named in
the draft.

Molecules are atom-explicit with real molecular formulas; isomers
(G6P/F6P, DHAP/G3P) are distinct values by atom order — the graph/
bond layer distinction awaits the structural layer (documented
simplification, not a chemistry claim). -/

/-- Build an atom list from (element, count) pairs. -/
def atomsOf (pairs : List (Element × Nat)) : List Atom :=
  pairs.flatMap fun (e, n) => List.replicate n (Atom.simple e)

def molOf (pairs : List (Element × Nat)) : Molecule :=
  ⟨atomsOf pairs, []⟩

/-- Glucose C₆H₁₂O₆. -/
def glc : Molecule := molOf [(.C, 6), (.H, 12), (.O, 6)]

/-- ATP C₁₀H₁₆N₅O₁₃P₃ (neutral-form formula bookkeeping). -/
def atp : Molecule := molOf [(.C, 10), (.H, 16), (.N, 5), (.O, 13), (.P, 3)]

/-- ADP C₁₀H₁₅N₅O₁₀P₂. -/
def adp : Molecule := molOf [(.C, 10), (.H, 15), (.N, 5), (.O, 10), (.P, 2)]

/-- Glucose-6-phosphate C₆H₁₃O₉P. -/
def g6p : Molecule := molOf [(.C, 6), (.H, 13), (.O, 9), (.P, 1)]

/-- Fructose-6-phosphate C₆H₁₃O₉P (same formula, distinct value by
atom order — toy encoding of an isomer). -/
def f6p : Molecule := molOf [(.C, 6), (.O, 9), (.H, 13), (.P, 1)]

/-- Fructose-1,6-bisphosphate C₆H₁₄O₁₂P₂. -/
def fbp : Molecule := molOf [(.C, 6), (.H, 14), (.O, 12), (.P, 2)]

/-- Dihydroxyacetone phosphate C₃H₇O₆P. -/
def dhap : Molecule := molOf [(.C, 3), (.H, 7), (.O, 6), (.P, 1)]

/-- Glyceraldehyde-3-phosphate C₃H₇O₆P (distinct value from DHAP by
atom order). -/
def g3p : Molecule := molOf [(.C, 3), (.O, 6), (.H, 7), (.P, 1)]

/-- Step 1 — hexokinase: glc + ATP → G6P + ADP. -/
def hexokinase : ContextCandidate :=
  ⟨[glc, atp], [g6p, adp], "hexokinase: glucose + ATP -> G6P + ADP"⟩

/-- Step 2 — phosphoglucose isomerase: G6P → F6P. -/
def pgi : ContextCandidate :=
  ⟨[g6p], [f6p], "phosphoglucose isomerase: G6P -> F6P"⟩

/-- Step 3 — phosphofructokinase: F6P + ATP → FBP + ADP. -/
def pfk : ContextCandidate :=
  ⟨[f6p, atp], [fbp, adp], "phosphofructokinase: F6P + ATP -> FBP + ADP"⟩

/-- Step 4 — aldolase: FBP → DHAP + G3P. -/
def aldolase : ContextCandidate :=
  ⟨[fbp], [dhap, g3p], "aldolase: FBP -> DHAP + G3P"⟩

/-- Step 5 — triose-phosphate isomerase: DHAP → G3P. -/
def tpi : ContextCandidate :=
  ⟨[dhap], [g3p], "triose-phosphate isomerase: DHAP -> G3P"⟩

/-- Upper-glycolysis context library. -/
def glycolysisLib : List ContextCandidate :=
  [hexokinase, pgi, pfk, aldolase, tpi]

/-- Starting state: one glucose, two ATP (no ADP yet). -/
def glycolysisStart : List Molecule := [glc, atp, atp]

/-- Target state after upper glycolysis: two G3P + two ADP. -/
def glycolysisTarget : List Molecule := [g3p, g3p, adp, adp]

/-- Every active part of the toy library balances. -/
theorem glycolysisLib_balanced : ContextLibraryBalanced glycolysisLib := by
  intro c hc
  simp only [glycolysisLib, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-- B20 (glycolysis-shaped agent task): the verified context search
drives glucose + 2 ATP through five active-only steps to 2 G3P +
2 ADP, spectators untouched. Proved by `decide` on the exact path. -/
theorem bench_glycolysis_upper_verified :
    proposeContextVerified glycolysisLib 6 glycolysisStart glycolysisTarget
      = .verified [hexokinase, pgi, pfk, aldolase, tpi] := by
  decide

/-- B20 strong soundness (unconditional gate reachability): the
verified glycolysis path is a core `Reachable` chain, so conservation
holds wholesale — the gate itself is the only door. -/
theorem bench_glycolysis_upper_conserves (e : Element)
    (he : e ∈ allElements) :
    sideCount glycolysisStart e = sideCount glycolysisTarget e :=
  (proposeContextVerified_reachable_gate
    bench_glycolysis_upper_verified).sideCount_eq he

/-- B21 (metabolic impossibility, proved): starting from glucose +
2 ATP, no balanced pathway can reach 2 G3P + 2 ATP (the ATP-
regenerating "free" cleavage claim). Carbon counts agree (26 = 26),
but hydrogen differs (44 vs 46): conservation refutes it. -/
def atpRegenTarget : List Molecule := [g3p, g3p, atp, atp]

theorem bench_glycolysis_atp_regen_impossible :
    conservationVerdict glycolysisStart atpRegenTarget
        = .impossibleByCounts .H 44 46 ∧
    ¬ Reachable glycolysisStart atpRegenTarget := by
  refine ⟨by decide, ?_⟩
  exact conservationVerdict_sound (by decide)

/-- B22 (conservation + gate on the glycolysis toy): no library and
no fuel can make the context gate verify a path to the ATP-
regenerating target — the impossibility is global. -/
theorem bench_glycolysis_atp_regen_cannot_verify
    (lib : List ContextCandidate) (fuel : Nat)
    (path : List ContextCandidate) :
    proposeContextVerified lib fuel glycolysisStart atpRegenTarget
      ≠ .verified path := by
  intro h
  have hv := conservationVerdict_of_context_verified h
  have hb : conservationVerdict glycolysisStart atpRegenTarget
      = .impossibleByCounts .H 44 46 := by decide
  rw [hb] at hv
  exact absurd hv (by decide)

end ChemLean.Glycolysis
