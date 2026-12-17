import ChemLean.Context
import ChemLean.Propose
import ChemLean.Pathway

namespace ChemLean

/-! Context proposers (v2 search half).

Whole-side search forced spectators into every state. Here a state
evolves by *erasure*: a context candidate applies wherever its active
reactants appear as a sub-multiset, spectators ride along untouched,
and every intermediate state is a first-class `List Molecule`. The
gate replays the path step-by-step through the context checker +
promotion, so search remains untrusted and only kernel-checked paths
escape. -/

/-- Why a context path was rejected. Active-part reasons reuse the
checker verdict; applicability names the main missing active
reactant, and step indices wrap failures exactly like v1. -/
inductive ContextRejectReason
  | /-- The active part itself is unbalanced (checker witness). -/
      activeRejected (reason : RejectReason)
  | /-- The active reactants are not all present in the current state. -/
      reactantMissing (missing : Molecule)
  | /-- Pathway step `index` failed with `reason`. -/
      stepRejected (index : Nat) (reason : ContextRejectReason)
deriving Repr, DecidableEq

/-- A context candidate is a `ContextDraft` viewed as library data:
same fields, library-facing name. Conversion is the identity on
fields because drafts *are* the library format for context steps. -/
abbrev ContextCandidate := ContextDraft

/-- Apply one context candidate to a state: erase active reactants,
append active products. `none` iff some active reactant is absent. -/
def applyContext (c : ContextCandidate) (s : List Molecule) :
    Option (List Molecule) :=
  (eraseAll c.reactants s).map fun ctx => c.products ++ ctx

/-- The synthesised whole-side draft for one applied step, rendered
for agents: premise + active sides (spectators omitted by design). -/
def contextStepDraft (c : ContextCandidate) : DraftStep :=
  ⟨c.reactants, c.products, c.premise⟩

/-- One-step context expansion: every candidate that applies to `s`,
paired with its successor state and the candidate that produced it. -/
def contextNextStates (lib : List ContextCandidate) (s : List Molecule) :
    List (List Molecule × ContextCandidate) :=
  lib.filterMap fun c =>
    (applyContext c s).map fun s' => (s', c)

/-- Fuel-bounded DFS over context states. Returns the context path
(first found within fuel) or none. Fuel keeps cyclic libraries total. -/
def searchContextPath (lib : List ContextCandidate) :
    Nat → List Molecule → List Molecule → Option (List ContextCandidate)
  | 0, s, t => if t = s then some [] else none
  | f + 1, s, t =>
      if t = s then some []
      else
        findSome' (contextNextStates lib s) fun (s', c) =>
          (searchContextPath lib f s' t).map (c :: ·)

/-- Trusted gate result for context paths. -/
inductive ContextProposeResult
  | /-- Verifier accepted: the context path (active steps only). -/
      verified (path : List ContextCandidate)
  | /-- No path within fuel. -/
      notFound
  | /-- The found path failed replay (active balance or applicability). -/
      rejectedByVerifier (reason : ContextRejectReason)
deriving Repr, DecidableEq

/-- Replay one context step against a state: applicability first
(erasure), then active balance. `some r` names the precise failure. -/
def checkContextStepAt (d : ContextCandidate) (s : List Molecule) :
    Option ContextRejectReason :=
  match eraseAll d.reactants s with
  | none =>
      -- name the first active reactant absent from the state
      match d.reactants.find? (fun m => !(m ∈ s)) with
      | some m => some (.reactantMissing m)
      | none => some (.activeRejected (.elementMismatch .H 0 0)) -- unreachable
  | some _ctx =>
      match checkContextStep d with
      | none => none
      | some r => some (.activeRejected r)

/-- Replay a whole context path from `start`, threading the state
and naming the first failing step. Acceptance needs every step both
applicable and active-balanced. -/
def checkContextPathAux (idx : Nat) (s : List Molecule) :
    List ContextCandidate → Option ContextRejectReason
  | [] => none
  | c :: cs =>
      match checkContextStepAt c s with
      | some r => some (.stepRejected idx r)
      | none =>
          match applyContext c s with
          | none => some (.stepRejected idx (.activeRejected (.elementMismatch .H 0 0)))
          | some s' => checkContextPathAux (idx + 1) s' cs

/-- Check a context path from `start` (index 0 at the first step). -/
def checkContextPath (start : List Molecule) (path : List ContextCandidate) :
    Option ContextRejectReason :=
  checkContextPathAux 0 start path

/-- Trusted gate: search, then replay-check. Only an accepted path
escapes; everything else is a typed diagnosis. -/
def proposeContextVerified (lib : List ContextCandidate) (fuel : Nat)
    (start target : List Molecule) : ContextProposeResult :=
  match searchContextPath lib fuel start target with
  | none => .notFound
  | some path =>
      match checkContextPath start path with
      | none => .verified path
      | some r => .rejectedByVerifier r

/-- The context library invariant: every active part balances. -/
def ContextLibraryBalanced (lib : List ContextCandidate) : Prop :=
  ∀ c ∈ lib, balancedBool c.reactants c.products = true

/-- After one accepted step, the remainder still accepts when replayed
from the successor state — the threading lemma for soundness. -/
theorem checkContextStepAt_none_apply {c : ContextCandidate} {s : List Molecule}
    (h : checkContextStepAt c s = none) :
    ∃ s', applyContext c s = some s' := by
  unfold checkContextStepAt at h
  cases herase : eraseAll c.reactants s with
  | none =>
      cases hfind : c.reactants.find? (fun m => !(m ∈ s)) with
      | some m => simp [herase, hfind] at h
      | none => simp [herase, hfind] at h
  | some ctx =>
      refine ⟨c.products ++ ctx, ?_⟩
      simp [applyContext, herase]

/-- A context path is threaded forward by erasure: run it from `s`. -/
def runContextPath (s : List Molecule) : List ContextCandidate →
    Option (List Molecule)
  | [] => some s
  | c :: cs =>
      match applyContext c s with
      | none => none
      | some s' => runContextPath s' cs

/-- Acceptance does not depend on the starting index (labels only). -/
theorem checkContextPathAux_none_iff :
    ∀ (i j : Nat) (s : List Molecule) (ps : List ContextCandidate),
      checkContextPathAux i s ps = none ↔
        checkContextPathAux j s ps = none := by
  intro i j s ps
  induction ps generalizing i j s with
  | nil => exact Iff.rfl
  | cons d ds ih =>
      cases hcs : checkContextStepAt d s with
      | some r =>
          simp [checkContextPathAux, hcs]
      | none =>
          obtain ⟨s1, hs1⟩ := checkContextStepAt_none_apply hcs
          simp only [checkContextPathAux, hcs]
          rw [hs1]
          exact ih (i := i + 1) (j := j + 1) (s := s1)

/-- Context soundness (replay): under the library invariant, a
found context path always replay-accepts from its start. The gate
re-checks anyway; this theorem says search and checker agree. -/
theorem searchContextPath_checks {lib : List ContextCandidate}
    (hbal : ContextLibraryBalanced lib) :
    ∀ {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate},
      searchContextPath lib fuel s t = some path →
      checkContextPath s path = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t path h
      simp only [searchContextPath] at h
      by_cases ht : t = s
      · rw [if_pos ht] at h
        simp at h
        subst h
        rfl
      · rw [if_neg ht] at h
        simp at h
  | succ f ih =>
      intro s t path h
      simp only [searchContextPath] at h
      by_cases hts : t = s
      · rw [if_pos hts] at h
        simp at h
        subst h
        rfl
      · rw [if_neg hts] at h
        obtain ⟨⟨s', c⟩, hmem, hsome⟩ := findSome'_mem h
        simp only [contextNextStates, List.mem_filterMap] at hmem
        obtain ⟨c', hcLib, happly⟩ := hmem
        obtain ⟨a, ha, hpair⟩ := Option.map_eq_some_iff.mp happly
        obtain ⟨ha1, ha2⟩ := Prod.mk.inj hpair
        rw [ha1] at ha
        rw [ha2] at ha hcLib
        have happ : applyContext c s = some s' := ha
        have htail : ∃ tail, searchContextPath lib f s' t = some tail ∧
            path = c :: tail := by
          obtain ⟨tail, htail, hpa⟩ :=
            Option.map_eq_some_iff.mp hsome
          exact ⟨tail, htail, hpa.symm⟩
        obtain ⟨tail, htail, rfl⟩ := htail
        have htailOk0 : checkContextPathAux 0 s' tail = none :=
          ih htail
        have htailOk : checkContextPathAux 1 s' tail = none :=
          (checkContextPathAux_none_iff 0 1 s' tail).mp htailOk0
        have herase : ∃ ctx, eraseAll c.reactants s = some ctx := by
          cases hcd : eraseAll c.reactants s with
          | some ctx => exact ⟨ctx, rfl⟩
          | none =>
              exfalso
              have hnone : applyContext c s = none := by
                simp [applyContext, hcd]
              rw [hnone] at happ
              cases happ
        obtain ⟨ctx, herase'⟩ := herase
        have hbalc : checkContextStep c = none :=
          checkStep_none_of_balanced (hbal c hcLib)
        have hstepOk : checkContextStepAt c s = none := by
          unfold checkContextStepAt
          rw [herase']
          dsimp only
          rw [hbalc]
        have hsomeCtx : applyContext c s = some (c.products ++ ctx) := by
          simp [applyContext, herase']
        rw [hsomeCtx] at happ
        have hs' : c.products ++ ctx = s' := Option.some.inj happ
        subst hs'
        have hwhole : checkContextPathAux 0 s (c :: tail) = none := by
          simp only [checkContextPathAux, hstepOk, hsomeCtx]
          exact htailOk
        exact hwhole

/-- Every replay-accepted context path, threaded forward, lands at a
state Reachable from the start: each accepted step promotes (active
balance + erasure witness) to a full `BalancedReaction`. -/
theorem checkContextPathAux_run_reachable :
    ∀ (idx : Nat) (s : List Molecule) (path : List ContextCandidate),
      checkContextPathAux idx s path = none →
      ∃ t, runContextPath s path = some t ∧ Reachable s t := by
  intro idx s path
  induction path generalizing idx s with
  | nil =>
      intro _
      exact ⟨s, rfl, Reachable.refl s⟩
  | cons c cs ih =>
      intro h
      have hstep : checkContextStepAt c s = none := by
        cases hcs : checkContextStepAt c s with
        | none => rfl
        | some r =>
            have h2 := h
            simp only [checkContextPathAux, hcs] at h2
            cases h2
      obtain ⟨s', happ⟩ := checkContextStepAt_none_apply hstep
      have htail : checkContextPathAux (idx + 1) s' cs = none := by
        have h2 := h
        simp only [checkContextPathAux, hstep] at h2
        rw [happ] at h2
        exact h2
      obtain ⟨t, hrun, hreach⟩ := ih (idx := idx + 1) (s := s') htail
      have herase : ∃ ctx, eraseAll c.reactants s = some ctx := by
        cases hcd : eraseAll c.reactants s with
        | some ctx => exact ⟨ctx, rfl⟩
        | none =>
            exfalso
            have hnone : applyContext c s = none := by
              simp [applyContext, hcd]
            rw [hnone] at happ
            cases happ
      obtain ⟨ctx, herase'⟩ := herase
      have hbalc : checkContextStep c = none := by
        unfold checkContextStepAt at hstep
        rw [herase'] at hstep
        cases hcc : checkContextStep c with
        | none => rfl
        | some r =>
            have h2 := hstep
            rw [hcc] at h2
            cases h2
      have hsomeCtx : applyContext c s = some (c.products ++ ctx) := by
        simp [applyContext, herase']
      rw [hsomeCtx] at happ
      have hs' : c.products ++ ctx = s' := Option.some.inj happ
      refine ⟨t, ?_, ?_⟩
      · have hrun' : runContextPath (c.products ++ ctx) cs = some t := by
          rw [hs']
          exact hrun
        show (match applyContext c s with
              | none => none
              | some s' => runContextPath s' cs) = some t
        rw [hsomeCtx]
        exact hrun'
      · exact Reachable.step
          (⟨s, c.products ++ ctx,
            balancedBool_apply ((checkContextStep_eq_none_iff c).mp hbalc)
              herase'⟩ : BalancedReaction)
          rfl hs' hreach

/-- The search threads its found path forward to the target state. -/
theorem searchContextPath_run {lib : List ContextCandidate} :
    ∀ {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate},
      searchContextPath lib fuel s t = some path →
      runContextPath s path = some t := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t path h
      simp only [searchContextPath] at h
      by_cases ht : t = s
      · rw [if_pos ht] at h
        simp at h
        subst h
        subst ht
        rfl
      · rw [if_neg ht] at h
        simp at h
  | succ f ih =>
      intro s t path h
      simp only [searchContextPath] at h
      by_cases hts : t = s
      · rw [if_pos hts] at h
        simp at h
        subst h
        subst hts
        rfl
      · rw [if_neg hts] at h
        obtain ⟨⟨s', c⟩, hmem, hsome⟩ := findSome'_mem h
        simp only [contextNextStates, List.mem_filterMap] at hmem
        obtain ⟨c', hcLib, happly⟩ := hmem
        obtain ⟨a, ha, hpair⟩ := Option.map_eq_some_iff.mp happly
        obtain ⟨ha1, ha2⟩ := Prod.mk.inj hpair
        rw [ha1] at ha
        rw [ha2] at ha hcLib
        have htail : ∃ tail, searchContextPath lib f s' t = some tail ∧
            path = c :: tail := by
          obtain ⟨tail, htail, hpa⟩ :=
            Option.map_eq_some_iff.mp hsome
          exact ⟨tail, htail, hpa.symm⟩
        obtain ⟨tail, htail, rfl⟩ := htail
        have hrunTail : runContextPath s' tail = some t := ih htail
        show (match applyContext c s with
              | none => none
              | some s' => runContextPath s' tail) = some t
        rw [ha]
        exact hrunTail

/-- The context gate's soundness: a verified result always carries a
replay-accepted context path. -/
theorem proposeContextVerified_sound {lib : List ContextCandidate}
    (hbal : ContextLibraryBalanced lib) {fuel : Nat} {s t : List Molecule}
    {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    checkContextPath s path = none := by
  have hsearch : searchContextPath lib fuel s t = some path := by
    unfold proposeContextVerified at h
    cases hs : searchContextPath lib fuel s t with
    | none => simp [hs] at h
    | some p =>
        rw [hs] at h
        cases hp : checkContextPath s p with
        | none =>
            simp only [hp] at h
            simp only [ContextProposeResult.verified.injEq] at h
            rw [h]
        | some r =>
            simp only [hp] at h
            simp at h
  exact searchContextPath_checks hbal hsearch

/-- Gate acceptance alone (no library invariant): `.verified` means
the gate itself replayed the path from `s` (`checkContextPath = none`).
Runtime behavior is exactly this — the gate re-checks every path. -/
theorem proposeContextVerified_gate_checked {lib : List ContextCandidate}
    {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    checkContextPath s path = none := by
  unfold proposeContextVerified at h
  cases hs : searchContextPath lib fuel s t with
  | none => simp [hs] at h
  | some p =>
      rw [hs] at h
      cases hp : checkContextPath s p with
      | none =>
          simp only [hp] at h
          simp only [ContextProposeResult.verified.injEq] at h
          rw [h] at hp
          exact hp
      | some r =>
          simp only [hp] at h
          simp at h

/-- Gate acceptance extracts the found search path. -/
theorem proposeContextVerified_search {lib : List ContextCandidate}
    {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    searchContextPath lib fuel s t = some path := by
  unfold proposeContextVerified at h
  cases hs : searchContextPath lib fuel s t with
  | none => simp [hs] at h
  | some p =>
      rw [hs] at h
      cases hp : checkContextPath s p with
      | none =>
          simp only [hp] at h
          simp only [ContextProposeResult.verified.injEq] at h
          rw [h]
      | some r =>
          simp only [hp] at h
          simp at h

/-- Unconditional gate reachability: `.verified` alone (no library
invariant) gives `Reachable s t` — replay-accepted paths thread to the
target and every accepted step promotes to a `BalancedReaction`. -/
theorem proposeContextVerified_reachable_gate {lib : List ContextCandidate}
    {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    Reachable s t := by
  have hcheck : checkContextPath s path = none :=
    proposeContextVerified_gate_checked h
  have hsearch : searchContextPath lib fuel s t = some path :=
    proposeContextVerified_search h
  have hcheck0 : checkContextPathAux 0 s path = none := hcheck
  obtain ⟨t', hrun', hreach⟩ :=
    checkContextPathAux_run_reachable 0 s path hcheck0
  have hrun : runContextPath s path = some t :=
    searchContextPath_run hsearch
  rw [hrun] at hrun'
  have ht : t = t' := Option.some.inj hrun'
  subst ht
  exact hreach

/-- Strong context soundness: a verified context path is a core
`Reachable` chain from start to target — spectators cancel by the
apply bridge at every step, so conservation holds wholesale. -/
theorem proposeContextVerified_reachable {lib : List ContextCandidate}
    (hbal : ContextLibraryBalanced lib) {fuel : Nat} {s t : List Molecule}
    {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    Reachable s t := by
  have hcheck : checkContextPath s path = none :=
    proposeContextVerified_sound hbal h
  have hsearch : searchContextPath lib fuel s t = some path := by
    unfold proposeContextVerified at h
    cases hs : searchContextPath lib fuel s t with
    | none => simp [hs] at h
    | some p =>
        rw [hs] at h
        cases hp : checkContextPath s p with
        | none =>
            simp only [hp] at h
            simp only [ContextProposeResult.verified.injEq] at h
            rw [h]
        | some r =>
            simp only [hp] at h
            simp at h
  have hcheck0 : checkContextPathAux 0 s path = none := hcheck
  obtain ⟨t', hrun', hreach⟩ :=
    checkContextPathAux_run_reachable 0 s path hcheck0
  have hrun : runContextPath s path = some t :=
    searchContextPath_run hsearch
  rw [hrun] at hrun'
  have ht : t = t' := Option.some.inj hrun'
  subst ht
  exact hreach

/-- One context step rendered for agents (active sides only). -/
def renderContextStep (c : ContextCandidate) : String :=
  renderStep (contextStepDraft c)

/-- A verified context path rendered one step per line. -/
def renderContextPath (path : List ContextCandidate) : String :=
  joinWith "\n" (path.map renderContextStep)

end ChemLean
