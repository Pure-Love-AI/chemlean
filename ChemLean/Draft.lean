import ChemLean.Reaction

namespace ChemLean

/-! The draft-and-check layer (Q2).

An AI (or a human) drafts candidate chemistry as *data* — plain molecule
lists with no proofs attached. The checker below is the kernel-side
auditor: every draft either promotes to a proof-carrying
`BalancedReaction` or is rejected with a named, inspectable reason
(which element, which charge, which step). Diagnostics are data, so a
repair loop can consume them; no silent failure anywhere in this file.

Correctness contract (proved below, not just intended):
`checkStep` accepts exactly the balanced drafts, and an accepted draft
promotes to a `BalancedReaction` that the rest of the core can reason
about. Nothing that is not balanced can pass. -/

/-- A drafted reaction: molecules only, no proof. This is the shape an
AI drafter emits — identifiers resolved to `Molecule` values first,
so balance checking is the only physics the checker must judge. -/
structure DraftStep where
  reactants : List Molecule
  products : List Molecule
  /-- The drafter's stated premises for this step (ledger input). -/
  premise : String
deriving Repr, DecidableEq

/-- Why a draft was rejected. Carries witnesses: the first offending
element with both counts, or the two charges, or the step index for
pathway failures. A repair loop can act on every variant. -/
inductive RejectReason
  | /-- Reactant side does not balance some element:
      `reactantCount ≠ productCount` for `element`. -/
      elementMismatch (element : Element) (reactantCount productCount : Nat)
  | /-- Formula balances but total charge does not. -/
      chargeMismatch (reactantCharge productCharge : Int)
  | /-- Pathway step `index` (0-based) was rejected. -/
      stepRejected (index : Nat) (reason : RejectReason)
deriving Repr, DecidableEq

/-- First element in `l` (list order) whose counts disagree on the two
sides, with both counts; none if every listed element balances. -/
def firstMismatch : List Molecule → List Molecule → List Element →
    Option (Element × Nat × Nat)
  | _, _, [] => none
  | a, b, e :: es =>
      if sideCount a e = sideCount b e then firstMismatch a b es
      else some (e, sideCount a e, sideCount b e)

/-- Witness correctness: a reported mismatch really mismatches. -/
theorem firstMismatch_some {a b : List Molecule} :
    ∀ {l : List Element} {e : Element} {ra pr : Nat},
      firstMismatch a b l = some (e, ra, pr) →
      e ∈ l ∧ sideCount a e = ra ∧ sideCount b e = pr ∧ ra ≠ pr := by
  intro l
  induction l with
  | nil =>
      intro e ra pr h
      simp [firstMismatch] at h
  | cons x xs ih =>
      intro e ra pr h
      by_cases hx : sideCount a x = sideCount b x
      · have h2 : firstMismatch a b xs = some (e, ra, pr) := by
          simpa [firstMismatch, hx] using h
        obtain ⟨he, h1, h2', h3⟩ := ih h2
        exact ⟨List.mem_cons_of_mem x he, h1, h2', h3⟩
      · have h3 : (x, sideCount a x, sideCount b x) = (e, ra, pr) := by
          simpa [firstMismatch, hx] using h
        simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact ⟨List.mem_cons_self, rfl, rfl, hx⟩

/-- No mismatch reported means every listed element balances. -/
theorem firstMismatch_none {a b : List Molecule} :
    ∀ {l : List Element}, firstMismatch a b l = none →
      ∀ {e : Element}, e ∈ l → sideCount a e = sideCount b e := by
  intro l
  induction l with
  | nil =>
      intro _ e he
      simp at he
  | cons x xs ih =>
      intro h e he
      by_cases hx : sideCount a x = sideCount b x
      · rcases List.mem_cons.mp he with rfl | htail
        · exact hx
        · exact ih (by simpa [firstMismatch, hx] using h) htail
      · simp [firstMismatch, hx] at h

/-- Bridge back to the core's boolean formula check. -/
theorem checksFormula_of_counts {a b : List Molecule} :
    ∀ {l : List Element}, (∀ e ∈ l, sideCount a e = sideCount b e) →
      checksFormula a b l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      have hx : sideCount a x = sideCount b x :=
        h x List.mem_cons_self
      have hxs := ih (fun e he => h e (List.mem_cons_of_mem x he))
      simp [checksFormula, hx, hxs]

theorem formulaBalanced_of_firstMismatch_none {a b : List Molecule}
    (h : firstMismatch a b allElements = none) :
    formulaBalanced a b = true :=
  checksFormula_of_counts (fun e he => firstMismatch_none h he)

/-- Check one drafted step: `none` accepts, `some r` rejects with the
reason `r`. Exact by construction — acceptance is `balancedBool`, and
the rejection branches name the first mismatching element, or the
charge pair when the formula balances. -/
def checkStep (d : DraftStep) : Option RejectReason :=
  if balancedBool d.reactants d.products then none
  else
    match firstMismatch d.reactants d.products allElements with
    | some (e, ra, pr) => some (.elementMismatch e ra pr)
    | none => some (.chargeMismatch (sideCharge d.reactants)
                                     (sideCharge d.products))

/-- The checker accepts exactly the balanced drafts. -/
theorem checkStep_eq_none_iff (d : DraftStep) :
    checkStep d = none ↔ balancedBool d.reactants d.products = true := by
  unfold checkStep
  by_cases h : balancedBool d.reactants d.products = true
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro hm
      exfalso
      rcases hf : firstMismatch d.reactants d.products allElements with
        _ | ⟨e, ra, pr⟩
      · simp [hf] at hm
      · simp [hf] at hm
    · intro hb
      exact absurd hb h

/-- Promotion: an accepted draft becomes a proof-carrying reaction.
The proof obligation is discharged by the checker's own verdict —
no trust in the drafter is involved at any point. -/
def DraftStep.toBalanced (d : DraftStep)
    (h : checkStep d = none) : BalancedReaction where
  reactants := d.reactants
  products := d.products
  balanced := (checkStep_eq_none_iff d).mp h

/-- Soundness, count form: accepted drafts balance elementwise. -/
theorem checkStep_none_counts {d : DraftStep} (h : checkStep d = none)
    {e : Element} (he : e ∈ allElements) :
    sideCount d.reactants e = sideCount d.products e :=
  (d.toBalanced h).count_eq he

/-- Completeness: balanced drafts are always accepted. -/
theorem checkStep_none_of_balanced {d : DraftStep}
    (h : balancedBool d.reactants d.products = true) :
    checkStep d = none :=
  (checkStep_eq_none_iff d).mpr h

/-- Diagnostic honesty (elements): a reported element mismatch
carries the true counts, and they really differ. -/
theorem checkStep_elementMismatch_witness {d : DraftStep}
    {e : Element} {ra pr : Nat}
    (h : checkStep d = some (.elementMismatch e ra pr)) :
    sideCount d.reactants e = ra ∧ sideCount d.products e = pr ∧ ra ≠ pr := by
  have hb : balancedBool d.reactants d.products ≠ true := by
    intro hb
    have hnone : checkStep d = none := (checkStep_eq_none_iff d).mpr hb
    rw [hnone] at h
    simp at h
  have hf : firstMismatch d.reactants d.products allElements
      = some (e, ra, pr) := by
    unfold checkStep at h
    rw [if_neg hb] at h
    rcases hf : firstMismatch d.reactants d.products allElements with
      _ | ⟨e', ra', pr'⟩
    · simp [hf] at h
    · rw [hf] at h
      simp only [Option.some.injEq,
        RejectReason.elementMismatch.injEq] at h
      obtain ⟨he, hra, hpr⟩ := h
      have h1 : e' = e := he
      have h2 : ra' = ra := hra
      have h3 : pr' = pr := hpr
      rw [h1, h2, h3]
  obtain ⟨_, h1, h2, h3⟩ := firstMismatch_some hf
  exact ⟨h1, h2, h3⟩

/-- Diagnostic honesty (charge): a reported charge mismatch carries
the true charges, and they really differ. -/
theorem checkStep_chargeMismatch_witness {d : DraftStep} {rc pc : Int}
    (h : checkStep d = some (.chargeMismatch rc pc)) :
    rc = sideCharge d.reactants ∧ pc = sideCharge d.products ∧ rc ≠ pc := by
  have hb : balancedBool d.reactants d.products ≠ true := by
    intro hb
    have hnone : checkStep d = none := (checkStep_eq_none_iff d).mpr hb
    rw [hnone] at h
    simp at h
  have hf : firstMismatch d.reactants d.products allElements = none ∧
      rc = sideCharge d.reactants ∧ pc = sideCharge d.products := by
    unfold checkStep at h
    rw [if_neg hb] at h
    rcases hf : firstMismatch d.reactants d.products allElements with
      _ | ⟨e, ra, pr⟩
    · rw [hf] at h
      simp only [Option.some.injEq,
        RejectReason.chargeMismatch.injEq] at h
      refine ⟨?_, h.1.symm, h.2.symm⟩
      rfl
    · simp [hf] at h
  obtain ⟨hfnone, hrc, hpc⟩ := hf
  have hform : formulaBalanced d.reactants d.products = true :=
    formulaBalanced_of_firstMismatch_none hfnone
  have hne : sideCharge d.reactants ≠ sideCharge d.products := by
    intro hceq
    apply hb
    simp [balancedBool, hform, hceq]
  exact ⟨hrc, hpc, by rw [hrc, hpc]; exact hne⟩

/-- Pathway check with step indices (auxiliary; the index only labels
reasons, acceptance is index-independent — see `checkPathAux_none_iff`). -/
def checkPathAux (idx : Nat) : List DraftStep → Option RejectReason
  | [] => none
  | d :: ds =>
      match checkStep d with
      | none => checkPathAux (idx + 1) ds
      | some r => some (.stepRejected idx r)

/-- Check a whole drafted pathway: `none` accepts everything;
`some (stepRejected i r)` names the first failing step. -/
def checkPath (ds : List DraftStep) : Option RejectReason :=
  checkPathAux 0 ds

/-- Acceptance does not depend on the starting index. -/
theorem checkPathAux_none_iff {i j : Nat} :
    ∀ {ds : List DraftStep},
      checkPathAux i ds = none ↔ checkPathAux j ds = none := by
  intro ds
  induction ds generalizing i j with
  | nil => exact Iff.rfl
  | cons d ds ih =>
      cases hcs : checkStep d with
      | none =>
          simp only [checkPathAux, hcs]
          exact ih
      | some r =>
          simp [checkPathAux, hcs]

theorem checkPath_cons_none_iff {d : DraftStep} {ds : List DraftStep} :
    checkPath (d :: ds) = none ↔ checkStep d = none ∧ checkPath ds = none := by
  constructor
  · intro h
    by_cases hcs : checkStep d = none
    · have h2 : checkPathAux 1 ds = none := by
        have hx : checkPath (d :: ds) = checkPathAux 1 ds := by
          simp [checkPath, checkPathAux, hcs]
        rw [hx] at h
        exact h
      exact ⟨hcs, (checkPathAux_none_iff (i := 1) (j := 0)).mp h2⟩
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, checkStep d = some r := by
        cases hcd : checkStep d with
        | none => exact absurd hcd hcs
        | some r =>
            refine ⟨r, ?_⟩
            rfl
      have hx : checkPath (d :: ds) = some (.stepRejected 0 r) := by
        simp [checkPath, checkPathAux, hr]
      rw [hx] at h
      simp at h
  · rintro ⟨h1, h2⟩
    have h2' : checkPathAux 1 ds = none :=
      (checkPathAux_none_iff (i := 0) (j := 1)).mp h2
    simp [checkPath, checkPathAux, h1, h2']

/-- Promotion: an accepted pathway becomes a list of balanced steps,
each carrying its kernel-checked proof. -/
def promotePath : (ds : List DraftStep) → checkPath ds = none →
    List BalancedReaction
  | [], _ => []
  | d :: ds, h =>
      let hd : checkStep d = none := (checkPath_cons_none_iff.mp h).1
      let hds : checkPath ds = none := (checkPath_cons_none_iff.mp h).2
      d.toBalanced hd :: promotePath ds hds

theorem promotePath_length :
    ∀ (ds : List DraftStep) (h : checkPath ds = none),
      (promotePath ds h).length = ds.length := by
  intro ds
  induction ds with
  | nil =>
      intro h
      rfl
  | cons d ds ih =>
      intro h
      obtain ⟨hd, hds⟩ := checkPath_cons_none_iff.mp h
      have heq : promotePath (d :: ds) h
          = d.toBalanced hd :: promotePath ds hds := rfl
      rw [heq]
      simp [ih hds]

/-- Soundness bridge: every promoted step is balanced in the strong
count sense — the checker and the core agree, by theorem. -/
theorem promotePath_count_eq (ds : List DraftStep) (h : checkPath ds = none)
    {idx : Nat} (hidx : idx < (promotePath ds h).length)
    {e : Element} (he : e ∈ allElements) :
    sideCount ((promotePath ds h)[idx]'hidx).reactants e
      = sideCount ((promotePath ds h)[idx]'hidx).products e :=
  ((promotePath ds h)[idx]'hidx).count_eq he

end ChemLean
