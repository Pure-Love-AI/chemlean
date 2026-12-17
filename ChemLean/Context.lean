import ChemLean.Draft

namespace ChemLean

/-! Context-carrying steps (the v2 trusted half).

Whole-side semantics (v1) forced every spectator molecule into every
state. A context step instead names only the *active* molecules:
applying it to a state erases the active reactants, keeps the rest as
context, and appends the active products. The checker judges only the
active part — context cancels in every invariant — and promotion
produces a full `BalancedReaction` on the whole state, proved here.
Search/MCP integration over context steps follows on top of this
checker; nothing here assumes it. -/

/-- Total charge of one molecule. -/
def molCharge (m : Molecule) : Int := chargeInAtoms m.atoms

/-- Remove the first occurrence of `x` (identity list if absent). -/
def eraseOne (x : Molecule) : List Molecule → List Molecule
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

/-- Erase each active reactant once from the state; `some ctx` iff
every active reactant was present, with `ctx` the spectators left. -/
def eraseAll : List Molecule → List Molecule → Option (List Molecule)
  | [], s => some s
  | x :: xs, s => if x ∈ s then eraseAll xs (eraseOne x s) else none

theorem sideCount_eraseOne {x : Molecule} :
    ∀ {s : List Molecule}, x ∈ s → ∀ (e : Element),
      sideCount (eraseOne x s) e + molCount x e = sideCount s e := by
  intro s
  induction s with
  | nil =>
      intro hx
      simp at hx
  | cons y ys ih =>
      intro hx e
      by_cases hhead : y = x
      · subst hhead
        have he : eraseOne y (y :: ys) = ys := by simp [eraseOne]
        rw [he]
        show sideCount ys e + molCount y e = molCount y e + sideCount ys e
        exact Nat.add_comm _ _
      · have hne : ¬ x = y := fun h => hhead h.symm
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne
        have ih' := ih hx' e
        have he : eraseOne x (y :: ys) = y :: eraseOne x ys := by
          simp [eraseOne, hhead]
        rw [he]
        show (molCount y e + sideCount (eraseOne x ys) e) + molCount x e
          = molCount y e + sideCount ys e
        calc (molCount y e + sideCount (eraseOne x ys) e) + molCount x e
            = molCount y e + (sideCount (eraseOne x ys) e + molCount x e) := by
              rw [Nat.add_assoc]
          _ = molCount y e + sideCount ys e := by rw [ih']

theorem sideCharge_eraseOne {x : Molecule} :
    ∀ {s : List Molecule}, x ∈ s →
      sideCharge (eraseOne x s) + molCharge x = sideCharge s := by
  intro s
  induction s with
  | nil =>
      intro hx
      simp at hx
  | cons y ys ih =>
      intro hx
      by_cases hhead : y = x
      · subst hhead
        have he : eraseOne y (y :: ys) = ys := by simp [eraseOne]
        rw [he]
        show sideCharge ys + molCharge y = molCharge y + sideCharge ys
        exact Int.add_comm _ _
      · have hne : ¬ x = y := fun h => hhead h.symm
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne
        have ih' := ih hx'
        have he : eraseOne x (y :: ys) = y :: eraseOne x ys := by
          simp [eraseOne, hhead]
        rw [he]
        show (molCharge y + sideCharge (eraseOne x ys)) + molCharge x
          = molCharge y + sideCharge ys
        calc (molCharge y + sideCharge (eraseOne x ys)) + molCharge x
            = molCharge y + (sideCharge (eraseOne x ys) + molCharge x) := by
              rw [Int.add_assoc]
          _ = molCharge y + sideCharge ys := by rw [ih']

/-- Erasure never invents members. -/
theorem mem_of_mem_eraseOne {y z : Molecule} :
    ∀ {t : List Molecule}, z ∈ eraseOne y t → z ∈ t := by
  intro t
  induction t with
  | nil =>
      intro hz
      simp [eraseOne] at hz
  | cons w ws ih =>
      intro hz
      by_cases hw : w = y
      · subst hw
        have he : eraseOne w (w :: ws) = ws := by simp [eraseOne]
        rw [he] at hz
        exact List.mem_cons_of_mem _ hz
      · have he : eraseOne y (w :: ws) = w :: eraseOne y ws := by
          simp [eraseOne, hw]
        rw [he] at hz
        rcases List.mem_cons.mp hz with rfl | hdiag
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hdiag)

theorem mem_of_eraseAll {xs : List Molecule} :
    ∀ {s ctx : List Molecule} {x : Molecule},
      eraseAll xs s = some ctx → x ∈ xs → x ∈ s := by
  induction xs with
  | nil =>
      intro s ctx x h hx
      simp at hx
  | cons y ys ih =>
      intro s ctx x h hx
      have hy : y ∈ s := by
        by_cases hmem : y ∈ s
        · exact hmem
        · exfalso
          have he : eraseAll (y :: ys) s = none := by
            simp only [eraseAll]
            rw [if_neg hmem]
          rw [he] at h
          cases h
      have hstep : eraseAll (y :: ys) s = eraseAll ys (eraseOne y s) := by
        simp [eraseAll, hy]
      rw [hstep] at h
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hy
      · have hmem : x ∈ eraseOne y s := ih h htail
        exact mem_of_mem_eraseOne hmem

theorem sideCount_eraseAll {xs : List Molecule} :
    ∀ {s ctx : List Molecule}, eraseAll xs s = some ctx → ∀ (e : Element),
      sideCount s e = sideCount xs e + sideCount ctx e := by
  induction xs with
  | nil =>
      intro s ctx h e
      have hctx : ctx = s := by
        simpa [eraseAll] using h.symm
      subst hctx
      simp [sideCount]
  | cons x xs ih =>
      intro s ctx h e
      have hx : x ∈ s := mem_of_eraseAll h List.mem_cons_self
      have hstep : eraseAll (x :: xs) s = eraseAll xs (eraseOne x s) := by
        simp [eraseAll, hx]
      rw [hstep] at h
      have ih' := ih h e
      have h1 := sideCount_eraseOne hx e
      show sideCount s e = (molCount x e + sideCount xs e) + sideCount ctx e
      calc sideCount s e
          = sideCount (eraseOne x s) e + molCount x e := h1.symm
        _ = molCount x e + (sideCount xs e + sideCount ctx e) := by
            rw [ih']; exact Nat.add_comm _ _
        _ = (molCount x e + sideCount xs e) + sideCount ctx e := by
            rw [Nat.add_assoc]

theorem sideCharge_eraseAll {xs : List Molecule} :
    ∀ {s ctx : List Molecule}, eraseAll xs s = some ctx →
      sideCharge s = sideCharge xs + sideCharge ctx := by
  induction xs with
  | nil =>
      intro s ctx h
      have hctx : ctx = s := by
        simpa [eraseAll] using h.symm
      subst hctx
      simp [sideCharge]
  | cons x xs ih =>
      intro s ctx h
      have hx : x ∈ s := mem_of_eraseAll h List.mem_cons_self
      have hstep : eraseAll (x :: xs) s = eraseAll xs (eraseOne x s) := by
        simp [eraseAll, hx]
      rw [hstep] at h
      have ih' := ih h
      have h1 := sideCharge_eraseOne hx
      show sideCharge s = (molCharge x + sideCharge xs) + sideCharge ctx
      calc sideCharge s
          = sideCharge (eraseOne x s) + molCharge x := h1.symm
        _ = molCharge x + (sideCharge xs + sideCharge ctx) := by
            rw [ih']; exact Int.add_comm _ _
        _ = (molCharge x + sideCharge xs) + sideCharge ctx := by
            rw [Int.add_assoc]

theorem sideCount_append {a b : List Molecule} (e : Element) :
    sideCount (a ++ b) e = sideCount a e + sideCount b e := by
  induction a with
  | nil => simp [sideCount]
  | cons x xs ih =>
      show molCount x e + sideCount (xs ++ b) e
        = (molCount x e + sideCount xs e) + sideCount b e
      rw [ih, Nat.add_assoc]

theorem sideCharge_append {a b : List Molecule} :
    sideCharge (a ++ b) = sideCharge a + sideCharge b := by
  induction a with
  | nil => simp [sideCharge]
  | cons x xs ih =>
      show molCharge x + sideCharge (xs ++ b)
        = (molCharge x + sideCharge xs) + sideCharge b
      rw [ih, Int.add_assoc]

/-- The apply bridge: if the active part balances and the active
reactants erase out of the state leaving `ctx`, then the full states
balance — spectators cancel in formula and charge alike. -/
theorem balancedBool_apply {aR aP s ctx : List Molecule}
    (hbal : balancedBool aR aP = true)
    (herase : eraseAll aR s = some ctx) :
    balancedBool s (aP ++ ctx) = true := by
  have hcountS : ∀ e : Element,
      sideCount s e = sideCount aR e + sideCount ctx e :=
    fun e => sideCount_eraseAll herase e
  have hchargeS : sideCharge s = sideCharge aR + sideCharge ctx :=
    sideCharge_eraseAll herase
  have hcountA : ∀ e ∈ allElements, sideCount aR e = sideCount aP e := by
    have h1 := hbal
    simp only [balancedBool, Bool.and_eq_true_iff] at h1
    exact fun e he => sideCount_eq_of_checksFormula h1.1 he
  have hchargeA : sideCharge aR = sideCharge aP := by
    have h1 := hbal
    simp only [balancedBool, Bool.and_eq_true_iff, decide_eq_true_eq] at h1
    exact h1.2
  simp only [balancedBool, Bool.and_eq_true_iff, decide_eq_true_eq,
    formulaBalanced]
  constructor
  · apply checksFormula_of_counts
    intro e he
    have h2 := hcountS e
    have h3 : sideCount (aP ++ ctx) e = sideCount aP e + sideCount ctx e :=
      sideCount_append e
    have h1 := hcountA e he
    calc sideCount s e
        = sideCount aR e + sideCount ctx e := h2
      _ = sideCount aP e + sideCount ctx e := by rw [h1]
      _ = sideCount (aP ++ ctx) e := h3.symm
  · have h3 : sideCharge (aP ++ ctx) = sideCharge aP + sideCharge ctx :=
      sideCharge_append
    calc sideCharge s
        = sideCharge aR + sideCharge ctx := hchargeS
      _ = sideCharge aP + sideCharge ctx := by rw [hchargeA]
      _ = sideCharge (aP ++ ctx) := h3.symm

/-- A context step draft: active molecules only, plus premise.
Spectators are *state*, not part of the draft. -/
structure ContextDraft where
  reactants : List Molecule
  products : List Molecule
  premise : String
deriving Repr, DecidableEq

/-- The active part as a plain draft — the checker judges it exactly
as v1 steps, because context cancels. -/
def ContextDraft.toDraft (d : ContextDraft) : DraftStep :=
  ⟨d.reactants, d.products, d.premise⟩

def checkContextStep (d : ContextDraft) : Option RejectReason :=
  checkStep d.toDraft

/-- Context acceptance is exactly active-part balance. -/
theorem checkContextStep_eq_none_iff (d : ContextDraft) :
    checkContextStep d = none ↔ balancedBool d.reactants d.products = true :=
  checkStep_eq_none_iff d.toDraft

/-- Promotion: an accepted context step applied to a state whose
spectators erase out yields a proof-carrying full reaction. -/
def ContextDraft.promote (d : ContextDraft) (s ctx : List Molecule)
    (hcheck : checkContextStep d = none)
    (herase : eraseAll d.reactants s = some ctx) : BalancedReaction where
  reactants := s
  products := d.products ++ ctx
  balanced := balancedBool_apply ((checkContextStep_eq_none_iff d).mp hcheck) herase

end ChemLean
