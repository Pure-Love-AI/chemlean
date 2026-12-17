import ChemLean.Reaction

namespace ChemLean

/-- Multi-step reachability between reaction sides (layer P):
reflexive closure under balanced steps, with the intermediate
side's syntactic form carried explicitly so steps compose. -/
inductive Reachable : List Molecule → List Molecule → Prop
  | refl (s : List Molecule) : Reachable s s
  | step {a b c : List Molecule} (r : BalancedReaction)
      (ha : r.reactants = a) (hb : r.products = b)
      (h : Reachable b c) : Reachable a c

/-- The first biology-ready theorem: balance is preserved along a
whole pathway, by induction on the path, from balance at each step. -/
theorem Reachable.sideCount_eq {a b : List Molecule} (h : Reachable a b)
    {e : Element} (he : e ∈ allElements) :
    sideCount a e = sideCount b e := by
  induction h with
  | refl s => rfl
  | step r ha hb _ ih =>
      have h1 : sideCount r.reactants e = sideCount r.products e :=
        r.count_eq he
      rw [ha, hb] at h1
      exact h1.trans ih

/-- Charge is likewise preserved along any pathway. -/
theorem Reachable.charge_eq {a b : List Molecule} (h : Reachable a b) :
    sideCharge a = sideCharge b := by
  induction h with
  | refl s => rfl
  | step r ha hb _ ih =>
      have h1 : sideCharge r.reactants = sideCharge r.products :=
        r.charge_eq
      rw [ha, hb] at h1
      exact h1.trans ih

end ChemLean
