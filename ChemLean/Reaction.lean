import ChemLean.Core

namespace ChemLean

/-- A reaction with its conservation proof built in (layer R):
an unbalanced equation cannot be constructed, because the third
field demands `balancedBool reactants products = true`. -/
structure BalancedReaction where
  reactants : List Molecule
  products : List Molecule
  balanced : balancedBool reactants products = true

/-- Layer F: a balanced step preserves the count of every element. -/
theorem BalancedReaction.count_eq (r : BalancedReaction)
    {e : Element} (he : e ∈ allElements) :
    sideCount r.reactants e = sideCount r.products e := by
  have h := r.balanced
  simp only [balancedBool, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact sideCount_eq_of_checksFormula h.1 he

/-- Layer F/E: a balanced step preserves total charge. -/
theorem BalancedReaction.charge_eq (r : BalancedReaction) :
    sideCharge r.reactants = sideCharge r.products := by
  have h := r.balanced
  simp only [balancedBool, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.2

/-- Layer M (v1 form): net stoichiometric coefficient of an element
in this reaction, products minus reactants, as an integer.
Phase 2 lifts these into a matrix over ℤ/ℚ whose kernel is exactly
the conservation constraints. -/
def BalancedReaction.stoichCoeff (r : BalancedReaction) (e : Element) : Int :=
  (sideCount r.products e : Int) - (sideCount r.reactants e : Int)

/-- Conservation restated: balanced reactions have zero net
coefficient for every element. -/
theorem BalancedReaction.stoichCoeff_eq_zero (r : BalancedReaction)
    {e : Element} (he : e ∈ allElements) :
    r.stoichCoeff e = 0 := by
  simp [BalancedReaction.stoichCoeff, r.count_eq he]

end ChemLean
