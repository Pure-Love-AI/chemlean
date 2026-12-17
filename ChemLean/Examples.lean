import ChemLean.Core
import ChemLean.Reaction
import ChemLean.Pathway
import ChemLean.Interfaces

open ChemLean

namespace ChemLean.Examples

/-- Hydrogen molecule: two H atoms, one single bond. -/
def h2 : Molecule :=
  ⟨[Atom.simple .H, Atom.simple .H], [⟨0, 1, .single⟩]⟩

/-- Oxygen molecule: two O atoms, one double bond. -/
def o2 : Molecule :=
  ⟨[Atom.simple .O, Atom.simple .O], [⟨0, 1, .double⟩]⟩

/-- Water molecule: O with two H, both single-bonded to the oxygen. -/
def h2o : Molecule :=
  ⟨[Atom.simple .O, Atom.simple .H, Atom.simple .H],
   [⟨0, 1, .single⟩, ⟨0, 2, .single⟩]⟩

theorem h2o_bonds_in_range : h2o.BondsInRange := by
  intro bd hbd
  have hcases : bd = ⟨0, 1, .single⟩ ∨ bd = ⟨0, 2, .single⟩ := by
    simpa [h2o] using hbd
  rcases hcases with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- 2H₂ + O₂ → 2H₂O, balanced by construction. -/
def waterReaction : BalancedReaction where
  reactants := [h2, h2, o2]
  products := [h2o, h2o]
  balanced := by decide

theorem water_balanced : balancedBool [h2, h2, o2] [h2o, h2o] = true := by
  decide

/-- Negative test: hydrogen alone cannot become water. The type
`BalancedReaction` simply cannot be built for this pair. -/
theorem h2_alone_cannot_become_water :
    ¬ balancedBool [h2] [h2o] = true := by
  decide

/-- Conservation on the water example, elementwise. -/
theorem water_count_H :
    sideCount [h2, h2, o2] .H = sideCount [h2o, h2o] .H := by
  decide

/-- Methane and carbon dioxide for the combustion validation. -/
def ch4 : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .H, Atom.simple .H,
     Atom.simple .H, Atom.simple .H],
   [⟨0, 1, .single⟩, ⟨0, 2, .single⟩, ⟨0, 3, .single⟩, ⟨0, 4, .single⟩]⟩

def co2 : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .O, Atom.simple .O],
   [⟨0, 1, .double⟩, ⟨0, 2, .double⟩]⟩

/-- CH₄ + 2O₂ → CO₂ + 2H₂O. -/
def methaneCombustion : BalancedReaction where
  reactants := [ch4, o2, o2]
  products := [co2, h2o, h2o]
  balanced := by decide

/-- Glucose, atom-explicit (implicit-H normalisation is Phase 2):
6 C, 12 H, 6 O as a flat atom list; bonds omitted at formula level. -/
def glucose : Molecule :=
  ⟨(List.replicate 6 (Atom.simple .C))
    ++ (List.replicate 12 (Atom.simple .H))
    ++ (List.replicate 6 (Atom.simple .O)), []⟩

/-- 6CO₂ + 6H₂O → C₆H₁₂O₆ + 6O₂ (photosynthesis, atom balance). -/
def photosynthesis : BalancedReaction where
  reactants := (List.replicate 6 co2) ++ (List.replicate 6 h2o)
  products := [glucose] ++ (List.replicate 6 o2)
  balanced := by decide

/-- Isomer pair: identical atoms, different bond arrangements. -/
def substrate : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .O, Atom.simple .H, Atom.simple .H],
   [⟨0, 1, .single⟩, ⟨0, 2, .single⟩, ⟨0, 3, .single⟩]⟩

def product : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .O, Atom.simple .H, Atom.simple .H],
   [⟨0, 1, .double⟩, ⟨1, 2, .single⟩, ⟨1, 3, .single⟩]⟩

/-- Abstract catalyst carrier: the same molecule on both sides of the
reaction, so it cancels in every invariant — the honest v1 model of
"enzyme present, unchanged". Not a structure claim about any real enzyme. -/
def enzymeMock : Molecule :=
  ⟨[Atom.simple .C, Atom.simple .H, Atom.simple .O,
     Atom.simple .N, Atom.simple .S], []⟩

/-- A + E → B + E: catalytic isomerization. -/
def catalystReaction : BalancedReaction where
  reactants := [substrate, enzymeMock]
  products := [product, enzymeMock]
  balanced := by decide

/-- The biology-bridge pathway: one catalytic step. -/
theorem catalystPath :
    Reachable [substrate, enzymeMock] [product, enzymeMock] :=
  Reachable.step catalystReaction rfl rfl (Reachable.refl _)

/-- Pathway-level conservation: the whole path balances because the
single step does (induction in `ChemLean.Pathway`). -/
theorem catalyst_preserves_counts (e : Element) (he : e ∈ allElements) :
    sideCount [substrate, enzymeMock] e
      = sideCount [product, enzymeMock] e :=
  catalystPath.sideCount_eq he

theorem h2o_not_organic : isOrganic h2o = false := rfl

theorem glucose_is_organic : isOrganic glucose = true := rfl

end ChemLean.Examples
