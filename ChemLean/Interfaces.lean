import ChemLean.Reaction

namespace ChemLean

/-! Phase-2 boundaries, typed now so the fence is visible in the code
(see docs/FIRST_PRINCIPLES.md §7). Nothing in this file asserts values
about nature: dynamics enters as data, reasoning stays conditional. -/

/-- Element presence in a molecule (layer O basic predicates). -/
def hasElement (m : Molecule) (e : Element) : Bool :=
  !(molCount m e == 0)

/-- Basic organic test: carbon and hydrogen both present.
A Phase-2 refinement replaces this with functional-group patterns
over the bond graph (layer O full form). -/
def isOrganic (m : Molecule) : Bool :=
  hasElement m .C && hasElement m .H

/-- Layer K boundary: activation barriers / rate data are hypotheses
supplied by the caller, never core facts. -/
structure KineticsData where
  barrier : BalancedReaction → Nat

/-- Layer T boundary: Gibbs-energy-like step data as supplied integers
(scaled units are the caller's convention, recorded here as an integer;
unit discipline is layer U's job in Phase 2). -/
structure ThermoData where
  dg : BalancedReaction → Int

/-- Pathway ΔG under supplied step data: pure summation of hypotheses.
Any spontaneity conclusion in Phase 2 will be conditional on this data
and its stated premises, in line with FIRST_PRINCIPLES §2. -/
def pathwayDG (t : ThermoData) : List BalancedReaction → Int
  | [] => 0
  | r :: rs => t.dg r + pathwayDG t rs

/-- Layer U stub: unit kinds for quantities. -/
inductive UnitKind
  | mol
  | kJperMol
  | dimensionless
deriving DecidableEq, Repr

/-- A quantity with an explicit unit tag; adding quantities requires
a same-unit proof argument, so mixed-unit addition is untypeable. -/
structure Quantity where
  value : Int
  unit : UnitKind

def addQuantity (x y : Quantity) (_h : x.unit = y.unit) : Quantity :=
  ⟨x.value + y.value, x.unit⟩

/-- Layer Q stub: quantum energy levels as opaque imported data.
Computing them belongs to the PhysLean side; this core only records
that another layer owns the values. -/
inductive EnergyLevel
  | ground
  | excited (n : Nat)
deriving DecidableEq, Repr

structure QuantumData where
  levels : Molecule → List EnergyLevel

/-- Layer S stub: stereochemistry extends a bond with wedge/dash data.
V1 molecules are flat by explicit design; see docs/BLUEPRINT_AZ.md. -/
inductive StereoKind
  | unspecified
  | wedge
  | dash
deriving DecidableEq, Repr

structure StereoBond where
  bond : Bond
  stereo : StereoKind

/-- Layer X stub: a SMILES document as raw text. Parsing, printing and
the roundtrip proof are Phase 2; the placeholder marks the boundary. -/
structure SmilesDoc where
  text : String

/-- Layer L/W seed: a traceable theory node with named premises and
dependencies (premise ledger, PhotoLean-style genealogy seed). Phase 2
grows this into the workbench; the fields already force every future
claim to name what it assumes. -/
structure TheoryNode where
  name : String
  premises : List String
  dependsOn : List String

def TheoryNode.hasPremise (n : TheoryNode) (p : String) : Bool :=
  n.premises.any (· == p)

end ChemLean
