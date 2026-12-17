namespace ChemLean

/-- The 118 chemical elements, in atomic-number order. -/
inductive Element
  | H | He | Li | Be | B | C | N | O | F | Ne
  | Na | Mg | Al | Si | P | S | Cl | Ar | K | Ca
  | Sc | Ti | V | Cr | Mn | Fe | Co | Ni | Cu | Zn
  | Ga | Ge | As | Se | Br | Kr | Rb | Sr | Y | Zr
  | Nb | Mo | Tc | Ru | Rh | Pd | Ag | Cd | In | Sn
  | Sb | Te | I | Xe | Cs | Ba | La | Ce | Pr | Nd
  | Pm | Sm | Eu | Gd | Tb | Dy | Ho | Er | Tm | Yb
  | Lu | Hf | Ta | W | Re | Os | Ir | Pt | Au | Hg
  | Tl | Pb | Bi | Po | At | Rn | Fr | Ra | Ac | Th
  | Pa | U | Np | Pu | Am | Cm | Bk | Cf | Es | Fm
  | Md | No | Lr | Rf | Db | Sg | Bh | Hs | Mt | Ds
  | Rg | Cn | Nh | Fl | Mc | Lv | Ts | Og
deriving DecidableEq, Repr, Inhabited

/-- All elements, for exhaustive decidable checks. -/
def allElements : List Element :=
  [.H, .He, .Li, .Be, .B, .C, .N, .O, .F, .Ne,
   .Na, .Mg, .Al, .Si, .P, .S, .Cl, .Ar, .K, .Ca,
   .Sc, .Ti, .V, .Cr, .Mn, .Fe, .Co, .Ni, .Cu, .Zn,
   .Ga, .Ge, .As, .Se, .Br, .Kr, .Rb, .Sr, .Y, .Zr,
   .Nb, .Mo, .Tc, .Ru, .Rh, .Pd, .Ag, .Cd, .In, .Sn,
   .Sb, .Te, .I, .Xe, .Cs, .Ba, .La, .Ce, .Pr, .Nd,
   .Pm, .Sm, .Eu, .Gd, .Tb, .Dy, .Ho, .Er, .Tm, .Yb,
   .Lu, .Hf, .Ta, .W, .Re, .Os, .Ir, .Pt, .Au, .Hg,
   .Tl, .Pb, .Bi, .Po, .At, .Rn, .Fr, .Ra, .Ac, .Th,
   .Pa, .U, .Np, .Pu, .Am, .Cm, .Bk, .Cf, .Es, .Fm,
   .Md, .No, .Lr, .Rf, .Db, .Sg, .Bh, .Hs, .Mt, .Ds,
   .Rg, .Cn, .Nh, .Fl, .Mc, .Lv, .Ts, .Og]

theorem allElements_length : allElements.length = 118 := rfl

/-- Chemical symbol text per element (data table, layer D). -/
def Element.symbol : Element → String
  | .H => "H" | .He => "He" | .Li => "Li" | .Be => "Be" | .B => "B"
  | .C => "C" | .N => "N" | .O => "O" | .F => "F" | .Ne => "Ne"
  | .Na => "Na" | .Mg => "Mg" | .Al => "Al" | .Si => "Si" | .P => "P"
  | .S => "S" | .Cl => "Cl" | .Ar => "Ar" | .K => "K" | .Ca => "Ca"
  | .Sc => "Sc" | .Ti => "Ti" | .V => "V" | .Cr => "Cr" | .Mn => "Mn"
  | .Fe => "Fe" | .Co => "Co" | .Ni => "Ni" | .Cu => "Cu" | .Zn => "Zn"
  | .Ga => "Ga" | .Ge => "Ge" | .As => "As" | .Se => "Se" | .Br => "Br"
  | .Kr => "Kr" | .Rb => "Rb" | .Sr => "Sr" | .Y => "Y" | .Zr => "Zr"
  | .Nb => "Nb" | .Mo => "Mo" | .Tc => "Tc" | .Ru => "Ru" | .Rh => "Rh"
  | .Pd => "Pd" | .Ag => "Ag" | .Cd => "Cd" | .In => "In" | .Sn => "Sn"
  | .Sb => "Sb" | .Te => "Te" | .I => "I" | .Xe => "Xe" | .Cs => "Cs"
  | .Ba => "Ba" | .La => "La" | .Ce => "Ce" | .Pr => "Pr" | .Nd => "Nd"
  | .Pm => "Pm" | .Sm => "Sm" | .Eu => "Eu" | .Gd => "Gd" | .Tb => "Tb"
  | .Dy => "Dy" | .Ho => "Ho" | .Er => "Er" | .Tm => "Tm" | .Yb => "Yb"
  | .Lu => "Lu" | .Hf => "Hf" | .Ta => "Ta" | .W => "W" | .Re => "Re"
  | .Os => "Os" | .Ir => "Ir" | .Pt => "Pt" | .Au => "Au" | .Hg => "Hg"
  | .Tl => "Tl" | .Pb => "Pb" | .Bi => "Bi" | .Po => "Po" | .At => "At"
  | .Rn => "Rn" | .Fr => "Fr" | .Ra => "Ra" | .Ac => "Ac" | .Th => "Th"
  | .Pa => "Pa" | .U => "U" | .Np => "Np" | .Pu => "Pu" | .Am => "Am"
  | .Cm => "Cm" | .Bk => "Bk" | .Cf => "Cf" | .Es => "Es" | .Fm => "Fm"
  | .Md => "Md" | .No => "No" | .Lr => "Lr" | .Rf => "Rf" | .Db => "Db"
  | .Sg => "Sg" | .Bh => "Bh" | .Hs => "Hs" | .Mt => "Mt" | .Ds => "Ds"
  | .Rg => "Rg" | .Cn => "Cn" | .Nh => "Nh" | .Fl => "Fl" | .Mc => "Mc"
  | .Lv => "Lv" | .Ts => "Ts" | .Og => "Og"

/-- Atomic number (proton count) per element (data table, layer D). -/
def Element.atomicNumber : Element → Nat
  | .H => 1 | .He => 2 | .Li => 3 | .Be => 4 | .B => 5
  | .C => 6 | .N => 7 | .O => 8 | .F => 9 | .Ne => 10
  | .Na => 11 | .Mg => 12 | .Al => 13 | .Si => 14 | .P => 15
  | .S => 16 | .Cl => 17 | .Ar => 18 | .K => 19 | .Ca => 20
  | .Sc => 21 | .Ti => 22 | .V => 23 | .Cr => 24 | .Mn => 25
  | .Fe => 26 | .Co => 27 | .Ni => 28 | .Cu => 29 | .Zn => 30
  | .Ga => 31 | .Ge => 32 | .As => 33 | .Se => 34 | .Br => 35
  | .Kr => 36 | .Rb => 37 | .Sr => 38 | .Y => 39 | .Zr => 40
  | .Nb => 41 | .Mo => 42 | .Tc => 43 | .Ru => 44 | .Rh => 45
  | .Pd => 46 | .Ag => 47 | .Cd => 48 | .In => 49 | .Sn => 50
  | .Sb => 51 | .Te => 52 | .I => 53 | .Xe => 54 | .Cs => 55
  | .Ba => 56 | .La => 57 | .Ce => 58 | .Pr => 59 | .Nd => 60
  | .Pm => 61 | .Sm => 62 | .Eu => 63 | .Gd => 64 | .Tb => 65
  | .Dy => 66 | .Ho => 67 | .Er => 68 | .Tm => 69 | .Yb => 70
  | .Lu => 71 | .Hf => 72 | .Ta => 73 | .W => 74 | .Re => 75
  | .Os => 76 | .Ir => 77 | .Pt => 78 | .Au => 79 | .Hg => 80
  | .Tl => 81 | .Pb => 82 | .Bi => 83 | .Po => 84 | .At => 85
  | .Rn => 86 | .Fr => 87 | .Ra => 88 | .Ac => 89 | .Th => 90
  | .Pa => 91 | .U => 92 | .Np => 93 | .Pu => 94 | .Am => 95
  | .Cm => 96 | .Bk => 97 | .Cf => 98 | .Es => 99 | .Fm => 100
  | .Md => 101 | .No => 102 | .Lr => 103 | .Rf => 104 | .Db => 105
  | .Sg => 106 | .Bh => 107 | .Hs => 108 | .Mt => 109 | .Ds => 110
  | .Rg => 111 | .Cn => 112 | .Nh => 113 | .Fl => 114 | .Mc => 115
  | .Lv => 116 | .Ts => 117 | .Og => 118

/-- An atom: element, mass number (isotope identity), formal charge.
`Atom.simple` defaults the mass number to the atomic number — a
skeleton convention, not an isotope claim; build atoms explicitly
when isotopes matter. -/
structure Atom where
  element : Element
  massNumber : Nat
  charge : Int
deriving DecidableEq, Repr

def Atom.simple (e : Element) : Atom :=
  ⟨e, e.atomicNumber, 0⟩

/-- Bond multiplicities/kinds as edge labels. Allowed-valence and
charge-state data tables are Phase 2 (layer B refinement). -/
inductive BondKind
  | single
  | double
  | triple
  | aromatic
  | dative
deriving DecidableEq, Repr

/-- A bond between atom-list indices `a` and `b` (layer G, v1 lists;
Mathlib `SimpleGraph` migration is Phase 2). -/
structure Bond where
  a : Nat
  b : Nat
  kind : BondKind
deriving DecidableEq, Repr

/-- A molecule: atom list plus labelled bonds over its indices. -/
structure Molecule where
  atoms : List Atom
  bonds : List Bond
deriving DecidableEq, Repr

/-- Well-formedness: every bond index points at a real atom. -/
def Molecule.BondsInRange (m : Molecule) : Prop :=
  ∀ bd ∈ m.bonds, bd.a < m.atoms.length ∧ bd.b < m.atoms.length

/-- STUB (layer H boundary): implicit-hydrogen normalisation.
V1 atoms are explicit, hydrogens included, so this is the identity.
Phase 2 replaces it with the organic-shorthand convention, stated
as a function with theorems, never as a silent convention. -/
def normalizeImplicitH (m : Molecule) : Molecule := m

/-- Count of one element in an atom list. -/
def countInAtoms : List Atom → Element → Nat
  | [], _ => 0
  | a :: as, e => (if a.element = e then 1 else 0) + countInAtoms as e

/-- Count of one element in a molecule. -/
def molCount (m : Molecule) (e : Element) : Nat :=
  countInAtoms m.atoms e

/-- Count of one element across a reaction side (layer J joining). -/
def sideCount : List Molecule → Element → Nat
  | [], _ => 0
  | m :: ms, e => molCount m e + sideCount ms e

/-- Composition as a counting function (layer C). Phase 2 migrates
this to `Element →₀ ℕ` (Finsupp) without changing theorem statements. -/
abbrev Formula := Element → Nat

def molFormula (m : Molecule) : Formula := molCount m

def sideFormula (ms : List Molecule) : Formula := sideCount ms

/-- Total formal charge of an atom list (layer E). -/
def chargeInAtoms : List Atom → Int
  | [] => 0
  | a :: as => a.charge + chargeInAtoms as

/-- Total formal charge across a reaction side. -/
def sideCharge : List Molecule → Int
  | [] => 0
  | m :: ms => chargeInAtoms m.atoms + sideCharge ms

/-- Decidable formula-balance check over an element list (layer D):
the boolean half of the bridge pattern in FIRST_PRINCIPLES §4. -/
def checksFormula (a b : List Molecule) : List Element → Bool
  | [] => true
  | e :: es => decide (sideCount a e = sideCount b e) && checksFormula a b es

/-- Formula balance over all 118 elements. -/
def formulaBalanced (a b : List Molecule) : Bool :=
  checksFormula a b allElements

/-- Full balance: formula balance plus charge conservation. -/
def balancedBool (a b : List Molecule) : Bool :=
  formulaBalanced a b && decide (sideCharge a = sideCharge b)

/-- Bridge lemma: the boolean check really says the counts agree. -/
theorem sideCount_eq_of_checksFormula {a b : List Molecule} :
    ∀ {l : List Element}, checksFormula a b l = true →
      ∀ {e : Element}, e ∈ l → sideCount a e = sideCount b e := by
  intro l
  induction l with
  | nil =>
      intro _ e he
      simp at he
  | cons x xs ih =>
      intro h e he
      simp only [checksFormula] at h
      obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.mp h
      have hxeq : sideCount a x = sideCount b x := by
        simpa using hx
      rcases List.mem_cons.mp he with hhead | htail
      · subst hhead
        exact hxeq
      · exact ih hxs htail

end ChemLean
