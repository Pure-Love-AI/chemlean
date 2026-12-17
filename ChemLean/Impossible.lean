import ChemLean.Pathway
import ChemLean.Draft
import ChemLean.ContextPropose

namespace ChemLean

/-! Conservation-based refutation ("prove none exists"), the other
half of the agent question. Search answers "is there a balanced path
within fuel?" — this module answers "is any balanced path possible at
all?" by checking the conservation invariants every balanced step
preserves: element counts and total charge. A mismatch is a machine-
checked certificate that no path exists, regardless of library or
fuel. `notRuledOut` is only the absence of a refutation — existence
still requires a verified search path. -/

/-- Conservation verdict between two states: either a proved
refutation (element counts differ, or charge differs) or the absence
of one (`notRuledOut`). -/
inductive ConservationVerdict
  | /-- Counts and charge agree: conservation does not rule out a path. -/
      notRuledOut
  | /-- This element's count differs between start and target. -/
      impossibleByCounts (element : Element) (startCount targetCount : Nat)
  | /-- Total charge differs between start and target. -/
      impossibleByCharge (startCharge targetCharge : Int)
deriving Repr, DecidableEq

/-- Check conservation laws between two states: first element-count
mismatch in `allElements` order, else charge, else not ruled out. -/
def conservationVerdict (s t : List Molecule) : ConservationVerdict :=
  match firstMismatch s t allElements with
  | some (e, a, b) => .impossibleByCounts e a b
  | none =>
      if sideCharge s = sideCharge t then .notRuledOut
      else .impossibleByCharge (sideCharge s) (sideCharge t)

/-- Soundness (counts): a reported element mismatch proves that no
balanced path exists — every balanced step preserves each count. -/
theorem not_reachable_of_firstMismatch {s t : List Molecule}
    {e : Element} {a b : Nat}
    (h : firstMismatch s t allElements = some (e, a, b)) :
    ¬ Reachable s t := by
  intro hr
  obtain ⟨he, hsa, htb, hne⟩ := firstMismatch_some h
  have hcount := hr.sideCount_eq he
  rw [hsa, htb] at hcount
  exact hne hcount

/-- Soundness (charge): different total charges prove that no
balanced path exists — every balanced step preserves charge. -/
theorem not_reachable_of_charge_ne {s t : List Molecule}
    (h : sideCharge s ≠ sideCharge t) : ¬ Reachable s t := by
  intro hr
  exact h hr.charge_eq

/-- Soundness of the refutation procedure: any verdict other than
`notRuledOut` really rules out every balanced path. -/
theorem conservationVerdict_sound {s t : List Molecule}
    (h : conservationVerdict s t ≠ .notRuledOut) :
    ¬ Reachable s t := by
  intro hr
  by_cases hcounts : firstMismatch s t allElements = none
  · have hcharge_ne : sideCharge s ≠ sideCharge t := by
      intro hc
      apply h
      simp [conservationVerdict, hcounts, hc]
    exact not_reachable_of_charge_ne hcharge_ne hr
  · obtain ⟨p, hp⟩ : ∃ p, firstMismatch s t allElements = some p := by
      cases hfm : firstMismatch s t allElements with
      | none => exact absurd hfm hcounts
      | some p => exact ⟨p, rfl⟩
    obtain ⟨e, a, b⟩ := p
    exact not_reachable_of_firstMismatch hp hr

/-- The context gate can never verify a path whose states fail
conservation — for any library, any fuel: `.verified` forces
`conservationVerdict = notRuledOut`. -/
theorem conservationVerdict_of_context_verified {lib : List ContextCandidate}
    {fuel : Nat} {s t : List Molecule} {path : List ContextCandidate}
    (h : proposeContextVerified lib fuel s t = .verified path) :
    conservationVerdict s t = .notRuledOut := by
  by_cases hv : conservationVerdict s t = .notRuledOut
  · exact hv
  · exfalso
    exact conservationVerdict_sound hv
      (proposeContextVerified_reachable_gate h)

end ChemLean
