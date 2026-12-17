import ChemLean.Pathway
import ChemLean.Draft

namespace ChemLean

/-! The proposer (Q2): deterministic, fuel-bounded depth-first search
over a candidate-step library. Semantics are deliberately plain: a step
rewrites the *whole* side (`products` replaces `reactants` exactly).
That keeps every search claim kernel-checkable with no list-removal
machinery; context-carrying rewrites are a Phase-2 extension.

Trust boundary (stated, not implied): the proposer is untrusted and
only ever feeds drafts to the checker. The verifier gate below is the
only way search output becomes chemistry, so a buggy or adversarial
proposer can waste fuel but can never corrupt a result. -/

/-- A list finder that pattern-matches on the list (unlike
`List.findSome?`, whose lemma shape fights structural induction).
Used by the search so soundness is plain list recursion. -/
def findSome' {α β : Type} (l : List α) (f : α → Option β) :
    Option β :=
  match l with
  | [] => none
  | x :: xs => (f x).or (findSome' xs f)

/-- A successful find names a real member producing the value. -/
theorem findSome'_mem {α β : Type} :
    ∀ {l : List α} {f : α → Option β} {b : β},
      findSome' l f = some b → ∃ a ∈ l, f a = some b := by
  intro l
  induction l with
  | nil =>
      intro f b h
      simp [findSome'] at h
  | cons x xs ih =>
      intro f b h
      by_cases hx : f x = some b
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hxs : findSome' xs f = some b := by
          have h2 : (f x).or (findSome' xs f) = some b := by
            simpa [findSome'] using h
          cases hfo : f x with
          | none =>
              rw [hfo] at h2
              simpa using h2
          | some b1 =>
              exfalso
              have hb1 : b1 = b := by
                rw [hfo] at h2
                simpa using h2
              apply hx
              rw [hfo, hb1]
        obtain ⟨a, ha, hfa⟩ := ih hxs
        exact ⟨a, List.mem_cons_of_mem x ha, hfa⟩

/-- A candidate step as data: whole-side rewrite plus its premise.
No balance claim is made here; the checker judges every step. -/
structure CandidateStep where
  reactants : List Molecule
  products : List Molecule
  premise : String
deriving Repr, DecidableEq

/-- Join strings with a separator (core `String.join` has none). -/
def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: ss => s ++ sep ++ joinWith sep ss

/-- Compact molecule rendering for tool output: element symbols with
bond kinds between indices, e.g. `H-H`, `O=O`. Atoms render as their
symbol, or `Sym^charge` when charged. This is display only — the
kernel verdicts never depend on it. -/
def Molecule.toCompact (m : Molecule) : String :=
  let syms := m.atoms.map fun a =>
    if a.charge = 0 then a.element.symbol
    else a.element.symbol ++ "^" ++ toString a.charge
  let bondStr := fun bd : Bond =>
    let k := match bd.kind with
      | .single => "-"
      | .double => "="
      | .triple => "#"
      | .aromatic => "~"
      | .dative => "->"
    toString bd.a ++ k ++ toString bd.b
  joinWith "-" syms ++
    (if m.bonds.isEmpty then "" else " [" ++ joinWith ", " (m.bonds.map bondStr) ++ "]")

/-- A side rendered compactly: molecules joined by ` + `. -/
def sideToCompact (ms : List Molecule) : String :=
  joinWith " + " (ms.map Molecule.toCompact)

/-- Candidate steps viewed as drafts: the proposer's output type is
the checker's input type, by definition. -/
def CandidateStep.toDraft (c : CandidateStep) : DraftStep :=
  ⟨c.reactants, c.products, c.premise⟩

/-- One-step expansion of a search state: apply each candidate whose
reactants equal the current side. -/
def nextStates (lib : List CandidateStep) (s : List Molecule) :
    List (List Molecule × DraftStep) :=
  (lib.filter fun c => c.reactants = s).map fun c =>
    (c.products, c.toDraft)

/-- Fuel-bounded DFS reachability in the whole-side candidate graph.
Returns the first path found within fuel (steps applied), or none.
Fuel is what keeps the search total on cyclic libraries. -/
def searchPath (lib : List CandidateStep) :
    Nat → List Molecule → List Molecule → Option (List DraftStep)
  | 0, s, t => if t = s then some [] else none
  | f + 1, s, t =>
      if t = s then some []
      else
        findSome' (nextStates lib s) fun (s', step) =>
          (searchPath lib f s' t).map (step :: ·)

/-- Trusted gate: run the proposer, then the checker. Only an
accepted, verifier-confirmed path escapes; everything else is a
typed diagnosis. The proposer never gets a second channel. -/
inductive ProposeResult
  | /-- Verifier accepted: the path and its premise strings. -/
      verified (path : List DraftStep)
  | /-- The search found no path within its fuel budget. -/
      notFound
  | /-- The search found a path the checker rejected (defensive:
      search only emits balanced steps under the library invariant,
      so this guards the seam otherwise). -/
      rejectedByVerifier (reason : RejectReason)
deriving Repr, DecidableEq

def proposeVerified (lib : List CandidateStep) (fuel : Nat)
    (start target : List Molecule) : ProposeResult :=
  match searchPath lib fuel start target with
  | none => .notFound
  | some path =>
      match checkPath path with
      | none => .verified path
      | some r => .rejectedByVerifier r

/-- The library invariant: every candidate step in `lib` balances.
Stated as a hypothesis so soundness is conditional and inspectable —
and the verifier gate below re-checks every step regardless, so a
violating library is caught per-path, not trusted. -/
def LibraryBalanced (lib : List CandidateStep) : Prop :=
  ∀ c ∈ lib, balancedBool c.reactants c.products = true

/-- Soundness (search): every step of a found path is balanced,
under the library invariant. Induction on fuel; the fuel step
consumes one balanced candidate per the finder lemma. -/
theorem searchPath_balanced {lib : List CandidateStep}
    (hbal : LibraryBalanced lib) :
    ∀ {fuel : Nat} {s t : List Molecule} {path : List DraftStep},
      searchPath lib fuel s t = some path → checkPath path = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t path h
      simp only [searchPath] at h
      by_cases ht : t = s
      · rw [if_pos ht] at h
        simp at h
        subst h
        rfl
      · rw [if_neg ht] at h
        simp at h
  | succ f ih =>
      intro s t path h
      simp only [searchPath] at h
      by_cases hts : t = s
      · rw [if_pos hts] at h
        simp at h
        subst h
        rfl
      · rw [if_neg hts] at h
        obtain ⟨⟨s', step⟩, hmem, hsome⟩ := findSome'_mem h
        simp only [nextStates, List.mem_map, List.mem_filter] at hmem
        obtain ⟨c, ⟨hcLib, -⟩, hpair⟩ := hmem
        have hstep : step = c.toDraft := by
          have h2 := congrArg Prod.snd hpair
          simpa using h2.symm
        have htail : ∃ tail, searchPath lib f s' t = some tail ∧
            path = step :: tail := by
          obtain ⟨tail, htail, hpa⟩ := Option.map_eq_some_iff.mp hsome
          exact ⟨tail, htail, hpa.symm⟩
        obtain ⟨tail, htail, rfl⟩ := htail
        have hstepOk : checkStep step = none := by
          rw [hstep]
          exact checkStep_none_of_balanced (hbal c hcLib)
        have htailOk : checkPath tail = none :=
          ih (s := s') (t := t) htail
        exact (checkPath_cons_none_iff).mpr ⟨hstepOk, htailOk⟩

/-- Search paths chain (under the library invariant): a path found
from `s` to `t` is Reachable in the core sense, so callers inherit
`Reachable.sideCount_eq`/`charge_eq` conservation for free. The
invariant hypothesis is load-bearing — without it a library could
contain unbalanced steps that cannot promote. -/
theorem searchPath_reachable {lib : List CandidateStep}
    (hbal : LibraryBalanced lib) :
    ∀ {fuel : Nat} {s t : List Molecule} {path : List DraftStep},
      searchPath lib fuel s t = some path → Reachable s t := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t path h
      simp only [searchPath] at h
      by_cases ht : t = s
      · rw [if_pos ht] at h
        simp at h
        subst h
        subst ht
        exact Reachable.refl _
      · rw [if_neg ht] at h
        simp at h
  | succ f ih =>
      intro s t path h
      simp only [searchPath] at h
      by_cases hts : t = s
      · rw [if_pos hts] at h
        simp at h
        subst h
        subst hts
        exact Reachable.refl _
      · rw [if_neg hts] at h
        obtain ⟨⟨s', step⟩, hmem, hsome⟩ := findSome'_mem h
        simp only [nextStates, List.mem_map, List.mem_filter] at hmem
        obtain ⟨c, ⟨hcLib, hcrb⟩, hpair⟩ := hmem
        have hcr : c.reactants = s := of_decide_eq_true hcrb
        have hstep : step = c.toDraft := by
          have h2 := congrArg Prod.snd hpair
          simpa using h2.symm
        have hcProd : s' = c.products := by
          have h2 := congrArg Prod.fst hpair
          simpa using h2.symm
        have htail : ∃ tail, searchPath lib f s' t = some tail ∧
            path = step :: tail := by
          obtain ⟨tail, htail, hpa⟩ := Option.map_eq_some_iff.mp hsome
          exact ⟨tail, htail, hpa.symm⟩
        obtain ⟨tail, htail, rfl⟩ := htail
        have hreachTail : Reachable s' t := ih htail
        have hstepR : step.reactants = s := by
          rw [hstep]
          exact hcr
        have hstepP : step.products = s' := by
          rw [hstep]
          exact hcProd.symm
        have hbalStep : balancedBool step.reactants step.products = true := by
          rw [hstep]
          exact hbal c hcLib
        exact Reachable.step
          (⟨step.reactants, step.products, hbalStep⟩ : BalancedReaction)
          hstepR hstepP hreachTail

/-- The gate's soundness: under the library invariant, a verified
result always carries a checker-accepted path. The verifier is the
only door; the proposer holds no key. -/
theorem proposeVerified_sound {lib : List CandidateStep}
    (hbal : LibraryBalanced lib) {fuel : Nat} {s t : List Molecule}
    {path : List DraftStep}
    (h : proposeVerified lib fuel s t = .verified path) :
    checkPath path = none := by
  have hsearch : searchPath lib fuel s t = some path := by
    unfold proposeVerified at h
    cases hs : searchPath lib fuel s t with
    | none => simp [hs] at h
    | some p =>
        rw [hs] at h
        cases hp : checkPath p with
        | none =>
            simp only [hp] at h
            simp only [ProposeResult.verified.injEq] at h
            rw [h]
        | some r =>
            simp only [hp] at h
            simp at h
  exact searchPath_balanced hbal hsearch

/-- Strong gate soundness: a verified result's path is not only
checker-accepted — it is a core `Reachable` chain from start to
target, so the full conservation theory applies to whatever the
proposer handed back. This is what the MCP layer relies on when it
returns the path itself to the calling agent. -/
theorem proposeVerified_reachable {lib : List CandidateStep}
    (hbal : LibraryBalanced lib) {fuel : Nat} {s t : List Molecule}
    {path : List DraftStep}
    (h : proposeVerified lib fuel s t = .verified path) :
    Reachable s t := by
  have hsearch : searchPath lib fuel s t = some path := by
    unfold proposeVerified at h
    cases hs : searchPath lib fuel s t with
    | none => simp [hs] at h
    | some p =>
        rw [hs] at h
        cases hp : checkPath p with
        | none =>
            simp only [hp] at h
            simp only [ProposeResult.verified.injEq] at h
            rw [h]
        | some r =>
            simp only [hp] at h
            simp at h
  exact searchPath_reachable hbal hsearch

/-- One verified step rendered for agents: premise + compact sides.
Display only; soundness comes from `proposeVerified_reachable`. -/
def renderStep (d : DraftStep) : String :=
  d.premise ++ ": " ++ sideToCompact d.reactants ++ " -> " ++ sideToCompact d.products

/-- The full verified path rendered one step per line. Agents consume
this verbatim; nothing here is trusted — every line was kernel-checked
before rendering (see `proposeVerified_reachable`). -/
def renderPath (path : List DraftStep) : String :=
  joinWith "\n" (path.map renderStep)

end ChemLean
