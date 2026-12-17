# First principles

## 1. Why a formal core at all

Informal chemistry text hides assumptions: implicit hydrogens, dropped
coefficients, "energy goes somewhere" hand-waving. A proof assistant
forces every premise into the open (the lesson of the Langmuir/BET
formalizations by Bobbin et al.: Lean prompted constraints the original
derivations had not reported). The goal of this core is *derivation
hygiene* for the layer biology stands on, not a simulation engine and
not quantum chemistry.

## 2. The three layers, never merged

| Layer | Content | V1 treatment |
|---|---|---|
| Syntax/structure | elements, atoms, bonds, molecules as labelled graphs | definitions, computable |
| Laws/invariants | atom balance, charge conservation | theorems, proved |
| Dynamics | rates, barriers, ΔG, equilibria | hypothesis structures only (`KineticsData`, `ThermoData`); no values asserted |

Merging layers is how formalizations rot: a rate constant baked into a
definition becomes unfalsifiable. Here dynamics can be *given* and
reasoned about conditionally, but the core asserts nothing about it.

## 3. Make illegal states untypeable

`BalancedReaction` is a structure whose third field is a proof that
reactants and products balance in formula and charge. You cannot build
an unbalanced reaction, the same trick dependent types play for
sockets, files and currencies elsewhere. Conservation stops being a
check you remember to run and becomes a typing fact.

## 4. Decidable first, propositions bridged

Balance is first a boolean function (`balancedBool`) so the kernel and
`decide` can evaluate textbook equations as tests. Theorems
(`BalancedReaction.count_eq`, `Reachable.sideCount_eq`) then bridge the
boolean check to the clean propositional statements users actually
reason with. Computability is a feature, not a compromise: every v1
definition can be `#eval`'d.

## 5. Dependency-free v1, Mathlib-shaped interfaces

V1 imports nothing beyond Lean core, so `lake build` works anywhere
with a toolchain and the skeleton is auditable end-to-end. Interfaces
are chosen to swap cleanly into Mathlib counterparts in Phase 2:

- `Formula` (a counting function `Element → ℕ`) → `Element →₀ ℕ`
- molecule atoms/bonds lists → `SimpleGraph` with labelled edges
- stoichiometry coefficients → `Matrix` over ℤ/ℚ, conservation as nullspace

Phase 2 is a migration, not a rewrite, because the public theorems
(count/charge preservation) keep their statements.

## 6. Premises are data (the ledger)

Following PhotoLean's genealogy idea: every theory-level claim should
be traceable to named premises. `TheoryNode` in `Interfaces.lean` is
the seed of a premise ledger — name, premise list, dependencies — so a
future workbench can show *which* assumptions each theorem consumed
instead of a flat proof term.

## 7. The fence

Explicitly out of v1: computing quantum energies, proving anything
about kinetics/ODEs, 3D conformers and stereochemistry, SMILES
parsing, and any reaction database. Each has a stub type marking the
boundary (`QuantumData`, `StereoBond`, `SmilesDoc`, …). A stub that
says "not here, on purpose" is infrastructure; a silent omission is a
lie by layout.

## 8. Biology is the customer

Every layer exists to serve one question: reachability in a reaction
network under conservation. The catalyst example (`A + E → B + E`, an
isomerization with the enzyme unchanged on both sides) is the seed of
metabolic pathway modeling. If a feature does not serve balance,
reachability, or premise hygiene, it waits.
