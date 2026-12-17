# Blueprint A–Z

Status key: **done** = implemented and compiled in v1 · **stub** = typed
boundary/interface only · **deferred** = designed, not started.
Evidence points at the theorem/example that would fail if the claim broke.

| # | Concept | Home | Status | Acceptance evidence |
|---|---|---|---|---|
| A | Atoms & elements: finite `Element` (118), `Atom` = element + mass number + charge | `Core` | done | `allElements` length; `Atom.simple` in every example molecule |
| B | Bonds: `BondKind` edge labels; indices into atom list; allowed-valence data | `Core` | done (valence data deferred) | `h2o_bonds_in_range` theorem |
| C | Composition: `Formula` as counting function `Element → ℕ` | `Core` | done; Finsupp migration Phase 2 | `sideCount` agreements in examples |
| D | Data & decidability: symbol/atomic-number tables, boolean balance check | `Core` | done | all `by decide` validation theorems |
| E | Electrons/charge: total charge as second invariant | `Core`, `Reaction` | done | `BalancedReaction.charge_eq` |
| F | Formula invariants: balanced steps preserve formula & charge | `Reaction` | done | `count_eq`, `charge_eq` theorems |
| G | Graphs: molecule = atoms + labelled bonds | `Core` | done (lists v1; `SimpleGraph` Phase 2) | isomer example (same atoms, different bonds) |
| H | Hydrogens: implicit-H normalization | `Core` | stub (identity; v1 atoms explicit incl. H) | documented boundary on `normalizeImplicitH` |
| I | Isomers: distinct graphs, same formula | `Examples` | done | substrate/product catalyst example |
| J | Joining: sides as molecule lists, counts sum | `Core` | done | every multi-molecule validation equation |
| K | Kinetics boundary: barriers/rates as hypothesis data | `Interfaces` | stub | `KineticsData` structure |
| L | Laws as premises: premise ledger nodes | `Interfaces` | stub | `TheoryNode` structure |
| M | Matrices/stoichiometry: integer coefficients per element | `Reaction` | done (coeffs); matrix/nullspace Phase 2 | `stoichCoeff_eq_zero` theorem |
| N | Normalisation: structural equality of molecules | `Core` | done (list equality); canonical labelling deferred | `DecidableEq Molecule` derived |
| O | Organic patterns: carbon/hydrogen presence predicates | `Interfaces` | done (basic) | `h2o_not_organic`, `glucose_is_organic` |
| P | Pathways: `Reachable` closure + induction preservation theorem | `Pathway` | done | `Reachable.sideCount_eq`, catalyst path |
| Q | Quantum stub: energy levels as opaque imported data | `Interfaces` | stub | `QuantumData` structure |
| R | Reaction: proof-carrying `BalancedReaction` | `Reaction` | done | unbalanced negative test `h2_alone_cannot_become_water` |
| S | Stereo: wedge/dash bond extension | `Interfaces` | stub | `StereoBond` structure |
| T | Thermodynamics conditional: ΔG sums over steps from hypothesis data | `Interfaces` | done (sums); conditional theorems Phase 2 | `pathwayDG` definition |
| U | Units: quantity = value + unit kind | `Interfaces` | stub | `Quantity`, `UnitKind` |
| V | Validation: textbook equations as compiled theorems | `Examples` | done | water, methane, photosynthesis reactions |
| W | Workbench/genealogy: inspectable theory nodes | `Interfaces` | stub | `TheoryNode` (PhotoLean-style ledger seed) |
| X | eXchange: SMILES parse/print roundtrip | `Interfaces` | stub (Phase 2) | `SmilesDoc` placeholder |
| Y | Yield: limiting-reagent/stoichiometric ratios | — | deferred | Phase 2 acceptance: computed ratio + correctness theorem from M |
| Z | Biology bridge: catalyst `A + E → B + E` reachability demo | `Examples` | done | `catalystPath`, `catalyst_preserves_counts` |

## Milestones

- **M1 (this infrastructure):** dependency-free core A–G, J–R done;
  K, L, Q, S, U, W, X typed stubs; H identity stub; Y deferred by design.
- **M2 Mathlib migration:** `Formula → Element →₀ ℕ`, molecules over
  `SimpleGraph`, stoichiometry as matrices with nullspace conservation
  theorems. Public statements preserved.
- **M3 Conditional dynamics:** thermodynamics/kinetics theorems of the
  form *premises → conclusion* over `ThermoData`/`KineticsData`;
  valence/charge-state data tables for B.
- **M4 Structure depth:** implicit-H normalisation (H), canonical
  labelling (N), stereo bonds (S), SMILES roundtrip (X), yield (Y).
- **M5 Scale:** reaction-network reading at database scale and a
  premise-ledger workbench (W) over the same core theorems.
