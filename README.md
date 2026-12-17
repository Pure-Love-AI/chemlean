# ChemLean — by Pure Love AI

> Proof-checked premises for AI science claims.

Built by **Suat** ([@Suat-B](https://github.com/Suat-B)), **Murinchack**, and **DeepSeek V4.1 Flash** at Pure Love AI.
See [`AUTHORS.md`](AUTHORS.md).

Lab index: **[Pure-Love-AI/lab](https://github.com/Pure-Love-AI/lab)** — `registry.json` + tiny lab MCP server · HF mirror `suatb/pure-love-lab`.

ChemLean core (v1 infrastructure) + draft-and-check loop (Q2).

A dependency-free Lean 4 core for formal chemistry — deliberately thin.
Its only customer is biology: answer *"starting from these molecules, can
this network reach that molecule without breaking conservation?"* with
machine-checked proofs, and nothing else yet.

**2027 direction (see `docs/ROADMAP_2027.md`):** the core is the audit
layer for AI-drafted science. An AI (or human) drafts candidate
chemistry as data; a kernel-checked verifier accepts it or rejects it
with named, proved witnesses. The proposer never holds a key — the
gate is the only door.

## First principles

1. **Syntax ≠ law ≠ dynamics.** What a molecule *is* (structure), what must
   hold (conservation invariants), and how fast things happen (kinetics)
   are three separate layers. Only the first two are proved in v1.
2. **Illegal reactions are untypeable.** `BalancedReaction` carries its
   balance proof in the structure, so an unbalanced equation cannot be
   constructed.
3. **Premises are data.** Energies, barriers and assumptions enter as
   explicit hypothesis structures (`ThermoData`, `KineticsData`), never
   baked in as facts about nature. Theorems read "if premises, then…".
4. **Decidable before elegant.** Balance is a computable boolean check
   bridged by theorem to the propositional statement, so examples are
   real tests (`by decide`) and everything stays executable.
5. **Reuse, don't reinvent.** V1 is dependency-free on purpose so the
   skeleton builds anywhere. The Mathlib migration path is recorded in
   `docs/BLUEPRINT_AZ.md` (Finsupp formulas, `SimpleGraph` molecules,
   matrix stoichiometry).
6. **Examples are the test suite.** Textbook equations (water formation,
   methane combustion, photosynthesis) and a catalyst/isomerization
   pathway are compiled theorems in `ChemLean/Examples.lean`.
7. **The fence is part of the design.** Quantum computation, kinetics
   proofs, stereochemistry, SMILES and reaction databases are Phase 2+
   and marked as stubs/interfaces, not silently absent.

Full rationale: `docs/FIRST_PRINCIPLES.md`. Letter-by-letter plan with
status per item: `docs/BLUEPRINT_AZ.md`.

## Build

Requires a Lean 4 toolchain (elan):

```sh
lake build
```

On this Windows host (script execution restricted), use
`powershell -NoProfile -ExecutionPolicy Bypass -File .\check.ps1`.

No external dependencies for v1.

## Layout

| File | Contents |
|---|---|
| `ChemLean/Core.lean` | Elements (all 118), atoms, bonds, molecules, formula/charge counting, balance check |
| `ChemLean/Reaction.lean` | `BalancedReaction` (proof-carrying), conservation theorems, stoichiometry coefficients |
| `ChemLean/Pathway.lean` | `Reachable` (multi-step pathways) + balance preservation by induction |
| `ChemLean/Interfaces.lean` | Phase-2 boundaries: thermo, kinetics, units, quantum/stereo/SMILES stubs, organic predicates, premise ledger |
| `ChemLean/Examples.lean` | Validation equations + biology bridge (catalyst pathway) as theorems |
| `ChemLean/Draft.lean` | Draft-and-check: `DraftStep` data, `checkStep`/`checkPath` with proved soundness+completeness, honest witnesses, promotion |
| `ChemLean/Propose.lean` | Untrusted fuel-bounded DFS proposer over candidate libraries + verifier gate (`proposeVerified`) with proved soundness |
| `ChemLean/Context.lean` | Context steps (v2): active-only drafts, `eraseAll` decomposition, apply bridge proving spectators cancel, promotion to `BalancedReaction` |
| `ChemLean/ContextPropose.lean` | Context proposer (v2 search): active-only DFS by erasure, replay gate (`proposeContextVerified`), proved soundness + reachability (spectators cancel at every step) |
| `ChemLean/Impossible.lean` | Conservation refutation ("prove none exists"): `conservationVerdict` certifies impossibility by element counts or charge, proved sound against every balanced path |
| `ChemLean/Glycolysis.lean` | Glycolysis-shaped toy agent tasks: upper glycolysis as 5 active-only context steps (B20 verified), ATP-regeneration impossibility (B21/B22) |
| `ChemLean/Benchmarks.lean` | Runnable benchmark instances B1–B19 (plus B20–B22 in Glycolysis): verified paths, context search + rejection, conservation refutations, adversarial libraries |
| `llms.txt` | Agent quickstart: tools, encoding, key distinctions, proven guarantees, example flow |
| `docs/FIRST_PRINCIPLES.md` | Design principles and trade-offs |
| `docs/BLUEPRINT_AZ.md` | A–Z roadmap: concept, home module, status, acceptance evidence |
| `docs/ROADMAP_2027.md` | 2027 plan: audit layer for AI science claims (Q1 Mathlib migration, Q2 this loop, Q3 agent env, Q4 release) |
| `mcp/purelove_chemlean_mcp.py` | MCP server (stdio, JSON-RPC): `check_draft`, `propose_verified` — agents call the gate live |
| `datasets/chemlean_benchmarks.jsonl` | Hugging Face dataset rows (B1–B9 + extensions): draft → verdict → witnesses |

## Agent access (MCP)

An MCP-capable agent can call the verifier as a tool instead of
reading about it. The server is dependency-free Python 3 stdlib,
speaks newline-delimited JSON-RPC over stdio, and shells out to the
local Lean toolchain (compiled results are never trusted —
every call re-evaluates in the kernel).

```sh
python mcp/purelove_chemlean_mcp.py
# tools:
#   check_draft        {reactants: [...], products: [...]}  -> accepted | elementMismatch | chargeMismatch
#   propose_verified   {library: [...], start, target, fuel} -> verified_path | not_found | rejected
#   propose_context    {library: [...], start, target, fuel} -> active-only steps by erasure (spectators untouched)
#   check_context_step {draft: {...}, state: [...]}         -> applicability + active balance for one context step
#   conservation_verdict {start, target}                     -> impossible_by_counts | impossible_by_charge | not_ruled_out
```

Molecule arguments are element-symbol lists, e.g. `["H","H"]` for H₂,
`["O","H","H"]` for H₂O. See `mcp/README.md` for the full protocol
and a runnable smoke test.

## Benchmarks at a glance

| ID | Task | Expected verdict |
|---|---|---|
| B1 | 2H₂ + O₂ → 2H₂O | verified (1 step) |
| B2 | CH₄ + 2O₂ → CO₂ + 2H₂O | verified (1 step) |
| B3 | catalyst round-trip A+E → B+E → A+E | verified |
| B4 | hallucinated H₂ → H₂O | rejected: `elementMismatch O 0 1` |
| B5a | H₂ → H⁺ + H⁻ | accepted (charge conserved) |
| B5b | H₂ → 2H⁺ | rejected: `chargeMismatch 0 2` |
| B6 | H₂ alone → H₂O via library search | notFound |
| B7 | adversarial library (unbalanced step) | rejectedByVerifier, gate holds |
| B8 | any balanced path H₂ → H₂O | impossible (proved, `¬ Reachable`) |
| B9 | diagnostic witnesses | proved honest |
| B10 | two-step isomer chain (3 distinct states) | verified (2 steps) |
| B11 | two-step atoms-distinct chain via MCP | verified_path + rendered path |
| B12 | context step in busy state | promoted, spectators preserved |
| B13 | context search, active-only 2-step | verified, spectators untouched |
| B14 | context adversarial active step | rejected: active elementMismatch O 0 1 |
| B15 | context step, active reactant absent | rejected: reactantMissing |
| B16 | conservation refutation, counts: H₂ vs H₂O | impossible_by_counts O 0 1 |
| B17 | conservation refutation, charge: H₂ vs 2H⁺ | impossible_by_charge 0 2 |
| B18 | conservation on a reachable pair | not_ruled_out |
| B19 | gate vs refuted states | no library/fuel can verify them |
| B20 | upper glycolysis (5 active-only context steps) | verified, spectators untouched |
| B21 | "regenerate both ATP" cleavage claim | impossible: H count 44 vs 46 |
| B22 | gate vs ATP-regen target | impossible for any library/fuel |

Dataset mirror for agent discovery: `datasets/chemlean_benchmarks.jsonl`
(B1–B21 rows; B22 is Lean-only) + Hugging Face card in `datasets/README.md`.
Live dataset: https://huggingface.co/datasets/suatb/chemlean-benchmarks

## License

MIT — see `LICENSE`. Cite as: Pure Love AI (Suat, Murinchack, DeepSeek V4.1 Flash),
*ChemLean: proof-checked premises for AI science claims*, 2026.
See `CITATION.cff`.

## Publishing (maintainer checklist, Pure Love)

Already committed locally. To make it discoverable, in order:

```sh
# 1. GitHub (org "Pure-Love-AI" or user suatb)
gh repo create Pure-Love-AI/chemlean --public --source=. --remote=origin --push
# 2. Lean Reservoir registration: submit the repo via
#    https://reservoir.lean-lang.org (one-time form; zero deps = easy)
# 3. Hugging Face dataset (huggingface-cli)
hf repo create suatb/chemlean-benchmarks --type dataset
hf upload suatb/chemlean-benchmarks chemlean_benchmarks.jsonl --repo-type dataset
hf upload suatb/chemlean-benchmarks README.md --repo-type dataset
```

MCP host config (Claude Desktop / Cursor / custom harness):

```json
{"mcpServers": {"purelove-chemlean": {
  "command": "python",
  "args": ["C:/path/to/chemlean/mcp/purelove_chemlean_mcp.py"]}}}
```
