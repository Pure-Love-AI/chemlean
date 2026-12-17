# Roadmap 2027 — audit layer for AI science claims

## Thesis

AI in 2027 will not lack generated science text; it will lack *checked*
science text. ChemLean's value is not the chemistry library — it's the
pattern: **draft as data → kernel-checked acceptance with named
witnesses → premise ledger**. Chemistry is the testbed because its
objects are clean enough that illegal states are untypeable
(`BalancedReaction` carries its conservation proof). The ledger and
checker pattern ports to any science whose invariants can be stated.

## The loop (implemented, Q2)

```
proposer (AI/human, untrusted)
   │  DraftStep data — molecules + premise string, no proofs
   ▼
checker  checkStep / checkPath          (ChemLean/Draft.lean)
   │  none = promote to BalancedReaction, else RejectReason with
   │  proved witnesses (element + counts, or charges, or step index)
   ▼
verifier gate  proposeVerified          (ChemLean/Propose.lean)
   │  verified | notFound | rejectedByVerifier
   ▼
core theorems  counts/charge preserved  (Reaction/Pathway)
```

Soundness and completeness of the checker are theorems
(`checkStep_eq_none_iff`), diagnostics are proved honest
(`checkStep_elementMismatch_witness`,
`checkStep_chargeMismatch_witness`), and search soundness is proved
under an explicit library invariant (`searchPath_balanced`,
`proposeVerified_sound`) — with the gate re-checking every step
regardless, so a violating library is caught per-path
(benchmark B7).

## Quarters

- **Q1 — Mathlib migration (M2):** `Formula → Element →₀ ℕ`,
  molecules over `SimpleGraph`, stoichiometry as matrices with
  nullspace conservation. Public theorem statements preserved; the
  checker loop above is rebuilt on the migrated core so other
  people's code can import it.
- **Q2 — Draft-and-check loop (done, v1):** checker + proposer +
  gate + benchmarks B1–B9 in `ChemLean/Benchmarks.lean`:
  reachable (B1, B2), catalytic round-trip (B3), diagnosed element
  rejection (B4), charge pair accepted / charge rejection (B5),
  unreachable by search (B6), adversarial library caught by the gate
  (B7), proved impossibility (B8, `¬ Reachable [h2] [h2o]` from
  count invariance), honest diagnostics (B9).
- **Q3 — Agent environment + benchmark tasks:** wrap `proposeVerified`
  as an environment step (draft in, verdict + witnesses out);
  tasks = find a balanced path or prove none exists (conservation
  refutation in `ChemLean/Impossible.lean`, MCP `conservation_verdict`);
  glycolysis-shaped toy network landed in `ChemLean/Glycolysis.lean`
  (B20–B22). Context-carrying rewrites are in
  (`ChemLean/Context.lean` + `ContextPropose.lean`, MCP
  `propose_context`): active-only steps applied by erasure, with
  proved spectator cancellation and reachability soundness.
- **Q4 — Dataset + release:** formalized textbook networks with
  premise ledgers as reasoning traces; expand toward real metabolic
  subnetworks. The dataset's value is that every trace is
  kernel-checked with named premises, so models trained on it learn
  to state assumptions before conclusions.

## Explicit non-goals

No giant reaction database, no quantum engine inside Lean, no
kinetics proofs asserted about nature. Dynamics stays hypothesis
data (`Interfaces.lean`); theorems stay conditional. The fence is in
`docs/FIRST_PRINCIPLES.md` §7.

## Open honesty notes

- Search completeness is *not* proved in general (fuel-bounded DFS);
  benchmark instances are proved by `decide`. A general
  completeness theorem needs a visited-set/totality argument — Q3.
- Axiom audit (2026-12-16): checker theorems depend only on
  `propext`; search/gate soundness on `propext, Classical.choice,
  Quot.sound` (standard Lean axioms, no `sorryAx`); benchmark
  diagnostics are axiom-free.
