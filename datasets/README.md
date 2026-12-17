---
license: mit
language:
- en
tags:
- formal-verification
- lean
- chemistry
- ai-safety
- benchmarks
pretty_name: ChemLean Benchmarks
---

# ChemLean Benchmarks — by Pure Love

> Proof-checked premises for AI science claims.

Dataset rows for the draft-and-check loop: an AI (or human) drafts
candidate chemistry as data; a kernel-checked Lean verifier accepts
it or rejects it with named, proved witnesses under conservation
laws. Each row is `{"id", "task", "draft"/"library", "expected"}`.

Built by **Suat** ([@Suat-B](https://github.com/Suat-B)), **Murinchack**, and **DeepSeek V4.1 Flash**, at Pure Love AI.
License: MIT. Code: https://github.com/Pure-Love-AI/chemlean

## Rows

| id | shape | expected |
|---|---|---|
| B1 | propose 2H₂+O₂ → 2H₂O | verified_path |
| B2 | propose CH₄+2O₂ → CO₂+2H₂O | verified_path |
| B3 | catalyst round-trip | verified_path |
| B4 | check_step H₂ → H₂O | elementMismatch O 0 1 |
| B5a | check_step H₂ → H⁺+H⁻ | accepted |
| B5b | check_step H₂ → 2H⁺ | chargeMismatch 0 2 |
| B6 | propose H₂ alone → H₂O | not_found |
| B7 | adversarial library | rejected_by_verifier (stepRejected 0 …) |
| B8 | impossibility H₂ → H₂O | proved ¬Reachable (counts) |
| B9 | diagnostics | witnesses proved honest |
| B10 | two-step isomer chain | verified (2 steps, Lean) |
| B11 | two-step atoms-distinct (MCP) | verified_path + rendered lines |
| B12 | context step, busy state | promoted, spectators preserved |
| B13 | context search, active-only 2-step (MCP) | verified_path, steps 2 |
| B14 | context adversarial active step | rejected_by_verifier, elementMismatch O 0→1 |
| B15 | context step missing reactant | reactantMissing |
| B16 | conservation refutation (counts) H₂ → H₂O | impossible_by_counts O 0→1 |
| B17 | conservation refutation (charge) H₂ → 2H⁺ | impossible_by_charge 0→2 |
| B18 | conservation on reachable pair | not_ruled_out |
| B19 | gate blocks verified for refuted states | impossible for any library/fuel |
| B20 | upper glycolysis (5 active-only context steps) | verified_path, steps 5 |
| B21 | ATP-regeneration cleavage claim | impossible_by_counts H 44→46 |
| B22 | gate vs ATP-regen target | impossible for any library/fuel |

Atom encoding: element symbols, optional `[symbol, charge]` pairs.
`not_found` ≠ impossible — impossibility is B8's counts proof.
