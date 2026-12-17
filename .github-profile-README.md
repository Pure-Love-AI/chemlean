# Pure Love AI

> Proof-checked premises for AI science claims.

**Pure Love AI** builds audit layers for AI-generated science:
drafts arrive as data, a kernel-checked verifier accepts them or
rejects them with named, proved witnesses. No counterfeit claims.

Built by **Suat** ([@Suat-B](https://github.com/Suat-B)) and **Murinchack** (DeepSeek V4.1 Flash).

## Flagship

### [chemlean](https://github.com/Pure-Love-AI/chemlean)
Dependency-free Lean 4 formal-chemistry core + draft-and-check loop:
the proposer (AI/human) never holds a key — the verifier gate is the
only door. Includes proved soundness/completeness, honest
diagnostics, context steps (active-only drafts; spectators cancel by
theorem), runnable benchmarks B1–B15, an MCP server (`check_draft`,
`propose_verified`, `propose_context`, `check_context_step`) so
agents call the gate live, and a Hugging Face dataset mirror.

License: MIT. Cite: Pure Love AI (Suat, Murinchack, DeepSeek V4.1 Flash), 2026.

## Find us where agents look

- GitHub: Pure-Love-AI
- Lean Reservoir: chemlean (registration in progress)
- Hugging Face: suatb/chemlean-benchmarks
