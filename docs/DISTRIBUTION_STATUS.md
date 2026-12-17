# Distribution status — Pure Love AI

Snapshot: 2026-12-17. Update this file as doors open; don't claim
a door is open until its acceptance check passes.

| Door | URL / handle | Status | Acceptance evidence |
|---|---|---|---|
| GitHub repo | https://github.com/Pure-Love-AI/chemlean | **live** | PUBLIC, default branch main, commits f3f83fa + 66999bc pushed; CI build + mcp-smoke both success (27s/32s) |
| GitHub org | https://github.com/Pure-Love-AI | **live** | org created by Suat-B; admin confirmed via API |
| Lean Reservoir | reservoir.lean-lang.org | pending (one web form) | after submit: package page resolves + `require chemlean` builds in a scratch project |
| Hugging Face dataset | https://huggingface.co/datasets/suatb/chemlean-benchmarks | **live** | PUBLIC, not gated; JSONL publicly fetchable (B1–B9 verified via resolve URL); tags lean/chemistry/ai-safety/benchmarks |
| MCP server | `mcp/purelove_chemlean_mcp.py` (in repo) | **live (local + CI)** | smoke verdicts B1/B4/B5a/B5b/B6/B7 correct locally and in CI mcp-smoke |
| Release tag | v0.1.0 | **live** | https://github.com/Pure-Love-AI/chemlean/releases/tag/v0.1.0 (not draft) |
| Org profile | https://github.com/Pure-Love-AI | **live** | Pure-Love-AI/.github profile/README.md pushed (953 bytes) |
| Repo topics | lean4, formal-verification, ai-safety, mcp, chemistry | **live** | set via gh repo edit; verified in repo view JSON |

## Hugging Face notes

Uploaded 2026-12-17 under HF user `suatb` (the token's account).
The `pure-love` HF org now exists (huggingface.co/pure-love,
GitHub Pure-Love-AI linked), but the upload token gets 403
creating under that namespace — the token lacks org write rights,
so the dataset stays live at `suatb/chemlean-benchmarks` until
transferred. Personal vs org matters only for branding/listing:
function, downloads, and agent discoverability are identical;
the org home is cleaner and future-proof.

To move it (browser, ~1 minute): open
huggingface.co/datasets/suatb/chemlean-benchmarks → Settings →
Transfer → `pure-love`, then update the three links
(README publish checklist, .github-profile-README.md, this file).

Token hygiene: the upload token was passed via env var only,
never written to disk or committed. Rotate it after use if desired.

## Remaining polish (no blockers)

- All done 2026-12-16/17: org profile repo + README, repo topics,
  v0.1.0 release, HF dataset. Next polish when desired: org
  avatar/logo, README badges (CI status), CITATION.cff
  `date-released` bump on future releases, HF dataset transfer
  to pure-love org (above; token lacks org-create rights).
