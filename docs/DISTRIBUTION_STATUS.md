# Distribution status — Pure Love AI

Snapshot: 2026-12-17. Update this file as doors open; don't claim
a door is open until its acceptance check passes.

| Door | URL / handle | Status | Acceptance evidence |
|---|---|---|---|
| GitHub repo | https://github.com/Pure-Love-AI/chemlean | **live** | PUBLIC, default branch main, commits f3f83fa + 66999bc pushed; CI build + mcp-smoke both success (27s/32s) |
| GitHub org | https://github.com/Pure-Love-AI | **live** | org created by Suat-B; admin confirmed via API |
| Lean Reservoir | reservoir.lean-lang.org | pending (one web form) | after submit: package page resolves + `require chemlean` builds in a scratch project |
| Hugging Face dataset | Pure-Love-AI/chemlean-benchmarks | blocked on HF token (see below) | after upload: dataset page lists B1–B9 + JSONL viewer loads |
| MCP server | `mcp/purelove_chemlean_mcp.py` (in repo) | **live (local + CI)** | smoke verdicts B1/B4/B5a/B5b/B6/B7 correct locally and in CI mcp-smoke |
| Release tag | v0.1.0 | **live** | https://github.com/Pure-Love-AI/chemlean/releases/tag/v0.1.0 (not draft) |
| Org profile | https://github.com/Pure-Love-AI | **live** | Pure-Love-AI/.github profile/README.md pushed (953 bytes) |
| Repo topics | lean4, formal-verification, ai-safety, mcp, chemistry | **live** | set via gh repo edit; verified in repo view JSON |

## To unblock Hugging Face (one human step)

huggingface_hub 1.32.0 is installed; no token is configured
(`LocalTokenNotFoundError` verified 2026-12-16). Either:

1. Create a token at huggingface.co → Settings → Access Tokens
   (read+write, user `PureLoveAI` or your HF account), then run:
   `hf auth login`
2. Or paste the token into a one-shot env var for the upload session:
   `$env:HF_TOKEN = "<token>"`

Then (from repo root):

```powershell
hf repo create Pure-Love-AI/chemlean-benchmarks --type dataset
hf upload Pure-Love-AI/chemlean-benchmarks datasets/chemlean_benchmarks.jsonl --repo-type dataset
hf upload Pure-Love-AI/chemlean-benchmarks datasets/README.md --repo-type dataset
```

If your HF account name is not `Pure-Love-AI`, create the org there
first (huggingface.co/organizations) or upload under your username
and update the links in `datasets/README.md` / repo README.

## Remaining polish (no blockers)

- All done 2026-12-16/17: org profile repo + README, repo topics,
  v0.1.0 release. Next polish when desired: org avatar/logo,
  README badges (CI status), CITATION.cff `date-released` bump on
  future releases.
