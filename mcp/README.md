# Pure Love ChemLean MCP server

Agents call the kernel-checked chemistry gate as tools instead of
reading about it. Stdio transport, newline-delimited JSON-RPC 2.0,
Python 3 stdlib only. License: MIT.

## Run

```sh
lake build   # once, from repo root (builds ChemLean oleans)
python mcp/purelove_chemlean_mcp.py
```

Requires `lake`/`lean` on PATH (elan). Override with `CHEMLEAN_LEAN`.

## Tools

### `check_draft`

```json
{"reactants": [["H","H"]], "products": [["O","H","H"]]}
```

Returns `{"accepted": false, "reason": "elementMismatch", "element": "O",
"reactantCount": 0, "productCount": 1}` — the same proved witnesses as
`ChemLean.checkStep_elementMismatch_witness`. Charge failures return
`chargeMismatch` with both charges. Atom charges: `["H", 1]` = H⁺.

### `propose_verified`

```json
{"library": [{"reactants": [["H","H"],["H","H"],["O","O"]],
              "products": [["O","H","H"],["O","H","H"]],
              "premise": "2H2 + O2 -> 2H2O"}],
 "start": [["H","H"],["H","H"],["O","O"]],
 "target": [["O","H","H"],["O","H","H"]], "fuel": 3}
```

Returns `verified_path`, `not_found`, or `rejected_by_verifier` with
the checker reason (including failing step index). `not_found` means
"no path within fuel" — impossibility is a separate counts proof
(benchmark B8), never inferred from search failure.

### `propose_context`

Context-step search: each library step names only its **active**
molecules; the state is rewritten by erasing the active reactants
(spectators ride along untouched) and appending the active products.
The gate replays every step (applicability + active balance) before
returning the path.

```json
{"library": [{"reactants": [["C","O"],["H","H"]],
              "products": [["C","H","H","O"]],
              "premise": "CO + H2 -> CH2O (context)"},
             {"reactants": [["C","H","H","O"],["H","H"]],
              "products": [["C","H","H","H","H","O"]],
              "premise": "CH2O + H2 -> CH4O (context)"}],
 "start": [["C","O"],["H","H"],["H","H"]],
 "target": [["C","H","H","H","H","O"]], "fuel": 4}
```

Returns `verified_path` with `steps`, `path` (rendered premise lines)
and `rendered`; `not_found`; or `rejected_by_verifier` with
`stepIndex` and an active-part witness (`elementMismatch`,
`chargeMismatch`, `reactantMissing`).

### `check_context_step`

Kernel-check **one** active-only draft against a state (erasure
applicability + active balance), e.g.:

```json
{"draft": {"reactants": [["H","H"]], "products": [["H","H"]],
           "premise": "no-op needing hydrogen"},
 "state": [["O","H","H"], ["C","O"]]}
```

→ `{"accepted": false, "reason": "reactantMissing", "scope": "context"}`.
Accepted active-unbalanced drafts return the element/charge witness.

### `conservation_verdict`

Conservation refutation between two states: if any element count
differs or total charge differs, returns a **proved impossible**
certificate (no balanced path exists at any fuel); otherwise
`not_ruled_out` (existence still needs a verified path).

```json
{"start": [["H","H"]], "target": [["O","H","H"]]}
```

→ `{"result": "impossible_by_counts", "element": "O",
"startCount": 0, "targetCount": 1, ...}`.

`propose_context`'s `not_found` responses automatically include this
`conservation` field when invariants refute a path.

## Smoke test (Windows)

```powershell
'{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' |
  python mcp/purelove_chemlean_mcp.py
```

CI smoke runs the same calls headlessly (`.github/workflows/mcp-smoke.yml`).
