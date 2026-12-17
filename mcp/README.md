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

## Smoke test (Windows)

```powershell
'{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' |
  python mcp/purelove_chemlean_mcp.py
```

CI smoke runs the same calls headlessly (`.github/workflows/mcp-smoke.yml`).
