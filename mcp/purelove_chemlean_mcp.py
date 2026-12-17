#!/usr/bin/env python3
"""Pure Love ChemLean MCP server (stdio, newline-delimited JSON-RPC 2.0).

Exposes the kernel-checked chemistry gate as agent tools:

  check_draft       {reactants, products}            -> verdict + witnesses
  propose_verified  {library, start, target, fuel}   -> verified_path | not_found | rejected

Molecules are element-symbol lists, e.g. ["H","H"] (H2), ["O","H","H"] (H2O).
Optional per-atom charges: use [symbol, charge] pairs, e.g. ["H", 1].

Every call writes a temp Lean file importing the local ChemLean build
and re-evaluates in the kernel; no verdict is ever cached or trusted
from the caller. Requires: elan/lean on PATH (or CHEMLEAN_LEAN env).

License: MIT. Pure Love (Suat, with Murinchack), 2026.
"""

import json
import os
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.environ.get("CHEMLEAN_LEAN", "lean")

ELEMENTS = {
    "H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne",
    "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar", "K", "Ca",
    "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn",
    "Ga", "Ge", "As", "Se", "Br", "Kr", "Rb", "Sr", "Y", "Zr",
    "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn",
    "Sb", "Te", "I", "Xe", "Cs", "Ba", "La", "Ce", "Pr", "Nd",
    "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb",
    "Lu", "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg",
    "Tl", "Pb", "Bi", "Po", "At", "Rn", "Fr", "Ra", "Ac", "Th",
    "Pa", "U", "Np", "Pu", "Am", "Cm", "Bk", "Cf", "Es", "Fm",
    "Md", "No", "Lr", "Rf", "Db", "Sg", "Bh", "Hs", "Mt", "Ds",
    "Rg", "Cn", "Nh", "Fl", "Mc", "Lv", "Ts", "Og",
}


def atom_lean(a):
    """One atom argument -> Lean Atom term string."""
    if isinstance(a, str):
        sym, charge = a, 0
    elif isinstance(a, list) and len(a) == 2:
        sym, charge = a[0], int(a[1])
    else:
        raise ValueError(f"atom must be symbol or [symbol, charge], got {a!r}")
    if sym not in ELEMENTS:
        raise ValueError(f"unknown element symbol: {sym!r}")
    if charge == 0:
        return f"Atom.simple .{sym}"
    return f"\u27e8.{sym}, Element.atomicNumber .{sym}, {charge}\u27e9"


def molecule_lean(mol):
    atoms = ", ".join(atom_lean(a) for a in normalize_atoms(mol))
    return f"\u27e8[{atoms}], []\u27e9"


def normalize_atoms(mol):
    """Accept atoms as symbols, [symbol, charge] pairs, or the flat
    [symbol, charge, symbol, charge] spelling an LLM may emit."""
    out = []
    i = 0
    while i < len(mol):
        item = mol[i]
        if isinstance(item, list):
            out.append(item)
            i += 1
        elif i + 1 < len(mol) and isinstance(mol[i + 1], int):
            out.append([item, mol[i + 1]])
            i += 2
        else:
            out.append(item)
            i += 1
    return out


def side_lean(side):
    return "[" + ", ".join(molecule_lean(m) for m in side) + "]"


def run_lean(exprs):
    """Evaluate Lean expressions; return stdout lines (errors -> RuntimeError)."""
    body = "\n".join(f"#eval {e}" for e in exprs)
    src = "import ChemLean\n\nopen ChemLean\n\n" + body + "\n"
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src)
        path = f.name
    try:
        env = dict(os.environ)
        # lake env is the reliable way to get LEAN_PATH right
        r = subprocess.run(
            ["lake", "env", LEAN, path],
            cwd=REPO, capture_output=True, text=True, timeout=120, env=env)
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass
    if r.returncode != 0:
        raise RuntimeError(f"lean failed: {r.stderr.strip()[:2000]}")
    return [ln for ln in r.stdout.splitlines() if ln.strip()]


def parse_reason(line):
    """Lean Repr of Option RejectReason -> compact verdict dict.

    Parses fields directly (no recursion): the repr may nest stepRejected
    around element/charge mismatch; fields are extracted in one pass."""
    import re
    line = line.strip()
    if line == "none":
        return {"accepted": True}
    out = {"accepted": False}
    m = re.search(r"stepRejected\s+(\d+)", line)
    if m:
        out["stepIndex"] = int(m.group(1))
    m = re.search(r"elementMismatch\s+\(?ChemLean\.Element\.(\w+)\)?\s+(\d+)\s+(\d+)", line)
    if m:
        out.update({"reason": "elementMismatch", "element": m.group(1),
                    "reactantCount": int(m.group(2)),
                    "productCount": int(m.group(3))})
        return out
    m = re.search(r"chargeMismatch\s+(-?\d+)\s+(-?\d+)", line)
    if m:
        out.update({"reason": "chargeMismatch",
                    "reactantCharge": int(m.group(1)),
                    "productCharge": int(m.group(2))})
        return out
    out.update({"reason": "unparsed", "raw": line})
    return out


def tool_check_draft(args):
    reactants = args.get("reactants", [])
    products = args.get("products", [])
    expr = (f"checkStep (\u27e8{side_lean(reactants)}, {side_lean(products)}, "
            f"\"mcp draft\"\u27e9 : DraftStep)")
    out = run_lean([expr])
    verdict = parse_reason(out[0])
    return {"tool": "check_draft", **verdict}


def tool_propose_verified(args):
    library = args.get("library", [])
    start = args.get("start", [])
    target = args.get("target", [])
    fuel = int(args.get("fuel", 4))
    lib_parts = []
    for step in library:
        prem = json.dumps(str(step.get("premise", "mcp candidate")))
        lib_parts.append(
            f"\u27e8{side_lean(step.get('reactants', []))}, "
            f"{side_lean(step.get('products', []))}, {prem}\u27e9")
    lib = "[" + ", ".join(lib_parts) + "]"
    expr = (f"proposeVerified ({lib} : List CandidateStep) {fuel} "
            f"{side_lean(start)} {side_lean(target)}")
    # second eval renders the verified path compactly for the agent;
    # soundness is the kernel's (proposeVerified_reachable), rendering
    # is display only and re-derived from the checked path
    render_expr = (f"match proposeVerified ({lib} : List CandidateStep) {fuel} "
                   f"{side_lean(start)} {side_lean(target)} with "
                   f"| .verified path => renderPath path "
                   f"| _ => \"\"")
    verdict_line = run_lean([expr])[0]
    import re
    if "ProposeResult.verified" in verdict_line:
        # separate call: the verified Repr is multiline and would
        # otherwise swallow the rendered string's line
        rendered = run_lean([render_expr])[0]
        rendered = rendered.strip().strip('"')
        steps = [s for s in rendered.split("\\n") if s.strip()]
        return {"tool": "propose_verified", "result": "verified_path",
                "steps": len(steps), "path": steps, "rendered": rendered}
    if "ProposeResult.notFound" in verdict_line:
        return {"tool": "propose_verified", "result": "not_found",
                "note": f"no path within fuel={fuel} (impossibility needs a counts proof, see B8)"}
    m = re.search(r"rejectedByVerifier\s*\((.*)\)\s*$", verdict_line)
    if m:
        inner = parse_reason("some (" + m.group(1) + ")")
        return {"tool": "propose_verified", "result": "rejected_by_verifier", **inner}
    return {"tool": "propose_verified", "result": "unparsed", "raw": verdict_line[:500]}


TOOLS = {
    "check_draft": {
        "description": "Kernel-check one drafted reaction (molecule lists as element symbols). "
                       "Returns accepted, or elementMismatch/chargeMismatch with proved witnesses.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "reactants": {"type": "array", "items": {"type": "array", "items": {}}},
                "products": {"type": "array", "items": {"type": "array", "items": {}}},
            },
            "required": ["reactants", "products"],
        },
        "handler": tool_check_draft,
    },
    "propose_verified": {
        "description": "Search a candidate-step library (fuel-bounded DFS), then gate the found path "
                       "through the kernel checker. On success returns the verified path itself "
                       "(steps + rendered premise lines); also not_found or rejected_by_verifier.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "library": {"type": "array", "items": {"type": "object"}},
                "start": {"type": "array", "items": {"type": "array", "items": {}}},
                "target": {"type": "array", "items": {"type": "array", "items": {}}},
                "fuel": {"type": "integer", "default": 4},
            },
            "required": ["library", "start", "target"],
        },
        "handler": tool_propose_verified,
    },
}


def handle(req):
    method = req.get("method", "")
    rid = req.get("id")
    if method == "initialize":
        return {"jsonrpc": "2.0", "id": rid, "result": {
            "protocolVersion": "2024-11-05",
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "purelove-chemlean", "version": "0.1.0"}}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": rid, "result": {"tools": [
            {"name": n, "description": t["description"], "inputSchema": t["inputSchema"]}
            for n, t in TOOLS.items()]}}
    if method == "tools/call":
        params = req.get("params", {})
        name = params.get("name", "")
        args = params.get("arguments", {}) or {}
        tool = TOOLS.get(name)
        if tool is None:
            return {"jsonrpc": "2.0", "id": rid, "error": {
                "code": -32601, "message": f"unknown tool: {name}"}}
        try:
            result = tool["handler"](args)
            text = json.dumps(result)
        except Exception as e:  # keep the server alive; report as tool error text
            text = json.dumps({"tool": name, "error": str(e)[:1000]})
        return {"jsonrpc": "2.0", "id": rid, "result": {
            "content": [{"type": "text", "text": text}]}}
    if method.startswith("notifications/"):
        return None
    return {"jsonrpc": "2.0", "id": rid, "error": {
        "code": -32601, "message": f"unknown method: {method}"}}


def main():
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError:
            continue
        resp = handle(req)
        if resp is not None:
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()


if __name__ == "__main__":
    main()
