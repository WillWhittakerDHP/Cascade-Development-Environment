#!/usr/bin/env bash
# Engineering state, read live from the systems of record (no hand-kept file).  Read-only.
#   scripts/eng-state.sh [--json] [--commission CE-nn] [--workspace NAME] [--client-tools JSON_FILE]
# Sources, each optional (a missing one is reported, never fatal):
#   - the research server's REST API: `status` (MCP: lab_status), and ops_status / ops_deploy_log when the token
#     has `ops`. Token: $CASCADE_LAB_TOKEN, else the file named by $CASCADE_LAB_TOKEN_FILE, else the first file with
#     "token" in its name in ~/cascade-eng/ or a staged copy of it (/mnt/user-data/uploads/cascade-eng/).
#     URL: $CASCADE_LAB_URL, default https://api.cascadelab.dev;
#   - GitHub through `gh api` (REST): branches not yet on main, and open issues labelled `owner-action` or `engineering`;
#   - VERSIONS.json: the active release, ordinary build and any open `cascade.transition` items.
# Engineering sessions run this first (ENGINEERING.md §1).
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
python3 -I -B - "$repo" "$@" <<'PY'
import argparse, json, os, pathlib, subprocess, sys, urllib.request
repo = pathlib.Path(sys.argv[1])
ap = argparse.ArgumentParser(prog="eng-state.sh")
ap.add_argument("--json", action="store_true")
ap.add_argument("--commission", help="look up workspaces belonging to this commission")
ap.add_argument("--workspace", help="inspect one workspace without synchronizing it")
ap.add_argument("--client-tools", type=pathlib.Path, help="JSON array of actual client tools, preferably name(arg, ...) strings")
args = ap.parse_args(sys.argv[2:])
as_json = args.json
GH_REPO = "WillWhittakerDHP/Cascade-Development-Environment"
out, notes = {}, []

def token():
    if os.environ.get("CASCADE_LAB_TOKEN"):
        return os.environ["CASCADE_LAB_TOKEN"].strip(), "CASCADE_LAB_TOKEN"
    cands = [pathlib.Path(os.environ["CASCADE_LAB_TOKEN_FILE"]).expanduser()] if os.environ.get("CASCADE_LAB_TOKEN_FILE") else []
    for d in (pathlib.Path.home() / "cascade-eng", pathlib.Path("/mnt/user-data/uploads/cascade-eng")):
        if d.is_dir():
            cands += sorted(f for f in d.iterdir() if f.is_file() and "token" in f.name.lower())
    for f in cands:
        if f.is_file():
            # The file may be `cascade-admin token create`'s output pasted whole: "token id t…", the secret, a note.
            # The secret is the one-word line; prefer one in the gateway's format.
            words = [l.strip() for l in f.read_text().splitlines() if l.strip() and " " not in l.strip()]
            line = next((w for w in words if w.startswith("cgw_")), words[0] if words else "")
            if line:
                return line, str(f)
    return None, None

def lab(op, body=None):
    url = os.environ.get("CASCADE_LAB_URL") or "https://api.cascadelab.dev"
    tok, _ = token()
    if not tok:
        raise RuntimeError("no token: set CASCADE_LAB_TOKEN or CASCADE_LAB_TOKEN_FILE, or put a *token* file in ~/cascade-eng/")
    req = urllib.request.Request(f"{url.rstrip('/')}/api/v1/{op}", data=json.dumps(body or {}).encode(),
                                 headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        res = json.load(r)
    if not res.get("ok"):
        raise RuntimeError(res.get("error", "error"))
    return res["result"]

def gh(path):
    p = subprocess.run(["gh", "api", path], capture_output=True, text=True, timeout=60)
    if p.returncode:
        raise RuntimeError((p.stderr or p.stdout).strip().splitlines()[-1] if (p.stderr or p.stdout) else "gh failed")
    return json.loads(p.stdout)

# Registry
try:
    v = json.loads((repo / "VERSIONS.json").read_text())["cascade"]
    rel = v.get("active_release"); out["registry"] = {"active_release": rel,
        "ordinary_build": v.get("releases", {}).get(rel, {}).get("ordinary_build")}
    t = v.get("transition")
    if t and t.get("open"):
        out["registry"]["transition_open"] = {"move": f"{t.get('from')} -> {t.get('to')}", "items": t["open"],
                                              "deployer": t.get("deployer"), "commission": t.get("commission")}
except Exception as e:  # noqa: BLE001
    notes.append(f"registry: unreadable ({e})")

# Local evidence is scoped to this checkout. The deployed tools and effective grants are read separately.
try:
    sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], stderr=subprocess.DEVNULL, text=True).strip()
except (OSError, subprocess.CalledProcessError):
    sha = None
out["checkout"] = {"head": sha, "present": [p for p in (
    "CascadeLab/CAPABILITIES.md", "CascadeMemory/consolidation/tree.py", "CascadeMemory/consolidation/finder.py"
) if (repo / p).is_file()]}
client = None
if args.client_tools:
    client = json.loads(args.client_tools.read_text())
    if not isinstance(client, list) or not all(isinstance(x, str) and x.strip() for x in client):
        ap.error("--client-tools expects a JSON array of tool names or signatures")
# Server
scopes = []
try:
    s = lab("status", {"my_tools": client} if client is not None else {}); c = s.get("cascade", {}); scopes = s.get("scopes", [])
    cap = s.get("capabilities") or {}
    out["capabilities"] = {k: cap[k] for k in (
        "tools", "tools_digest", "needs_permissions_you_lack", "compared", "current",
        "missing_from_your_client", "unknown_to_server", "stale_parameters"
    ) if k in cap}
    if "compared" not in cap:
        out["capabilities"]["compared"] = "client unverified; pass --client-tools or lab_status(my_tools=...)"
    idx = s.get("structural_index") or {}
    exp = idx.get("experimental") or {}
    out["coverage"] = {k: exp.get(k) for k in ("units", "units_indexed", "units_not_compiled", "pending")}
    out["coverage"]["sweep_candidates"] = (idx.get("sweep") or {}).get("candidates")
    out["server"] = {"gateway_commit": cap.get("server_commit"),
                     "active_release": c.get("active_release"), "ordinary_build": c.get("ordinary_build"),
                     "builds": {k: b.get("server_status") for k, b in (c.get("builds") or {}).items()},
                     "workspaces_active": s.get("workspaces"), "disk_free_gb": s.get("disk_free_gb"),
                     "mem_available": (s.get("mem") or {}).get("MemAvailable"), "principal": s.get("principal"),
                     "scopes": scopes}
except Exception as e:  # noqa: BLE001
    notes.append(f"server: unavailable ({e}); use lab_status (Cascade Lab) and ops_status (Cascade Ops) over MCP instead")
else:
    out["server"]["token_from"] = token()[1]
    for option, operation, value in (("commission", "workspace_list", args.commission),
                                     ("workspace", "workspace_status", args.workspace)):
        if value:
            try:
                out[operation] = lab(operation, {option: value})
            except Exception as e:
                notes.append(f"{operation} unavailable ({e}). Treat the working state as unknown.")
if "ops" in scopes:
    try:
        ops = lab("ops_status")
        items = (ops.get("ops") or ops.get("operations") or ops) if isinstance(ops, dict) else ops
        out["recent_ops"] = items[:8] if isinstance(items, list) else items
    except Exception as e:  # noqa: BLE001
        notes.append(f"ops_status: unavailable ({e})")
    try:
        out["deploy_log_tail"] = lab("ops_deploy_log", {"lines": 5})
    except Exception as e:  # noqa: BLE001
        notes.append(f"ops_deploy_log: unavailable ({e})")
elif scopes:
    notes.append("token lacks `ops`: no ops_status / deploy log here (ENGINEERING.md §4)")

# GitHub
try:
    main = gh(f"repos/{GH_REPO}/commits/main")["sha"]; out["main_head"] = main
    dep = (out.get("server") or {}).get("gateway_commit")
    if dep and dep != main:
        # Name what main has that the server doesn't; docs-only differences need no deploy.
        cmp = gh(f"repos/{GH_REPO}/compare/{dep}...{main}")
        files = sorted({f["filename"] for f in cmp.get("files", [])})
        deployable = [f for f in files if not f.endswith(".md")]
        out["main_vs_gateway"] = (f"{cmp.get('ahead_by')} commit(s); "
                                     + (f"changed files: {', '.join(deployable[:10])}" if deployable else "documentation changes only"))
    elif dep:
        out["main_vs_gateway"] = "none (gateway matches main)"
    # What is pushed and not on main: each branch that has commits main lacks, with how many, newest first.
    flight = []
    for b in gh(f"repos/{GH_REPO}/branches?per_page=100"):
        if b["name"] in ("main", "atlas"):
            continue
        cmp = gh(f"repos/{GH_REPO}/compare/{main}...{b['commit']['sha']}?per_page=1")
        if cmp.get("ahead_by"):
            last = gh(f"repos/{GH_REPO}/commits/{b['commit']['sha']}")["commit"]
            flight.append((last["committer"]["date"], f"{b['name']} @ {b['commit']['sha']}: {cmp['ahead_by']} commit(s), {last['message'].splitlines()[0]}"))
    out["branches_in_flight"] = [f"{x} ({d[:10]})" for d, x in sorted(flight, reverse=True)]
    for label in ("owner-action", "engineering"):
        out[f"issues_{label}"] = [f"#{i['number']} {i['title']}" for i in
                                  gh(f"repos/{GH_REPO}/issues?state=open&labels={label}&per_page=50")
                                  if "pull_request" not in i]
except Exception as e:  # noqa: BLE001
    notes.append(f"github: unavailable ({e})")

if notes:
    out["not_available"] = notes
if as_json:
    print(json.dumps(out, indent=1, ensure_ascii=False))
else:
    print("CASCADE ENGINEERING STATE (live)")
    for k, val in out.items():
        if isinstance(val, list):
            print(f"  {k}:" + ("" if val else " none"))
            for x in val:
                print(f"    - {x if isinstance(x, str) else json.dumps(x, ensure_ascii=False)}")
        elif isinstance(val, dict):
            print(f"  {k}: {json.dumps(val, ensure_ascii=False)}")
        else:
            print(f"  {k}: {val}")
PY
