#!/usr/bin/env bash
# Engineering state, read live from the systems of record (no hand-kept file).  Read-only.
#   scripts/eng-state.sh [--json]
# Sources, each optional (a missing one is reported, never fatal):
#   - the research server's REST API: lab_status, and ops_status / ops_deploy_log when the token has `ops`
#     (needs CASCADE_LAB_URL and CASCADE_LAB_TOKEN, the same variables .mcp.json uses);
#   - GitHub through `gh api` (REST): open PRs, and open issues labelled `owner-action` or `engineering`;
#   - VERSIONS.json: the active release, ordinary build and any open `cascade.transition` items.
# Engineering sessions run this first (ENGINEERING.md §1).  It replaces the old hand-written handoff.
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
python3 -I -B - "$repo" "$@" <<'PY'
import json, os, pathlib, subprocess, sys, urllib.request
repo = pathlib.Path(sys.argv[1]); as_json = "--json" in sys.argv[2:]
GH_REPO = "WillWhittakerDHP/Cascade-Development-Environment"
out, notes = {}, []

def lab(op, body=None):
    url, tok = os.environ.get("CASCADE_LAB_URL"), os.environ.get("CASCADE_LAB_TOKEN")
    if not (url and tok):
        raise RuntimeError("CASCADE_LAB_URL / CASCADE_LAB_TOKEN not set")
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
        out["registry"]["transition_open"] = {"move": f"{t.get('from')} -> {t.get('to')}", "items": t["open"]}
except Exception as e:  # noqa: BLE001
    notes.append(f"registry: unreadable ({e})")

# Server
scopes = []
try:
    s = lab("lab_status"); c = s.get("cascade", {}); scopes = s.get("scopes", [])
    out["server"] = {"deployed_commit": (s.get("capabilities") or {}).get("server_commit"),
                     "active_release": c.get("active_release"), "ordinary_build": c.get("ordinary_build"),
                     "builds": {k: b.get("server_status") for k, b in (c.get("builds") or {}).items()},
                     "workspaces_active": s.get("workspaces"), "disk_free_gb": s.get("disk_free_gb"),
                     "mem_available": (s.get("mem") or {}).get("MemAvailable"), "principal": s.get("principal"),
                     "scopes": scopes}
except Exception as e:  # noqa: BLE001
    notes.append(f"server: unavailable ({e}); use lab_status over MCP instead")
if "ops" in scopes:
    try:
        ops = lab("ops_status"); items = ops.get("operations", ops) if isinstance(ops, dict) else ops
        out["recent_ops"] = items[:8] if isinstance(items, list) else items
    except Exception as e:  # noqa: BLE001
        notes.append(f"ops_status: unavailable ({e})")
    try:
        out["deploy_log_tail"] = lab("ops_deploy_log", {"lines": 5})
    except Exception as e:  # noqa: BLE001
        notes.append(f"ops_deploy_log: unavailable ({e})")
elif scopes:
    notes.append("token lacks `ops`: no ops_status / deploy log (ENGINEERING.md §3)")

# GitHub
try:
    main = gh(f"repos/{GH_REPO}/commits/main")["sha"]; out["main_head"] = main
    dep = (out.get("server") or {}).get("deployed_commit")
    if dep:
        out["deployed_is_main_head"] = dep == main
    out["open_prs"] = [f"#{p['number']} {p['title']} ({p['head']['ref']}, {p['user']['login']})"
                       for p in gh(f"repos/{GH_REPO}/pulls?state=open&per_page=50")]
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
