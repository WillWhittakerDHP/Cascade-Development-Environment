#!/usr/bin/env python3
"""Turn the server's alert snapshot into GitHub issues labelled `alert` (Owner, 19 Dec 2026).

Reads GET https://api.cascadelab.dev/status/alerts (public, no secrets). For each alert key: an open issue titled
`[alert] <key> — <title>` is created once and not repeated while it stays open (deduplication). An open alert issue
whose key is no longer reported gets a recovery comment and is closed. If the server cannot be reached, that is
itself the alert `server-unreachable`. Uses the workflow's GITHUB_TOKEN through the REST API; no other credential.

  python3 scripts/alerts_to_issues.py [--dry-run] [--snapshot FILE]
"""
import json, os, sys, urllib.request, urllib.error

URL = os.environ.get("CASCADE_ALERTS_URL", "https://api.cascadelab.dev/status/alerts")
REPO = os.environ.get("GITHUB_REPOSITORY", "WillWhittakerDHP/Cascade-Development-Environment")
API = f"https://api.github.com/repos/{REPO}"
LABEL = "alert"


def gh(method, path, body=None):
    req = urllib.request.Request(API + path, method=method, data=None if body is None else json.dumps(body).encode(),
                                 headers={"Authorization": f"Bearer {os.environ['GITHUB_TOKEN']}",
                                          "Accept": "application/vnd.github+json", "User-Agent": "cascade-alerts"})
    with urllib.request.urlopen(req, timeout=30) as r:
        t = r.read()
    return json.loads(t) if t else None


def snapshot(path=None):
    if path:
        return json.load(open(path))
    try:
        with urllib.request.urlopen(URL, timeout=30) as r:
            return json.loads(r.read())
    except urllib.error.HTTPError as e:
        try:
            return json.loads(e.read())
        except ValueError:
            pass
        err = f"HTTP {e.code}"
    except (urllib.error.URLError, TimeoutError, ValueError) as e:
        err = str(e)[:200]
    return {"ok": True, "at": None, "alerts": [{"key": "server-unreachable", "title": "the server's alert endpoint "
            "could not be read", "detail": f"{URL}: {err}"}]}


def key_of(title):
    return title[len("[alert] "):].split(" — ", 1)[0].strip() if title.startswith("[alert] ") else None


def plan(snap, open_issues):
    """(to_create, to_close): alerts with no open issue; open issues whose key is no longer reported."""
    alerts = snap.get("alerts") or []
    if snap.get("ok") is False and not alerts:
        alerts = [{"key": "alerts-unavailable", "title": "the server has no alert snapshot",
                   "detail": snap.get("error", "")}]
    have = {key_of(i["title"]): i for i in open_issues if key_of(i["title"])}
    now = {a["key"]: a for a in alerts}
    return [a for k, a in now.items() if k not in have], [i for k, i in have.items() if k not in now]


def main(argv):
    dry = "--dry-run" in argv
    snap = snapshot(argv[argv.index("--snapshot") + 1] if "--snapshot" in argv else None)
    if dry and "GITHUB_TOKEN" not in os.environ:
        print(json.dumps({"snapshot": snap}, indent=1)); return 0
    try:
        gh("POST", "/labels", {"name": LABEL, "color": "d73a4a", "description": "Failed or stale server operation"})
    except urllib.error.HTTPError:
        pass                                                     # it exists
    open_issues = gh("GET", f"/issues?state=open&labels={LABEL}&per_page=100") or []
    create, close = plan(snap, [i for i in open_issues if "pull_request" not in i])
    for a in create:
        body = (f"{a.get('detail', '')}\n\nReported by the server at {snap.get('at')}. An engineering session fixes it: "
                "`ops_health` shows failed units and the backup journal. This issue closes itself when the alert "
                "clears.")
        print("create:", a["key"])
        if not dry:
            gh("POST", "/issues", {"title": f"[alert] {a['key']} — {a['title']}", "body": body, "labels": [LABEL]})
    for i in close:
        print("recovered:", key_of(i["title"]))
        if not dry:
            gh("POST", f"/issues/{i['number']}/comments", {"body": f"Recovered: no longer reported by the server "
                                                                   f"(snapshot {snap.get('at')}). Closing."})
            gh("PATCH", f"/issues/{i['number']}", {"state": "closed", "state_reason": "completed"})
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
