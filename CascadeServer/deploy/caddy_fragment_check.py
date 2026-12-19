"""Check a co-hosted application's Caddy fragment, adapted to JSON, against what Cascade lets it do.

Used by caddy_apply.sh (OPERATIONS.md, "Co-hosted applications"):

    caddy adapt ... | python3 -I caddy_fragment_check.py site|redirect HOST

`site`: the fragment, imported after a placeholder site on :9, may serve exactly HOST and nothing else: every route
of every server it adds is matched on that host alone (no catch-all, wildcard or second host), it listens only on the
standard ports, and it adds no apps beyond http and tls certificate automation for HOST.

`redirect`: the fragment, imported inside Cascade's reserved path, may only rewrite, set headers and answer; every
answer carrying a Location is a temporary redirect (302 or 307) to https://HOST, followed by nothing, by a path or
query, or by the request URI. It cannot proxy or serve files: the application is served on its own origin only.

Prints the first violation and exits 1; exits 0 when the fragment keeps to its bounds.
"""
import json
import re
import sys

PLACEHOLDER_LISTEN = [":9"]
REDIRECT_HANDLERS = {"subroute", "rewrite", "static_response", "headers"}
REDIRECT_STATUS = {"302", "307"}


def fail(msg):
    print(msg)
    sys.exit(1)


def handlers(node):
    """Every handler object anywhere below node."""
    if isinstance(node, dict):
        if "handler" in node:
            yield node
        for v in node.values():
            yield from handlers(v)
    elif isinstance(node, list):
        for v in node:
            yield from handlers(v)


def check_site(cfg, host):
    apps = cfg.get("apps", {})
    extra = set(apps) - {"http", "tls"}
    if extra:
        fail(f"adds apps Cascade does not allow: {', '.join(sorted(extra))}")
    tls = apps.get("tls", {})
    if set(tls) - {"automation"}:
        fail(f"tls may only automate certificates for {host}")
    for pol in tls.get("automation", {}).get("policies", []):
        subjects = pol.get("subjects")
        if not subjects or set(subjects) != {host}:
            fail(f"a certificate policy names {subjects or 'every host'}, not {host} alone")
    found = False
    for name, srv in apps.get("http", {}).get("servers", {}).items():
        listen = srv.get("listen", [])
        if listen == PLACEHOLDER_LISTEN:
            continue
        if any(a not in (":443", ":80") for a in listen):
            fail(f"listens on {listen}; only the standard ports are allowed")
        for route in srv.get("routes", []):
            match = route.get("match")
            if not match:
                fail("has a route that answers every hostname")
            for m in match:
                hosts = m.get("host")
                if not hosts or set(hosts) != {host}:
                    fail(f"serves {hosts or 'every hostname'}; it may serve {host} only")
            found = True
    if not found:
        fail(f"serves nothing on {host}")


def check_redirect(cfg, host):
    apps = cfg.get("apps", {})
    if set(apps) != {"http"}:
        fail("may only add routes inside the reserved path")
    servers = apps["http"].get("servers", {})
    if [s.get("listen") for s in servers.values()] != [PLACEHOLDER_LISTEN]:
        fail("may only add routes inside the reserved path")
    target = re.compile(r"^https://" + re.escape(host) + r"(?:$|[/?]|\{http\.request\.uri\}$)")
    redirects = 0
    for h in handlers(servers):
        kind = h["handler"]
        if kind not in REDIRECT_HANDLERS:
            fail(f"uses {kind}; the reserved path may only redirect (the application is served on its own origin)")
        if kind != "static_response":
            continue
        loc = (h.get("headers") or {}).get("Location")
        if loc is None:
            continue
        status = str(h.get("status_code", ""))
        if status not in REDIRECT_STATUS:
            fail(f"redirects with {status or 'no status'}; use 307 (or 302) so pausing is never cached as permanent")
        for value in loc:
            if not target.match(value):
                fail(f"redirects to {value!r}; the only destination allowed is https://{host}")
        redirects += 1
    if not redirects:
        fail(f"has no redirect to https://{host}")


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ("site", "redirect"):
        fail("usage: caddy_fragment_check.py site|redirect HOST < adapted.json")
    try:
        cfg = json.load(sys.stdin)
    except ValueError as e:
        fail(f"adapted configuration is not JSON ({e})")
    (check_site if sys.argv[1] == "site" else check_redirect)(cfg, sys.argv[2])


if __name__ == "__main__":
    main()
