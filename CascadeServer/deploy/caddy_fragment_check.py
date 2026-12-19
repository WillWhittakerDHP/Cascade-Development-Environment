"""Check a co-hosted application's Caddy fragment, adapted to JSON, against what Cascade lets it do.

Used by caddy_apply.sh (OPERATIONS.md, "Co-hosted applications"):

    python3 -I caddy_fragment_check.py site HOST CANDIDATE.json SOCKET_DIR
    python3 -I caddy_fragment_check.py redirect HOST CANDIDATE.json BASELINE.json APP

Both are allow-lists: anything not named here is refused.

`site`: the fragment, imported after a placeholder site on :9, serves exactly HOST and nothing else: every route of
every server it adds is matched on that host alone (no catch-all, wildcard or second host); it listens only on the
standard ports; it adds nothing but HTTP servers and certificate automation for HOST (no on-demand certificates, no
global logging, storage or admin); and its handlers are those a reverse-proxied application needs. It proxies only to
fixed Unix sockets directly in SOCKET_DIR (/run/<app>), never to a TCP address, so it cannot expose Caddy's admin API,
the gateway or anything else listening on the host. It cannot serve files from the host, run templates, or write logs
to files.

`redirect`: the fragment is a single `route { ... }` block, imported inside Cascade's reserved path between two
sentinels. With that one block taken out, the adapted configuration must equal BASELINE (the same wrapper around an
empty fragment), so the fragment cannot close the reserved block and reach the rest of the lessons site. Inside the
block it may only strip /APP from the path and answer with a temporary redirect (302 or 307), with no body and no
header but Location, to https://HOST followed by nothing, a path, a query or the request URI.

Prints the first violation and exits 1; exits 0 when the fragment keeps to its bounds.
"""
import json
import re
import sys

PLACEHOLDER_LISTEN = [":9"]
SENTINEL = {"handler": "headers", "response": {"set": {"X-Cascade-Reserved": ["before"]}}}
SITE_HANDLERS = {"subroute", "reverse_proxy", "authentication", "headers", "encode", "static_response", "rewrite",
                 "request_body", "vars", "error", "copy_response", "copy_response_headers"}
SITE_SERVER_KEYS = {"listen", "routes", "errors", "logs"}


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


def check_site(cfg, host, socket_dir):
    sock = re.compile(r"^unix/" + re.escape(socket_dir.rstrip("/")) + r"/[A-Za-z0-9_][A-Za-z0-9._-]*$")
    if set(cfg) - {"apps"}:
        fail(f"sets {', '.join(sorted(set(cfg) - {'apps'}))}; a site may only add its own server")
    apps = cfg.get("apps", {})
    if set(apps) - {"http", "tls"}:
        fail(f"adds apps Cascade does not allow: {', '.join(sorted(set(apps) - {'http', 'tls'}))}")
    tls = apps.get("tls", {})
    if set(tls) - {"automation"} or set(tls.get("automation", {})) - {"policies"}:
        fail(f"tls may only automate certificates for {host}")
    for pol in tls.get("automation", {}).get("policies", []):
        if set(pol.get("subjects") or []) != {host}:
            fail(f"a certificate policy names {pol.get('subjects') or 'every host'}, not {host} alone")
        if pol.get("on_demand"):
            fail("asks for on-demand certificates")
    found = False
    for srv in apps.get("http", {}).get("servers", {}).values():
        listen = srv.get("listen", [])
        if listen == PLACEHOLDER_LISTEN:
            continue
        if any(a not in (":443", ":80") for a in listen):
            fail(f"listens on {listen}; only the standard ports are allowed")
        if set(srv) - SITE_SERVER_KEYS:
            fail(f"sets server options Cascade does not allow: {', '.join(sorted(set(srv) - SITE_SERVER_KEYS))}")
        for route in srv.get("routes", []):
            match = route.get("match")
            if not match:
                fail("has a route that answers every hostname")
            for m in match:
                if set(m.get("host") or []) != {host}:
                    fail(f"serves {m.get('host') or 'every hostname'}; it may serve {host} only")
            found = True
        for h in handlers(srv):
            kind = h["handler"]
            if kind not in SITE_HANDLERS:
                fail(f"uses {kind}; a site may only authenticate, set headers, encode, rewrite and reverse-proxy")
            if kind == "reverse_proxy":
                if (h.get("transport") or {}).get("protocol", "http") != "http":
                    fail("reverse-proxies over a transport other than http")
                if "dynamic_upstreams" in h or not h.get("upstreams"):
                    fail("reverse-proxies to upstreams chosen at request time")
                for u in h["upstreams"]:
                    dial = u.get("dial", "")
                    if set(u) - {"dial"} or not sock.match(dial) or ".." in dial:
                        fail(f"reverse-proxies to {dial!r}; only a fixed Unix socket in {socket_dir} is allowed")
            if kind == "authentication" and set(h.get("providers") or {}) - {"http_basic"}:
                fail("authenticates with a provider other than basic authentication")
    if not found:
        fail(f"serves nothing on {host}")


def take_fragment(node):
    """Find the handler list holding SENTINEL; remove and return the one handler after it (the fragment's block)."""
    if isinstance(node, list):
        for i, v in enumerate(node):
            if v == SENTINEL:
                if i + 1 >= len(node) or node[i + 1].get("handler") != "subroute":
                    return None
                return node.pop(i + 1)
        for v in node:
            got = take_fragment(v)
            if got is not None:
                return got
    elif isinstance(node, dict):
        for v in node.values():
            got = take_fragment(v)
            if got is not None:
                return got
    return None


def check_redirect(cfg, host, baseline, app):
    block = take_fragment(cfg)
    if block is None:
        fail("must be a single route { ... } block")
    if cfg != baseline:
        fail("reaches outside the reserved path (unbalanced braces, or more than one block)")
    target = re.compile(r"^https://" + re.escape(host) + r"(?:$|[/?]|\{http\.request\.uri\}$)")
    redirects = 0
    for h in handlers(block):
        kind = h["handler"]
        if kind == "subroute":
            continue
        if kind == "rewrite":
            if set(h) != {"handler", "strip_path_prefix"} or h["strip_path_prefix"] != f"/{app}":
                fail(f"rewrites the request other than by stripping /{app}")
            continue
        if kind != "static_response":
            fail(f"uses {kind}; the reserved path may only redirect (the application is served on its own origin)")
        if set(h) - {"handler", "status_code", "headers"}:
            fail("answers with a body or other options; only a redirect is allowed")
        if str(h.get("status_code", "")) not in ("302", "307"):
            fail(f"answers {h.get('status_code') or 200}; use 307 (or 302) so a pause is never cached as permanent")
        loc = (h.get("headers") or {})
        if set(loc) != {"Location"} or len(loc["Location"]) != 1:
            fail("a redirect must carry exactly one Location header and nothing else")
        if not target.match(loc["Location"][0]):
            fail(f"redirects to {loc['Location'][0]!r}; the only destination allowed is https://{host}")
        redirects += 1
    if not redirects:
        fail(f"has no redirect to https://{host}")


def main():
    a = sys.argv[1:]
    if not ((len(a) == 4 and a[0] == "site") or (len(a) == 5 and a[0] == "redirect")):
        fail("usage: caddy_fragment_check.py site HOST CANDIDATE.json SOCKET_DIR | redirect HOST CANDIDATE.json BASELINE.json APP")
    try:
        cfg = json.load(open(a[2]))
        if a[0] == "site":
            check_site(cfg, a[1], a[3])
        else:
            check_redirect(cfg, a[1], json.load(open(a[3])), a[4])
    except (OSError, ValueError) as e:
        fail(f"adapted configuration unreadable ({e})")


if __name__ == "__main__":
    main()
