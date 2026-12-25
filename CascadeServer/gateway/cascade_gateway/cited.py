"""Which declarations the server's records cite, for the integration check.

A change that makes a declaration vanish or say something else has to know whether a review or an application of
the bank stands on it.  A record keeps the name and the closure digest it cited, and the declaration may have another
name since, so `POST /status/cited {"names": […], "closures": […]}` answers, for at most 500 of each, with every
citation of one of those names or closure digests, `{"name", "closure"}` as recorded, and with nothing about what cites
them: not the store, the record, a case or how many.  It needs no token, because the check of a change has none.
A sealed claim is not reported at all, even here.

When a store cannot be read there is no answer (503): the check then says that
it does not know, and never that nothing is cited.
"""
from __future__ import annotations

import asyncio
import json
import time

from starlette.requests import Request
from starlette.responses import JSONResponse

from . import core as C, research as R

MOST, KEEP = 500, 60
BODY = 400_000
_CITES: dict = {}
_LOCK = asyncio.Lock()


async def _stores():
    """Every (name, closure digest) the two stores cite, read at most once a minute."""
    async with _LOCK:
        if "at" in _CITES and _CITES["at"] > time.monotonic() - KEEP:     # never "fresh" before a first read
            return _CITES["citations"]
        out = set()
        for what, ask in (("reviews", R._request), ("bank", C.bank_request)):
            code, res = await ask("POST", "/decl/cites" if what == "reviews" else "/cites", {})
            if code != 200 or not isinstance(res.get("citations"), list):
                raise C.GatewayError(f"the {what} store did not answer")
            out.update((c["name"], c["closure"]) for c in res["citations"])
        _CITES.update(at=time.monotonic(), citations=out)
        return out


async def among(names, closures):
    """The citations a record makes of one of these names or closure digests."""
    names, closures = set(names), set(closures)
    return [{"name": n, "closure": c} for n, c in sorted(await _stores(), key=lambda x: (x[0], x[1] or ""))
            if n in names or c in closures]


async def route(request: Request):
    size = request.headers.get("content-length") or ""          # a body of unstated size is not read
    raw = await request.body() if size.isdigit() and int(size) <= BODY else b""
    try:
        asked = json.loads(raw)
        names, closures = asked["names"], asked["closures"]
        for x in (names, closures):
            if not isinstance(x, list) or len(x) > MOST or not all(isinstance(n, str) for n in x):
                raise ValueError
        if not names and not closures:
            raise ValueError
    except (ValueError, KeyError, TypeError):
        return JSONResponse({"ok": False, "error": f'{{"names": […], "closures": […]}}: up to {MOST} declaration names and closure digests'}, 400)
    try:
        return JSONResponse({"ok": True, "cited": await among(names, closures)})
    except Exception as e:  # noqa: BLE001 — not knowing is an answer of its own, and never "none"
        return JSONResponse({"ok": False, "error": f"not known now ({type(e).__name__})"}, 503)
