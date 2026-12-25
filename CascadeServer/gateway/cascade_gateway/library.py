"""CascadeLibrary in the gateway: the `library` permission's MCP tools and REST operations.

The library service (cascade-library) owns all library data and is reached only over its Unix socket; this module
authenticates nothing itself — it passes the already-authenticated caller (principal, scopes, owner) to the service,
which enforces delivery decisions on every path that returns source text.
"""
from __future__ import annotations

import asyncio, json, os, re

from . import core as C, orientation as OR, research as R

SOCK = os.environ.get("CASCADE_LIBRARY_SOCKET", "/run/cascade-library/library.sock")
# Principals treated as the Owner for delivery decisions, besides any admin-scoped token (comma list of token names).
OWNERS = {x.strip() for x in os.environ.get("CASCADE_LIBRARY_OWNERS", "").split(",") if x.strip()}


def caller(p: C.Principal):
    return {"principal": p.name, "scopes": list(p.scopes), "owner": p.is_owner or p.name in OWNERS}


async def request(method, path, body=None, timeout=900):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise C.GatewayError("the library service is not available")
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: library\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    try:
        await writer.drain()
        data = await asyncio.wait_for(reader.read(), timeout)
        head, _, payload = data.partition(b"\r\n\r\n")
        return int(head.split()[1]), json.loads(payload)
    except (OSError, asyncio.TimeoutError, IndexError, ValueError):
        raise C.GatewayError("the library service did not finish its answer; it may have done what was asked, so repeat a write with the same request_id")
    finally:
        writer.close()


async def call(p: C.Principal, path, body=None, method="POST"):
    C.require(p, "library")
    code, res = await request(method, path, dict(body or {}, _caller=caller(p)))
    if code != 200:
        e = C.GatewayError(f"library refused ({code}): {res.get('error')}")
        e.status = code if code in (400, 403, 404, 409, 413) else 502
        raise e
    res.pop("ok", None)
    return res


# ------------------------------------------------------------------------------------------- operations

async def op_status(p):
    return await call(p, "/status", method="GET")


async def op_search(p, query: str, include_texts: bool = True, limit: int = 20):
    return await call(p, "/search", {"query": query, "include_texts": include_texts, "limit": limit})


async def op_read(p, source: str, first_page: int = 1, last_page: int | None = None):
    return await call(p, "/read", {"source": source, "first_page": first_page, "last_page": last_page or first_page})


async def op_query(p, ids: list[str] | None = None, tradition: str | None = None, kind: str | None = None, limit: int = 50, view: str | None = None):
    asked = {"ids": ids, "tradition": tradition, "kind": kind, "limit": limit, "view": view}
    res = await call(p, "/query", {k: v for k, v in asked.items() if v not in (None, [], "")})
    if ids and view != "brief" and res.get("records"):
        where = await asyncio.to_thread(OR.citing, [r["id"] for r in res["records"]])
        for r in res["records"]:
            r["cited_in"] = where.get(r["id"], [])
    return res


async def op_register(p, record_type: str, record: dict, commission: str | None = None, participant_id: str | None = None, id: str | None = None,
                      request_id: str | None = None):
    C.require(p, "library")         # scope first, then the commission (design #79 step 3)
    b = await R.bind(p, commission, participant_id, f"library_register:{record_type}")
    if not b["commission"]:            # informal: a source, written under the connection
        b = dict(b, participant_id=re.sub(r"[^A-Za-z0-9 ._:/-]+", "-", p.name).strip("-")[:80] or "client")
    return await call(p, "/register", {"record_type": record_type, "record": record,
                                       "participant_id": b["participant_id"], "commission": b["commission"],
                                       "_binding": b, "id": id, "request_id": request_id})


async def texts(sources):
    """{source: {"held", "sha256", "record"}} for those of these the Library serves; None when it does not answer. For the reviews
    that compare a declaration with a publication, so it asks for no permission and returns no text."""
    try:
        code, res = await request("POST", "/texts", {"ids": sorted(sources)}, timeout=30)
    except C.GatewayError:
        return None
    return res.get("sources") if code == 200 else None


# ------------------------------------------------------------------------------------------- MCP + REST

def register(mcp, me, RO):
    """Add the library tools to the gateway's MCP server; returns the REST operations."""

    @mcp.tool(annotations=RO)
    async def library_status() -> dict:
        """CascadeLibrary: how many sources it has, and how many texts it holds."""
        return await op_status(me())

    @mcp.tool(annotations=RO)
    async def library_search(query: str, include_texts: bool = True, limit: int = 20) -> dict:
        """Search the Library's source records and the texts it holds, best matches first. A result need not have every
        word; the rarest words count most. Text snippets appear only where the source's delivery setting allows them to
        you; otherwise you see which pages match, never their text."""
        return await op_search(me(), query, include_texts, limit)

    @mcp.tool(annotations=RO)
    async def library_read(source: str, first_page: int = 1, last_page: int | None = None) -> dict:
        """Read up to 15 pages of a held source (SRC-…), if its delivery setting allows passages to you. Restate what
        you use in your own words; quotation is the justified exception."""
        return await op_read(me(), source, first_page, last_page)

    @mcp.tool(annotations=RO)
    async def library_query(ids: list[str] | None = None, tradition: str | None = None, kind: str | None = None, limit: int = 50,
                            view: str | None = None) -> dict:
        """The sources: all, those named by `ids`, or those of a tradition or a kind (paper, book, …). view="brief" (the
        default for listings) gives a few fields of each, with whether its text is held and who may read it;
        view="full" (the default when you name ids) the complete record: edition, identifiers, access, and `cited_in`,
        the places in Cascade's mathematics that cite it, each with the passage and the declarations it names."""
        return await op_query(me(), ids, tradition, kind, limit, view)

    @mcp.tool()
    async def library_register(record_type: str, record: dict, commission: str | None = None, participant_id: str | None = None,
                               id: str | None = None, request_id: str | None = None) -> dict:
        """Register a publication (record_type="source"; with `id`, correct its record), or, for the Owner, set who may
        receive its text (record_type="delivery", under a commission). library_guide gives the fields. What a publication
        says is not recorded here: what matters of it is stated in Lean, with its place cited there."""
        return await op_register(me(), record_type, record, commission, participant_id, id, request_id)

    @mcp.tool(annotations=RO)
    def library_guide() -> dict:
        """The fields and rules of a source record, and how a publication is cited and compared."""
        C.require(me(), "library")
        return GUIDE

    return {
        "library_status": (lambda: op_status(me()), True),
        "library_search": (lambda **k: op_search(me(), **k), True),
        "library_read": (lambda **k: op_read(me(), **k), True),
        "library_query": (lambda **k: op_query(me(), **k), True),
        "library_register": (lambda **k: op_register(me(), **k), True),
        "library_guide": (lambda: (C.require(me(), "library"), GUIDE)[1], False),
    }


GUIDE = {
    "about": "The Library holds publications: which work and edition each is, where our copy came from, its terms, and for "
             "some the text. Whether a source's identifier is that of the work described nothing here checks: compare them.",
    "using_one": [
        "find it with library_search or library_query, and read it with library_read where the text is held and delivered to you; otherwise from the "
        "publisher or archive its identifiers name",
        "cite it in Lean where a declaration states the result, an instance of it or the notion defined there, and say which: in the module header, or "
        "the docstring of a definition, the declaration's full name in backquotes, the source's id, the edition and the place, as in \"`Cascade.X.y` is "
        "Theorem 1 of SRC-0176 (arXiv 2012.12126v1, p. 10)\". Say \"as reported by …\" when only a secondary source was read",
        "compare them with review_declaration, claim_source=\"SRC-0176, Theorem 1, p. 10\": narrowed, with a scope, where the declaration is a case of "
        "what stands there. A reader who has not read the text at that place files no comparison",
    ],
    "records": {
        "source": {"required": ["kind", "title", "authors", "access.provenance", "access.license",
                                "identifiers {doi | arxiv | isbn | url | a catalogue's name: the number, handle or address there}"],
                   "optional": ["year", "venue", "traditions",
                                "access.license_source", "access.verified_on"],
                   "enums": {"kind": ["paper", "book", "chapter", "thesis", "report", "notes", "encyclopedia-entry"]},
                   "rules": ["a source is outside literature: it has an identifier there, or the Owner has given its text; "
                             "an older work has its address in a library's or an archive's catalogue. With neither it is not served",
                             "provenance = where our copy came from; license = the actual reuse terms (R4)",
                             "holding/file_ref are set when the owner ingests a text; delivery only by the owner",
                             "new sources default to delivery passages=owner, snippets=none"]},
        "delivery": {"owner only": True, "required": ["source", "passages", "snippets", "basis"],
                     "enums": {"passages": ["none", "owner", "commissioned-investigators", "any-authenticated"],
                               "snippets": ["none", "same-as-passages"]}},
    },
}
