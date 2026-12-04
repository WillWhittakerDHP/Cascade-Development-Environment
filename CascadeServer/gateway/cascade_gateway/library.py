"""CascadeLibrary in the gateway: the `library` permission's MCP tools and REST operations.

The library service (cascade-library) owns all library data and is reached only over its Unix socket; this module
authenticates nothing itself — it passes the already-authenticated caller (principal, scopes, owner) to the service,
which enforces delivery decisions on every path that returns source text. The one operation that runs Lean,
`library_rebuild`, uses the ordinary sandboxed job path and records only what compiled against exactly what.
"""
from __future__ import annotations

import asyncio, json, os

from . import core as C

SOCK = os.environ.get("CASCADE_LIBRARY_SOCKET", "/run/cascade-library/library.sock")
# Principals treated as the Owner for delivery decisions, besides any admin-scoped token (comma list of token names).
OWNERS = {x.strip() for x in os.environ.get("CASCADE_LIBRARY_OWNERS", "").split(",") if x.strip()}


def caller(p: C.Principal):
    return {"principal": p.name, "scopes": list(p.scopes), "owner": "admin" in p.scopes or p.name in OWNERS}


async def request(method, path, body=None, timeout=900):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise C.GatewayError("the library service is not available")
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: library\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    data = await asyncio.wait_for(reader.read(), timeout)
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    return int(head.split()[1]), json.loads(payload or b"{}")


WRITES = {"/register", "/record_build"}     # what leaves the gateway into the library's records


async def call(p: C.Principal, path, body=None, method="POST"):
    C.require(p, "library")
    if method == "POST" and path in WRITES:
        await C.check_protected(body or {}, "this library registration")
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


async def op_search(p, query: str, record_type: str | None = None, include_texts: bool = True, limit: int = 20):
    return await call(p, "/search", {"query": query, "record_type": record_type, "include_texts": include_texts,
                                     "limit": limit})


async def op_read(p, source: str, first_page: int = 1, last_page: int | None = None):
    return await call(p, "/read", {"source": source, "first_page": first_page, "last_page": last_page or first_page})


async def op_query(p, **filters):
    return await call(p, "/query", {k: v for k, v in filters.items() if v not in (None, False, [], "")})


async def op_register(p, record_type: str, record: dict, participant_id: str, id: str | None = None,
                      request_id: str | None = None):
    return await call(p, "/register", {"record_type": record_type, "record": record, "participant_id": participant_id,
                                       "id": id, "request_id": request_id})


async def op_rebuild(p, record: str, workspace: str, participant_id: str):
    """Compile a bridge's or formalization's Lean file in a workspace and record a build event: the result and
    the exact revisions involved. Never writes an assessment or changes a status."""
    C.require(p, "lean")
    got = await call(p, "/query", {"ids": [record]})
    if not got["records"]:
        raise C.NotFound(f"no record {record}")
    rec = got["records"][0]
    if rec["type"] not in ("bridge", "formalization"):
        raise C.GatewayError("rebuild applies to bridges and formalizations")
    path = rec["lean"]["path"]
    meta = C.get_ws(workspace, p)
    commit = C.git(workspace, "rev-parse", "HEAD").strip()
    dirty = bool(C.git(workspace, "status", "--porcelain", "--untracked-files=no").strip())
    file_dirty = bool(C.git(workspace, "status", "--porcelain", "--", path).strip())
    job, out, err = await C.run_job(workspace, "elab", ["check", path])
    report = C.parse_json_tail(out) or {}
    ok = bool(report.get("ok"))
    diag = []
    for m in report.get("modules", []) or []:
        for row in m.get("rows", []) or []:
            for e in (row.get("errors") or [])[:5]:
                diag.append(str(e)[:400])
    env = {"workspace": workspace, "branch": meta.get("branch"), "commit": commit, "tree_dirty": dirty,
           "file_dirty": file_dirty, "release": meta.get("release"), "build_id": meta.get("build_id"),
           "pinned_revision": rec["lean"].get("revision"),
           "matches_pinned_revision": (rec["lean"].get("revision") in (None, commit)) and not file_dirty}
    res = await call(p, "/record_build", {"record": record, "participant_id": participant_id, "environment": env,
                                          "result": "compiled" if ok else "failed", "job": job.get("job") if isinstance(job, dict) else None,
                                          "diagnostics": "\n".join(diag) or (err[-2000:] if not ok else "")})
    res["note"] = ("A build event records compilation only. Whether the relationship survived, narrowed, "
                   "strengthened or failed is an assessment an investigator registers, citing proof or counterexample.")
    return res


async def op_export(p, workspace: str):
    """Write the public-tier registry (never source text) into a workspace as Markdown under library/; publish it
    with workspace_publish."""
    C.require(p, "lean")
    files = (await call(p, "/export", {}))["files"]
    written = [C.write_file(workspace, f["path"], f["content"])["path"] for f in files]
    return {"workspace": workspace, "written": len(written), "paths": written[:200],
            "next": "workspace_publish to commit and push these files"}


# ------------------------------------------------------------------------------------------- MCP + REST

def register(mcp, me, RO):
    """Add the library tools to the gateway's MCP server; returns the REST operations."""

    @mcp.tool(annotations=RO)
    async def library_status() -> dict:
        """CascadeLibrary: record counts, texts held, bridges unassessed at current revisions, formalizations with
        unreviewed cards."""
        return await op_status(me())

    @mcp.tool(annotations=RO)
    async def library_search(query: str, record_type: str | None = None, include_texts: bool = True,
                             limit: int = 20) -> dict:
        """Search the library's records (sources, cards, formalizations, bridges, questions) and the texts it holds.
        Text snippets appear only where the source's delivery setting allows them to you; otherwise you see which
        pages match, never their text."""
        return await op_search(me(), query, record_type, include_texts, limit)

    @mcp.tool(annotations=RO)
    async def library_read(source: str, first_page: int = 1, last_page: int | None = None) -> dict:
        """Read up to 15 pages of a held source (SRC-…), if its delivery setting allows passages to you. Restate
        what you use in extraction cards in your own words; quotation is the justified exception."""
        return await op_read(me(), source, first_page, last_page)

    @mcp.tool(annotations=RO)
    async def library_query(record_type: str | None = None, ids: list[str] | None = None,
                            tradition: str | None = None, stance: str | None = None, rivals_of: str | None = None,
                            touches: str | None = None, kind: str | None = None, source: str | None = None,
                            status: str | None = None, unassessed: bool = False, lacking_review: bool = False,
                            open_only: bool = False, limit: int = 50) -> dict:
        """Structured queries over the registry, with derived state: e.g. record_type="card", source="SRC-0003";
        rivals_of="SRC-0012"; record_type="bridge", unassessed=true (newer build than assessment);
        lacking_review=true (formalizations whose current revision has unreviewed cards); touches="FRM-0002"."""
        return await op_query(me(), record_type=record_type, ids=ids, tradition=tradition, stance=stance,
                              rivals_of=rivals_of, touches=touches, kind=kind, source=source, status=status,
                              unassessed=unassessed, lacking_review=lacking_review, open_only=open_only, limit=limit)

    @mcp.tool()
    async def library_register(record_type: str, record: dict, participant_id: str, id: str | None = None,
                               request_id: str | None = None) -> dict:
        """Create (no id) or update (id) a library record. record_type: source | card | formalization | bridge |
        question, or an event: review (scoped fidelity review of a formalization, by a critic other than its author,
        comparing cited definitions with named Lean declarations) | assessment (an investigator's judgment of a
        bridge — survived/narrowed/strengthened/failed — citing proof or counterexample) | delivery (owner only).
        Call library_guide for each record's fields. participant_id names who is writing (e.g. "B3-L01 critic")."""
        return await op_register(me(), record_type, record, participant_id, id, request_id)

    @mcp.tool(annotations=RO)
    def library_guide() -> dict:
        """The registry's record fields and rules (design draft 0.2)."""
        C.require(me(), "library")
        return GUIDE

    @mcp.tool()
    async def library_rebuild(record: str, workspace: str, participant_id: str) -> dict:
        """Compile a bridge's or formalization's Lean file in a workspace (sandboxed) and record a build event:
        compiled/failed plus the exact commit, build and release. It makes no mathematical judgment."""
        return await op_rebuild(me(), record, workspace, participant_id)

    @mcp.tool()
    async def library_export(workspace: str) -> dict:
        """Write the public-tier registry as Markdown under library/ in a workspace (never source text), for
        workspace_publish."""
        return await op_export(me(), workspace)

    return {
        "library_status": (lambda: op_status(me()), True),
        "library_search": (lambda **k: op_search(me(), **k), True),
        "library_read": (lambda **k: op_read(me(), **k), True),
        "library_query": (lambda **k: op_query(me(), **k), True),
        "library_register": (lambda **k: op_register(me(), **k), True),
        "library_rebuild": (lambda **k: op_rebuild(me(), **k), True),
        "library_export": (lambda **k: op_export(me(), **k), True),
        "library_guide": (lambda: (C.require(me(), "library"), GUIDE)[1], False),
    }


GUIDE = {
    "design": "RESEARCH/library/CascadeLibrary_Registry_Design.md (draft 0.2)",
    "records": {
        "source": {"required": ["kind", "title", "authors", "stance", "access.provenance", "access.license"],
                   "optional": ["year", "venue", "identifiers", "traditions", "bears_on", "rivals", "notes",
                                "access.license_source", "access.verified_on"],
                   "enums": {"kind": ["paper", "book", "chapter", "thesis", "report", "notes", "encyclopedia-entry"],
                             "stance": ["foundational", "rival", "bridge-language", "background"]},
                   "rules": ["provenance = where our copy came from; license = the actual reuse terms (R4)",
                             "holding/file_ref are set when the owner ingests a text; delivery only by the owner",
                             "new sources default to delivery passages=owner, snippets=none"]},
        "card": {"required": ["source", "locator", "item", "name", "statement"],
                 "optional": ["hypotheses", "authors_framing", "our_reading", "cascade_relevance", "mathlib",
                              "quotations [{text, locator, justification}]"],
                 "enums": {"item": ["definition", "theorem", "construction", "example", "counterexample",
                                    "assumption", "remark"]},
                 "rules": ["restate in your own words and notation, with the page/number locator (R3)",
                           "a 12-word verbatim run from a held text is refused unless declared as a quotation "
                           "with its justification", "keep the author's framing, our reading and the Cascade "
                           "relevance in their separate fields"]},
        "formalization": {"required": ["renders [CARD…]", "lean.path", "lean.revision (commit)",
                                       "fidelity.deviations"],
                          "optional": ["lean.branch", "lean.namespace", "lean.main_theorems", "build",
                                       "fidelity.headline_results", "fidelity.examples_reproduced",
                                       "fidelity.counterexamples_reproduced", "status (draft|kernel-checked)"],
                          "rules": ["companion code never imports canonical Cascade",
                                    "reviews are registered separately (record_type=review)"]},
        "review": {"required": ["formalization", "revision", "scope [CARD… rendered by it]", "verdict",
                                "declarations_compared [Lean names]", "method", "findings"],
                   "enums": {"verdict": ["faithful", "faithful-with-noted-deviations", "unfaithful"]},
                   "rules": ["the critic (participant_id) must not be the formalization's author",
                             "compare each cited definition and hypothesis with the Lean declaration directly; the "
                             "author's deviations list is input, not the object of review",
                             "a review covers only its scope at its revision; it is void once the revision moves"]},
        "bridge": {"required": ["kind", "endpoints [{ref, revision} ×2]", "statement", "lean.path"],
                   "optional": ["lean.revision", "lean.branch", "lean.main_theorems", "build", "status"],
                   "enums": {"kind": ["representation", "correspondence", "common-generalization", "obstruction"],
                             "status": ["conjectured", "kernel-checked", "reviewed (owner sets)"]},
                   "rules": ["a CASCADE endpoint's revision is {math_version, commit}; other endpoints a commit",
                             "an obstruction must give obstruction.translation_class (S) and obstruction.property (P)",
                             "build events come only from library_rebuild and carry no judgment"]},
        "assessment": {"required": ["bridge", "endpoint_revisions [2]", "judgment", "evidence"],
                       "optional": ["evidence_lean [path:theorem…] (required unless judgment=failed)",
                                    "scope_change (required for narrowed/strengthened)"],
                       "enums": {"judgment": ["survived", "narrowed", "strengthened", "failed"]}},
        "question": {"required": ["question"], "optional": ["concerns", "status", "addressed_by"]},
        "delivery": {"owner only": True, "required": ["source", "passages", "snippets", "basis"],
                     "enums": {"passages": ["none", "owner", "commissioned-investigators", "any-authenticated"],
                               "snippets": ["none", "same-as-passages"]}},
    },
}
