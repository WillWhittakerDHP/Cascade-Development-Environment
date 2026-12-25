"""Reading the Lean of a workspace or a named revision: each file compiled once per content.

named.py traces a research file outside the corpus with CascadeLab's DeclTrace in a system workspace of the ordinary
build. A result is content-addressed: its key is (build_id, extractor digest, every closure file's sha256), and it lies
in STATE/expindex/units/<key>.json. Nothing here lists commits, or remembers which commission a file came from.
"""
from __future__ import annotations

import hashlib, json, subprocess

from . import core as C

SCHEMA = "CASCADE-EXPINDEX-1"
UNITS = C.STATE / "expindex/units"
BODY = "CascadeLab/cascadelab/directory/DeclTrace.body.lean"
KEEP = ("name", "kind", "module", "line", "end_line", "type", "doc", "type_refs", "value_refs", "stree", "unused",
        "stree_truncated", "private", "user_name")


def extractor():
    body = (C.REPO_SNAPSHOT / BODY).read_text()
    return body, hashlib.sha256(body.encode()).hexdigest()[:16]


def unit_key(build_id: str, ext: str, sources: dict) -> str:
    closure = sorted((p, hashlib.sha256(t.encode()).hexdigest()) for p, t in sources.items())
    return hashlib.sha256(json.dumps([SCHEMA, build_id, ext, closure]).encode()).hexdigest()[:32]


def ensure_ws(ident):
    ws = "eng-expindex-" + hashlib.sha256(ident["build_id"].encode()).hexdigest()[:10]
    if C.ws_meta_path(ws).exists():
        return ws
    r = subprocess.run(C.job_cmd("ws-create", ws, ident["build_id"]), capture_output=True, text=True, timeout=120)
    if r.returncode and "exists" not in (r.stderr + r.stdout):
        raise C.GatewayError(f"the workspace for tracing was refused: {r.stderr[-300:]}")
    (C.STATE / "workspaces").mkdir(exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "system": True, "release": ident.get("release"), "foundation": ident["name"],
                                        "build_id": ident["build_id"], "branch": None, "created_by": "system",
                                        "created_at": C.now(), "last_used_at": C.now()})
    return ws
