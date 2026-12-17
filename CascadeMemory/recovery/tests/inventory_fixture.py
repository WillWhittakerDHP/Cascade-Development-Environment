"""A synthetic snapshot for account_test.py and baseline_test.py: a few invented records, two invented subjects and
the other inputs, written in the layout pull.py writes. Nothing here is real card text."""
import hashlib
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import common  # noqa: E402

COMMIT = "f" * 40
EXP = "1" * 40
ARCHIVE = "archive:sha256:" + "2" * 64


def rev(body):
    return hashlib.sha256(body.encode()).hexdigest()[:16]


def record(rid, kind="finding", body=None, current=True, citations=(), origin=("CT-01",), **extra):
    body = body or f"# Synthetic {rid}\n\nOne two three four five.\n"
    r = {"id": rid, "kind": kind, "grade": extra.pop("grade", "argued" if kind == "finding" else None),
         "state": extra.pop("state", None), "version": "1.0.1", "version_flag": "current", "concepts": ["synthetic"],
         "title": f"Synthetic {rid}", "body": body, "frontmatter": {"id": rid, "kind": kind, "padding": "x " * 50},
         "relations_out": [], "inbound": [], "citations": list(citations), "revision": rev(body),
         "revisions": [{"id": rev(body), "current": True}], "reviews": [], "origin_commissions": list(origin),
         "source_commissions": list(origin), "file": f"research/records/{rid}.md", "current": current, "read": "ok"}
    if current:
        r["former_ids"] = []
    else:
        r["retired"] = True
    r.update(extra)
    return r


def records():
    return [
        record("syn00001", citations=[{"decl": "Syn.a", "build": "1.0.1+lean4.36.0", "path": "S/A.lean", "source": "exp:" + EXP},
                                      {"decl": "Cascade.Syn.b", "build": "1.0.1+lean4.36.0"}]),
        record("syn00002", citations=[{"decl": "Syn.c", "build": EXP}],
               body="# Synthetic syn00002\n\nAlpha beta gamma.\n\n## Open questions\n\n- one\n- two\n"),
        record("syn00003", citations=[{"decl": "Syn.d", "build": ARCHIVE}], origin=("CT-02",)),
        record("syn00004", citations=[{"decl": "Syn.e", "build": "1.0.1+lean4.36.0-abcdef0123456789", "path": "W/E.lean",
                                       "workspace": "syn-ws"}], origin=("CT-02",)),
        record("syn00005", kind="question", state="open", origin=()),
        record("syn00006", kind="objection", grade="argued"),
        record("syn00007", kind="objection", grade="argued",
               inbound=[{"from": "syn00001", "relation": "answers"}]),
        record("syn00008", kind="obligation", state="open", current=False, superseded_by=["syn00001"]),
        record("syn00009", current=False, carried_by=[{"by": "syn00002", "complete": True, "part": "all"}],
               revisions=[{"id": "0" * 16, "text": {"sha256": "0" * 64, "chars": 9}},
                          {"id": "x", "current": True}]),
        record("syn00010", kind="opportunity"),
    ]


def subject_files(root, name, cards, account_words):
    d = root / "repo/CascadeMemory/subjects" / name
    lean = root / f"repo/CascadeMemory/Corpus/{name.capitalize()}/Core.lean"
    lean.parent.mkdir(parents=True, exist_ok=True)
    lean.write_text("theorem syn : True := trivial\n", encoding="utf-8")
    module = f"CascadeMemory.Corpus.{name.capitalize()}.Core"
    (d / "views").mkdir(parents=True, exist_ok=True)
    (d / "account.md").write_text("# Synthetic account\n\n" + "word " * account_words + "\n\n{{lean syn}}\n\n"
                                  "> [!open] an-open-item\n> still open\n", encoding="utf-8")
    (d / "views/mathematics.md").write_text("generated " * 1000, encoding="utf-8")
    common.write_json(d / "subject.json", {"title": name, "modules": {module: "corpus"}})
    common.write_json(d / "legacy.json", {"cards": {rid: {"disposition": disp, "sections": [], "note": "kept note here"}
                                                    for rid, disp in cards.items()}, "declarations": {}})
    common.write_json(d / "facts.json", {"build": "1.0.1+lean4.36.0", "digest": "d" * 16, "decls": [
        {"name": "syn", "kind": "theorem", "module": module, "origin": "subject"},
        {"name": "synDef", "kind": "def", "module": module, "origin": "subject"},
        {"name": "Cascade.out", "kind": "theorem", "module": "Cascade.Out", "origin": "outside"}]})


def write(root, recs=None, card_revisions=None, status_records=None, served=True):
    """Write the synthetic snapshot under `root` (a snapshot directory). Returns the records written."""
    root = pathlib.Path(root)
    recs = records() if recs is None else recs
    by = {r["id"]: r for r in recs}
    disposed = {"alpha": {"syn00001": "incorporated", "syn00002": "partly", "syn00008": "referenced"},
                "beta": {"syn00003": "outside"}}
    subject_files(root, "alpha", disposed["alpha"], 20)
    subject_files(root, "beta", disposed["beta"], 7)
    cards = {}
    for s, mine in disposed.items():
        for rid, disp in mine.items():
            cards[rid] = {"card_revision": (card_revisions or {}).get(rid, by[rid].get("revision") if rid in by else "gone"),
                          "title": "t", "treated": [{"subject": s, "disposition": disp, "note": "kept note here",
                                                     "sections": [], "title": s}]}
    if served:                                   # the server's generated field, as research_get gives it
        for rid, c in cards.items():
            if rid in by and by[rid].get("read") == "ok":
                by[rid]["maintained"] = {"treated": [{"subject": t["subject"], "disposition": t["disposition"]}
                                                     for t in c["treated"]], "index_commit": "9" * 40}
    common.write_json(root / "repo/CascadeMemory/subjects/cards.json",
                      {"format": "MEMORY-CARDS-1", "subjects": {"alpha": "Alpha", "beta": "Beta"}, "cards": cards})
    common.write_jsonl(root / "records.jsonl", recs)
    common.write_jsonl(root / "revisions.jsonl", [{"id": "syn00009", "texts": [{"revision": "0" * 16, "body": "old text gone"}]}])
    common.write_jsonl(root / "sweep.jsonl", [{"fingerprint": "s1", "kind": "duplicate", "ledger": {"state": "new"}},
                                              {"fingerprint": "s2", "kind": "duplicate", "ledger": {"state": "examined"}}],
                       key="fingerprint")
    common.write_json(root / "workspaces.json", [{"ws": "syn-ws", "branch": "lab/syn-ws", "commission": "CT-02",
                                                  "retired_at": None}, {"ws": "other", "retired_at": "2026-01-01"}])
    common.write_json(root / "lab_status.json", {"structural_index": {"experimental": {
        "units": 3, "units_indexed": 1, "units_not_compiled": 2, "units_to_retry": 0,
        "failures": [{"source": "exp:" + EXP, "path": "S/A.lean", "state": "not_compiled", "error": "synthetic"}]}}})
    common.write_jsonl(root / "commissions.jsonl", [{"id": "CT-01", "read": "ok", "commission": {"phase": "T", "state": "open"}},
                                                    {"id": "CT-02", "read": "ok", "commission": {"phase": "T", "state": "closed"}}])
    common.write_json(root / "open_search.json", {"count": 3, "shown": 0, "results": []})
    kinds = {}
    for r in recs:
        if r.get("kind"):
            kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
    files = {p.relative_to(root / "repo").as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in sorted((root / "repo").rglob("*")) if p.is_file()}
    inputs = {p.name: {"sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in sorted(root.glob("*.json*"))
              if p.name != "pins.json"}
    common.write_json(root / "pins.json", {
        "schema": "cascade.recovery.snapshot/1", "memory_commit": COMMIT, "pulled_at": "2026-01-01T00:00:00Z",
        "research_status": {"records": len(recs) if status_records is None else status_records, "by_kind": kinds},
        "inputs": inputs, "repository": {"commit": "9" * 40, "files": files},
        "foundations": [{"id": "1.0.1-synthetic"}], "not_obtained": [{"what": "synthetic gap", "why": "synthetic"}]})
    return recs


def tree(path):
    """{relative path: bytes} of every file under a directory."""
    path = pathlib.Path(path)
    return {p.relative_to(path).as_posix(): p.read_bytes() for p in sorted(path.rglob("*")) if p.is_file()}


def lines(data):
    return {json.loads(x)["id"]: x for x in data.decode("utf-8").splitlines()}
