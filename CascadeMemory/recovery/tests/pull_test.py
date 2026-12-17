"""pull.py against a synthetic memory served in-process: the enumeration reaches retired records, the count is
reconciled with the server's, a rerun reuses the cache, a moved head re-reads only what changed, and nothing but the
listed reads can be sent.
    python3 CascadeMemory/recovery/tests/pull_test.py
"""
import copy
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import pull  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""), flush=True)


class Memory:
    """A stand-in for the Lab: the reads pull.py makes, over records held here, with a head that tests move."""

    def __init__(self):
        self.head = "a" * 40
        self.recs = {}
        self.log = []
        self.extra_count = 0
        self.fail_next = 0
        self.move_after = None          # (number of research_get calls, new head)
        self.sweep = [{"fingerprint": f"f{i:03d}", "kind": "duplicate", "members": []} for i in range(230)]

    def add(self, rid, kind="finding", relations=(), body=None, lean=(), **fm):
        self.recs[rid] = {"fm": {"id": rid, "kind": kind, "version": "1.0.1", "concepts": ["synthetic"],
                                 "relations": list(relations), **({"lean": list(lean)} if lean else {}), **fm},
                          "body": body or f"# Synthetic record {rid}\n\nSynthetic text of {rid}.\n"}

    def retired(self, rid):
        return any((r.get("supersedes") == rid) or (r.get("carries") == rid and r.get("complete"))
                   for x in self.recs.values() for r in x["fm"]["relations"])

    def inbound(self, rid):
        out = []
        for k, x in sorted(self.recs.items()):
            for r in x["fm"]["relations"]:
                verb = next(v for v in r if v not in pull.REL_META)
                if r[verb] == rid:
                    out.append({"from": k, "relation": verb})
        return out

    def revision(self, rid):
        return hashlib.sha256(self.recs[rid]["body"].encode()).hexdigest()[:16]

    def __call__(self, tool, body):
        self.log.append((tool, dict(body)))
        if self.fail_next:
            self.fail_next -= 1
            raise OSError("synthetic network failure")
        try:
            return 200, {"ok": True, "result": getattr(self, "t_" + tool)(body)}
        except KeyError as e:
            return 404, {"ok": False, "error": f"no record {e}"}

    def t_research_status(self, b):
        kinds = {}
        for x in self.recs.values():
            kinds[x["fm"]["kind"]] = kinds.get(x["fm"]["kind"], 0) + 1
        return {"head": self.head, "records": len(self.recs) + self.extra_count, "by_kind": kinds,
                "active_release": "1.0.1", "valid": True, "service_sha256": "0" * 64, "edition": None}

    def t_research_view(self, b):
        ids = [k for k in sorted(self.recs) if not self.retired(k)]
        return {"name": "register", "markdown": "\n".join(f"- [{k} — t](../records/{k}.md) — finding" for k in ids)}

    def t_research_get(self, b):
        gets = sum(1 for t, x in self.log if t == "research_get" and "section" not in x)
        if self.move_after and "section" not in b and gets >= self.move_after[0]:
            self.head, self.move_after = self.move_after[1], None
        rid = b["id"]
        x = self.recs[rid]
        fm = x["fm"]
        if b.get("section") == "sources":
            return {"id": rid, "lean": fm.get("lean") or [], "origin_commissions": ["CT-01"],
                    "source_commissions": ["CT-01"], "source_links": []}
        if b.get("section") == "revisions":
            old = [{"revision": "0" * 16, "text": {"commit": "c" * 40, "title": "Old", "body": "# Old\n\nOld text.",
                                                   "grade": None, "lean": []},
                    "reviews": [], "then": {"at": "2026-01-01T00:00:00Z", "reason": "synthetic", "by": "t"}}] \
                if fm.get("revisions") else []
            return {"id": rid, "revisions": old + [{"revision": self.revision(rid), "current": True, "reviews": [],
                                                     "text": {"title": "t", "body": x["body"].strip()}}]}
        rec = {"id": rid, "name": f"{rid} — t", "title": f"Synthetic record {rid}", "kind": fm["kind"],
               "grade": fm.get("grade"), "state": fm.get("state"), "version": "1.0.1", "version_flag": "current",
               "concepts": fm["concepts"], "file": f"research/records/{rid}.md", "inbound": self.inbound(rid),
               "frontmatter": copy.deepcopy(fm), "body": x["body"], "revision": self.revision(rid)}
        if self.retired(rid):
            return {"now": [{"id": "aaaa0001", "title": "t", "steps": [], "text": "dropped"}], "record": rec}
        return {"record": dict(rec, reviews=[])}

    def t_research_search(self, b):
        return {"count": 0, "shown": 0, "complete": True, "results": []}

    def t_research_schema(self, b):
        return {"kinds": ["finding"]}

    def t_status(self, b):
        return {"cascade": {"active_release": "1.0.1"}}

    def t_ws_list(self, b):
        return [{"ws": "synthetic", "commission": "CT-01"}]

    def t_sweep_candidates(self, b):
        assert b.get("state") == "all", b
        rows = self.sweep[b.get("offset", 0):b.get("offset", 0) + b.get("limit", 20)]
        return {"run": "r", "total": len(self.sweep), "offset": b.get("offset", 0), "results": rows}

    def t_commission_status(self, b):
        if b["commission"] == "list":
            return {"ids": ["CT-01", "CT-02"]}
        return {"commission": {"id": b["commission"], "state": "open"}, "returns": []}


def memory():
    m = Memory()
    m.add("aaaa0001", relations=[{"supersedes": "aaaa0002"}, {"relates": "aaaa0004"}], grade="argued",
          lean=[{"decl": "Synthetic.thm", "build": "exp:" + "1" * 40, "path": "S.lean", "source": "exp:" + "1" * 40}])
    m.add("aaaa0002", relations=[{"carries": "aaaa0003", "complete": True, "part": "all"}], grade="argued",
          revisions=[{"from_revision": "0" * 16, "at": "2026-01-01T00:00:00Z"}])
    m.add("aaaa0003", kind="question", state="open")                      # retired by a retired record
    m.add("aaaa0004", kind="obligation", state="open")
    m.add("aaaa0005", kind="note", grade="remarked", relations=[{"carries": "aaaa0004", "part": "one section"}])
    return m


def repo_fixture(path):
    path.mkdir()
    git = lambda *args: subprocess.run(["git", "-C", str(path), *args], check=True, capture_output=True)
    git("init")
    (path / "S.lean").write_text("def synthetic := 1\n", encoding="utf-8")
    git("add", "S.lean")
    git("-c", "user.name=Synthetic", "-c", "user.email=synthetic@example.test", "commit", "-m", "initial")
    return path


def run(m, data, **kw):
    lab = pull.Lab(api="https://lab.test/api/v1", transport=m, pause=lambda s: None,
                   commission="CE-36", participant_id="engineer-2")
    lines = []
    pins, out = pull.pull(lab, data, repo=repo, workers=2, reuse_record_cache=True,
                          log=lines.append, atlas=lambda: ({"editions": []}, None), **kw)
    return pins, out, lab


def gets(m, since=0):
    full = [b["id"] for t, b in m.log[since:] if t == "research_get" and "section" not in b]
    sect = [(b["id"], b["section"]) for t, b in m.log[since:] if t == "research_get" and "section" in b]
    return full, sect


with tempfile.TemporaryDirectory(prefix="recovery-pull-test-") as tmp:
    private = pathlib.Path(tmp)
    repo = repo_fixture(private / "source")
    data = private / "data"
    m = memory()
    pins, out, lab = run(m, data)
    rows = [json.loads(x) for x in (out / "records.jsonl").read_text(encoding="utf-8").splitlines()]
    by = {r["id"]: r for r in rows}
    check(out.name.startswith(m.head + "-") and pins["memory_commit"] == m.head, "the snapshot name distinguishes repeated captures at the pinned commit")
    check([r["id"] for r in rows] == sorted(m.recs), "every record is pulled, sorted by id", [r["id"] for r in rows])
    check(pins["records"]["found_by"] == {"register": 3, "relation-target": 2},
          "retired records are found through relations, also behind another retired record", pins["records"])
    check(pins["records"]["reconciled"] and pins["records"]["complete"] and (out / "READY").exists(),
          "the count reconciles with the server's and READY is written")
    check([by[k]["current"] for k in sorted(by)] == [True, False, False, True, True]
          and by["aaaa0002"].get("retired") and "retired" not in by["aaaa0001"], "current and retired are told apart")
    check(by["aaaa0002"]["superseded_by"] == ["aaaa0001"]
          and by["aaaa0003"]["carried_by"] == [{"by": "aaaa0002", "complete": True, "part": "all"}]
          and "superseded_by" not in by["aaaa0004"], "superseded_by and carried_by come from the successors")
    check(by["aaaa0004"]["current"] and by["aaaa0004"]["carried_by"][0]["by"] == "aaaa0005",
          "a partly carried record stays current")
    check(by["aaaa0001"]["citations"][0]["decl"] == "Synthetic.thm" and by["aaaa0003"]["citations"] == []
          and by["aaaa0001"]["origin_commissions"] == ["CT-01"], "citations and commissions come from the sources read")
    check(by["aaaa0001"]["relations_out"] == [{"relation": "supersedes", "target": "aaaa0002"},
                                              {"relation": "relates", "target": "aaaa0004"}], "relations_out")
    check(by["aaaa0001"]["former_ids"] == [] and "former_ids" not in by["aaaa0002"]
          and "text" not in by["aaaa0002"]["now"][0], "a field the server does not give is absent")
    check(all(r["read"] == "ok" for r in rows), "every record is read")
    old = [json.loads(x) for x in (out / "revisions.jsonl").read_text(encoding="utf-8").splitlines()]
    check([o["id"] for o in old] == ["aaaa0002"] and old[0]["texts"][0]["body"].startswith("# Old")
          and by["aaaa0002"]["revisions"][0]["text"]["chars"] == len("# Old\n\nOld text.")
          and by["aaaa0002"]["revisions"][-1].get("current"), "earlier texts are kept apart, with their digests")
    sweep = (out / "sweep.jsonl").read_text(encoding="utf-8").splitlines()
    states = {b.get("state") for t, b in m.log if t == "sweep_candidates"}
    check(len(sweep) == 230 and states == {"all"}, "the whole sweep is paged with state=all only", states)
    check({"records.jsonl", "sweep.jsonl", "workspaces.json", "lab_status.json", "commissions.jsonl",
           "research_status.json"} <= set(pins["inputs"])
          and all(len(v["sha256"]) == 64 for v in pins["inputs"].values()), "every input has a digest in pins.json")
    check(all(b.get("commission") == "CE-36" and b.get("participant_id") == "engineer-2"
              for t, b in m.log if t.startswith("research_") and t not in ("research_status", "research_schema")),
          "research reads carry the commission and participant")
    first = (out / "records.jsonl").read_bytes()

    # an unchanged rerun reads no record again and writes the same bytes
    n = len(m.log)
    pins2, out2, _ = run(m, data)
    full, sect = gets(m, n)
    check(not full and not sect, "a rerun at the same head reads no record again", (full, sect))
    check((out2 / "records.jsonl").read_bytes() == first and out2 != out and (out / "READY").exists(), "and captures the records into a distinct immutable snapshot")

    # the head moves and one record changed: every record is compared, only the changed one is read in full
    m.head = "b" * 40
    m.recs["aaaa0004"]["body"] = "# Synthetic record aaaa0004\n\nChanged synthetic text.\n"
    n = len(m.log)
    pins3, out3, _ = run(m, data)
    full, sect = gets(m, n)
    check(sorted(full) == sorted(m.recs) and sorted(sect) == [("aaaa0002", "revisions"), ("aaaa0003", "revisions"),
                                                              ("aaaa0004", "revisions"), ("aaaa0004", "sources")],
          "at a new head every record is compared; sections are re-read for the changed record (and reviews of "
          "retired records, which only the revisions give)", sect)
    a = {json.loads(x)["id"]: x for x in first.decode().splitlines()}
    b = {json.loads(x)["id"]: x for x in (out3 / "records.jsonl").read_text(encoding="utf-8").splitlines()}
    check(out3.name.startswith("b" * 40 + "-") and [k for k in a if a[k] != b[k]] == ["aaaa0004"],
          "the new snapshot differs only in the changed record")
    check((out / "records.jsonl").read_bytes() == first, "the earlier snapshot is left as it was")

    # the head moves during a pass: the pass is repeated and the snapshot is pinned to the later head
    m2 = memory()
    m2.move_after = (2, "c" * 40)
    pins4, out4, _ = run(m2, data / "moved")
    check(len(pins4["head"]["passes"]) == 2 and pins4["memory_commit"] == "c" * 40
          and pins4["head"]["at_start"] == "a" * 40 and (out4 / "READY").exists(),
          "a head that moves during the pass is seen, and the records are compared again at the new head",
          pins4["head"])

    # a count the enumeration cannot reach is a failure, not a guess
    m3 = memory()
    m3.extra_count = 1
    pins5, out5, _ = run(m3, data / "short")
    check(not pins5["records"]["complete"] and not (out5 / "READY").exists()
          and pins5["records"]["differences"] == ["records: pulled 5, the server counts 6"],
          "a population that does not reconcile is reported and gets no READY", pins5["records"]["differences"])

    # a relation that names no record is listed, never counted
    m4 = memory()
    m4.recs["aaaa0005"]["fm"]["relations"].append({"relates": "zzzz9999"})
    pins6, out6, _ = run(m4, data / "dangling")
    check(pins6["records"]["complete"] and [d["id"] for d in pins6["records"]["linked_ids_not_read"]] == ["zzzz9999"]
          and pins6["records"]["pulled"] == 5, "a relation to something that is not a record is listed apart")

    # the transport: retries on failure, no retry of a refusal, and only reads
    m5 = memory()
    m5.fail_next = 2
    lab = pull.Lab(transport=m5, pause=lambda s: None, commission="CT-01", participant_id="lead")
    check(lab.call("research_status", attributed=False)["records"] == 5 and len(m5.log) == 3,
          "a failed request is retried")
    n = len(m5.log)
    try:
        lab.call("research_get", {"id": "nope"})
        check(False, "a refusal is raised")
    except pull.LabError as e:
        check(e.status == 404 and len(m5.log) == n + 1, "a refusal is an answer and is not repeated")
    refused = []
    for tool, body in (("research_record", {}), ("research_maintain", {}), ("sweep_mark", {}), ("bank_add", {}),
                       ("workspace_create", {}), ("sweep_candidates", {}), ("sweep_candidates", {"state": "new"})):
        try:
            lab.call(tool, body)
        except pull.LabError:
            refused.append(tool)
    check(len(refused) == 7 and len(m5.log) == n + 1, "writes and a marking sweep listing are never sent", refused)

print(f"{P} passed, {F} failed")
sys.exit(1 if F else 0)
