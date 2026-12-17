"""sources.py against a synthetic Lab served in-process and a temporary tree: only the listed reads can be sent, the
walk skips the excluded groups, a workspace-only file is told from a Git one, declarations are compared by name and
statement, and files are placed and their imports rewritten as the tree's own normalisation does.
    python3 CascadeMemory/consolidation/tests/sources_test.py
"""
import concurrent.futures
import json
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import sources as S  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""), flush=True)


class FakeLab:
    """The reads sources.py makes, over workspaces held here: {ws: {path: text}}."""

    def __init__(self, workspaces, meta):
        self.ws, self.meta, self.log, self.fail_next = workspaces, meta, [], 0

    def __call__(self, tool, body):
        self.log.append((tool, dict(body)))
        if self.fail_next:
            self.fail_next -= 1
            return 500, {"ok": False, "error": "internal error: Boom"}
        if tool == "workspace_list":
            if "commission" in body or "participant_id" in body:
                return 400, {"ok": False, "error": "bad arguments: unexpected keyword argument"}
            rows = self.meta[body["offset"]:body["offset"] + body["limit"]]
            nxt = body["offset"] + body["limit"]
            return 200, {"ok": True, "result": {"total": len(self.meta), "workspaces": rows,
                                                "live": sum(1 for m in self.meta if not m.get("retired_at")),
                                                "next_offset": nxt if nxt < len(self.meta) else None}}
        if tool == "return_file":
            return 200, {"ok": True, "result": {"filed": True}}
        files = self.ws.get(body.get("workspace"))
        if files is None:
            return 404, {"ok": False, "error": f"workspace {body.get('workspace')} is retired"}
        if tool == "file_list":
            d = body["path"]
            names = {}
            for p, t in files.items():
                if d and not p.startswith(d + "/"):
                    continue
                rest = p[len(d) + 1 if d else 0:]
                head = rest.split("/", 1)[0]
                names[head] = {"name": head, "kind": "dir"} if "/" in rest else \
                    {"name": head, "kind": "file", "bytes": len(t.encode())}
            return 200, {"ok": True, "result": [names[k] for k in sorted(names)]}
        if tool == "file_read":
            if body["path"] not in files:
                return 404, {"ok": False, "error": "no such file"}
            if "Locked" in body["path"]:
                return 400, {"ok": False, "error": "refused (Permission denied)"}
            return 200, {"ok": True, "result": {"content": files[body["path"]]}}
        return 400, {"ok": False, "error": "unknown"}


CORE = "import Mathlib\nnamespace W\n/-- doc -/\ntheorem a : 1 = 1 := rfl\nend W\n"
NEW = ("import W.Core\nimport Mathlib\nnamespace W\n@[simp]\ntheorem b (n : Nat) :\n    n = n := by\n  rfl\n"
       "def two : Nat := 2\ninstance : Inhabited Nat := ⟨two⟩\nend W\n")
SCRATCH = "import W.Core\n#check W.a\n"


def lab_tests():
    meta = [{"ws": "w-one", "kind": "research", "commission": "A001", "last_used_at": "2026-12-10T00:00:00Z"},
            {"ws": "rel-1", "kind": "release", "last_used_at": "2026-12-09T00:00:00Z"},
            {"ws": "gone", "kind": "research", "retired_at": "2026-12-01T00:00:00Z"}]
    files = {"w-one": {"README.md": "x", "W/Core.lean": CORE, "W/New.lean": NEW, "W/Locked.lean": "theorem x : True := trivial\n",
                       "CascadeLab/tests/T.lean": "def t := 1\n", ".lake/build/X.lean": "def x := 1\n",
                       "sources/old/Y.lean": "def y := 1\n", "notes/review.md": "private"},
             "rel-1": {"Cascade/Basic.lean": "def f := 1\n"}}
    fake = FakeLab(files, meta)
    lab = S.Lab(transport=fake, pause=lambda s: None, commission="CE-36", participant_id="actual-reader")
    for tool, body in (("file_write", {"workspace": "w-one", "path": "a", "content": "b"}), ("ws_retire", {"workspace": "w-one"}),
                       ("publish", {}), ("sync", {}), ("python", {}), ("sweep_mark", {}), ("ws_create", {}),
                       ("sweep_candidates", {}), ("sweep_candidates", {"state": "new"}), ("return_file", {"text": "t"})):
        try:
            lab.call(tool, body)
            check(False, f"refuses {tool} {body.get('state', '')}")
        except S.LabError:
            check(True, f"refuses {tool} {body.get('state', '')}")
    check(not fake.log, "a refused call never reaches the transport", fake.log)
    check(lab.call("return_file", {"text": "t"}, write=True) == {"filed": True}, "the return is the one write")
    check(fake.log[-1][1]["commission"] == "CE-36" and fake.log[-1][1]["participant_id"] == "actual-reader",
          "calls carry the commission's attribution")
    listing = S.list_workspaces(lab, page=2)
    check(listing["total"] == 3 and listing["live"] == 2 and [w["ws"] for w in listing["workspaces"]] ==
          ["w-one", "rel-1", "gone"], "the listing is paged to its end", listing)
    fake.fail_next = 2
    check(lab.call("file_list", {"workspace": "w-one", "path": "W"})[0]["name"] == "Core.lean",
          "a server error is retried")
    n = len(fake.log)
    try:
        lab.call("file_read", {"workspace": "w-one", "path": "W/None.lean"})
        check(False, "a refusal is raised")
    except S.LabError as e:
        check(e.status == 404 and len(fake.log) == n + 1, "a refusal is an answer and is not repeated")

    known = {S.blob_id(CORE.encode())}
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(4) as pool:
        out = pathlib.Path(tmp)
        fake.log.clear()
        S.sweep(lab, listing, known, out=out, log=lambda *a, **k: None)
        one = json.loads((out / "ws" / "w-one.json").read_text())
        rows = {r["path"]: r for r in one["lean"]}
        check(sorted(rows) == ["W/Core.lean", "W/Locked.lean", "W/New.lean"], "only research Lean is read", sorted(rows))
        check(set(one["skipped_dirs"]) == {"CascadeLab", ".lake", "sources"}, "excluded groups are not entered",
              one["skipped_dirs"])
        check(rows["W/Core.lean"]["state"] == "in_git" and rows["W/New.lean"]["state"] == "workspace_only" and
              rows["W/Locked.lean"]["state"] == "unreadable", "Git, workspace-only and unreadable are told apart", rows)
        check((out / "blobs" / f"{rows['W/New.lean']['sha256']}.lean").read_text() == NEW and
              len(list((out / "blobs").iterdir())) == 1, "only workspace-only text is kept")
        check(not any(t == "file_read" and not b["path"].endswith(".lean") for t, b in fake.log),
              "nothing but .lean files is read")
        rel = json.loads((out / "ws" / "rel-1.json").read_text())
        check(rel["state"] == "not_walked" and "lean" not in rel, "a release workspace is listed, not walked", rel)
        check(not (out / "ws" / "gone.json").exists() and not any(b.get("workspace") == "gone" for _, b in fake.log),
              "a retired workspace is not asked for files")
        fake.log.clear()
        check(S.sweep(lab, listing, known, out=out, log=lambda *a, **k: None) == 0 and not fake.log,
              "a second sweep reuses what was read")
    data = "theorem ü : True := trivial\n".encode()
    with tempfile.NamedTemporaryFile() as f:
        f.write(data); f.flush()
        real = subprocess.run(["git", "hash-object", f.name], capture_output=True, text=True).stdout.strip()
    check(S.blob_id(data) == real, "blob ids are Git's", (S.blob_id(data), real))


def declaration_tests():
    ds = S.declarations(NEW)
    names = [d["name"] for d in ds]
    check(names[:2] == ["W.b", "W.two"] and names[2].startswith("W.«instance "), "names carry the namespace", names)
    check(ds[0]["statement"] == "@[simp] theorem b (n : Nat) : n = n" and ds[0]["text"].endswith(":= by rfl"),
          "a theorem's statement stops at its proof", ds[0])
    check(ds[1]["statement"] == "def two : Nat := 2", "a definition's statement is its whole text")
    text = ("namespace A\nsection S\nvariable (n : Nat)\nprivate theorem t : True := trivial\nend S\nend A\n"
            "-- theorem ghost : False := sorry\n/- def ghost2 := 1 -/\ntheorem _root_.u : True := trivial\n"
            "open Nat in\ntheorem v : True := trivial\nmutual\ndef e : Nat → Bool\n  | 0 => true\n  | n+1 => o n\n"
            "def o : Nat → Bool\n  | 0 => false\n  | n+1 => e n\nend\nnamespace B\ndef w := \"-- not a comment\"\nend B\n")
    names = [d["name"] for d in S.declarations(text)]
    check(names == ["A.t", "u", "v", "e", "o", "B.w"], "sections, comments, mutual blocks and strings", names)
    check(S.declarations(text)[-1]["text"] == 'def w := "-- not a comment"', "a string is not a comment")

    base = "namespace N\ntheorem a : 1 = 1 := rfl\ndef d : Nat := 1\nend N\n"
    same = "namespace N\n-- a remark\ntheorem a : 1 = 1 :=\n  rfl\n\ndef d : Nat := 1\nend N\n"
    check(S.compare(base, same)["class"] == "identical", "comments and spacing do not make a version")
    check(S.compare(base, "import X\n" + base)["class"] == "identical_declarations", "an import is not a declaration")
    longer = base.replace("end N", "theorem b : 2 = 2 := rfl\nend N")
    r = S.compare(longer, base)
    check(r["class"] == "earlier" and r["only_in_chosen"] == ["N.b"], "a version the chosen file contains is earlier", r)
    r = S.compare(base, longer)
    check(r["class"] == "divergent" and r["shape"] == "superset" and r["only_in_other"] == ["N.b"],
          "a version with a declaration the chosen file lacks is divergent", r)
    r = S.compare(base, base.replace("theorem a : 1 = 1 := rfl", "theorem a : 1 = 1 := by decide"))
    check(r["class"] == "earlier" and r["proof_differs"] == ["N.a"], "another proof of one statement is not divergence", r)
    inst = "instance : Inhabited Nat := ⟨1⟩\n"
    r = S.compare(inst, inst.replace("⟨1⟩", "⟨2⟩"))
    check(r["class"] == "divergent" and len(r["statement_differs"]) == 1 and not r["only_in_other"],
          "an anonymous instance with other data is the same name with another statement", r)
    r = S.compare(longer, base.replace("def d : Nat := 1", "def d : Nat := 2"))
    check(r["class"] == "divergent" and r["shape"] == "both_sides" and r["statement_differs"] == ["N.d"],
          "another definition under one name is divergent", r)


def placing_tests():
    check(S.beside("Research/A/B.lean", "ws", "critic-a003") == "Research/A/B__ws_critic_a003.lean" and
          S.beside("X.lean", "alt", "lab/formal-x") == "X__alt_lab_formal_x.lean", "a second file's name")
    text, loose = S.rewrite_imports("import Mathlib\nimport Core\nimport Gone\n-- import Core\n", "research/W/New.lean",
                                    {"research/W/Core.lean", "research/W/New.lean", "research/W/Gone.lean"},
                                    lambda dep: "Research/W/Core.lean" if dep.endswith("Core.lean") else None)
    check(text == "import Mathlib\nimport Research.W.Core\nimport Gone\n-- import Core\n" and loose == ["Gone"],
          "a local import takes the file's one module name; an unplaced one is reported", (text, loose))
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        root, sw = tmp / "Successor", tmp / "sweep"
        (root / "Research" / "W").mkdir(parents=True)
        (root / "Research" / "W" / "Core.lean").write_text(CORE)
        (root / "Research" / "W" / "Old.lean").write_text("namespace W\ntheorem o : True := trivial\nend W\n")
        core_blob = S.blob_id(CORE.encode())
        pop = {"files": {"research/W/Core.lean": {"blob": core_blob, "alternates": []},
                         "research/W/Old.lean": {"blob": "0" * 40, "alternates": []}}}
        (tmp / "pop.json").write_text(json.dumps(pop))
        later = "namespace W\ntheorem o : True := trivial\ntheorem o2 : True := trivial\nend W\n"
        rival = NEW.replace("def two : Nat := 2", "def two : Nat := 3")
        subset = NEW.replace("def two : Nat := 2\ninstance : Inhabited Nat := ⟨two⟩\n", "")
        ws = {"w-one": {"research/W/Core.lean": CORE, "research/W/New.lean": NEW, "research/W/S.lean": SCRATCH,
                        "research/W/Old.lean": later, "A/Lift.lean": "def lift := 1\n", "A/Kept.lean": "def kept := 1\n"},
              "w-two": {"research/W/Core.lean": CORE, "research/W/New.lean": rival},
              "w-three": {"research/W/New.lean": subset},
              "eng-w": {"research/W/Audit.lean": "theorem audit : True := trivial\n",
                        "eng/Gen.lean": "def gen := 1\n"}}
        meta = [{"ws": "w-one", "commission": "A001", "last_used_at": "2026-12-11T00:00:00Z"},
                {"ws": "w-two", "commission": "A002", "last_used_at": "2026-12-10T00:00:00Z"},
                {"ws": "w-three", "commission": "A003", "last_used_at": "2026-12-12T00:00:00Z"},
                {"ws": "eng-w", "commission": "CE-04", "last_used_at": "2026-12-02T00:00:00Z"},
                {"ws": "w-late", "last_used_at": "2026-12-01T00:00:00Z"},
                {"ws": "gone", "retired_at": "2026-12-01T00:00:00Z", "commission": "A001"}]
        lab = S.Lab(transport=FakeLab(ws, meta), pause=lambda s: None)
        listing = S.list_workspaces(lab)
        lift, kept = S.blob_id(b"def lift := 1\n"), S.blob_id(b"def kept := 1\n")
        texts = {lift: "def lift := 1\n", kept: "def kept := 1\n"}
        S.sweep(lab, listing, {core_blob, lift, kept}, out=sw, only=["w-one", "w-two", "w-three", "eng-w"], log=lambda *a, **k: None)
        (sw / "workspaces.json").write_text(json.dumps(listing))
        doc = S.include(sweep_dir=sw, root=root, pop_path=tmp / "pop.json", out_path=tmp / "ws.json",
                        cards={"w-one\tresearch/W/New.lean": ["card0001"]},
                        paths_of={core_blob: {"research/W/Core.lean"}, lift: {"CascadeMemory/Inherited/A/Lift.lean"},
                                  kept: {"CascadeMemory/Inherited/A/Kept.lean"}},
                        roles={"CascadeMemory/Inherited/A/Kept.lean": "subject-k"}, read_blob=texts.get)
        by = {(e["workspace"], e["path"]): e for e in doc["files"]}
        new = by[("w-one", "research/W/New.lean")]
        check(new["successor"] == "Research/W/New.lean" and new["cited_by"] == ["card0001"] and
              (root / "Research/W/New.lean").read_text().startswith("import Research.W.Core\nimport Mathlib\n"),
              "a workspace-only file takes its path, with the directory moved and its import made canonical", new)
        check(by[("w-two", "research/W/New.lean")]["successor"] == "Research/W/New__ws_w_two.lean",
              "a divergent version in another workspace is placed beside it", by[("w-two", "research/W/New.lean")])
        check(by[("w-three", "research/W/New.lean")]["successor"] is None and
              "earlier" in by[("w-three", "research/W/New.lean")]["why_not_copied"],
              "an earlier version in another workspace is listed, not copied")
        check(by[("w-one", "research/W/S.lean")]["successor"] is None and
              by[("w-one", "research/W/S.lean")]["why_not_copied"].startswith("no declarations"),
              "scratch with no declarations is listed, not copied")
        old = by[("w-one", "research/W/Old.lean")]
        check(old["successor"] == "Research/W/Old__ws_w_one.lean" and old["against_tree"]["only_in_other"] == ["W.o2"] and
              (root / "Research/W/Old.lean").read_text().count("theorem") == 1,
              "a later workspace version of a tree file is added beside it; the tree's file is untouched", old)
        check(by[("w-one", "A/Lift.lean")]["successor"] == "A/Lift.lean" and
              by[("w-one", "A/Lift.lean")]["git_copies"] == ["CascadeMemory/Inherited/A/Lift.lean"],
              "bytes Git holds only in an excluded group are added, with the copy named")
        check(by[("w-one", "A/Kept.lean")]["successor"] is None and "subject-k" in by[("w-one", "A/Kept.lean")]["why_not_copied"],
              "a maintained subject's inherited source is not added twice")
        check(S.engineering({"ws": "eng-x", "commission": "CE-28"}) and S.engineering({"ws": "ce22-a"}) and
              S.engineering({"ws": "e2e-1"}) and not S.engineering({"ws": "critic-a003", "commission": "A003"}) and
              not S.engineering({"ws": "scratchpad"}), "an engineering workspace is told from a research one")
        check(S.scratch("R/Ping.lean", [{"kind": "theorem"}]) and S.scratch("R/P.lean", [{"kind": "example"}]) and
              S.scratch("R/P.lean", []) and not S.scratch("R/P.lean", [{"kind": "example"}, {"kind": "def"}]),
              "scratch is told from a file with a named declaration")
        c = doc["counts"]
        check(by[("eng-w", "research/W/Audit.lean")]["successor"] == "Research/W/Audit.lean" and
              by[("eng-w", "eng/Gen.lean")]["successor"] is None and
              by[("eng-w", "eng/Gen.lean")]["why_not_copied"].startswith("engineering workspace (CE-04)"),
              "an engineering workspace's file is taken only beside research Lean the population holds")
        check((c["examined"], c["not_reached"], c["added_to_tree"], c["not_copied"]) == (4, 1, 5, 4) and
              doc["not_reached"] == ["w-late"] and doc["retired"]["count"] == 1, "the counts say what was not reached", c)
        check(doc["workspaces"]["w-one"]["in_population"] == 1 and doc["workspaces"]["w-one"]["workspace_only"] == 3 and
              doc["workspaces"]["w-one"]["in_git_elsewhere"] == 2, "each workspace's files are accounted for",
              doc["workspaces"]["w-one"])
        again = S.include(sweep_dir=sw, root=root, pop_path=tmp / "pop.json", out_path=tmp / "ws.json",
                          paths_of={core_blob: {"research/W/Core.lean"}, lift: {"CascadeMemory/Inherited/A/Lift.lean"},
                                    kept: {"CascadeMemory/Inherited/A/Kept.lean"}},
                          roles={"CascadeMemory/Inherited/A/Kept.lean": "subject-k"}, read_blob=texts.get)
        check([e["successor"] for e in again["files"]] == [e["successor"] for e in doc["files"]],
              "a rerun places every file where it was")
        user = "import W.New\nnamespace W\ntheorem uses : True := trivial\nend W\n"
        ws["w-three"]["research/W/User.lean"] = user
        (sw / "ws" / "w-three.json").unlink()
        S.sweep(lab, listing, {core_blob, lift, kept}, out=sw, only=["w-three"], log=lambda *a, **k: None)
        common = dict(sweep_dir=sw, root=root, pop_path=tmp / "pop.json", out_path=tmp / "ws2.json", read_blob=texts.get,
                      paths_of={core_blob: {"research/W/Core.lean"}}, roles={})
        d1 = {(e["workspace"], e["path"]): e for e in S.include(**common)["files"]}
        check((root / d1[("w-three", "research/W/User.lean")]["successor"]).read_text().startswith("import Research.W.New\n")
              and d1[("w-three", "research/W/User.lean")]["imports_other_version"],
              "an import of a covered earlier copy goes to the covering file, and is recorded as another version")


if __name__ == "__main__":
    lab_tests()
    declaration_tests()
    placing_tests()
    print(f"\n{P} passed, {F} failed")
    sys.exit(1 if F else 0)
