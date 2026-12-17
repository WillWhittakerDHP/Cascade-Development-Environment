"""Release effects and the version policy, read-only (names stage, CE-35, design §13).

Everything here is an assessment from files at the pin. A judgment about a gap is written once, below, beside the
exact text it rests on; on every run each premise is looked up again, so a gap whose premise has gone is reported
as `re-examine`, and one whose file cannot be read as `unresolved`, never as still standing."""
import json
import pathlib
import re

import names_scan as S
import names_table as T

RUNBOOK, AGENT = T.RUNBOOK, T.AGENT
MEMPY = "CascadeMemory/memory.py"
MEMREADME = "CascadeMemory/README.md"
ENGINEERING = "ENGINEERING.md"
WORKFLOW = ".github/workflows/memory.yml"
SUBJECTS_MD = ".claude/specialists/SUBJECTS.md"
FACTS_LEAN = "CascadeMemory/tools/Facts.lean.in"
MAINTAINED = "CascadeServer/gateway/cascade_gateway/maintained.py"
CARDS = "CascadeMemory/subjects/cards.json"
JOB = "CascadeServer/sbin/cascade-job"
PHASE_C = "GUIDANCE/PHASE_C.md"
SKILL_C = ".claude/skills/phase-c-consolidator/SKILL.md"
VERSIONS_PY = "scripts/cascade_versions.py"
CORPUS_WORDS = r"CascadeMemory|memory\.py|maintained (?:subject|account)|subject revision|cards\.json|facts\.json"


class Files:
    """Texts of the tree, read once, with line lookup."""

    def __init__(self, tree):
        self.tree, self._t = tree, {}
        self._paths = set(tree.paths())

    def has(self, path):
        return path in self._paths

    def text(self, path):
        if path not in self._t:
            self._t[path] = S.text_of(self.tree.read(path))[0] if path in self._paths else None
        return self._t[path]

    def find(self, path, rx):
        """(line, excerpt) of the first match, None if no match, or False if the file cannot be read."""
        text = self.text(path)
        if text is None:
            return False
        m = re.search(rx, text, re.M)
        if not m:
            return None
        return text.count("\n", 0, m.start()) + 1, S._excerpt(text, m.start(), m.end())

    def count(self, path, rx):
        text = self.text(path)
        return None if text is None else len(re.findall(rx, text, re.M))

    def json(self, path):
        text = self.text(path)
        if text is None:
            return None
        try:
            return json.loads(text)
        except ValueError:
            return None


def probe(files, pid, path, rx, expect="present", says=""):
    """One premise: `rx` is present in (or absent from) `path`. holds is None when the file cannot be read."""
    hit = files.find(path, rx)
    r = {"id": pid, "path": path, "expect": expect, "says": says}
    if hit is False:
        r.update(holds=None, found=None)
    elif hit is None:
        r.update(holds=expect == "absent", found=False)
    else:
        r.update(holds=expect == "present", found=True, line=hit[0], excerpt=hit[1])
    return r


def probe_any(files, pid, paths, rx, expect="absent", says=""):
    """A premise over several files: absent from all of them (or present in one)."""
    rs = [probe(files, pid, p, rx, expect, says) for p in paths]
    if any(r["holds"] is None for r in rs):
        return dict(rs[0], path=", ".join(paths), holds=None, found=None)
    hit = next((r for r in rs if r["found"]), None)
    if hit:
        return dict(hit, holds=expect == "present")
    return dict(rs[0], path=", ".join(paths), holds=expect == "absent", found=False)


def status_of(premises):
    if any(p["holds"] is None for p in premises):
        return "unresolved"
    return "stands" if all(p["holds"] for p in premises) else "re-examine"


def premise_grounds(premises):
    return {p["id"]: {"holds": p["holds"], "text": " ".join((p.get("excerpt") or "").split())} for p in premises}


def premise_evidence(premises, pin):
    ev = []
    for p in premises:
        if p["holds"] is None:
            ev.append({"what": p["says"] + " (not read: the file is missing at this pin)", "source": f"{p['path']} @ {pin}"})
        elif p["found"]:
            ev.append({"what": p["says"] if p["expect"] == "present" else p["says"] + " (premise no longer holds: found)",
                       "source": f"{p['path']}:{p['line']} @ {pin}", "excerpt": p["excerpt"]})
        else:
            ev.append({"what": p["says"] + (" (searched: no match)" if p["expect"] == "absent" else " (premise no longer holds: not found)"),
                       "source": f"{p['path']} @ {pin}"})
    return ev


# ------------------------------------------------------------------------------------------------- registry

def registry(files):
    """What VERSIONS.json says now. Returns None when it cannot be read."""
    v = files.json("VERSIONS.json")
    if not isinstance(v, dict):
        return None
    c = v.get("cascade") or {}
    active = c.get("active_release")
    rel = (c.get("releases") or {}).get(active) or {}
    build = rel.get("ordinary_build")
    b = (c.get("builds") or {}).get(build) or {}
    src = (v.get("foundations") or {}).get(rel.get("source")) or {}
    reg = {
        "schema": v.get("schema"), "active_release": active, "release_status": rel.get("status"),
        "release_tag": rel.get("tag"), "release_repository": rel.get("repository"), "source": rel.get("source"),
        "source_commit": src.get("source_commit"),
        "foundation_tag": ((src.get("runtime") or {}).get("release") or {}).get("tag"),
        "native_manifest_sha256": src.get("native_manifest_sha256"),
        "ordinary_build": build, "build_status": b.get("status"), "toolchain": b.get("toolchain"),
        "mathlib_tag": b.get("mathlib_tag"),
        "lab_version": (v.get("lab") or {}).get("version"), "lab_path": (v.get("lab") or {}).get("path"),
        "runtime_version": (v.get("runtime") or {}).get("version"), "runtime_path": (v.get("runtime") or {}).get("path"),
        "runtime_default_lean": (v.get("runtime") or {}).get("lean_version"),
        "transition": c.get("transition"),
        "releases": {k: {"status": r.get("status"), "source": r.get("source"), "tag": r.get("tag"),
                         "ordinary_build": r.get("ordinary_build"), "builds": r.get("builds")}
                     for k, r in sorted((c.get("releases") or {}).items())},
        "builds": {k: x.get("status") for k, x in sorted((c.get("builds") or {}).items())},
        "foundations": sorted(v.get("foundations") or {}),
        "foundation_runtime_keys": sorted({k for f in (v.get("foundations") or {}).values()
                                           for k in (f.get("runtime") or {})}),
        "tags": sorted({t for f in (v.get("foundations") or {}).values()
                        for t in [((f.get("runtime") or {}).get("release") or {}).get("tag")] if t}
                       | {r.get("tag") for r in (c.get("releases") or {}).values() if r.get("tag")}),
    }
    lab_file = files.text((reg["lab_path"] or "CascadeLab") + "/VERSION")
    reg["lab_version_file"] = lab_file.strip() if lab_file is not None else None
    m = re.search(r"LIVE_DOCS\s*=\s*\[([^\]]*)\]", files.text(VERSIONS_PY) or "")
    reg["live_docs"] = re.findall(r"[\"']([^\"']+)[\"']", m.group(1)) if m else None
    return reg


def version_names(reg):
    """Name rows for the version strings and registry keys, so the one scan counts who states each."""
    rows = []

    def lit(nid, label, value, tail=r"(?![\w.])", head=r"(?<![\w.+-])"):
        if value:
            rows.append((nid, "release", f"{label}: {value}", head + re.escape(str(value)) + tail, ""))
    if reg:
        lit("ver.release", "Cascade release", reg["active_release"], tail=r"(?![\w.]|\+|-rc)")
        lit("ver.build", "ordinary build", reg["ordinary_build"])
        lit("ver.tag", "Cascade tag", reg["release_tag"], head=r"(?<![\w.-])")
        lit("ver.foundation-tag", "foundation bundle tag", reg["foundation_tag"], head=r"(?<![\w.])")
        lit("ver.source-commit", "release source commit", reg["source_commit"], head=r"(?<![0-9a-f])", tail=r"(?![0-9a-f])")
        lit("ver.lab", "Lab version", reg["lab_version"])
        lit("ver.runtime", "runtime version", reg["runtime_version"])
        if reg.get("toolchain"):
            lit("ver.toolchain", "toolchain of the ordinary build", str(reg["toolchain"]).replace("lean", ""))
    rows += [("ver.key-active", "release", "active_release (registry pointer)", r"\bactive_release\b", ""),
             ("ver.key-build", "release", "ordinary_build (registry pointer)", r"\bordinary_build\b", ""),
             ("ver.key-transition", "release", "cascade.transition (open release move)", r"\btransition\b", ""),
             ("ver.registry-file", "release", "VERSIONS.json (the registry file)", r"\bVERSIONS\.json\b", "")]
    return rows


def unsynced(scan_names, reg):
    """Live files that state the release or the ordinary build by hand: not the registry, not a doc that
    --sync-docs rewrites, not generated, not history. A release move has to find each of them."""
    synced = set(reg.get("live_docs") or []) | {"VERSIONS.json"}
    out = {}
    for nid in ("ver.release", "ver.build", "ver.tag", "ver.foundation-tag"):
        for (cat, standing), cell in (scan_names.get(nid) or {}).items():
            if standing != "live" or cat == "path":
                continue
            for f in cell.files:
                if f not in synced:
                    out.setdefault(f, set()).add(nid)
    return {f: sorted(v) for f, v in sorted(out.items())}


# ------------------------------------------------------------------------------------------- public surface

def adopted_roots(files):
    m = re.search(r"^ADOPTED_ROOTS\s*=\s*\{([^}]*)\}", files.text(MEMPY) or "", re.M)
    return sorted(re.findall(r"[\"'](\w+)[\"']", m.group(1))) if m else None


def lean_imports(text):
    return [m.group(1) for m in re.finditer(r"^import[ \t]+([\w.]+)", text or "", re.M)]


def foundation_facts(found):
    """What the adopted foundation's own files say is public, and its import graph. `found` is a directory
    holding NATIVE/LEAN (read-only), or None."""
    if not found:
        return None
    lean = pathlib.Path(found) / "NATIVE" / "LEAN"
    if not lean.is_dir():
        return None
    out = {"dir": pathlib.Path(found).name, "libs": [], "entry_line": None}
    lake = lean / "lakefile.toml"
    if lake.is_file():
        text = lake.read_text(encoding="utf-8", errors="replace")
        for block in re.split(r"^\[\[", text, flags=re.M)[1:]:
            kind = block.split("]]", 1)[0]
            name = re.search(r'^name\s*=\s*"([^"]+)"', block, re.M)
            roots = re.search(r"^roots\s*=\s*\[([^\]]*)\]", block, re.M)
            globs = re.search(r"^globs\s*=\s*\[([^\]]*)\]", block, re.M)
            if kind == "lean_lib" and name:
                out["libs"].append({"name": name.group(1),
                                    "roots": re.findall(r'"([^"]+)"', roots.group(1)) if roots else [],
                                    "globs": re.findall(r'"([^"]+)"', globs.group(1)) if globs else []})
        for i, line in enumerate(text.split("\n"), 1):
            if "public entry" in line:
                out["entry_line"] = (i, " ".join(line.split()))
                break
    graph = {}
    for p in sorted(lean.rglob("*.lean")):
        rel = p.relative_to(lean)
        if ".lake" in rel.parts:
            continue
        graph[".".join(rel.with_suffix("").parts)] = lean_imports(p.read_text(encoding="utf-8", errors="replace"))
    out["modules"] = len(graph)

    def closure(roots):
        seen, todo = set(), [r for r in roots if r in graph]
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += [i for i in graph[m] if i in graph]
        return seen
    out["graph"] = graph
    out["closure"] = closure
    out["bench"] = (pathlib.Path(found) / "NATIVE" / "BENCH").is_dir()
    return out


def public_surface(files, tree, found, reg, map_dir=None):
    roots = adopted_roots(files)
    rset = set(roots or [])
    out = {"adopted_roots": roots, "imports": {}, "decls": {}, "subjects": {}, "recovers": {}, "unknown": []}
    # 1. what the corpus Lean imports from the adopted release
    for p in tree.paths():
        if p.startswith(("CascadeMemory/Corpus/", "CascadeMemory/bridges/", "CascadeMemory/Inherited/")) and p.endswith(".lean"):
            text = files.text(p)
            for imp in lean_imports(text):
                if imp.split(".")[0] in rset:
                    out["imports"].setdefault(imp, []).append(p)
            if p.startswith("CascadeMemory/Corpus/"):
                for m in re.finditer(r"recovers:\s+(\S+)\s+@\s+(\S+)", text or ""):
                    kind = m.group(2).split(":")[0] if ":" in m.group(2) else "other"
                    key = m.group(2) if kind == "adopted" else kind
                    out["recovers"][key] = out["recovers"].get(key, 0) + 1
    # 2. the adopted declarations the subjects' facts refer to
    for p in tree.paths():
        m = re.fullmatch(r"CascadeMemory/subjects/([^/]+)/facts\.json", p)
        if not m:
            continue
        facts = files.json(p)
        if not isinstance(facts, dict):
            out["unknown"].append({"what": p, "why": "facts.json could not be parsed"})
            continue
        names = [d for d in facts.get("decls", []) if d.get("origin") == "outside"
                 and str(d.get("module", "")).split(".")[0] in rset]
        out["subjects"][m.group(1)] = {"release": facts.get("release"), "build": facts.get("build"),
                                       "digest": facts.get("digest"), "adopted_decls": len(names),
                                       "subject_decls": sum(1 for d in facts.get("decls", []) if d.get("origin") == "subject")}
        for d in names:
            out["decls"].setdefault(d["module"], set()).add(d["name"])
    out["decls"] = {k: sorted(v) for k, v in sorted(out["decls"].items())}
    out["imports"] = {k: sorted(v) for k, v in sorted(out["imports"].items())}
    # 3. other consumers that name adopted declarations
    name_rx = re.compile(r"(?<![\w./])(?:" + "|".join(map(re.escape, roots or ["Cascade"])) + r")\.[A-Z]\w*(?:\.[\w']+)*")
    fixtures = "CascadeServer/tests/deps_check.py"
    out["fixtures"] = sorted(set(name_rx.findall(files.text(fixtures) or ""))) if files.has(fixtures) else None
    snap = f"CascadeLab/contracts/snapshots/{reg['ordinary_build']}.json" if reg and reg.get("ordinary_build") else None
    contract = files.json(snap) if snap and files.has(snap) else None
    if isinstance(contract, dict):
        cited = sorted({d for c in (contract.get("cites") or {}).values() for d in c.get("declarations", [])})
        out["contracts"] = {"path": snap, "release_declarations": len(contract.get("declarations") or {}),
                            "release_modules": len(contract.get("modules") or {}),
                            "instruments": len(contract.get("cites") or {}), "cited_declarations": len(cited),
                            "lab": contract.get("lab")}
    else:
        out["contracts"] = None
    out["lessons"] = []
    for p in tree.paths():
        if p.startswith("Lessons/") and p.endswith("lesson.json"):
            j = files.json(p) or {}
            out["lessons"].append((p, (j.get("teaches") or {}).get("foundation")))
    by_top = {}
    for p in tree.paths():
        if S.excluded(p) or p.startswith("CascadeMemory/") or S.classify(p)[1] != "live":
            continue
        text = files.text(p) if p.endswith((".py", ".md", ".json", ".lean", ".sh", ".yml", ".js", ".html")) else None
        found_names = set(name_rx.findall(text)) if text else ()
        if found_names:
            top = p.split("/")[0] if "/" in p else "(top level)"
            row = by_top.setdefault(top, [set(), 0])
            row[0] |= found_names
            row[1] += 1
    out["other_live"] = {k: {"names": len(v[0]), "files": v[1]} for k, v in sorted(by_top.items())}
    # 4. what the foundation itself declares
    f = foundation_facts(found)
    if f is None:
        out["foundation"] = None
        out["unknown"].append({"what": "the adopted foundation's Lean tree", "why": "not present in this session "
                               "(pass --foundation DIR); the declared public entry and its import closure are unread"})
    else:
        lib_roots = sorted({r for lib in f["libs"] for r in lib["roots"]})
        public = [r for r in lib_roots if r.endswith(".Public")] or lib_roots[:1]
        cl_public, cl_roots = f["closure"](public), f["closure"](lib_roots)
        used = sorted(set(out["imports"]) | set(out["decls"]))
        out["foundation"] = {
            "dir": f["dir"], "modules": f["modules"], "libs": f["libs"], "entry_line": f["entry_line"],
            "public_roots": public, "library_roots": lib_roots, "closure_public": len(cl_public),
            "closure_roots": len(cl_roots),
            "outside_public": sorted(set(f["graph"]) - cl_public)[:400],
            "used": {m: {"exists": m in f["graph"], "in_public": m in cl_public, "in_roots": m in cl_roots} for m in used},
            "roots_agree": sorted({g.split(".")[0] for lib in f["libs"] for g in lib["globs"] + lib["roots"] + [lib["name"]]}
                                  & rset) == sorted(rset & {g.split(".")[0] for lib in f["libs"]
                                                            for g in lib["globs"] + lib["roots"] + [lib["name"]]}),
            "bench": f["bench"],
        }
        globs = {g.split(".")[0] for lib in f["libs"] for g in lib["globs"] + lib["roots"]}
        out["foundation"]["roots_in_lakefile_not_in_tool"] = sorted(globs - rset)
        out["foundation"]["roots_in_tool_not_in_lakefile"] = sorted(rset - globs)
        del out["foundation"]["roots_agree"]
    # 5. population-wide dependents, from the objects stage when it has run
    out["objects"] = None
    if map_dir is not None and (pathlib.Path(map_dir) / "objects.json").is_file():
        out["objects"] = str(pathlib.Path(map_dir) / "objects.json")
    return out


# ------------------------------------------------------------------------------- the runbook and the corpus

ROUTINES = [
    # (request, runbook routine, what already reaches the maintained corpus, what is missing)
    ("TRIAL", "1",
     "A registry pull request changes VERSIONS.json, which starts memory.yml; it elaborates every subject, but on "
     "the release that is active, not on the pair under trial.",
     "The corpus is not elaborated on the trial build, so a compatibility report says nothing about it."),
    ("CANDIDATE", "2",
     "The evidence compares every declaration of the candidate with its base.",
     "No evidence item lists the corpus statements that refer to a changed adopted declaration, though each "
     "subject's facts.json holds those references."),
    ("FOLLOW-THROUGH", "3",
     "The pointer pull request changes VERSIONS.json, so memory.yml re-elaborates every subject on the new "
     "release and compares the declarations with the committed facts.",
     "No follow-through item names the maintained subjects: their facts, views, reviews, recoveries and card "
     "index are in none of the lists, and `cascade.transition.open` has no kind for them."),
    ("PORT", "3a",
     "A workspace holding a revision is found like any stale workspace, examined, preserved and backed up.",
     "Nothing says a workspace may hold an open subject revision, or what migrating one must check."),
    ("DEPLOY", "4",
     "Any deploy checks the repository out, so the card index at that commit goes live.",
     "The step table has no row for CascadeMemory, so nothing tells a deployer that a subject change is live "
     "after any step, or that it needs none."),
    ("DRILL", "5",
     "Subjects are repository files; workspaces, where revisions live, are in the server's backup.",
     "Not examined further: nothing in the files shows a drill restoring a workspace that holds a revision."),
    ("WATCH", "6", "Nothing needed: it ends at Routine 1.", ""),
    ("RECONCILE", "7",
     "It compares registry, server, branches and foundations.",
     "It does not compare each subject's facts (release, build) or the served card index with the registry."),
]


def routines(files):
    text = files.text(RUNBOOK)
    if text is None:
        return None
    heads = [(m.group(1), m.start(), text.count("\n", 0, m.start()) + 1)
             for m in re.finditer(r"^## Routine (\w+):", text, re.M)]
    ends = [m.start() for m in re.finditer(r"^## ", text, re.M)] + [len(text)]
    rows = []
    for request, num, covers, missing in ROUTINES:
        h = next((x for x in heads if x[0] == num), None)
        if h is None:
            rows.append({"request": request, "routine": num, "line": None, "mentions": None, "covers": covers, "missing": missing})
            continue
        end = min(e for e in ends if e > h[1])
        section = text[h[1]:end]
        rows.append({"request": request, "routine": num, "line": h[2], "lines": section.count("\n"),
                     "mentions": len(re.findall(CORPUS_WORDS, section)), "covers": covers, "missing": missing})
    return rows


def gaps(files):
    """The five supports §13 asks about, each with its premises looked up afresh."""
    P = lambda *a, **k: probe(files, *a, **k)
    not_named = probe_any(files, "runbook-does-not-name-the-corpus", [RUNBOOK, AGENT], CORPUS_WORDS, "absent",
                          "Neither the runbook nor the Migration Assistant names CascadeMemory, memory.py, maintained "
                          "subjects, a subject revision, cards.json or facts.json")
    out = []
    out.append({
        "id": "revision-across-release", "title": "A subject revision open across a release move",
        "premises": [
            not_named,
            P("base-release-recorded", MEMPY, r'"base": \{"commit": commit, "dirty": dirty, "release": release\}',
              says="A revision records the release that was active when it began"),
            P("base-release-never-read", MEMPY, r'base"\]\["release"\]|base"\]\.get\("release"\)|base\.get\("release"\)|\["release"\] !=',
              "absent", "Nothing reads that recorded release again: no status, enactment or close compares it with the active one"),
            P("one-revision", MEMREADME, r"One revision is open in a tree at a time", says="One revision is open in a tree at a time"),
            P("active-commission-left", RUNBOOK, r"\*\*Commission still active:\*\*",
              says="Routine 3a leaves a workspace alone while its commission is active"),
            P("corpus-stays", SUBJECTS_MD, r"The corpus stays on the adopted release",
              says="Specialists are told the corpus stays on the adopted release"),
        ],
        "consequence": "A revision begun on one release and enacted after a move carries facts and a base from the "
                       "old release into main: its status then mixes what the revision changed with what the release "
                       "changed, passages settled before the move stop the enactment once facts are regenerated, "
                       "and nothing tells the lead or the Migration Assistant that the two releases differ.",
        "smallest": "memory.py `revision status` prints the recorded base release beside the registry's active "
                    "release and says when they differ (the field is already stored); the runbook gains one "
                    "follow-through item, maintained subjects, and one sentence in Routine 3a: a workspace holding "
                    "CascadeMemory/revisions/ is read with `memory.py revision status --json` and returned to its "
                    "lead, never ported."})
    out.append({
        "id": "passages-evidence-reviews", "title": "Unsettled passages, evidence and reviews outrun by a changed definition",
        "premises": [
            not_named,
            P("outrun-exists", MEMPY, r'else "current" if self\.version\(s\) == r\.get\("digest"\) else "outrun"',
              says="A review is reported outrun when its passage's version differs from the one it examined"),
            P("version-follows-meaning", MEMPY, r'parts \+= \[n \+ ":" \+ self\.meaning\.get\(n, "absent"\) for n in v\]',
              says="A passage's version follows the meaning of the statements in it, adopted ones included"),
            P("body-is-term-hash", FACTS_LEAN, r"\.defnInfo d => some d\.value\.hash",
              says="A definition's body enters the facts as a hash of its elaborated term"),
            P("records-only", RUNBOOK, r"\*\*Research memory\.\*\* Records carry `version_flag`",
              says="The runbook's research-memory follow-through re-checks records only"),
            P("changes-exists", MEMREADME, r"memory\.py changes \w+ --against REV",
              says="A comparison of statements, definitions and changed meanings against an earlier state exists"),
            P("verify-ignores-labels", MEMPY, r'if new\["digest"\] == old\.get\("digest"\) and new\["sources"\] == old\.get\("sources"\):',
              says="Verification compares declarations and sources, not the release and build written in facts.json"),
        ],
        "consequence": "After a move a review reads as outrun only once someone regenerates the facts, and then "
                       "without saying whether the passage was edited or the release changed a definition under it; "
                       "committed facts can keep the old release and build while verification passes; whether a "
                       "toolchain-only move changes the body hashes, and so outruns reviews with no change of "
                       "meaning, cannot be told from the files.",
        "smallest": "One follow-through item: keep each subject's facts.json from before the move, regenerate on the "
                    "new ordinary build, run `memory.py changes SUBJECT --against` the kept facts, and list for the "
                    "lead the reviews outrun and the statements whose meaning changed; `verify` also compares the "
                    "release and build in facts.json with the registry."})
    out.append({
        "id": "recoveries-inherited-pins", "title": "Recoveries checked against inherited pins",
        "premises": [
            not_named,
            P("inherited-unchanged", MEMREADME, r"Inherited/<commission>/\*\.lean\s+unchanged copies of inherited files",
              says="Inherited files are unchanged copies, kept so recoveries can be checked against them"),
            P("recovery-check", MEMREADME, r"example : SameStatement \(@new\) \(@Inherited\.name\) := trivial",
              says="A recovery is a Lean check that the new and the inherited statement are the same type"),
            P("bridge-reads-commit", MEMPY, r'\["git", "-C", ROOT, "show", f"\{sha\}:\{f\}"\]',
              says="A bridge is checked against inherited files read from their commit, at their original paths"),
            P("bridge-not-in-ci", WORKFLOW, r"\bbridge\b", "absent", "The memory workflow never runs a bridge"),
            P("library-bridges-only", RUNBOOK, r"\*\*Library bridges\.\*\*",
              says="The only bridges the runbook's follow-through names are the Library's"),
        ],
        "consequence": "An inherited copy that stops elaborating on a new release cannot be ported without ceasing "
                       "to be the unchanged copy its recovery is checked against; a recovery pinned to an adopted "
                       "release by name is re-checked against the new release's statement under the old label; "
                       "corpus bridges are re-run by no routine and no workflow.",
        "smallest": "State the rule in the runbook's sweep: inherited files are sweep modules; one that fails on the "
                    "new build is listed and never edited, and its recovery is shown as checked on the earlier "
                    "build. `memory.py verify` runs a subject's declared bridges; an `adopted:` pin is moved only "
                    "with a recorded comparison of the two statements."})
    out.append({
        "id": "cards-json-deployed-commit", "title": "cards.json served at the deployed commit",
        "premises": [
            not_named,
            P("index-path", MAINTAINED, r'INDEX = "CascadeMemory/subjects/cards\.json"',
              says="The server reads the card index from its repository checkout"),
            P("live-with-any-deploy", ENGINEERING, r"\*\*The card index goes live with any deploy",
              says="The card index goes live with any deploy"),
            P("pointer-deploy", RUNBOOK, r"\*\*Deploy\*\* the merged commit with steps 50 52 55 60 67",
              says="Routine 3 deploys the pointer commit"),
            P("index-has-no-release", CARDS, r'"(?:release|build)"\s*:', "absent",
              "The card index carries no release or build"),
        ],
        "consequence": "Deploying the pointer commit makes whatever card index is on main live for every reader of "
                       "research_get and research_on, whether or not the subjects it points to were verified on the "
                       "new release; the maintained field names the index commit but no release, so a reader "
                       "cannot tell.",
        "smallest": "`memory.py build all` writes each subject's release and build from its facts into cards.json "
                    "and the gateway passes them through beside index_commit; the pointer pull request lists "
                    "maintained subjects in `cascade.transition.open` until they are verified on the new release."})
    out.append({
        "id": "workspaces-pinned-build", "title": "Workspaces pinned to a build",
        "premises": [
            not_named,
            P("pinned-at-creation", ENGINEERING, r"\*\*Workspaces pin their build at creation\.\*\*",
              says="Workspaces pin their build at creation"),
            P("branch-resumed", RUNBOOK, r"an existing branch is resumed",
              says="Routine 3a migrates by resuming the old branch on the ordinary build"),
            P("build-from-job", MEMPY, r'"build": args\.build or os\.environ\.get\("CASCADE_BUILD_ID"\)',
              says="facts.json takes its build from the job that generates it"),
            P("release-from-tree", MEMPY, r'release = \(versions\.get\("cascade"\) or \{\}\)\.get\("active_release"\)',
              says="facts.json takes its release from the VERSIONS.json in the workspace's own tree"),
            P("job-sets-build", JOB, r'"--setenv", "CASCADE_BUILD_ID", ident\["build_id"\]',
              says="A server job is given the workspace's build"),
            P("digest-comparison", MEMREADME, r"The same sources on the same release give the same digest",
              says="Facts digests are how a cloud session and a workspace are compared"),
        ],
        "consequence": "A subject workspace pinned to the old build goes on producing facts for the old release; "
                       "migrated onto its resumed branch it keeps that branch's older registry, so regenerated "
                       "facts take their release from a stale VERSIONS.json and their build from the job: the two "
                       "can disagree, and the digest no longer compares with a session on main.",
        "smallest": "Routine 3a, Migrate: for a workspace that changed CascadeMemory/, bring the current "
                    "VERSIONS.json across first, then run `memory.py verify all` there, not only `lean_check`, and "
                    "record the facts digest before and after; `memory.py facts` refuses when the tree's active "
                    "release is not the release of the build it runs on."})
    for g in out:
        g["status"] = status_of(g["premises"])
    return out


def gap_extras(files, surface):
    """Counts that size the gaps: subjects, reviews, recoveries by pin, bridges, inherited files."""
    n = {"subjects": 0, "reviews": 0, "bridges": 0, "inherited_files": 0, "corpus_files": 0}
    for p in files.tree.paths():
        if re.fullmatch(r"CascadeMemory/subjects/[^/]+/subject\.json", p):
            n["subjects"] += 1
            n["bridges"] += len((files.json(p) or {}).get("bridges", []))
        elif re.fullmatch(r"CascadeMemory/subjects/[^/]+/reviews\.json", p):
            n["reviews"] += len((files.json(p) or {}).get("reviews", []))
        elif p.startswith("CascadeMemory/Inherited/") and p.endswith(".lean"):
            n["inherited_files"] += 1
        elif p.startswith("CascadeMemory/Corpus/") and p.endswith(".lean"):
            n["corpus_files"] += 1
    cards = files.json(CARDS)
    n["cards"] = len(cards.get("cards", {})) if isinstance(cards, dict) else 0
    n["recoveries"] = sum(surface["recovers"].values())
    n["recoveries_adopted_pin"] = sum(v for k, v in surface["recovers"].items() if k.startswith("adopted:"))
    return n


# ----------------------------------------------------------------------------- Phase C and a recommendation

def presentation(files):
    """§13's proposed decision rule, element by element: what Phase C has today and what it lacks."""
    P = lambda *a, **k: probe(files, *a, **k)
    PA = lambda pid, rx, says: probe_any(files, pid, [PHASE_C, SKILL_C], rx, "absent", says)
    rows = [
        {"element": "A comparison generated from the corpus and the adopted sources",
         "has": [P("commitments", PHASE_C, r"keeps it, rewords it, moves it, changes its meaning or drops it",
                   says="A revision's status says, for each earlier commitment, whether the replacement keeps, rewords, moves, changes or drops it"),
                 P("probe-receipt", PHASE_C, r"keeps, beside its receipt, the patch from the release tag to the tree it built",
                   says="A probe's release check keeps the patch from the release tag beside its receipt")],
         "lacks": "The commitments are compared with the revision's own base, an earlier state of the corpus, not "
                  "with the adopted release; no step sets a subject's statements beside the adopted statements "
                  "they would replace or extend."},
        {"element": "What can be inferred or reused afterwards",
         "has": [P("impact", MEMREADME, r"memory\.py impact \w+ \w+\s+what falls and what stands if this goes",
                   says="`memory.py impact` lists what falls and what stands if a statement goes, in every subject")],
         "lacks": "Nothing states the gain: which questions the release could answer after adoption that it cannot now."},
        {"element": "Any lost statement or changed hypothesis",
         "has": [P("changes", MEMREADME, r"statements, definitions, and statements\s+that read the same and now mean something else",
                   says="`memory.py changes` reports changed statements, definitions and changed meanings")],
         "lacks": "It compares corpus with corpus. Against the adopted release the only comparison is the Migration "
                  "Assistant's, made after a candidate exists."},
        {"element": "Affected callers",
         "has": [P("used-by", SKILL_C, r'trace_dependencies\(name, direction="used_by", experimental=true\)',
                   says="Before changing an inherited declaration the lead asks what uses it, experimental Lean included")],
         "lacks": "The answer is per declaration and stays in a card or a note; there is no list for the whole "
                  "difference, and maintained subjects' own references (facts.json) are not part of that question."},
        {"element": "Work needed to port them",
         "has": [P("broken-callers", PHASE_C, r"what changed, which callers are broken, what each needs",
                   says="Broken callers are written down where they matter, with what each needs")],
         "lacks": "No total is brought to Will: the count and kind of ports (unchanged, mechanical, a question of meaning)."},
        {"element": "Keep in research, group with other ready changes, or propose a release now",
         "has": [P("adoption-owner", PHASE_C, r"Adoption is the Owner's", says="Adoption is the Owner's")],
         "lacks": "Phase C has no return for the recommendation itself.",
         "absent": [PA("no-recommendation", r"(?i)release recommendation|recommend",
                       "Neither Phase C page uses the words release recommendation or recommend")]},
        {"element": "Patch, minor or breaking, against a decided public surface",
         "has": [P("versioning-table", RUNBOOK, r"\| Compatible extension or new capability \| Minor \|",
                   says="The runbook carries Cascade's versioning table")],
         "lacks": "Phase C guidance never classes a difference, and no file says which names are the public surface.",
         "absent": [PA("no-bump-class", r"(?i)\bminor\b|\bmajor\b|\bbreaking\b|public (?:surface|interface)",
                       "Neither Phase C page mentions minor, major, breaking, or a public surface or interface")]},
    ]
    for r in rows:
        r["premises"] = r["has"] + r.get("absent", [])
    return rows
