#!/usr/bin/env python3
"""Recovery map, names stage (CE-35, design §13): the environment's names, who consumes each, and what a release
move would meet in the maintained corpus.

    python3 CascadeMemory/recovery/names.py [--snapshot COMMIT] [--out DIR]
                                            [--rev REV] [--atlas REF|none] [--design REF|none] [--foundation DIR|none]

Read-only and deterministic. It reads the blobs of one repository commit (default HEAD; uncommitted edits never
enter), the tree of the branch `atlas` and the design on `design/mathematical-memory` if those refs are already
fetched, and the adopted foundation's Lean tree if this session holds it. Each of those is an input with its pin in
names.json. It fetches nothing, renames nothing and edits no guidance: it writes names.json and findings/names.jsonl
under the map directory of the snapshot (or, while no snapshot exists, under map/_repo-<commit>/).

The scan leaves out CascadeMemory/recovery/ itself, which names every spelling by construction.

What reopens a decision. A finding's grounds hold which spellings are in use and which kinds of consumer each has,
never the counts: one more mention in a file that already used the name changes `reach`, not the grounds. A new
spelling, a name reaching a new kind of consumer, a premise of a release gap that no longer reads as it did, or a
changed registry value does change them."""
import argparse
import collections
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common                                   # noqa: E402
import names_release as R                       # noqa: E402
import names_scan as S                          # noqa: E402
import names_table as T                         # noqa: E402

STAGE = "names"
GAP_REACH = {"revision-across-release": ("subjects", "corpus_files"),
             "passages-evidence-reviews": ("subjects", "reviews", "adopted_decls"),
             "recoveries-inherited-pins": ("recoveries", "recoveries_adopted_pin", "inherited_files", "bridges"),
             "cards-json-deployed-commit": ("subjects", "cards"),
             "workspaces-pinned-build": ("subjects", "corpus_files")}


class _Blank(dict):
    def __missing__(self, key):
        return "an unmeasured number of"


def _link(loc, pin, atlas_pin):
    path, line, _ = loc
    if path.startswith("atlas:"):
        return {"file": path[6:] + (f":{line}" if line else ""), "pin": atlas_pin or "atlas"}
    return {"file": path + (f":{line}" if line else ""), "pin": pin}


def _src(loc, pin, atlas_pin):
    path, line, _ = loc
    if path.startswith("atlas:"):
        return f"{path[6:]}{':' + str(line) if line else ''} @ atlas {atlas_pin or ''}".strip()
    return f"{path}{':' + str(line) if line else ''} @ {pin}"


def design_section(text):
    """§13 of the design, or None."""
    m = re.search(r"^## 13\. .*?(?=^## \d+\. |\Z)", text or "", re.M | re.S)
    return m.group(0) if m else None


def build(tree, atlas=None, design_text=None, design_pin=None, foundation=None, records=None, map_dir=None,
          snapshot=None):
    """The stage's document and findings for one tree. Everything else is an optional input; an absent one is
    reported as unread, and what it would have shown stays unknown."""
    pin = tree.pin()
    atlas_pin = atlas.pin() if atlas is not None else None
    files = R.Files(tree)
    reg = R.registry(files)
    tools = S.discover_tools(tree)
    families = S.tool_families(tools)
    names = list(T.NAMES) + S.tool_names(families) + R.version_names(reg)
    spec = {n[0]: n for n in names}
    scan = S.scan(tree, names, atlas=atlas)
    summ = {nid: S.name_summary(cells) for nid, cells in scan["names"].items()}
    unknowns, measures, tables, findings = [], [], [], []

    def live_files(nids, edit_only=True):
        out = set()
        for nid in nids:
            for (cat, standing), cell in scan["names"][nid].items():
                if standing == "live" and not (edit_only and cat == "path"):
                    out |= cell.files
        return out

    def locs_of(nid, standings=("live",), k=2):
        out = []
        cells = scan["names"][nid]
        for key in sorted(cells, key=lambda c: (c[0] == "path", c[0] in T.SOFT, -cells[c].n, c)):
            if key[1] in standings:
                for loc in cells[key].locs[:1]:
                    out.append((key[0], loc))
        return out[:k]

    # ----------------------------------------------------------------------------------- inputs and their pins
    inputs = {"repository": pin, "atlas": atlas_pin or "unread", "design": design_pin or "unread",
              "foundation": pathlib.Path(foundation).name if foundation else "unread",
              "registry": common.text_digest(files.text("VERSIONS.json") or "") if files.has("VERSIONS.json") else "unread",
              "records": "unread" if records is None else common.digest(sorted(r.get("id", "") + ":" + str(r.get("revision", "")) for r in records))}
    if atlas is None:
        unknowns.append({"what": "the tree of branch atlas", "why": "the ref is not fetched here; its paths and lessons are uncounted", "count": 1})
    sec13 = design_section(design_text)
    if sec13 is None:
        unknowns.append({"what": "design §13 at its branch", "why": "the design ref is not fetched here; the table's citations of §13 were not re-checked", "count": 1})
    else:
        inputs["design_section_13"] = common.text_digest(sec13)
        gone = [w for w in ("CascadeDev", "MemoryDeck", "Laboratory", "ToolBox", "Bench", "Library", "Atlas", "Lessons")
                if w not in sec13]
        if gone:
            unknowns.append({"what": "working names the table cites that §13 no longer contains: " + ", ".join(gone),
                             "why": "the design changed after the table was written", "count": len(gone)})
    if scan["files"]["unread"]:
        for why, n in sorted(scan["files"]["unread"].items()):
            unknowns.append({"what": f"files not scanned for text ({why}); their paths are counted", "why": why, "count": n})
    for path, why in getattr(tree, "skipped", []):
        unknowns.append({"what": path, "why": f"not a file in the commit ({why})", "count": 1})

    # ------------------------------------------------------------------------------- records, if a snapshot
    record_hits = {}
    if records is not None:
        rxs = [(n[0], re.compile(n[3])) for n in names if "i" not in n[4]]
        for r in records:
            if str(r.get("read", "ok")) != "ok":
                continue
            text = "\n".join([str(r.get("title") or ""), str(r.get("body") or ""), common.canon(r.get("citations") or [])])
            for nid, rx in rxs:
                if rx.search(text):
                    row = record_hits.setdefault(nid, [0, 0])
                    row[0 if r.get("current", True) else 1] += 1
        unread = sum(1 for r in records if str(r.get("read", "ok")) != "ok")
        if unread:
            unknowns.append({"what": "records whose text was not read at the snapshot", "why": "unread in records.jsonl", "count": unread})
    else:
        unknowns.append({"what": "research records that cite each name or path", "why": "no snapshot of research memory to read (pull has not run)", "count": None})

    # ---------------------------------------------------------------------------------------- name tables
    by_ref = collections.defaultdict(list)
    for n in names:
        by_ref[n[1]].append(n[0])
    name_rows, consumer_rows = [], []
    for nid, ref, label, _rx, flags in sorted(names):
        s = summ[nid]
        cards = record_hits.get(nid)
        name_rows.append([nid, ref, label, "proposed" if "p" in flags else "subset" if "s" in flags else "word" if "i" in flags else "name",
                          s["hard"], s["soft"], s["generated"], s["immutable"], s["paths"], s["live_files"],
                          "" if cards is None else cards[0]])
        for (cat, standing), cell in sorted(scan["names"][nid].items()):
            consumer_rows.append([nid, cat, standing, cell.n, len(cell.files),
                                  _link(cell.locs[0], pin, atlas_pin) if cell.locs else ""])
    tables.append({"id": "names", "title": "Every name looked for, by standing of its consumers",
                   "columns": ["name", "referent", "spelling", "kind", "live: breaks if missed", "live: prose", "generated",
                               "immutable", "paths", "live files to edit", "current records citing it"],
                   "rows": name_rows,
                   "note": "live: breaks if missed = identifiers, imports, paths, services, CI, registry, hooks, tests; "
                           "live: prose = guidance, agents, docs, lessons; generated = rewritten by a tool; immutable = "
                           "receipts, history, pinned sources, which keep the spelling and must stay resolvable. A "
                           "subset row is counted inside another name; a word row cannot be told apart by sense."})
    tables.append({"id": "consumers", "title": "Consumers of each name by category",
                   "columns": ["name", "consumer category", "standing", "occurrences", "files", "first location"],
                   "rows": consumer_rows, "note": "lean:import and python:import are import lines; path counts tracked paths with the spelling in a component."})

    # -------------------------------------------------------------------------------------- numbers for options
    def total(ref, field, skip="sp"):
        return sum(summ[n][field] for n in by_ref[ref] if not set(spec[n][4]) & set(skip))
    num = _Blank()
    num.update(
        store_live=total("research-store", "live"), store_files=len(live_files([n for n in by_ref["research-store"] if not set(spec[n][4]) & set("sp")])),
        research_tools=len(families.get("research", [])),
        maint_paths=summ["maint.cascadememory"]["paths"], maint_imports=summ["maint.lean-modules"]["imports"],
        maint_generated=summ["maint.lean-modules"]["generated"],
        deck_live=summ["deck.word"]["live"], memorydeck=summ["store.memorydeck"]["live"] + summ["store.memorydeck"]["immutable"],
        atlas_tools=len(families.get("atlas", [])), lessons_live=sum(summ[n]["live"] for n in ("site.lessons-dir", "site.service", "site.module")),
        titles="; ".join(sorted({t for _, t in scan["titles"] if "Lab" not in t and "memory" not in t
                                 and not re.fullmatch(r"__\w+__", t)})) or "none found",
        lab_soft=total("laboratory", "soft", "spi"), lab_hard=total("laboratory", "hard", "spi"),
        lab_files=len(live_files([n for n in by_ref["laboratory"] if not set(spec[n][4]) & set("spi")])),
        lab_paths=summ["lab.cascadelab"]["paths"], lab_immutable=total("laboratory", "immutable", "spi"),
        toybox_live=summ["lab.toybox"]["live"],
        bench_taken=summ["lab.bench"]["live"] + summ["lab.bench"]["immutable"] + summ["lab.bench"]["generated"],
        slug_live=summ["env.slug"]["live"] + summ["env.slug-lower"]["live"], slug_files=len(live_files(["env.slug", "env.slug-lower"])),
        slug_immutable=summ["env.slug"]["immutable"] + summ["env.slug-lower"]["immutable"],
        rt_hard=sum(summ[n]["hard"] for n in ("rt.cascaderuntime", "rt.command", "rt.python", "rt.lock", "rt.fetch")),
        rt_files=len(live_files(["rt.cascaderuntime", "rt.command", "rt.python", "rt.lock", "rt.fetch"])),
        lib_prefix=summ["lib.cascadelibrary"]["live"])

    def options(group):
        d = T.DECISIONS[group]
        return [{"option": o, "cost": c.format_map(num)} for o, c in d["options"]]

    dec_rows = []
    for group, d in sorted(T.DECISIONS.items()):
        for o in options(group):
            dec_rows.append([group, "first deliverable" if d["first"] else "", d["question"], o["option"], o["cost"], d["waiting"]])
    tables.append({"id": "decisions", "title": "The decisions these findings feed, with what each option costs",
                   "columns": ["group", "§13", "question", "option", "what it costs", "consequence of waiting"],
                   "rows": dec_rows, "note": "Options and costs are written in names_table.DECISIONS; the numbers are this run's."})

    # ------------------------------------------------------------------------------- env-name, one per referent
    ref_rows = []
    for ref in T.REFERENTS:
        rid = ref["id"]
        nids = sorted(by_ref[rid])
        used = [n for n in nids if summ[n]["files"] or summ[n]["paths"]]
        counted = [n for n in used if not set(spec[n][4]) & set("spi")]
        words = [spec[n][2] for n in used if "i" in spec[n][4]]
        live = sum(summ[n]["live"] for n in counted)
        hard = sum(summ[n]["hard"] for n in counted)
        gen = sum(summ[n]["generated"] for n in counted)
        imm = sum(summ[n]["immutable"] for n in counted)
        paths = sum(summ[n]["paths"] for n in counted)
        files_live = len(live_files(counted))
        proposed_taken = [spec[n][2] for n in used if "p" in spec[n][4]]
        ref_rows.append([rid, ref["working"], len(counted), hard, live - hard, gen, imm, paths, files_live, ref["group"]])
        if not nids:
            continue
        top = sorted(counted, key=lambda n: (-summ[n]["live"], n))[:4]
        said = "; ".join(f"{spec[n][2]} {summ[n]['live']} live" for n in top) or "none found in the tree"
        grounds = {"referent": rid, "design": ref["design"],
                   "names": {n: {"spelling": spec[n][2], "proposed": "p" in spec[n][4],
                                 "consumers": sorted(k for k, v in summ[n]["categories"].items() if v)} for n in used}}
        evidence = []
        for n in sorted(used, key=lambda n: (-summ[n]["hard"], -summ[n]["live"], n))[:6]:
            for cat, loc in locs_of(n, k=2):
                evidence.append({"what": f"{spec[n][2]}: {cat}", "source": _src(loc, pin, atlas_pin), "excerpt": loc[2]})
        for n in sorted(used, key=lambda n: (-summ[n]["immutable"], n))[:2]:
            for cat, loc in locs_of(n, standings=("immutable",), k=1):
                evidence.append({"what": f"{spec[n][2]}: {cat}, kept as written", "source": _src(loc, pin, atlas_pin), "excerpt": loc[2]})
        if rid == "site":
            for where, title in scan["titles"]:
                evidence.append({"what": "page title a reader sees", "source": f"{where.replace('atlas:', '')} @ {atlas_pin if where.startswith('atlas:') else pin}", "excerpt": title})
        reach = {"names": len(counted), "occurrences_live": live, "breaks_if_missed": hard, "files": files_live,
                 "paths": paths, "generated": gen, "immutable": imm}
        cards = sum(record_hits.get(n, [0, 0])[0] for n in counted) if records is not None else None
        if cards is not None:
            reach["cards"] = cards
        f = common.finding(
            STAGE, "env-name", "naming", [common.member("name", "referent:" + rid, pin, ref["title"])], grounds,
            f"{ref['title']}: {len(counted)} spellings in use ({said}); renaming all of them together would edit "
            f"{files_live} live files and move {paths} tracked paths; {imm} occurrences in receipts, history and "
            f"pinned sources would keep the present spelling"
            + (f"; not counted, because the scan cannot tell their sense: {', '.join(words)}" if words else "")
            + (f"; proposed spelling already present: {', '.join(proposed_taken)}" if proposed_taken else "") + ".",
            evidence, work="owner", group=ref["group"], reach=reach,
            at_risk=(f"{imm} occurrences in receipts, history and pinned sources cannot be rewritten and must still "
                     f"resolve after a rename; {hard} live occurrences are identifiers, imports, paths, services, CI, "
                     f"registry or tests, each of which breaks if one is missed.") if imm or hard else None)
        f["options"] = options(ref["group"])
        f["question"] = T.DECISIONS[ref["group"]]["question"]
        f["waiting"] = T.DECISIONS[ref["group"]]["waiting"]
        findings.append(f)
    tables.append({"id": "referents", "title": "The §13 referents and what a coordinated rename of each would touch",
                   "columns": ["referent", "§13 working name", "spellings in use", "live: breaks if missed", "live: prose",
                               "generated", "immutable", "paths", "live files to edit", "decision"],
                   "rows": ref_rows, "note": "Subset rows and proposed names are left out of the totals. Paths are tracked paths with a spelling in a component."})

    # --------------------------------------------------------------------------------------- collisions
    col_rows, established = [], 0
    for c in T.COLLISIONS:
        senses = []
        for i, (label, _rx, _where, cite) in enumerate(c["senses"]):
            cell = scan["senses"][(c["word"], i)]
            n = cell["hard"].n + cell["live"].n + cell["other"].n
            n_live = cell["hard"].n + cell["live"].n
            locs = (cell["hard"].locs + cell["live"].locs + cell["other"].locs)[:2]
            role = "context" if cite.startswith("context:") else "proposed" if cite else "sense"
            s = {"label": label, "n": n, "live": n_live, "role": role, "cite": cite, "locs": locs,
                 "files": len(cell["hard"].files | cell["live"].files | cell["other"].files)}
            if role == "proposed":
                # the proposal is evidence only as far as §13 still says it: looked for again when the design is read
                m = re.search(T.PROPOSED[c["word"]], sec13) if sec13 is not None and c["word"] in T.PROPOSED else None
                s["in_design"] = None if sec13 is None or c["word"] not in T.PROPOSED else bool(m)
                s["design_excerpt"] = S._excerpt(sec13, m.start(), m.end()) if m else None
                if s["in_design"] is False:
                    unknowns.append({"what": f"the proposed sense of {c['word']}: {label}",
                                     "why": "§13 as read at its pin no longer has the words the table cites; the proposal is not counted",
                                     "count": 1})
            senses.append(s)
            col_rows.append([c["word"], label, role if role != "proposed" or s["in_design"] is not False else "proposal not found in §13",
                             n, n_live, s["files"], _link(locs[0], pin, atlas_pin) if locs else (cite or "")])
        found = [s for s in senses if s["role"] == "sense" and s["n"]]
        proposed = [s for s in senses if s["role"] == "proposed" and s["in_design"] is not False]
        taken = [s for s in proposed if s["n"]]                 # the proposed spelling is already in the tree
        things = found + proposed
        if len(things) < 2 or not (found or taken):
            continue
        established += 1
        evidence = []
        for s in senses:
            note = "" if s["role"] == "sense" else " (context, not a sense of the word)" if s["role"] == "context" else ""
            for loc in s["locs"]:
                evidence.append({"what": s["label"] + note, "source": _src(loc, pin, atlas_pin), "excerpt": loc[2]})
            if s["role"] == "proposed" and s["in_design"] is not False:
                e = {"what": s["label"] + (f" (already {s['n']} uses in the tree)" if s["n"] else " (not in the tree)")
                             + ("" if s["in_design"] else "; §13 was not read here, so the proposal is cited from the table"),
                     "source": s["cite"] + (f" @ {design_pin}" if s["in_design"] else "")}
                if s["design_excerpt"]:
                    e["excerpt"] = s["design_excerpt"]
                evidence.append(e)
        if c["word"].startswith("Research"):
            p = R.probe(files, "case-collision", R.MEMREADME, r"`Research/` and `RESEARCH/` are one directory on a Mac",
                        says="The maintained tree moved because Research/ and RESEARCH/ are one directory on a Mac")
            if p["holds"]:
                evidence.append({"what": p["says"], "source": f"{p['path']}:{p['line']} @ {pin}", "excerpt": p["excerpt"]})
        if c["word"] == "Lab" and tools:
            other = sum(len(v) for k, v in families.items() if k != "lab")
            evidence.append({"what": f"The connector named for the Lab registers {len(tools)} tools; one of them, `lab`, runs "
                                     f"the package and {other} do other things ({', '.join(sorted(k for k in families if k != 'lab')[:12])} …)",
                             "source": f"{tools.get('lab') or sorted(tools.values())[0]} @ {pin}"})
        two = [s for s in found if s["locs"]][:2]
        f = common.finding(
            STAGE, "name-collision", "naming", [common.member("name", "word:" + c["word"], pin, c["word"])],
            {"word": c["word"], "senses": {s["label"]: {"found": bool(s["n"]), "live": bool(s["live"]), "role": s["role"],
                                                        "proposed": (s["cite"] if s["role"] == "proposed" and s["in_design"] is not False else None)}
                                           for s in senses}},
            f"{c['word']} names {len(things)} different things: "
            + "; ".join(f"{s['label']} ({s['live']} live uses)" if s["role"] == "sense" else
                        f"{s['label']} (proposed in §13" + (f", and already {s['n']} uses in the tree)" if s["n"] else ", not in the tree)")
                        for s in things) + ".",
            evidence, work="owner", group=c["group"],
            reach={"senses": len(found), "proposed": len(proposed), "occurrences_live": sum(s["live"] for s in things),
                   "occurrences": sum(s["n"] for s in things), "files": sum(s["files"] for s in things),
                   "context_occurrences": sum(s["n"] for s in senses if s["role"] == "context")},
            at_risk="A rename that settles one sense and keeps the word leaves the others under it; an instruction that "
                    "says the word without a qualifier then points at the wrong thing.",
            example=(f"{two[0]['label']}: “{two[0]['locs'][0][2]}” ({_src(two[0]['locs'][0], pin, atlas_pin)}) — "
                     f"{two[1]['label']}: “{two[1]['locs'][0][2]}” ({_src(two[1]['locs'][0], pin, atlas_pin)})") if len(two) == 2 else None)
        f["question"] = c["question"]
        findings.append(f)
    tables.append({"id": "collisions", "title": "Words examined for naming more than one thing",
                   "columns": ["word", "sense", "counts as", "occurrences", "live", "files", "first location or citation"],
                   "rows": col_rows, "note": "A collision is reported as a finding only on evidence of two senses: two found in the tree, or one found and one that §13 proposes. A context row is evidence and is never counted as a sense."})

    # -------------------------------------------------------------------------- discovered tokens and tools
    tok_rows, unassigned = [], []
    covered = {}
    for tok, (n, fs, live, kind) in sorted(scan["tokens"].items()):
        ref = S.assign(tok)
        tok_rows.append([tok, kind, n, len(fs), live, ref or "unassigned"])
        if ref is None:
            unassigned.append((tok, n))
        covered[ref or "unassigned"] = covered.get(ref or "unassigned", 0) + 1
    tables.append({"id": "discovered", "title": "Every token shaped like an environment name, as found",
                   "columns": ["token", "shape", "occurrences", "files", "outside history", "referent"],
                   "rows": tok_rows, "note": "Found by shape (Cascade + capital, cascade- or cascade_ + word, Cascade-Word, hosts), not from the table of names. Unassigned tokens fit no prefix rule: many are Lean or test identifiers, none is dropped."})
    if unassigned:
        unknowns.append({"what": "discovered tokens no rule assigns to a referent: " + ", ".join(t for t, _ in sorted(unassigned, key=lambda x: (-x[1], x[0]))[:25]),
                         "why": "not classified: see table `discovered`", "count": len(unassigned)})
    tables.append({"id": "tools", "title": "MCP tools the gateway registers, by family",
                   "columns": ["family", "tools", "referent", "names"],
                   "rows": [[fam, len(v), ("laboratory" if fam == "lab" else "server" if fam == "lab_" else T.TOOL_FAMILY_REFERENT.get(fam, "outside-13")),
                             ", ".join(v)] for fam, v in sorted(families.items())],
                   "note": "From @….tool registrations under CascadeServer/gateway/."})
    tables.append({"id": "site-titles", "title": "Titles a reader of the site and its pages sees",
                   "columns": ["title", "where"], "rows": [[t, w] for w, t in scan["titles"]],
                   "note": "Literal <title> elements of live pages and templates; test files are left out, and a __NAME__ title is a template filled in when the page is made."})

    # ============================================================================================ release
    surface = R.public_surface(files, tree, foundation, reg, map_dir)
    unknowns += [dict(u, count=1) for u in surface["unknown"]]
    gaps = R.gaps(files)
    extras = R.gap_extras(files, surface)
    extras["adopted_decls"] = sum(len(v) for v in surface["decls"].values())
    routines = R.routines(files)
    pres = R.presentation(files)

    # ---- what the registry says, and who states each version by hand
    if reg is None:
        unknowns.append({"what": "VERSIONS.json", "why": "missing or unparsable at this pin: no version finding is made", "count": 1})
    else:
        rows, ev = [], []
        for nid, what, value, extra in (
                ("ver.release", "Cascade release (cascade.active_release)", reg["active_release"],
                 f"{reg['release_status']}; tag {reg['release_tag']} in {reg['release_repository']}; source {reg['source']}"),
                ("ver.build", "ordinary build", reg["ordinary_build"], f"{reg['build_status']}; {reg['toolchain']}, Mathlib {reg['mathlib_tag']}"),
                ("ver.lab", "Lab (lab.version)", reg["lab_version"], f"{reg['lab_path']}/VERSION says {reg['lab_version_file']}"),
                ("ver.runtime", "runtime (runtime.version)", reg["runtime_version"], f"path {reg['runtime_path']}; default Lean {reg['runtime_default_lean']}"),
                ("ver.foundation-tag", "foundation bundle tag", reg["foundation_tag"], "published release assets"),
                ("ver.tag", "Cascade tag", reg["release_tag"], ""),
                ("ver.source-commit", "release source commit", reg["source_commit"], ""),
                ("ver.toolchain", "toolchain number", str(reg["toolchain"] or "").replace("lean", ""), "")):
            s = summ.get(nid)
            if s is None:
                continue
            rows.append([what, value, extra, s["hard"], s["soft"], s["generated"], s["immutable"], s["live_files"]])
            for cat, loc in locs_of(nid, k=2):
                ev.append({"what": f"{what} {value}: {cat}", "source": _src(loc, pin, atlas_pin), "excerpt": loc[2]})
        for nid in ("ver.key-active", "ver.key-build", "ver.registry-file"):
            s = summ[nid]
            rows.append([spec[nid][2], "", "who reads the registry", s["hard"], s["soft"], s["generated"], s["immutable"], s["live_files"]])
        tables.append({"id": "registry", "title": "What the registry says now, and where each version string is stated",
                       "columns": ["identity", "value", "registry says", "live: breaks if missed", "live: prose", "generated", "immutable", "live files"],
                       "rows": rows, "note": "Counts are of the literal string; an unrelated use of the same digits is possible, so read them as an upper bound."})
        f = common.finding(
            STAGE, "version-registry", "release", [common.member("file", "VERSIONS.json", pin, "the registry")],
            {"active_release": reg["active_release"], "ordinary_build": reg["ordinary_build"], "release_status": reg["release_status"],
             "lab_version": reg["lab_version"], "runtime_version": reg["runtime_version"], "transition_open": reg["transition"] is not None,
             "releases": reg["releases"], "builds": reg["builds"]},
            f"The registry records Cascade {reg['active_release']} ({reg['release_status']}, ordinary build {reg['ordinary_build']}, "
            f"{reg['build_status']}), Lab {reg['lab_version']} and runtime {reg['runtime_version']}; "
            + ("a release move is open." if reg["transition"] else "no release move is open.")
            + " Three separate counters, of which only the first names mathematics.",
            ev[:10], work="owner", group="release:version-policy",
            reach={"releases": len(reg["releases"]), "builds": len(reg["builds"]), "foundations": len(reg["foundations"]),
                   "files": summ["ver.registry-file"]["live_files"]},
            at_risk="Relabelling a registered release or build to catch up with later research would break every pinned "
                    "receipt and lock that names it.")
        f["options"] = options("release:version-policy")
        f["question"] = T.DECISIONS["release:version-policy"]["question"]
        findings.append(f)
        hand = R.unsynced(scan["names"], reg)
        tables.append({"id": "hand-kept-pins", "title": "Live files that state the release, build or tags by hand",
                       "columns": ["file", "category", "states"],
                       "rows": [[{"file": p, "pin": pin}, S.classify(p)[0] if not p.startswith("atlas:") else "atlas-branch", ", ".join(v)] for p, v in hand.items()],
                       "note": f"Outside VERSIONS.json and the docs `cascade_versions.py --sync-docs` rewrites ({', '.join(reg.get('live_docs') or []) or 'none read'}), and outside generated files and history."})
        if hand:
            known = R.probe(files, "known-places", T.RUNBOOK, r"\*\*Pins outside `VERSIONS\.json`\.\*\*",
                            says="The runbook lists the known places and finds the rest with a grep")
            bycat = collections.Counter(S.classify(p)[0] if not p.startswith("atlas:") else "atlas-branch" for p in hand)
            findings.append(common.finding(
                STAGE, "hand-kept-pins", "release", [common.member("name", "release:hand-kept-pins", pin)],
                {"files": sorted(hand), "release": reg["active_release"], "build": reg["ordinary_build"]},
                f"{len(hand)} live files state Cascade {reg['active_release']}, its build or its tags by hand, outside the registry "
                f"and the synced docs ({', '.join(f'{k} {v}' for k, v in sorted(bycat.items()))}); a release move has to find "
                "each, and the count is an upper bound because the literal string is what is counted.",
                [{"what": ", ".join(v), "source": f"{p} @ {pin}"} for p, v in list(hand.items())[:12]]
                + R.premise_evidence([known], pin),
                work="mechanical", group="release:migration-support",
                reach={"files": len(hand), "atlas_branch": sum(1 for p in hand if p.startswith("atlas:"))},
                at_risk="A file missed in a move goes on naming the superseded release as current."))

    # ---- the public mathematical surface
    used_mods = sorted(set(surface["imports"]) | set(surface["decls"]))
    n_decls = sum(len(v) for v in surface["decls"].values())
    fnd = surface["foundation"]
    sp_rows = []
    for m in used_mods:
        u = (fnd or {}).get("used", {}).get(m)
        sp_rows.append([m, len(surface["decls"].get(m, [])), len(surface["imports"].get(m, [])),
                        "unread" if u is None else "yes" if u["in_public"] else "no",
                        "unread" if u is None else "yes" if u["exists"] else "no"])
    tables.append({"id": "public-surface", "title": "Adopted modules the maintained corpus depends on",
                   "columns": ["adopted module", "declarations the subjects' facts refer to", "corpus files importing it",
                               "inside the declared public entry's closure", "exists in the foundation read"],
                   "rows": sp_rows,
                   "note": "Population-wide dependents of adopted names: " + (f"see {surface['objects']}" if surface["objects"] else "see objects stage (objects.json is not in the map directory yet).")})
    if surface["objects"] is None:
        unknowns.append({"what": "population-wide dependents of adopted names", "why": "the objects stage has not written objects.json in this map directory", "count": None})
    ev = []
    p_roots = R.probe(files, "adopted-roots", R.MEMPY, r"^ADOPTED_ROOTS = \{[^}]*\}", says="The tool's own list of adopted module roots")
    p_every = R.probe(files, "every-declaration", T.AGENT, r"For every declaration in the release, compare the statement before and after",
                      says="The Migration Assistant compares every declaration of the release")
    ev += R.premise_evidence([p_roots, p_every], pin)
    if fnd and fnd["entry_line"]:
        ev.append({"what": "The foundation's lakefile names a public entry", "source": f"foundation {fnd['dir']}: NATIVE/LEAN/lakefile.toml:{fnd['entry_line'][0]}",
                   "excerpt": fnd["entry_line"][1][:180]})
    for sid, sj in sorted(surface["subjects"].items()):
        ev.append({"what": f"Subject {sid}: {sj['adopted_decls']} adopted declarations referred to by {sj['subject_decls']} of its own, on {sj['build']}",
                   "source": f"CascadeMemory/subjects/{sid}/facts.json @ {pin}"})
    if surface["fixtures"] is not None:
        ev.append({"what": f"The e2e dependency fixtures name {len(surface['fixtures'])} adopted declarations", "source": f"CascadeServer/tests/deps_check.py @ {pin}"})
    if surface["contracts"]:
        k = surface["contracts"]
        ev.append({"what": f"{k['instruments']} instruments cite {k['cited_declarations']} declarations; the release has {k['release_declarations']} in {k['release_modules']} modules ({k['lab']})",
                   "source": f"{k['path']} @ {pin}"})
    for path, fid in surface["lessons"]:
        ev.append({"what": f"A lesson teaches foundation {fid}", "source": f"{path} @ {pin}"})
    inside = None if fnd is None else sum(1 for m in used_mods if fnd["used"][m]["in_public"])
    grounds = {"release": reg["active_release"] if reg else None, "adopted_roots": surface["adopted_roots"],
               "modules_used": used_mods, "recovers_pins": sorted(surface["recovers"]),
               "public_roots": fnd and fnd["public_roots"], "library_roots": fnd and fnd["library_roots"],
               "used_outside_public": fnd and sorted(m for m in used_mods if not fnd["used"][m]["in_public"]),
               "roots_tool_only": fnd and fnd["roots_in_tool_not_in_lakefile"], "roots_lakefile_only": fnd and fnd["roots_in_lakefile_not_in_tool"],
               "premises": R.premise_grounds([p_roots, p_every])}
    f = common.finding(
        STAGE, "public-surface", "release", [common.member("name", "release:public-surface", pin)], grounds,
        f"The maintained corpus refers to {n_decls} adopted declarations in {len(used_mods)} modules"
        + (f" of Cascade {reg['active_release']}" if reg else "")
        + (f"; the foundation names {', '.join(fnd['public_roots'])} as its public entry, whose imports reach {fnd['closure_public']} of {fnd['modules']} modules, "
           f"{inside} of the {len(used_mods)} the corpus uses among them" if fnd else "; the foundation's own declaration of a public entry was not read")
        + "; no file says which names a release promises to keep.",
        ev, work="owner", group="release:public-interface",
        reach={"decls": n_decls, "modules": len(used_mods), "subjects": len(surface["subjects"]),
               "callers": len(surface["fixtures"] or []) + ((surface["contracts"] or {}).get("cited_declarations") or 0),
               "release_declarations": (surface["contracts"] or {}).get("release_declarations")},
        at_risk="Take the surface too narrowly and a statement the corpus stands on can change in a patch; take it as "
                "every declaration and renaming a helper is a breaking release.")
    f["options"] = options("release:public-interface")
    f["question"] = T.DECISIONS["release:public-interface"]["question"]
    f["waiting"] = T.DECISIONS["release:public-interface"]["waiting"]
    findings.append(f)
    tables.append({"id": "public-surface-consumers", "title": "Who else names adopted declarations (live files outside CascadeMemory)",
                   "columns": ["top-level directory", "distinct adopted names", "files"],
                   "rows": [[k, v["names"], v["files"]] for k, v in surface["other_live"].items()],
                   "note": "Names with an adopted module root, as memory.py lists the roots. Prose can mention a name without depending on it."})

    # ---- the Migration Assistant, the runbook and the corpus
    if routines is None:
        unknowns.append({"what": T.RUNBOOK, "why": "missing at this pin: the routines were not examined", "count": 1})
    else:
        tables.append({"id": "routines", "title": "The Migration Assistant's routines against the maintained corpus",
                       "columns": ["request", "runbook routine", "at", "lines", "mentions of the corpus", "what already reaches it", "what is missing"],
                       "rows": [[r["request"], r["routine"], {"file": f"{T.RUNBOOK}:{r['line']}", "pin": pin} if r["line"] else "not found",
                                 r.get("lines", ""), "" if r["mentions"] is None else r["mentions"], r["covers"], r["missing"]] for r in routines],
                       "note": "Mentions are of CascadeMemory, memory.py, maintained subjects or accounts, a subject revision, cards.json or facts.json within the routine's section."})
        implicit = [R.probe(files, "workflow-on-registry", R.WORKFLOW, r"^\s*- 'VERSIONS\.json'", says="A change to VERSIONS.json starts the memory workflow"),
                    R.probe(files, "registry-means-every-subject", R.MEMPY, r'every = bool\(changed & \{f"\{rel\}/tools/Facts\.lean\.in", "VERSIONS\.json"\}\)',
                            says="A changed registry makes verification elaborate every subject"),
                    gaps[0]["premises"][0]]
        found_r = [r for r in routines if r["line"]]
        findings.append(common.finding(
            STAGE, "runbook-coverage", "release", [common.member("file", T.RUNBOOK, pin), common.member("file", T.AGENT, pin)],
            {"routines": {r["request"]: {"found": bool(r["line"]), "mentions": r["mentions"]} for r in routines},
             "premises": R.premise_grounds(implicit)},
            f"Of the Migration Assistant's {len(routines)} routines, {sum(1 for r in found_r if r['mentions'])} name the maintained corpus; "
            "what reaches it does so by a side door: a registry change starts the memory workflow, which elaborates every "
            "subject on the release that is active after the change.",
            R.premise_evidence(implicit, pin)
            + [{"what": f"{r['request']} (Routine {r['routine']}): {r['missing'] or r['covers']}", "source": f"{T.RUNBOOK}:{r['line']} @ {pin}"} for r in found_r],
            work="owner", group="release:migration-support",
            reach={"routines": len(routines), "subjects": extras["subjects"], "reviews": extras["reviews"], "recoveries": extras["recoveries"],
                   "bridges": extras["bridges"], "inherited_files": extras["inherited_files"], "corpus_files": extras["corpus_files"]},
            at_risk="The existing build, candidate, adoption, port and recovery machinery is sound and is kept; the corpus is simply not in its lists."))
    gap_rows = []
    for g in gaps:
        gap_rows.append([g["id"], g["title"], g["status"], g["consequence"], g["smallest"]])
        f = common.finding(
            STAGE, "release-support-gap", "release", [common.member("name", "release-gap:" + g["id"], pin, g["title"])],
            {"gap": g["id"], "status": g["status"], "premises": R.premise_grounds(g["premises"])},
            (f"{g['title']}: " + g["consequence"]) if g["status"] == "stands" else
            (f"{g['title']}: a premise of this gap no longer reads as it did; examine it again before relying on it." if g["status"] == "re-examine"
             else f"{g['title']}: a file this assessment rests on could not be read at this pin; nothing is concluded."),
            R.premise_evidence(g["premises"], pin), work="owner" if g["status"] == "stands" else "unexamined",
            group="release:migration-support",
            reach={k: extras[k] for k in GAP_REACH[g["id"]]},
            at_risk=g["consequence"] if g["status"] == "stands" else None)
        f["status"] = g["status"]
        f["proposal"] = g["smallest"]
        f["options"] = options("release:migration-support")
        findings.append(f)
        if g["status"] == "unresolved":
            unknowns.append({"what": f"release-support gap {g['id']}", "why": "a file it rests on is missing at this pin", "count": 1})
    tables.append({"id": "release-support-gaps", "title": "Missing support for the maintained corpus across a release move",
                   "columns": ["gap", "what", "status", "consequence of leaving it", "smallest change that would close it"],
                   "rows": gap_rows, "note": "Each is a proposal: the runbook and the agent are not edited here. Status stands = every premise was found again at this pin."})
    unknowns.append({"what": "whether a toolchain-only build move changes the body hashes in facts.json, and so marks reviews outrun with no change of meaning",
                     "why": "the hash is of the elaborated term (CascadeMemory/tools/Facts.lean.in); telling needs the same sources on two builds", "count": None})

    # ---- how Phase C would present a recommendation today
    pres_prem = [p for r in pres for p in r["premises"]]
    pstatus = R.status_of(pres_prem)
    tables.append({"id": "release-presentation", "title": "§13's proposed decision rule against what Phase C has today",
                   "columns": ["what the rule asks Phase C to show", "exists", "where", "missing"],
                   "rows": [[r["element"], "; ".join(p["says"] for p in r["has"] if p["holds"]) or "nothing found",
                             ", ".join(f"{p['path']}:{p['line']}" for p in r["has"] if p.get("line")), r["lacks"]] for r in pres],
                   "note": "Read from GUIDANCE/PHASE_C.md, the phase-c-consolidator skill, CascadeMemory/README.md and the runbook."})
    f = common.finding(
        STAGE, "release-presentation", "release", [common.member("file", R.PHASE_C, pin), common.member("file", R.SKILL_C, pin)],
        {"status": pstatus, "premises": R.premise_grounds(pres_prem)},
        "Phase C today has the parts of a release comparison as separate tools (commitments kept or dropped, impact, changes, "
        "callers, a probe's receipt) and none of the assembly: nothing compares a subject with the adopted release, classes "
        "the difference as patch, minor or breaking, totals the porting work, or gives the recommendation a return."
        if pstatus == "stands" else "The Phase C pages no longer read as this assessment found them, or could not be read; examine again.",
        R.premise_evidence(pres_prem, pin) + [{"what": "missing: " + r["lacks"], "source": T.DESIGN + " “Proposed decision rule for Will”: " + r["element"]} for r in pres],
        work="owner" if pstatus == "stands" else "unexamined", group="release:phase-c-recommendation",
        reach={"elements": len(pres), "elements_with_a_part": sum(1 for r in pres if any(p["holds"] for p in r["has"])),
               "subjects": extras["subjects"]},
        at_risk="A material difference found during consolidation reaches Will as prose assembled by hand, and the same "
                "difference can be classed differently by two leads.",
        needs=["release:public-interface"])
    f["status"] = pstatus
    f["options"] = options("release:phase-c-recommendation")
    f["question"] = T.DECISIONS["release:phase-c-recommendation"]["question"]
    f["waiting"] = T.DECISIONS["release:phase-c-recommendation"]["waiting"]
    findings.append(f)

    # ------------------------------------------------------------------------------------------- measures
    def M(name, value, unit, status="measured", note=""):
        measures.append({"name": name, "value": value, "unit": unit, "status": status, "note": note})
    in_use = [n for n in names if n[1] != "release" and (summ[n[0]]["files"] or summ[n[0]]["paths"])]
    M("files scanned for names", scan["files"]["scanned"], "files", note=f"{scan['files']['excluded']} under CascadeMemory/recovery/ left out; live {scan['files']['by_standing']['live']}, generated {scan['files']['by_standing']['generated']}, immutable {scan['files']['by_standing']['immutable']}"
      + (f"; {sum(1 for _ in atlas.paths())} paths of branch atlas" if atlas is not None else ""))
    M("files not read as text", sum(scan["files"]["unread"].values()), "files", note="binary or too large: paths counted, contents not")
    M("§13 referents", len([r for r in T.REFERENTS if r["id"] != "outside-13"]), "referents", note="the store, the maintained accounts and the inherited deck are counted apart; so are runtime and server")
    M("names and spellings found in use", len(in_use), "names", note=f"of {len([n for n in names if n[1] != 'release'])} looked for")
    M("proposed names already present in the tree", len([n for n in in_use if "p" in n[4]]), "names",
      note=", ".join(n[2] for n in in_use if "p" in n[4]) or "none of CascadeDev, MemoryDeck, Laboratory, ToolBox, Bench occurs")
    M("words found naming more than one thing", established, "collisions", note=f"of {len(T.COLLISIONS)} examined")
    M("tokens shaped like environment names", len(scan["tokens"]), "tokens", note=f"{len(unassigned)} fit no referent rule (table discovered)")
    M("MCP tools registered by the gateway", len(tools) if tools else None, "tools", "measured" if tools else "unknown", f"{len(families)} families")
    M("release-support gaps that stand", sum(1 for g in gaps if g["status"] == "stands"), "gaps", note=f"of {len(gaps)}; re-examine {sum(1 for g in gaps if g['status'] == 're-examine')}, unresolved {sum(1 for g in gaps if g['status'] == 'unresolved')}")
    M("routines of the runbook that name the maintained corpus", None if routines is None else sum(1 for r in routines if r["mentions"]), "routines",
      "unknown" if routines is None else "measured", f"of {len(R.ROUTINES)}")
    M("adopted declarations the maintained corpus refers to", n_decls, "declarations", note=f"in {len(used_mods)} modules, from the subjects' facts.json")
    M("adopted modules the corpus uses that lie inside the declared public entry", inside, "modules", "unknown" if inside is None else "measured",
      f"of {len(used_mods)}" + ("" if fnd else "; foundation not read"))
    M("live files stating the release or build by hand", None if reg is None else len(R.unsynced(scan["names"], reg)), "files", "unknown" if reg is None else "measured",
      "an upper bound: the literal string is counted")
    M("elements of §13's decision rule Phase C has a part of", sum(1 for r in pres if any(p["holds"] for p in r["has"])), "elements", note=f"of {len(pres)}; none is assembled into a recommendation")

    for t in tables:
        t["rows"] = sorted(t["rows"], key=common.canon)
    doc = {"stage": STAGE, "snapshot": snapshot, "inputs": inputs, "measures": measures, "tables": tables,
           "unknowns": sorted(unknowns, key=common.canon),
           "registry": reg, "exclusions": list(T.EXCLUDE_PREFIXES),
           "path_rules": [[rx, cat, standing, why] for rx, cat, standing, why in T.PATH_RULES]}
    return doc, findings


# ------------------------------------------------------------------------------------------------- command

def _git_tree(repo, rev):
    try:
        return S.GitTree(repo, rev)
    except (LookupError, OSError):
        return None


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit of the snapshot whose map directory receives the output")
    ap.add_argument("--out", help="write names.json and findings/names.jsonl under this directory instead")
    ap.add_argument("--repo", help="explicit checkout for a live or exploratory names scan")
    ap.add_argument("--rev", help="repository commit to read")
    ap.add_argument("--atlas", help="ref of the atlas branch, or none")
    ap.add_argument("--design", help="ref holding the design, or none")
    ap.add_argument("--foundation", help="directory holding the adopted foundation's NATIVE/LEAN, or none")
    a = ap.parse_args(argv)
    from replay_inputs import SCHEMA, foundation_dir

    snapshot = a.snapshot or common.latest_snapshot()
    snap = common.snapshot_dir(snapshot) if snapshot else None
    pins = common.pins(snapshot) if snap and (snap / "pins.json").is_file() else {}
    if a.repo:
        source, rev = a.repo, a.rev or "HEAD"
        atlas_ref, design_ref = a.atlas or "origin/atlas", a.design or "origin/" + T.DESIGN_REF
        foundation = a.foundation
    elif pins.get("schema") == SCHEMA:
        if any((a.rev, a.atlas, a.design, a.foundation)):
            ap.error("explicit source overrides require --repo")
        source = snap / "history.git"
        local = pins["repository"]
        rev, atlas_ref, design_ref = local["commit"], local["atlas"], local["design"]
        foundation = foundation_dir(snap, pins)
    else:
        ap.error("an exploratory scan without sealed inputs requires --repo")
    try:
        tree = S.GitTree(source, rev)
    except LookupError as e:
        sys.exit(f"names: {e}")
    atlas = _git_tree(source, atlas_ref) if atlas_ref and atlas_ref != "none" else None
    design = _git_tree(source, design_ref) if design_ref and design_ref != "none" else None
    design_text = S.text_of(design.read(T.DESIGN_PATH))[0] if design else None
    if foundation == "none":
        foundation = None
    records = None
    if snapshot and (common.snapshot_dir(snapshot) / "records.jsonl").is_file():
        records = common.records(snapshot)
    if a.out:
        out = pathlib.Path(a.out)
    elif snapshot:
        out = common.map_dir(snapshot)
    else:
        out = common.data_root() / "map" / f"_repo-{tree.commit[:12]}"
        print(f"names: no snapshot of research memory yet; writing under {out}")
    doc, findings = build(tree, atlas=atlas, design_text=design_text, design_pin=design.commit if design_text else None,
                          foundation=foundation, records=records, map_dir=out, snapshot=snapshot)
    for t in (tree, atlas, design):
        if t is not None:
            t.close()
    common.write_json(out / "names.json", doc)
    n = common.write_jsonl(out / "findings" / "names.jsonl", findings)
    print(f"names: repository {tree.commit}")
    for k in ("atlas", "design", "foundation", "records"):
        print(f"names: {k} {doc['inputs'][k]}")
    for m in doc["measures"]:
        print(f"names: {m['name']}: {'unknown' if m['value'] is None else m['value']} {m['unit']}")
    kinds = collections.Counter(f["kind"] for f in findings)
    print("names: findings " + str(n) + " (" + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())) + ")")
    print(f"names: unknowns {len(doc['unknowns'])}")
    print(f"names: wrote {out / 'names.json'} and {out / 'findings' / 'names.jsonl'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
