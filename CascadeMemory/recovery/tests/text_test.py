"""The text stage of the recovery map (CE-35): residue families and roles, record contents, material without Lean,
vocabulary, repeated paragraphs, rerun identity and what a changed record reopens. Synthetic records only.
    python3 CascadeMemory/recovery/tests/text_test.py
"""
import copy
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import common                                                               # noqa: E402
import text                                                                 # noqa: E402
import text_items                                                           # noqa: E402
import text_md                                                              # noqa: E402
import text_repeat                                                          # noqa: E402
import text_residue                                                         # noqa: E402
import text_vocab                                                           # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""), flush=True)


def rec(i, title, body, kind="finding", **kw):
    fm = {"id": i, "kind": kind, "version": kw.get("version", "1.0.1"), "concepts": kw.get("concepts", []),
          "relations": kw.get("relations", [])}
    if kw.get("lean"):
        fm["lean"] = kw["lean"]
    if kw.get("revisions"):
        fm["revisions"] = kw["revisions"]
    return {"id": i, "kind": kind, "grade": kw.get("grade"), "state": kw.get("state"),
            "version": fm["version"], "concepts": fm["concepts"], "title": title,
            "body": f"# {title}\n\n{body}", "frontmatter": fm, "relations_out": fm["relations"],
            "inbound": kw.get("inbound", []), "citations": kw.get("lean", []), "revision": kw.get("revision", "r-" + i),
            "former_ids": kw.get("former_ids", []), "file": f"research/records/{i}.md",
            "current": kw.get("current", True), "read": "ok"}


PINNED = ("Checked on build 1.0.0+lean4.35.0 at commit abcdef1234567 with the standard axioms only; it was not "
          "checked again on the later release build.")
SHARED = ("A reading settles a question at a point when every admissible continuation of the record gives the same "
          "answer there, whatever else the record leaves open about other points.")
NEAR_A = ("The stable refinement is the coarsest partition whose blocks are closed under one step of the system, "
          "and it is reached by splitting blocks until no block is split by any step of the system at all.")
NEAR_B = ("The stable refinement is the coarsest partition whose blocks are closed under one step of the system, "
          "and it is reached by splitting blocks until no block is split by any single step of the system.")

FIXTURE = [
    rec("fxa2b3c4", "Estimates outside the family (Book III)", "\n\n".join([
        "The estimate fails outside the family, as in B3-A06. Under the Gen 9 assumptions the converse holds, and "
        "Book I's theorem gives the bound.",
        "**Definition.** A pair is **confused** when both members agree on every reading (`Sample.Blurred`).",
        "**Scope.** Only for finite families; the infinite case is not yet proved.",
        "**Proof sketch.** By induction on the size of the family.",
        "Lean: `B3A06.Filter.estimate`, from B3-A06 (COMMISSIONS/B3-A06/x.lean).",
        "Source: B005 return 007, where critic-1 narrowed the claim to finite families and asked for the bound.",
        SHARED, NEAR_A, PINNED,
        "## Open\n\n- Is the bound sharp?\n- A counterexample for infinite families is wanted.",
    ]), lean=[{"decl": "B3A06.Filter.estimate", "path": "COMMISSIONS/B3-A06/x.lean", "build": "1.0.1"}],
        concepts=["confused pair", "stable refinement", "book iii"], grade="formal",
        relations=[{"depends_on": "fxa2b3c5", "note": "Uses the RR-06 criterion for fixed images."}]),
    rec("fxa2b3c5", "A question carried from the earlier register", "\n\n".join([
        "**Question.** Does the fixed-image criterion decide every case?",
        "**Original row:** Book III register `PA-F02` · a claim about wholes.",
        SHARED, NEAR_B,
        "Origin: B003 lead openings return 009-lead-openings-recovery-2, item 1.",
        "The file was read at /Users/someone/Gen9/intake.md on the Owner's Mac.",
        "---",
        "*Migrated from the earlier register* (https://github.com/Example/Repo/blob/0123abc4567d/RESEARCH/records/"
        "R-20261202-g9-sample-question.md), where it was `idea`, status `open`.",
        "Aliases: `Gen9:2026-11-19-J`.",
        "Sources recorded there:\n- Gen 9 Hypothesis Intake, revision 16 (sha256 4435fccb…094f)",
        "*Migration note:* Earlier kind was idea. Version N chosen; Gen9 is the alternative.",
    ]), kind="question", state="open", version="N", former_ids=["2026-12-02-g9-sample-question"],
        concepts=["confused pairs", "Stable Refinement"],
        inbound=[{"from": "fxa2b3c4", "relation": "depends_on"}]),
    rec("fxa2b3c6", "Confusion again", "\n\n".join([
        "We call a pair **confused** if a single observer cannot tell its members apart after two steps, which is "
        "a property of the observer and not of the pair.",
        "For example, two states with equal outputs are confused. This does not hold for three states.",
        "**Objection.** critic-2 objects that the definition conflates two readings.",
        "**Reply.** The definition is repaired by fixing the observer.",
        "Depends on fxa2b3c4 for the estimate.", PINNED,
    ]), kind="note", grade="argued", concepts=["confused pair", "observer"]),
    rec("fxa2b3c7", "A retired record", "It restated the Book II theorem under Version N.\n\n" + SHARED,
        current=False, version="N"),
    rec("fxa2b3c8", "A plain card", "Nothing historical here. The map is monotone and the order is total on "
        "every chain of the family that the map preserves.", concepts=["monotone map"]),
]


def run(records):
    return text.build(copy.deepcopy(records), "fixture0")


def table(doc, i):
    return next(t for t in doc["tables"] if t["id"] == i)


def measure(doc, name):
    return next(m["value"] for m in doc["measures"] if m["name"] == name)


doc, findings = run(FIXTURE)

# --- shape of the outputs ------------------------------------------------------------------------------------------
check(doc["stage"] == "text" and doc["snapshot"] == "fixture0" and all(k in doc for k in
                                                                        ("inputs", "measures", "tables", "unknowns")),
      "the stage document has the contract's keys")
check(all(set(m) == {"name", "value", "unit", "status", "note"} for m in doc["measures"]), "measures have the shape")
check(all(set(t) >= {"id", "title", "columns", "rows", "note"} and all(len(r) == len(t["columns"]) for r in t["rows"])
          for t in doc["tables"]), "every table row has one cell per column",
      [t["id"] for t in doc["tables"] if any(len(r) != len(t["columns"]) for r in t["rows"])])
check(all(set(u) == {"what", "why", "count"} for u in doc["unknowns"]), "unknowns have the shape")
need = {"id", "stage", "kind", "class", "members", "grounds", "grounds_digest", "summary", "evidence", "work", "group"}
check(all(need <= set(f) and f["class"] in common.CLASSES and f["work"] in common.WORK and f["stage"] == "text"
          for f in findings), "findings have the contract's fields")
check(len({f["id"] for f in findings}) == len(findings), "finding ids are unique")
check(all(f["grounds_digest"] == common.grounds_digest(f["grounds"]) for f in findings), "grounds digests agree")

# --- 1. residue: each family and role on a crafted line ------------------------------------------------------------
CASES = [
    ("The bound is proved as in B3-A06.", "body", "commission-old", "mathematical"),
    ("The Book II notion of a route is used here.", "body", "book", "mathematical"),
    ("It holds under the Gen 9 assumptions.", "body", "gen9", "mathematical"),
    ("Version N's proposal sharpens the marker.", "body", "version", "mathematical"),
    ("RR-06 assumes the image is feasible.", "body", "rr", "mathematical"),
    ("Book I §15 gives the corollary.", "body", "book", "mathematical"),
    ("A001's every-pair theorem is the strengthening.", "body", "commission-new", "mathematical"),
    ("Reviewed (B005 return 006, same commission).", "body", "commission-new", "provenance"),
    ("The B003 lead doubted the step.", "body", "commission-new", "provenance"),
    ("It was argued by critic-1 and then checked.", "body", "participant", "provenance"),
    ("See return 007-lead-openings-recovery-1 for the list.", "body", "return-ref", "provenance"),
    ("Fixed in PR #6 after the audit.", "body", "pr-issue", "provenance"),
    ("The file is at /Users/someone/notes/a.md today.", "body", "machine", "provenance"),
    ("Bounds beyond lists (Book I)", "title", "book", "structural"),
    ("Gen 9 qualifications", "heading", "gen9", "structural"),
    ("cross-book", "concepts", "book", "structural"),
    ("`B005.Compression.rfut_insert_iff` holds.", "body", "commission-new", "identifier"),
    ("See COMMISSIONS/B3-A06/REVIEW.md for it.", "body", "source-location", "identifier"),
    ("https://github.com/Example/Repo/blob/0123abc/RESEARCH/records/R-20261202-g9-x.md", "body",
     "source-location", "identifier"),
    ("RR-15 re-pin of the branch", "revision-note", "rr", "provenance"),
    ("2026-12-02-g9-sample", "former-id", "alias", "identifier"),
    ("The translation between the B3A06 and RR18 settings is open.", "body", "commission-old", "mathematical"),
    ("Third Assembly left it open.", "body", "phase-label", "mathematical"),
    ("Row PA-F02 was copied.", "body", "register-row", "unclassified"),
    ("*Migration note:* Earlier kind was idea.", "body", "migration", "provenance"),
    ("See `R-20261202-reach-of-invalidation` for the consumer.", "body", "alias", "unclassified"),
    ("Nothing is said about B3-A07 here", "body", "commission-old", "unclassified"),
]
for s, loc, fam, role in CASES:
    got = [(o["family"], o["role"]) for o in text_residue.scan_text(s, loc)]
    check((fam, role) in got, f"{fam} as {role}: {s[:48]}", got)
check(all(any(f == fam for _, _, f, _ in [(0, 0, c[2], 0) for c in CASES]) for fam in text_residue.NAMED),
      "every family named in the design has a crafted case", sorted(text_residue.NAMED - {c[2] for c in CASES}))
check({c[3] for c in CASES} == set(text_residue.ROLES), "every role has a crafted case")
strong = text_residue.scan_text("Source: the Book II notion of a route, B005 return 006.", "body", "source-label")
check(all(o["role"] == "provenance" for o in strong) and any(o["mixed"] for o in strong),
      "a mathematical cue on a source line is provenance marked mixed", strong)
check(not text_residue.scan_text("Let B be a set and N a natural number; U_N decreases in N.", "body"),
      "plain mathematics with B and N raises no marker", text_residue.scan_text(
          "Let B be a set and N a natural number; U_N decreases in N.", "body"))
check([o["family"] for o in text_residue.scan_text("R-20261202-g9-reopen-book-i-primitives", "body")] == ["alias"],
      "one stretch of text is counted once, under the longest marker")

# --- roles and work in the fixture -------------------------------------------------------------------------------
res = [f for f in findings if f["class"] == "residue"]


def of(card, fam, role):
    return [f for f in res if any(m["key"] == card for m in f["members"])
            and any(m["key"] == f"residue/{fam}/{role}" for m in f["members"])]


check(of("fxa2b3c4", "commission-old", "mathematical") and of("fxa2b3c4", "gen9", "mathematical")
      and of("fxa2b3c4", "book", "mathematical"), "mathematical references are findings", [f["summary"] for f in res])
check(all(f["work"] == "specialist" for f in res if "/mathematical" in f["group"].replace(":", "/")),
      "a mathematical reference is specialist work")
check(not any(f["work"] == "mechanical" for f in res if f["grounds"]["role"] != "provenance/pin-kept"),
      "nothing but a pin-kept source line is mechanical")
check(text_residue.work_of("mathematical", ["kept"], False) == "specialist"
      and text_residue.work_of("provenance", ["kept"], True) == "unexamined"
      and text_residue.work_of("provenance", ["kept", "only-here"], False) == "unexamined"
      and text_residue.work_of("provenance", ["kept"], False) == "mechanical"
      and text_residue.work_of("structural", [], False) == "unexamined",
      "work: mechanical needs provenance, every pin kept and no mathematical cue")
kept = of("fxa2b3c4", "commission-old", "provenance/pin-kept")
check(kept and kept[0]["work"] == "mechanical", "a Lean line whose pins are in the citations is mechanical", res)
src = of("fxa2b3c4", "commission-new", "provenance")
check(src and src[0]["work"] == "unexamined" and "return 007" in src[0].get("at_risk", ""),
      "a source line whose pin is nowhere else is unexamined and names the pin", src)
check(of("fxa2b3c4", "book", "structural") and of("fxa2b3c5", "version", "mathematical"),
      "a title reference is structural; version: N is a finding")
check(of("fxa2b3c5", "machine", "provenance"),
      "a machine location is found", [f["summary"] for f in res if "machine" in f["group"]])
check(of("fxa2b3c5", "migration", "provenance") and of("fxa2b3c5", "alias", "provenance"),
      "migration boilerplate and aliases are provenance")
check(of("fxa2b3c4", "rr", "mathematical"), "a relation note is scanned", [f["group"] for f in res])
check(not any(any(m["key"] == "fxa2b3c7" for m in f["members"]) for f in findings),
      "a historical record raises no finding")
check(not any(any(m["key"] == "fxa2b3c8" for m in f["members"]) for f in res), "a card without markers has none")
fr = {(r[0], r[2]): r for r in table(doc, "residue-family-role")["rows"]}
check(fr[("book", "mathematical")][5] >= 1 and fr[("version", "mathematical")][5] >= 1,
      "historical records are counted in their own columns", fr.get(("book", "mathematical")))
check(measure(doc, "residue_current_cards_title_or_body_named_families") == 2
      and measure(doc, "residue_historical_records_title_or_body_named_families") == 1,
      "the comparable figure counts current cards with a named-family marker in title or body",
      measure(doc, "residue_current_cards_title_or_body_named_families"))
ex = table(doc, "residue-examples")["rows"]
check([r[0]["card"] for r in ex] == list(text.EXAMPLES) and all(r[1] == "not in the snapshot" for r in ex),
      "the six example cards are reported even when absent")

# --- 2. what a record contains -------------------------------------------------------------------------------------
rc = {r[0]["card"]: dict(zip(table(doc, "record-contents")["columns"], r))
      for r in table(doc, "record-contents")["rows"]}
check(set(text_items.TYPES) <= set(table(doc, "record-contents")["columns"]), "every item type has a column")
a = rc["fxa2b3c4"]
check(a["claim"] >= 1 and a["definition"] >= 1 and a["qualification"] >= 1 and a["proof"] >= 1
      and a["unfinished"] >= 1 and a["open_question"] >= 2 and a["counterexample"] >= 1
      and a["declared dependencies"] == 1, "claims, definitions, limits, proofs, open items are counted", a)
c = rc["fxa2b3c6"]
check(c["definition"] >= 1 and c["example"] >= 1 and c["objection"] >= 1 and c["reply"] >= 1 and c["dependency"] >= 1,
      "examples, objections, replies and stated dependencies are counted", c)
check(rc["fxa2b3c8"]["unmarked blocks"] == 0 and rc["fxa2b3c8"]["claim"] == 1,
      "the lead paragraph of a finding is its claim", rc["fxa2b3c8"])
check(any(r[0]["card"] == "fxa2b3c4" and "open_question(section)" in r[3] for r in table(doc, "record-items")["rows"]),
      "an entry under an Open heading is an open question")

# --- 3. material without Lean --------------------------------------------------------------------------------------
nl = {r[0]["card"]: r for r in table(doc, "no-lean-records")["rows"]}
check(set(nl) == {"fxa2b3c5", "fxa2b3c6", "fxa2b3c8"}, "current cards with no citation are listed", sorted(nl))
check(nl["fxa2b3c5"][5] == "question" and nl["fxa2b3c5"][12] == 1 and nl["fxa2b3c8"][11] == 0,
      "their character and their relations to formal cards are given", nl["fxa2b3c5"])
check(measure(doc, "no_lean_current_cards") == 3 and measure(doc, "no_lean_related_to_formal_card") == 1
      and measure(doc, "no_lean_historical_records") == 1, "no-Lean measures")

# --- 4. vocabulary -------------------------------------------------------------------------------------------------
kinds = {}
for f in findings:
    kinds.setdefault(f["kind"], []).append(f)
names = [sorted(m["key"] for m in f["members"]) for f in kinds.get("lexical-variants", [])]
check(["confused pair", "confused pairs"] in names and ["Stable Refinement", "stable refinement"] in names,
      "singular/plural and case variants are grouped", names)
check(all(f["class"] == "naming" and f["work"] == "owner" for f in kinds["lexical-variants"]),
      "variants are a naming question for the owner")
gl = kinds.get("term-glossed-differently", [])
check(len(gl) == 1 and len(gl[0]["evidence"]) == 2 and "single observer" in gl[0]["evidence"][1]["excerpt"]
      and "agree on every reading" in gl[0]["evidence"][0]["excerpt"] and gl[0]["work"] == "specialist",
      "one term with two different glosses quotes both", gl)
pl = kinds.get("prose-and-lean-name", [])
check(len(pl) == 1 and {m["key"] for m in pl[0]["members"]} == {"confused", "Sample.Blurred"},
      "a defined term beside a differently spelled Lean name is reported", pl)
check(text_vocab.name_differs("confused", "X.Confused")[0] is False
      and text_vocab.name_differs("support", "Support.IsSupport")[0] is False
      and text_vocab.name_differs("residual pair catalogue", "residualPairCatalogue")[0] is False,
      "a Lean name that spells the term is not a difference")
check(all(r[2] == "" for r in table(doc, "vocabulary-candidates")["rows"]), "no term is proposed")

# --- 5. repeated explanations --------------------------------------------------------------------------------------
same = kinds.get("same-paragraph", [])
check(len(same) == 1 and same[0]["class"] == "identity"
      and [m["key"] for m in same[0]["members"]] == ["fxa2b3c4", "fxa2b3c5"] and "Same text" in same[0]["summary"],
      "the same paragraph in two current cards is an identity of text", same)
near = kinds.get("near-paragraph", [])
check(len(near) == 1 and near[0]["class"] == "similarity", "a nearly equal paragraph is a similarity", near)
check(measure(doc, "repeated_words_same_text_every_copy") == 2 * measure(doc, "repeated_words_same_text_kept_once")
      and measure(doc, "repeated_paragraphs_same_text") == 2, "repeated words are counted every time and once")
srcl = kinds.get("same-source-line", [])
check(len(srcl) == 1 and [m["key"] for m in srcl[0]["members"]] == ["fxa2b3c4", "fxa2b3c6"]
      and measure(doc, "repeated_source_lines") == 2, "a repeated citation line is counted apart from exposition",
      srcl)
check(len(text_repeat.shingles(text_md.norm_text(SHARED))) > 10 and
      text_repeat.shingles(text_md.norm_text(SHARED)) == text_repeat.shingles(text_md.norm_text(SHARED.upper())),
      "shingles ignore case and are stable")
check(text_residue.citation_like(PINNED) and not text_residue.citation_like(SHARED),
      "a paragraph that is mostly pins is a source line")
check(not text_vocab.plausible("not") and text_vocab.plausible("confused"), "a stressed word is not a term")
bp = {r[0] for r in table(doc, "boilerplate-paragraphs")["rows"]}
check({"migrated-from", "migration-note", "origin-line", "original-row"} <= bp, "boilerplate is counted apart", bp)

# --- rerun identity and a changed record ---------------------------------------------------------------------------
d2, f2 = run(list(reversed(FIXTURE)))
check(json.dumps(doc, sort_keys=True) == json.dumps(d2, sort_keys=True) and findings == f2,
      "the order of the input does not change the output")
changed = copy.deepcopy(FIXTURE)
changed[4]["body"] += "\n\nThis is the Book II notion of a chain, as in B3-A06.\n"
changed[4]["revision"] = "r-changed"
d3, f3 = run(changed)
before = {f["id"]: f["grounds_digest"] for f in findings}
after = {f["id"]: f["grounds_digest"] for f in f3}
moved = {i for i in set(before) | set(after) if before.get(i) != after.get(i)}
members = {f["id"]: {m["key"] for m in f["members"]} for f in findings + f3}
check(moved and all("fxa2b3c8" in members[i] for i in moved),
      "a changed record changes only the grounds of its own findings", [(i, members[i]) for i in moved])
changed2 = copy.deepcopy(FIXTURE)
changed2[0]["body"] = changed2[0]["body"].replace("By induction on the size of the family.",
                                                  "By induction on the number of members.")
f4 = run(changed2)[1]
check({f["id"]: f["grounds_digest"] for f in f4} == before,
      "a change to a paragraph no finding rests on reopens nothing")

T = Path(tempfile.mkdtemp(prefix="text-test-"))
snap = T / "snapshot" / "fixture0"
snap.mkdir(parents=True)
(snap / "records.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in FIXTURE),
                                    encoding="utf-8")
(snap / "pins.json").write_text(json.dumps({"pulled_at": "2026-01-01T00:00:00Z"}), encoding="utf-8")
outs = []
for seed in ("0", "1", "4242"):
    env = dict(os.environ, CASCADE_RECOVERY_DATA=str(T), PYTHONHASHSEED=seed)
    p = subprocess.run([sys.executable, str(HERE.parent / "text.py")], env=env, capture_output=True, text=True)
    check(p.returncode == 0 and "text: findings = " in p.stdout, f"the command runs (hash seed {seed})", p.stderr)
    outs.append(((T / "map" / "fixture0" / "text.json").read_bytes(),
                 (T / "map" / "fixture0" / "findings" / "text.jsonl").read_bytes()))
check(outs[0] == outs[1] == outs[2], "an unchanged rerun is byte-identical")
check(common.read_jsonl(T / "map" / "fixture0" / "findings" / "text.jsonl") ==
      sorted(findings, key=lambda f: f["id"]), "the written findings are the built ones, sorted by id")
p = subprocess.run([sys.executable, str(HERE.parent / "text.py"), "--snapshot", "absent"],
                   env=dict(os.environ, CASCADE_RECOVERY_DATA=str(T)), capture_output=True, text=True)
check(p.returncode == 2 and "missing" in p.stderr, "a missing snapshot is refused, not guessed")

# --- helpers -------------------------------------------------------------------------------------------------------
check(text_md.is_key("fxa2b3c4") and not text_md.is_key("relation") and not text_md.is_key("ab0cd1ef"),
      "a card key has two digits and no excluded characters")
bl = text_md.blocks("# T\n\nfirst\nline\n\n## H\n\n- a\n- b\n\n```\ncode\n```\n")
check([b["kind"] for b in bl] == ["title", "para", "heading", "item", "item", "code"] and bl[1]["text"] == "first line"
      and bl[1]["under_title"] and not bl[3]["under_title"], "blocks: paragraphs, headings, list entries, code")
check(text_md.norm_term("Confused pairs") == text_md.norm_term("confused-pair") == "confusedpair", "term normal form")
check(text_residue.pin_status("Lean: `A.b_c` at abcdef1234.", '["A.b_c", "abcdef1234567"]', set())[0] == "kept"
      and text_residue.pin_status("Lean: `A.b_c` at abcdef1234.", '["A.b_c"]', set())[0] == "only-here"
      and text_residue.pin_status("A note with no pin.", "[]", set())[0] == "none", "pin status of a source line")

print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
