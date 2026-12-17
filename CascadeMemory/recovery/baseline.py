#!/usr/bin/env python3
"""Recovery map (CE-35): the fixed-population baseline and what compression has actually happened (design §12,
"Establish the baseline and measure actual compression" and "How we will know it worked").

    python3 CascadeMemory/recovery/baseline.py [--snapshot COMMIT] [--out DIR]

Reads the snapshot, and the other stages' files in the map directory when they exist (objects.json, text.json and
the findings). Writes map/<commit>/baseline.json. It sets no target and makes no recommendation.

Counting rules (also written into the output):
  - The population is every record at the pinned memory commit. Current and historical records are counted apart.
  - Words are whitespace-separated tokens of authored text. A record's words are its body (title and text); its
    frontmatter is not counted. Earlier revisions are recoverable history and are counted apart.
  - Generated output (a subject's views, cards.md, index.html, facts.json) is counted apart from authored text (a
    subject's account.md, its Lean, the notes of its legacy.json). A file is counted once across the population.
  - Three columns are never merged: a candidate (an estimate of what could go), a validated replacement (the evidence
    shows a successor states it) and a realized reduction (it was actually removed). Nothing has been removed from
    the deck, so every realized reduction is zero and the successor's text is, today, an addition.
  - Only a card a subject records as `incorporated` counts as replaced, and only as validated. `partly`,
    `referenced` and `outside` leave the card as the account: their words stay in the successor cost.
  - No credit for an obligation that moved: an open item in a subject's account is still open.
  - 1 - after/before is reported only for a positive baseline. A quantity no stage has measured is `unknown`, with
    the reason, never zero.
"""
import argparse
import hashlib
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common  # noqa: E402
import account as A  # noqa: E402

STAGE = "baseline"
SUBJECTS_DIR = "repo/CascadeMemory/subjects"
INQUIRY_KINDS = ("question", "hypothesis", "obligation", "opportunity")
STATEMENT_KINDS = ("theorem", "lemma")
DEFINITION_KINDS = ("def", "abbrev", "structure", "inductive", "class", "instance")
BLOCK = re.compile(r"^> \[!(\w+)\]", re.M)
# Measures taken from other stages when they have run: {measure here: (stage file, the names it may have there)}.
# The first name is the one the stage uses today; the others are accepted so a rename there does not lose the figure.
FROM_STAGES = {
    "definitions": ("objects", ("research_definitions", "definitions")),
    "theorem_statements": ("objects", ("research_theorem_statements", "theorem_statements")),
    "proofs": ("objects", ("research_proofs", "proofs")),
    "unowned_declarations": ("objects", ("research_unowned", "unowned_declarations")),
    "multiply_explained_declarations": ("objects", ("research_multiply_explained", "multiply_explained_declarations")),
    "adopted_definitions": ("objects", ("adopted_definitions",)),
    "adopted_theorem_statements": ("objects", ("adopted_theorem_statements",)),
    "repeated_definitions": ("objects", ("repeated_definitions", "findings_copied-definition_identity")),
    "repeated_statements_and_proofs": ("objects", ("repeated_statements", "findings_identical-statement_identity")),
    "citations_missing_evidence": ("objects", ("citations_missing_evidence",)),
    "repeated_explanations": ("text", ("repeated_paragraphs_near_text", "repeated_explanations")),
    "repeated_explanations_same_text": ("text", ("repeated_paragraphs_same_text",)),
    "repeated_words_removable_if_kept_once": ("text", ("repeated_words_removable_if_kept_once",)),
    "historical_residue_current_cards": ("text", ("residue_current_cards_title_or_body_named_families",)),
}
RULES = [" ".join(rule.split()).removeprefix("- ")
         for rule in __doc__.split("Counting rules (also written into the output):")[1].strip().split("\n  - ")]


def words(text):
    return len((text or "").split())


def ratio(before, after):
    """1 - after/before for a positive baseline, to four places; otherwise None."""
    return round(1 - after / before, 4) if isinstance(before, (int, float)) and before > 0 else None


def file_digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def read_text(path):
    try:
        return pathlib.Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None


def stage_measures(map_dir, stage):
    """({name: measure}, why not) for another stage's file in the map directory."""
    p = pathlib.Path(map_dir) / f"{stage}.json"
    if not p.is_file():
        return None, f"{stage}.json is not in the map directory: the {stage} stage has not run on this snapshot"
    data = A.read_json(p)
    if not isinstance(data, dict):
        return None, f"{stage}.json could not be read"
    return {m.get("name"): m for m in data.get("measures") or [] if isinstance(m, dict)}, None


# ----------------------------------------------------------------------------------------------- subjects

def subject_files(snap, subject):
    """The files of one subject by role: authored, copied, generated. Paths are repository paths."""
    root = snap / "repo"
    sdir = root / "CascadeMemory/subjects" / subject
    meta = A.read_json(sdir / "subject.json", {}) or {}
    out = []
    for module, role in sorted((meta.get("modules") or {}).items()):
        path = module.replace(".", "/") + ".lean"
        out.append((path, {"inherited": "copied"}.get(role, "authored"), f"Lean ({role})"))
    for b in meta.get("bridges") or []:
        if isinstance(b, dict) and b.get("file"):
            out.append((b["file"], "authored", "Lean (bridge)"))
    base = f"CascadeMemory/subjects/{subject}"
    out += [(f"{base}/account.md", "authored", "account"), (f"{base}/legacy.json", "authored", "dispositions and notes"),
            (f"{base}/reviews.json", "authored", "reviews"), (f"{base}/subject.json", "authored", "subject description"),
            (f"{base}/seed.json", "copied", "the inherited cards as read"),
            (f"{base}/facts.json", "generated", "facts extracted from the Lean")]
    for p in sorted((sdir / "views").glob("*")) if (sdir / "views").is_dir() else []:
        out.append((f"{base}/views/{p.name}", "generated", "view"))
    return [(p, role, what) for p, role, what in out if (root / p).is_file()]


def legacy_note_words(legacy):
    cards = sum(words(v.get("note")) for v in (legacy.get("cards") or {}).values() if isinstance(v, dict))
    decls = sum(words(v.get("note")) for v in (legacy.get("declarations") or {}).values() if isinstance(v, dict))
    return cards, decls


def subject_measures(snap, subject, cards, by_id, counted):
    """Everything measured about one subject: its inherited cards by disposition, its own text, its statements."""
    root = snap / "repo"
    sdir = root / "CascadeMemory/subjects" / subject
    legacy = A.read_json(sdir / "legacy.json", {}) or {}
    facts = A.read_json(sdir / "facts.json", {}) or {}
    meta = A.read_json(sdir / "subject.json", {}) or {}
    mine = {rid: t for rid, c in cards.items() for t in c.get("treated") or [] if t.get("subject") == subject}
    disp = {}
    for rid, t in sorted(mine.items()):
        rec = by_id.get(rid)
        d = disp.setdefault(t["disposition"], {"cards": 0, "words": 0, "citations": 0, "decls": set(), "unread": 0,
                                               "historical": 0, "revised_since": 0, "open": 0, "ids": []})
        d["cards"] += 1
        d["ids"].append(rid)
        if rec is None or str(rec.get("read", "ok")).startswith("unread"):
            d["unread"] += 1
            continue
        d["words"] += words(rec.get("body"))
        d["citations"] += len(rec.get("citations") or [])
        d["decls"] |= {str(c.get("decl")) for c in rec.get("citations") or [] if isinstance(c, dict)}
        d["historical"] += not rec.get("current")
        d["revised_since"] += rec.get("revision") != cards[rid].get("card_revision")
        kind, state = rec.get("kind"), rec.get("state")
        d["open"] += kind == "opportunity" or (kind in A.STATEFUL and (state or "open") == "open") \
            or bool(A.open_sections(rec.get("body") or ""))
    files = []
    for path, role, what in subject_files(snap, subject):
        text = read_text(root / path)
        shared = path in counted
        counted.setdefault(path, subject)
        files.append({"path": path, "role": role, "what": what, "words": words(text) if text is not None else None,
                      "lines": text.count("\n") if text is not None else None, "bytes": (root / path).stat().st_size,
                      "counted_under": counted[path], "shared": shared})
    account = read_text(sdir / "account.md") or ""
    note_cards, note_decls = legacy_note_words(legacy)
    roles = meta.get("modules") or {}
    stated = [d for d in facts.get("decls") or [] if d.get("origin") == "subject"]

    def of(kinds, role_in):
        return sum(1 for d in stated if d.get("kind") in kinds and roles.get(d.get("module")) in role_in)
    own = ("corpus", "example", "recovers")
    return {"subject": subject, "dispositions": disp, "files": files,
            "account_words": words(account), "note_words_cards": note_cards, "note_words_declarations": note_decls,
            "blocks": {k: len(re.findall(rf"^> \[!{k}\]", account, re.M)) for k in sorted(set(BLOCK.findall(account)))},
            "embedded_statements": len(re.findall(r"^\{\{lean\b", account, re.M)),
            "definitions_own": of(DEFINITION_KINDS, own), "statements_own": of(STATEMENT_KINDS, own),
            "definitions_copied": of(DEFINITION_KINDS, ("inherited",)), "statements_copied": of(STATEMENT_KINDS, ("inherited",)),
            "other_declarations": sum(1 for d in stated if d.get("kind") not in DEFINITION_KINDS + STATEMENT_KINDS),
            "legacy_declarations": legacy.get("declarations") or {},
            "facts_build": facts.get("build"), "facts_digest": facts.get("digest")}


def comparison(nm, unit, before, candidate_after, validated_after, realized_after, note):
    """One comparable measure in the three columns. `after` is what the successor side would hold; a None is unknown."""
    def col(after, status):
        if after is None or before is None:
            return {"after": None, "change": None, "one_minus_after_over_before": None, "status": "unknown"}
        return {"after": after, "change": after - before, "one_minus_after_over_before": ratio(before, after),
                "status": status}
    return {"measure": nm, "unit": unit, "before": before, "candidate": col(candidate_after, "estimate"),
            "validated": col(validated_after, "measured"), "realized": col(realized_after, "measured"), "note": note}


def subject_comparisons(m):
    """The same inherited contributions on both sides, for one subject."""
    d = m["dispositions"]

    def total(key, which=None):
        return sum(v[key] for k, v in d.items() if which is None or k in which)
    cards_n, cards_w = total("cards"), total("words")
    inc_n, inc_w = total("cards", ("incorporated",)), total("words", ("incorporated",))
    partly_w = total("words", ("partly",))
    successor = m["account_words"] + m["note_words_cards"] + m["note_words_declarations"]
    unread = total("unread")
    known = None if unread else cards_w
    rows = [
        comparison("authored words: the inherited cards against the cards that stay plus the subject's account and notes",
                   "words", known,
                   None if unread else cards_w - inc_w - partly_w + successor,
                   None if unread else cards_w - inc_w + successor,
                   None if unread else cards_w + successor,
                   "candidate: also assumes every `partly` card shrinks to the note the subject keeps about it (a "
                   "lower bound on the successor, not a finding). validated: only `incorporated` cards are replaced. "
                   "realized: no card was removed, so the account and notes are an addition."),
        comparison("independently maintained accounts: the inherited cards against the cards that stay plus one subject",
                   "accounts", cards_n, cards_n - inc_n + 1, cards_n - inc_n + 1, cards_n + 1,
                   "a `partly`, `referenced` or `outside` card stays an account of its own; nothing was retired on the "
                   "subject's evidence"),
    ]
    before_decls = len(set().union(*[v["decls"] for v in d.values()])) if d else 0
    stay_decls = len(set().union(*[v["decls"] for k, v in d.items() if k != "incorporated"])) if d else 0
    own = m["definitions_own"] + m["statements_own"]
    rows.append(comparison(
        "declarations to maintain: those the inherited cards cite against those the staying cards cite plus the "
        "subject's own", "declarations", None if unread else before_decls,
        None, None if unread else stay_decls + own, None if unread else before_decls + own,
        "names as cited, not resolved (objects.py resolves them); the subject's inherited copies are not added. A "
        "candidate needs the duplicate and identity findings and is unknown here."))
    return rows


# ----------------------------------------------------------------------------------------------- the baseline

def build(snapshot, map_dir):
    snap, pins, recs = snapshot["dir"], snapshot["pins"], snapshot["records"]
    by_id = {r["id"]: r for r in recs}
    read = [r for r in recs if not str(r.get("read", "ok")).startswith("unread")]
    unread = len(recs) - len(read)
    cur = [r for r in read if r.get("current")]
    hist = [r for r in read if not r.get("current")]
    measures, tables, unknowns = [], [], []
    inputs = A.input_pins(snapshot, ("records.jsonl", "revisions.jsonl"))
    for path, sha in sorted(((pins.get("repository") or {}).get("files") or {}).items()):
        inputs[path] = sha
    inputs["foundations"] = ",".join(f.get("id", "") for f in pins.get("foundations") or []) or None

    def measure(nm, value, unit, status="measured", note=None):
        measures.append({"name": nm, "value": value, "unit": unit, "status": status, **({"note": note} if note else {})})

    def is_inquiry(r):
        return r.get("kind") == "opportunity" or (r.get("kind") in A.STATEFUL and (r.get("state") or "open") == "open")
    inquiries = [r for r in cur if is_inquiry(r)]
    closed = [r for r in cur if r.get("kind") in A.STATEFUL and not is_inquiry(r)]
    accounts = [r for r in cur if not is_inquiry(r) and r.get("kind") not in A.STATEFUL]
    origins = sorted({o for r in read for o in r.get("origin_commissions") or []})
    cards = (snapshot["cards"] or {}).get("cards") or {}
    subjects = sorted((snapshot["cards"] or {}).get("subjects") or {})

    # ---- authored words of the population
    w_cur, w_hist = sum(words(r.get("body")) for r in cur), sum(words(r.get("body")) for r in hist)
    rev_path = snap / "revisions.jsonl"
    if rev_path.is_file():
        earlier = [t for row in common.read_jsonl(rev_path) for t in row.get("texts") or []]
        w_rev, n_rev = sum(words(t.get("body")) for t in earlier), len(earlier)
    else:
        w_rev = n_rev = None
        unknowns.append({"what": "words in earlier revisions", "count": None, "why": "revisions.jsonl was not pulled"})
    measure("records", len(recs), "records", note="the fixed population: every record at the pinned memory commit")
    measure("independently_maintained_accounts", len(accounts), "records",
            note="current records that state something (findings, objections, notes, decisions): each is edited and "
                 "reviewed on its own. The two maintained subjects are counted apart and replace none of them yet.")
    measure("independent_inquiries", len(inquiries), "records",
            note="current open questions, hypotheses and obligations, and opportunities")
    measure("closed_inquiry_records", len(closed), "records", note="current questions, hypotheses and obligations "
                                                                  "that are settled or withdrawn")
    measure("historical_records", len(hist), "records", note="retired; recoverable history, not current accounts")
    measure("origin_commissions", len(origins), "commissions",
            note="distinct commissions under which records were created: lines of inquiry as commissioned")
    measure("maintained_subjects", len(subjects), "subjects")
    measure("authored_words_current_records", w_cur, "words", note="bodies of current records; frontmatter excluded")
    measure("authored_words_historical_records", w_hist, "words", note="bodies of retired records")
    measure("authored_words_earlier_revisions", w_rev, "words", "measured" if w_rev is not None else "unknown",
            note=None if n_rev is None else f"{n_rev} earlier texts of revised records: recoverable history")
    no_lean = [r for r in cur if not r.get("citations")]
    placed_no_lean = [r for r in no_lean if r["id"] in cards]
    measure("current_records_without_lean", len(no_lean), "records", note="cite no declaration")
    measure("authored_words_current_records_without_lean", sum(words(r.get("body")) for r in no_lean), "words")
    measure("current_records_without_lean_with_a_disposition", len(placed_no_lean), "records",
            note="coverage of material without Lean: those a maintained subject has a disposition for")
    if unread:
        unknowns.append({"what": "words of unread records", "count": unread, "why": "the record was not read"})

    def by_kind(sel):
        out = {}
        for r in sel:
            k = r.get("kind") or "(none)"
            n, w = out.get(k, (0, 0))
            out[k] = (n + 1, w + words(r.get("body")))
        return out
    kc, kh = by_kind(cur), by_kind(hist)
    order = [k for k in A.KINDS if k in kc or k in kh] + sorted(k for k in set(kc) | set(kh) if k not in A.KINDS)
    tables.append({"id": "words-by-kind", "title": "Authored words of the population by kind",
                   "columns": ["kind", "current records", "current words", "historical records", "historical words"],
                   "rows": [[k, kc.get(k, (0, 0))[0], kc.get(k, (0, 0))[1], kh.get(k, (0, 0))[0], kh.get(k, (0, 0))[1]]
                            for k in order] + [["total", len(cur), w_cur, len(hist), w_hist]],
                   "note": "words are whitespace-separated tokens of the body; frontmatter is not counted"})

    # ---- measures other stages supply
    stage_rows = []
    for nm, (stage, names) in FROM_STAGES.items():
        got, why = stage_measures(map_dir, stage)
        m = next((got[n] for n in names if got and n in got), None)
        if m is None:
            why = why or f"{stage}.json has no measure named {' or '.join(names)}"
            measure(nm, None, "unknown", "unknown", why)
            unknowns.append({"what": nm, "count": None, "why": why})
            stage_rows.append([nm, "", "unknown", why])
        else:
            status = m.get("status") if m.get("status") in ("measured", "estimate", "unknown") else "unknown"
            measure(nm, m.get("value"), m.get("unit") or "count", status,
                    f"from {stage}.json measure `{m.get('name')}`" + (f": {m['note']}" if m.get("note") else ""))
            stage_rows.append([nm, "" if m.get("value") is None else m.get("value"), status, f"{stage}.json `{m.get('name')}`"])
        p = pathlib.Path(map_dir) / f"{stage}.json"
        if p.is_file():
            inputs[f"map/{stage}.json"] = file_digest(p)
    tables.append({"id": "from-other-stages", "title": "Population measures the object and text stages supply",
                   "columns": ["measure", "value", "status", "source or reason"], "rows": stage_rows,
                   "note": "definitions, statements, proofs, repetition and ownership need the Lean and the text "
                           "read; this stage does not estimate them"})

    # ---- the maintained subjects: authored against generated, and the same contributions on both sides
    counted, comparisons, subj = {}, [], []
    for s in subjects:
        subj.append(subject_measures(snap, s, cards, by_id, counted))
    disp_rows, file_rows, own_rows = [], [], []
    for m in subj:
        for dname in [x for x in A.DISPOSITIONS if x in m["dispositions"]] + sorted(set(m["dispositions"]) - set(A.DISPOSITIONS)):
            v = m["dispositions"][dname]
            disp_rows.append([m["subject"], dname, v["cards"], v["words"], v["citations"], len(v["decls"]), v["open"],
                              v["historical"], v["revised_since"], v["unread"]])
        for role in ("authored", "copied", "generated"):
            sel = [f for f in m["files"] if f["role"] == role and not f["shared"]]
            file_rows.append([m["subject"], role, len(sel), sum(f["words"] or 0 for f in sel),
                              sum(f["bytes"] for f in sel), ", ".join(sorted({f["what"] for f in sel}))])
        own_rows.append([m["subject"], m["account_words"], m["note_words_cards"], m["note_words_declarations"],
                         m["definitions_own"], m["statements_own"], m["definitions_copied"], m["statements_copied"],
                         m["embedded_statements"], m["blocks"].get("open", 0), m["blocks"].get("argued", 0),
                         m["blocks"].get("limit", 0), len(m["legacy_declarations"])])
        for c in subject_comparisons(m):
            comparisons.append({"scope": m["subject"], **c})
    shared_root = [(p, "generated") for p in ("cards.json", "cards.md", "index.html")] + [("README.md", "authored")]
    for name_, role in shared_root:
        p = snap / SUBJECTS_DIR / name_
        if p.is_file():
            text = read_text(p)
            file_rows.append(["(all subjects)", role, 1, words(text), p.stat().st_size, name_])
    tables.append({"id": "subject-inherited", "title": "The inherited cards each subject took up, by what became of them",
                   "columns": ["subject", "disposition", "cards", "words", "citations", "distinct declarations cited",
                               "open or with Open… sections", "now historical", "revised since read", "unread"],
                   "rows": disp_rows,
                   "note": "words and citations of the cards as they stand at the pinned commit. Only `incorporated` "
                           "counts as replaced, and only as validated; no card was removed."})
    tables.append({"id": "subject-text", "title": "Each subject's own text and statements",
                   "columns": ["subject", "account words", "words of card notes", "words of declaration notes",
                               "definitions stated", "theorems stated", "definitions in inherited copies",
                               "theorems in inherited copies", "passages embedding statements", "open items",
                               "argued items", "limits", "inherited declarations with a recorded fate"],
                   "rows": own_rows,
                   "note": "statements are counted from facts.json (generated from the Lean at the facts' build); an "
                           "open item in the account is open work that moved or was restated, never a reduction"})
    tables.append({"id": "authored-generated", "title": "Authored text, copies and generated output of the subjects",
                   "columns": ["subject", "role", "files", "words", "bytes", "what"], "rows": file_rows,
                   "note": "a file two subjects use is counted once, under the first; generated output is never "
                           "added to authored words"})

    # ---- the population in the three columns
    inc = [rid for rid, c in cards.items() if any(t["disposition"] == "incorporated" for t in c.get("treated") or [])]
    partly = [rid for rid, c in cards.items() if rid not in inc and any(t["disposition"] == "partly" for t in c.get("treated") or [])]
    inc_cur = [rid for rid in inc if (by_id.get(rid) or {}).get("current")]
    w_inc = sum(words((by_id.get(rid) or {}).get("body")) for rid in inc_cur)
    w_partly = sum(words((by_id.get(rid) or {}).get("body")) for rid in partly if (by_id.get(rid) or {}).get("current"))
    successor_words = sum(m["account_words"] + m["note_words_cards"] + m["note_words_declarations"] for m in subj)
    repeated = next((m for m in measures if m["name"] == "repeated_words_removable_if_kept_once"), {})
    rep = repeated.get("value") if isinstance(repeated.get("value"), int) else None
    comparisons.insert(0, {"scope": "population", **comparison(
        "authored words: current records against the records that stay plus the subjects' accounts and notes",
        "words", None if unread else w_cur,
        None if unread or rep is None else w_cur - w_inc - rep + successor_words,
        None if unread else w_cur - w_inc + successor_words,
        None if unread else w_cur + successor_words,
        "validated: the current `incorporated` cards of every subject, each counted once. candidate: also takes "
        "the text stage's upper estimate of repeated wording kept once; it covers repeated text only. What "
        "identical statements, copied definitions and inherited residue could release needs the object findings "
        "and the decisions on them, and is not in any column.")})
    comparisons.insert(1, {"scope": "population", **comparison(
        "independently maintained accounts and inquiries: current records against those that stay plus the subjects",
        "accounts", len(cur), None, len(cur) - len(inc_cur) + len(subjects), len(cur) + len(subjects),
        "a card-to-account ratio measures neither content nor savings; shown because the design asks for the count")})
    tables.append({"id": "compression", "title": "Before and after, in three columns that are never merged",
                   "columns": ["scope", "measure", "unit", "before", "candidate after (estimate)", "candidate 1 − after/before",
                               "validated after", "validated change", "validated 1 − after/before",
                               "realized after", "realized change", "realized 1 − after/before"],
                   "rows": [[c["scope"], c["measure"], c["unit"], show(c["before"]), show(c["candidate"]["after"]),
                             show(c["candidate"]["one_minus_after_over_before"]), show(c["validated"]["after"]),
                             show(c["validated"]["change"]), show(c["validated"]["one_minus_after_over_before"]),
                             show(c["realized"]["after"]), show(c["realized"]["change"]),
                             show(c["realized"]["one_minus_after_over_before"])] for c in comparisons],
                   "note": "realized: nothing has been deleted from the deck, so the realized reduction is zero and the "
                           "successor's text is an addition (a negative 1 − after/before is growth). validated: a "
                           "subject records the card as incorporated; it authorizes no deletion. candidate: an "
                           "estimate, shown only where a stated assumption gives one. `unknown` is never zero."})
    measure("realized_reduction_records", 0, "records", note="no record was removed on a subject's evidence")
    measure("realized_reduction_words", 0, "words", note="no card text was removed; the subjects' text is an addition")
    measure("validated_replacement_records", len(inc_cur), "records",
            note=f"current cards a subject records as incorporated ({len(inc)} with historical ones)")
    measure("validated_replacement_words", w_inc, "words", note="bodies of those cards")
    measure("candidate_reduction_words", None if rep is None else rep + w_inc, "words",
            "unknown" if rep is None else "estimate",
            "needs the text stage's estimate of repeated wording" if rep is None else
            "repeated wording kept once (the text stage's upper estimate) plus the incorporated cards; mathematical "
            "duplication is not included: it needs the identity findings and the decisions on them")
    measure("successor_authored_words", successor_words, "words",
            note="the subjects' accounts and legacy notes; their Lean and generated views are counted apart")
    measure("partly_incorporated_current_words", w_partly, "words",
            note="bodies of current cards recorded as partly: they stay whole in the successor cost")

    # ---- open work is never a saving
    open_rows = []
    for m in subj:
        cards_open = sum(v["open"] for v in m["dispositions"].values())
        open_rows.append([m["subject"], cards_open, m["blocks"].get("open", 0),
                          sum(v["open"] for k, v in m["dispositions"].items() if k != "incorporated")])
    tables.append({"id": "open-work", "title": "Open work on both sides (no credit for moving it)",
                   "columns": ["subject", "inherited cards that are open or have Open… sections",
                               "open items in the subject's account", "of those cards, not incorporated"],
                   "rows": open_rows,
                   "note": "counts of places where something is open, not of distinct questions: text.py inventories "
                           "the items. An item restated in the account and still on its card is counted on both sides."})

    # ---- what the stages found so far, by who can finish it
    work = {}
    fdir = pathlib.Path(map_dir) / "findings"
    for p in sorted(fdir.glob("*.jsonl")) if fdir.is_dir() else []:
        inputs[f"map/findings/{p.name}"] = file_digest(p)
        for f in common.read_jsonl(p):
            k = (f.get("stage") or p.stem, f.get("class") or "?", f.get("work") or "unexamined")
            g = work.setdefault(k, [0, set()])
            g[0] += 1
            g[1].add(f.get("group"))
    tables.append({"id": "work", "title": "Findings so far, by who can finish them",
                   "columns": ["stage", "class", "work", "findings", "groups (decisions)"],
                   "rows": [[a, b, c, v[0], len(v[1])] for (a, b, c), v in sorted(work.items())],
                   "note": "from the findings files present in the map directory when this stage ran; a group is "
                           "decided once"})
    measure("findings_so_far", sum(v[0] for v in work.values()), "findings",
            note="all stages' findings present when the baseline ran")
    measure("mechanically_completed_consolidations", 0, "records",
            note="the map is read-only: it proposes, and nothing in the memory was changed")

    out = {"stage": STAGE, "snapshot": pins.get("memory_commit"), "inputs": {k: v for k, v in inputs.items() if v},
           "counting_rules": RULES, "measures": measures, "tables": tables, "comparisons": comparisons,
           "unknowns": sorted(unknowns, key=lambda u: str(u["what"])),
           "pins": {"memory_commit": pins.get("memory_commit"),
                    "repository_commit": (pins.get("repository") or {}).get("commit"),
                    "foundations": pins.get("foundations") or [],
                    "treatment_revisions": {m["subject"]: {"facts_build": m["facts_build"], "facts_digest": m["facts_digest"],
                                                           "account_sha256": (pins.get("repository") or {}).get("files", {}).get(
                                                               f"CascadeMemory/subjects/{m['subject']}/account.md")}
                                            for m in subj},
                    "exclusions": ["frontmatter", "review texts (not served)", "generated views from authored words",
                                   "earlier revisions from current words", "the case bank", "workspace and archive files"]}}
    return out


def show(v):
    return "unknown" if v is None else v


def run(snapshot_dir, out_dir):
    snapshot = A.load_snapshot(snapshot_dir)
    out_dir = pathlib.Path(out_dir)
    baseline = build(snapshot, out_dir)
    common.write_json(out_dir / "baseline.json", baseline)
    return baseline


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit of the snapshot (default: the latest)")
    ap.add_argument("--out", help="output directory (default: map/<commit>/); other stages' files are read from it")
    a = ap.parse_args(argv)
    commit = a.snapshot or common.latest_snapshot()
    if not commit:
        raise SystemExit("no snapshot: run pull.py first")
    baseline = run(common.snapshot_dir(commit), a.out or common.map_dir(commit))
    for m in baseline["measures"]:
        print(f"{m['name']} {'unknown' if m['value'] is None else m['value']} ({m['status']})")
    print(f"unknowns {len(baseline['unknowns'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
