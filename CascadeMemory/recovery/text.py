#!/usr/bin/env python3
"""Recovery map, text stage (CE-35, design §12): what the words of every record say about themselves.

    python3 CascadeMemory/recovery/text.py [--snapshot COMMIT] [--out DIR]

Reads snapshot/<commit>/records.jsonl and writes map/<commit>/text.json and map/<commit>/findings/text.jsonl:

  1. historical residue    Books, old commission codes, RR, Gen 9, Version N, former ids, migration boilerplate,
                           machine locations and the families the data shows; each occurrence with a role
  2. what a record holds   claims, definitions, examples, counterexamples, qualifications, proofs, unfinished
                           arguments, open questions, objections, replies, dependencies, by conventional markers
  3. material without Lean records that cite no declaration: what they are and whether they touch formal cards
  4. vocabulary            names in use, lexical variants, co-used labels, differing glosses, prose and Lean names
  5. repeated explanations the same or nearly the same paragraph in more than one current card

Read-only, deterministic, standard library only, no model. Every rule is a fixed pattern; what no pattern decided
is counted as unclassified and listed under `unknowns`. Card text stays in the data directory."""
import argparse
import hashlib
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common                                                               # noqa: E402
import text_items as items                                                  # noqa: E402
import text_md as md                                                        # noqa: E402
import text_repeat as repeat                                                # noqa: E402
import text_residue as residue                                              # noqa: E402
import text_vocab as vocab                                                  # noqa: E402

STAGE = "text"
EXAMPLES = ("pbh57f6j", "bt83khkp", "z68empv6", "tk4nzz6m", "w3pd8x7r", "ecd48k28")      # named in design §12
EXCERPT_CHARS = 300          # the 15 December examination read titles and search excerpts of about this length
# Read once by the author of the rules, on the snapshot at memory commit 700b1109; not recomputed by a run.
HAND_CHECK = ("Heuristic, with limited precision. Hand check of 17 December 2026 on 1,274 current cards: of 20 "
              "sampled references classed mathematical, 18 were; of 20 classed provenance by a weak cue (a source "
              "word beside the marker, a parenthetical, an attribution), 17 were; 10 of 10 on labelled source "
              "lines were; of 20 left unclassified, about 8 were decidable by a reader, mostly as mathematical. "
              "Items in 7 sampled cards (37 marked blocks): a label, heading or lead was right about 9 times in "
              "10, a phrase match about 6 in 10. Repeats are found by shared four-word runs, so a paraphrase is "
              "not found. Prose definitions are found only where the term is set in bold, italics or quotes "
              "beside a defining verb.")
FINDING_ROLES = ("mathematical", "provenance", "structural", "unclassified")
ROLE_WORDS = {"mathematical": "in place of mathematics", "provenance": "on source lines",
              "structural": "in its title, headings or concept labels", "unclassified": "in a role no rule decided"}


def card(rec):
    return common.member("card", rec["id"], pin=rec.get("revision"), label=rec.get("title"))


def is_current(rec):
    return bool(rec.get("current", True))


def readable(rec):
    return str(rec.get("read", "ok")) == "ok" and isinstance(rec.get("body"), str)


def targets(rec):
    """Ids this record is related to, both directions, with the relation name: [(other id, relation, direction)]."""
    out = []
    fm = rec.get("frontmatter") or {}
    rel = rec.get("relations_out") if rec.get("relations_out") is not None else fm.get("relations") or []
    for r in rel:
        if not isinstance(r, dict):
            continue
        to = r.get("target") if isinstance(r.get("target"), str) else r.get("to")
        if isinstance(to, str):
            out.append((to, str(r.get("relation") or r.get("type") or "?"), "out"))
            continue
        for k, v in r.items():
            if k != "note" and isinstance(v, str) and md.is_key(v):
                out.append((v, k, "out"))
    for r in rec.get("inbound") or []:
        if isinstance(r, dict) and isinstance(r.get("from"), str):
            out.append((r["from"], str(r.get("relation") or "?"), "in"))
    return out


def measure(name, value, unit, status="measured", note=""):
    return {"name": name, "value": value, "unit": unit, "status": status, "note": note}


def tally(d, key, n=1):
    d[key] = d.get(key, 0) + n


# ---------------------------------------------------------------------------------------------- 1. residue

def residue_part(records, blocks_of):
    scans = {}
    for r in records:
        scans[r["id"]] = residue.scan_record(r, blocks_of[r["id"]])
    fam_role, fam_loc, fam_pat, cue = {}, {}, {}, {}
    cards_with = {}
    per_record = []
    look, look_recs, look_samples, cur_ids = {}, {}, {}, {}
    findings = []
    for r in sorted(records, key=lambda r: r["id"]):
        sc, cur = scans[r["id"]], is_current(r)
        col = 0 if cur else 1
        bl = blocks_of[r["id"]]
        body = r.get("body") or ""
        start_of_excerpt = body.find("\n") + 1 if body.startswith("#") else 0
        roles_here, fams_here = {}, {}
        in_scope = {k: False for k in ("named_text", "any_text", "named_text_with_pins", "named_displayed",
                                       "any_displayed", "named_stored_too", "named_excerpt")}
        for o in sc["occurrences"]:
            for table, key in ((fam_role, (o["family"], o["role"])), (fam_loc, (o["family"], o["location"])),
                               (fam_pat, (o["family"], o["pattern"])), (cue, (o["role"], o["cue"]))):
                e = table.setdefault(key, [0, 0, set(), set()])
                e[col] += 1
                e[2 + col].add(r["id"])
            named = o["family"] in residue.NAMED
            text_loc = o["location"] in residue.EXPOSITION
            shown = o["location"] in residue.DISPLAYED
            pin = o["role"] == "identifier"
            if shown and not pin:
                tally(roles_here, o["role"])
                tally(fams_here, o["family"])
            in_scope["named_text"] |= named and text_loc and not pin
            in_scope["any_text"] |= text_loc and not pin
            in_scope["named_text_with_pins"] |= named and text_loc
            in_scope["named_displayed"] |= named and shown and not pin
            in_scope["any_displayed"] |= shown and not pin
            in_scope["named_stored_too"] |= named
            if named and text_loc:
                line_start = 0
                if o["block"] is not None:
                    # offset of the block in the body is not kept; the block's first line is enough here
                    line_start = sum(len(s) + 1 for s in body.splitlines()[:bl[o["block"]]["line"] - 1])
                in_scope["named_excerpt"] |= o["location"] == "title" or \
                    line_start + o["start"] < start_of_excerpt + EXCERPT_CHARS
        for k, v in in_scope.items():
            if v:
                cards_with.setdefault(k, [set(), set()])[col].add(r["id"])
        for shape, s in sc["lookalikes"]:
            tally(look, shape)
            look_recs.setdefault(shape, set()).add(r["id"])
            ss = look_samples.setdefault(shape, set())
            if len(ss) < 40:
                ss.add(s)
        for kind, s in sc["current_ids"]:
            e = cur_ids.setdefault(kind, [0, set()])
            e[0] += 1
            e[1].add(r["id"])
        per_record.append([{"card": r["id"]}, "current" if cur else "historical", r.get("kind") or "",
                           sum(roles_here.values()), roles_here.get("mathematical", 0),
                           roles_here.get("provenance", 0), roles_here.get("structural", 0),
                           roles_here.get("unclassified", 0),
                           sum(1 for o in sc["occurrences"] if o["role"] == "identifier"),
                           " ".join(f"{f}:{n}" for f, n in sorted(fams_here.items()))])
        if cur:
            findings += residue_findings(r, sc, bl)
    return {"scans": scans, "fam_role": fam_role, "fam_loc": fam_loc, "fam_pat": fam_pat, "cue": cue,
            "cards_with": cards_with, "per_record": per_record, "look": look, "look_recs": look_recs,
            "look_samples": look_samples, "cur_ids": cur_ids, "findings": findings}


def context_text(rec, o, bl):
    if o.get("block") is not None:
        return bl[o["block"]]["text"]
    if o["location"] == "title":
        return rec.get("title") or ""
    if o["location"] == "relation-note":
        rel = (rec.get("frontmatter") or {}).get("relations") or rec.get("relations_out") or []
        n = o.get("relation", 0)
        return str(rel[n].get("note") or "") if n < len(rel) and isinstance(rel[n], dict) else o["text"]
    return o["text"]


def residue_findings(rec, sc, bl):
    """One finding per card, family and role (source lines whose pins are all kept in the metadata are a finding
    of their own, since only those can be handled by rule). Stored metadata and formal identifiers raise none."""
    groups = {}
    for o in sc["occurrences"]:
        if o["role"] not in FINDING_ROLES or o["location"] not in residue.DISPLAYED:
            continue
        key = o["role"]
        if o["role"] == "provenance" and o.get("pin_status") == "kept" and not o["mixed"]:
            key = "provenance/pin-kept"
        groups.setdefault((o["family"], key), []).append(o)
    out = []
    for (fam, key), occ in sorted(groups.items()):
        role = key.split("/")[0]
        statuses = [o.get("pin_status") or "none" for o in occ] if role == "provenance" else []
        mixed = any(o["mixed"] for o in occ)
        work = residue.work_of(role, statuses, mixed)
        marks, evidence, lost = [], [], []
        for o in occ:
            ctx = context_text(rec, o, bl)
            marks.append([o["location"], o["text"], common.text_digest(ctx, 12)])
            lost += o.get("lost_pins") or []
            if len(evidence) < 3:
                where = f"line {o['line']}" if o.get("line") else o["location"]
                evidence.append({"what": f"{o['text']} ({o['cue']}, {where})",
                                 "source": f"{rec.get('file') or rec['id']}@{rec.get('revision') or '?'}",
                                 "excerpt": md.excerpt(ctx, o["start"], o["end"], 180) if ctx != o["text"]
                                 else o["text"]})
        if role == "mathematical":
            risk = residue.AT_RISK["mathematical"]
        elif role == "provenance":
            if key.endswith("pin-kept"):
                risk = residue.AT_RISK["pin-kept"]
            elif lost:
                risk = residue.AT_RISK["pin-only-here"].format(pins=", ".join(sorted(set(lost))[:5]))
            elif "kept-with-prose" in statuses:
                risk = residue.AT_RISK["pin-kept-with-prose"]
            else:
                risk = residue.AT_RISK["pin-none"]
            if mixed:
                risk += " At least one of these lines also uses the reference mathematically."
        else:
            risk = residue.AT_RISK[role]
        n = len(occ)
        strings = sorted({o["text"] for o in occ})
        summary = (f"Card {rec['id']} has {n} {fam} reference{'s' if n != 1 else ''} {ROLE_WORDS[role]}"
                   + (", every pin on those lines also kept in its metadata" if key.endswith("pin-kept") else "")
                   + f": {', '.join(strings[:4])}{' …' if len(strings) > 4 else ''}.")
        out.append(common.finding(
            STAGE, "historical-residue", "residue",
            [card(rec), common.member("name", f"residue/{fam}/{key}")],
            {"family": fam, "role": key, "marks": sorted(marks)}, summary, evidence, work=work,
            group=f"residue:{fam}:{key.replace('/', ':')}",
            reach={"cards": 1, "occurrences": n,
                   "low_confidence": sum(1 for o in occ if o["low_confidence"])},
            at_risk=risk))
    return out


def residue_tables(part, records):
    n_cur = sum(1 for r in records if is_current(r))
    n_hist = len(records) - n_cur
    tables, measures, unknowns = [], [], []

    def rows(table):
        out = []
        for key, (c, h, cs, hs) in sorted(table.items()):
            out.append(list(key) + [c, len(cs), h, len(hs)])
        return out

    fr = []
    for (fam, role), (c, h, cs, hs) in sorted(part["fam_role"].items()):
        fr.append([fam, "yes" if fam in residue.NAMED else "found in the data", role, c, len(cs), h, len(hs)])
    tables.append({"id": "residue-family-role", "title": "Historical residue by marker family and role",
                   "columns": ["family", "named in design §12", "role", "occurrences, current cards",
                               "current cards", "occurrences, historical records", "historical records"],
                   "rows": fr,
                   "note": "Roles are decided by fixed rules (text_residue.py). identifier: part of a formal "
                           "name, path, URL or stored pin, kept as it is. One stretch of text is counted once, "
                           "under the longest marker that covers it."})
    tables.append({"id": "residue-family-location", "title": "Historical residue by family and where it sits",
                   "columns": ["family", "location", "occurrences, current cards", "current cards",
                               "occurrences, historical records", "historical records"],
                   "rows": rows(part["fam_loc"]), "note": "title, heading and body are the exposition; "
                   "concepts, relation-note, version-field and frontmatter are displayed metadata; former-id, "
                   "revision-note and citation are stored metadata (recoverable history outside the exposition)."})
    tables.append({"id": "residue-family-pattern", "title": "Historical residue by family and pattern",
                   "columns": ["family", "pattern", "occurrences, current cards", "current cards",
                               "occurrences, historical records", "historical records"],
                   "rows": rows(part["fam_pat"]),
                   "note": "Low-confidence patterns (a bare letter-digit code or a bare N can be a variable): "
                           + ", ".join(f"{f}/{p}" for f, p in sorted(residue.LOW_CONFIDENCE)) + "."})
    tables.append({"id": "residue-role-cue", "title": "Which rule decided each role",
                   "columns": ["role", "rule", "occurrences, current cards", "current cards",
                               "occurrences, historical records", "historical records"],
                   "rows": rows(part["cue"]), "note": "A reader can discount a rule they do not trust."})
    tables.append({"id": "residue-records", "title": "Historical residue per record",
                   "columns": ["card", "standing", "kind", "occurrences shown to a reader", "mathematical",
                               "provenance", "structural", "unclassified", "inside identifiers and pins",
                               "families"],
                   "rows": [row for row in part["per_record"] if row[3] or row[8]],
                   "note": "Records with no occurrence are left out."})
    by_id = {r["id"]: r for r in records}
    ex = []
    for i in EXAMPLES:
        r = by_id.get(i)
        if r is None:
            ex.append([{"card": i}, "not in the snapshot", 0, "", "", ""])
            continue
        occ = [o for o in part["scans"][i]["occurrences"] if o["location"] in residue.DISPLAYED]
        fams, roles = {}, {}
        for o in occ:
            tally(fams, o["family"])
            tally(roles, o["role"])
        ex.append([{"card": i}, "current" if is_current(r) else "historical", len(occ),
                   " ".join(f"{k}:{v}" for k, v in sorted(fams.items())),
                   " ".join(f"{k}:{v}" for k, v in sorted(roles.items())),
                   "; ".join(sorted({f"{o['text']} [{o['role']}, {o['location']}]" for o in occ
                                     if o["role"] in ("mathematical", "structural", "unclassified")})[:12])])
    tables.append({"id": "residue-examples", "title": "The six example cards of design §12, rechecked",
                   "columns": ["card", "standing", "occurrences shown to a reader", "families", "roles",
                               "references in titles, in place of mathematics, or undecided"],
                   "rows": ex, "note": "Counts are over title, headings, body, concepts, relation notes and the "
                                       "version field."})
    tables.append({"id": "residue-lookalikes", "title": "Code-shaped strings no marker family claimed",
                   "columns": ["shape", "occurrences", "records", "examples"],
                   "rows": sorted(([shape, n, len(part["look_recs"][shape]),
                                    " ".join(sorted(part["look_samples"][shape])[:8])]
                                   for shape, n in part["look"].items()), key=lambda r: (-r[1], r[0])),
                   "note": "Letters and digits shaped like a register row or a code (C1, T3, K0-10). Many are a "
                           "card's own labels for its cases; some are rows of earlier registers. Not classified."})
    tables.append({"id": "residue-current-identifiers", "title": "Identifiers recognized as current, not residue",
                   "columns": ["kind", "occurrences", "records"],
                   "rows": sorted([k, n, len(s)] for k, (n, s) in part["cur_ids"].items()),
                   "note": "Case ids, bank draws, library entries and release numbers in body text."})

    cw = part["cards_with"]

    def cur(k):
        return len(cw.get(k, [set(), set()])[0])

    def hist(k):
        return len(cw.get(k, [set(), set()])[1])

    measures += [
        measure("residue_current_cards_title_or_body_named_families", cur("named_text"), "current cards",
                note=f"Of {n_cur} current cards: at least one marker of a family named in design §12 in the "
                     "title, a heading or the body, not counting markers inside formal names, paths and URLs. "
                     "The figure to set beside 'at least 609 of 1,264' (15 December, titles and search "
                     "excerpts): this one reads full bodies, at this snapshot's population."),
        measure("residue_current_cards_title_or_excerpt_named_families", cur("named_excerpt"), "current cards",
                status="estimate",
                note=f"The same families within the title or the first {EXCERPT_CHARS} characters of the body, "
                     "pins included: what a reading of titles and short excerpts finds on this population. If it "
                     "is far below 609, the 15 December examination searched more text than that; its exact "
                     "method is not recorded in the design."),
        measure("residue_current_cards_title_or_body_named_families_with_pins", cur("named_text_with_pins"),
                "current cards", note="As the first figure, also counting markers inside formal names, paths "
                                      "and URLs."),
        measure("residue_current_cards_title_or_body_any_family", cur("any_text"), "current cards",
                note="Adds the families found in the data: current commission codes, participants, returns, "
                     "pull requests and issues, register rows, phase labels."),
        measure("residue_current_cards_displayed_named_families", cur("named_displayed"), "current cards",
                note="Title, headings, body, concepts, relation notes and the version field (version: N)."),
        measure("residue_current_cards_displayed_any_family", cur("any_displayed"), "current cards"),
        measure("residue_current_cards_anywhere_named_families", cur("named_stored_too"), "current cards",
                note="Adds stored metadata: former ids, revision notes, citations."),
        measure("residue_historical_records_title_or_body_named_families", hist("named_text"),
                "historical records", note=f"Of {n_hist} records that are not current cards."),
        measure("residue_historical_records_anywhere_named_families", hist("named_stored_too"),
                "historical records"),
    ]
    role_tot = {}
    for (fam, role), (c, h, cs, hs) in part["fam_role"].items():
        e = role_tot.setdefault(role, [0, set(), 0])
        e[0] += c
        e[1] |= cs
        e[2] += h
    for role in residue.ROLES:
        c, cs, h = role_tot.get(role, [0, set(), 0])
        measures.append(measure(f"residue_occurrences_{role}", c, "occurrences in current cards",
                                note=f"In {len(cs)} current cards; {h} more in historical records."))
    unknowns.append({"what": "residue occurrences whose role no rule decided",
                     "why": "the sentence gives neither a source cue nor a mathematical cue",
                     "count": role_tot.get("unclassified", [0])[0] + role_tot.get("unclassified", [0, 0, 0])[2]})
    unknowns.append({"what": "code-shaped strings no marker family claimed (table residue-lookalikes)",
                     "why": "a card's own case labels and rows of earlier registers look alike",
                     "count": sum(part["look"].values())})
    low = sum(c + h for (f, p), (c, h, cs, hs) in part["fam_pat"].items() if (f, p) in residue.LOW_CONFIDENCE)
    unknowns.append({"what": "occurrences matched by a low-confidence pattern (bare B1–B4, bare N, g9, CP-nn, "
                             "revision nn, #nn)",
                     "why": "the same string can be a variable or an ordinary number; counted in their family",
                     "count": low})
    return tables, measures, unknowns


# ---------------------------------------------------------------------------- 2. contents, 3. without Lean

def contents_part(records, blocks_of):
    contents = {r["id"]: items.record_items(r, blocks_of[r["id"]]) for r in records}
    tables, measures, unknowns = [], [], []
    rec_rows, item_rows = [], []
    tot = {t: [0, 0, 0, 0, 0] for t in items.TYPES}          # items cur, strong cur, records cur, items hist, recs
    how_tot = {}
    for r in sorted(records, key=lambda r: r["id"]):
        c, cur = contents[r["id"]], is_current(r)
        for t in items.TYPES:
            if cur:
                tot[t][0] += c["counts"][t]
                tot[t][1] += c["strong"][t]
                tot[t][2] += 1 if c["counts"][t] else 0
            else:
                tot[t][3] += c["counts"][t]
                tot[t][4] += 1 if c["counts"][t] else 0
        rec_rows.append([{"card": r["id"]}, "current" if cur else "historical", r.get("kind") or "", c["words"],
                         c["prose_blocks"]] + [c["counts"][t] for t in items.TYPES] +
                        [c["declared_dependencies"], c["questions"], c["unmarked_blocks"], c["unmarked_words"]])
        if cur:
            for it in c["items"]:
                for t, how in it["types"].items():
                    tally(how_tot, (t, how))
                item_rows.append([{"card": r["id"]}, it["line"], it["section"][:60],
                                  " ".join(f"{t}({how})" for t, how in sorted(it["types"].items())),
                                  it["words"], md.excerpt(it["text"], 0, 0, 110)])
    tables.append({"id": "record-contents", "title": "What each record contains",
                   "columns": ["card", "standing", "kind", "words", "prose blocks"] + list(items.TYPES) +
                              ["declared dependencies", "question sentences", "unmarked blocks", "unmarked words"],
                   "rows": rec_rows,
                   "note": "An item is a paragraph or list entry that a conventional marker claimed: a label, "
                           "the heading above it, or a phrase. One block can count under several types. Unmarked "
                           "blocks are prose no marker claimed: they may hold claims stated plainly."})
    tables.append({"id": "record-items", "title": "The items of each current card",
                   "columns": ["card", "line", "section", "types (how recognized)", "words", "opening words"],
                   "rows": item_rows,
                   "note": "What a consolidation of this card has to carry or account for. how: label, section, "
                           "lead (first paragraph, by the record's kind), phrase, question."})
    tables.append({"id": "contents-totals", "title": "Items by type",
                   "columns": ["type", "items in current cards", "of which by label, heading or lead",
                               "current cards with one", "items in historical records",
                               "historical records with one"],
                   "rows": [[t] + tot[t] for t in items.TYPES],
                   "note": "Recognized by label, heading or lead is the firmer figure; a phrase match is weaker "
                           "(\"because\" marks an argument, not always a proof)."})
    tables.append({"id": "contents-recognition", "title": "How items were recognized (current cards)",
                   "columns": ["type", "how", "items"],
                   "rows": [[t, how, n] for (t, how), n in sorted(how_tot.items())], "note": ""})
    cur = [r for r in records if is_current(r)]
    for t in items.TYPES:
        measures.append(measure(f"items_{t}", tot[t][0], "items in current cards",
                                note=f"{tot[t][1]} by label, heading or lead; in {tot[t][2]} cards. Pattern "
                                     "counts, not a reading."))
    um = sum(contents[r["id"]]["unmarked_blocks"] for r in cur)
    umw = sum(contents[r["id"]]["unmarked_words"] for r in cur)
    measures.append(measure("items_total_marked_blocks", sum(len(contents[r["id"]]["items"]) for r in cur),
                            "blocks in current cards", note="Prose blocks at least one marker claimed."))
    measures.append(measure("declared_dependencies", sum(contents[r["id"]]["declared_dependencies"] for r in cur),
                            "depends_on relations of current cards"))
    unknowns.append({"what": "prose blocks of current cards that no marker claimed",
                     "why": f"no label, heading or phrase matched ({umw} words); they may hold plain claims",
                     "count": um})
    return contents, tables, measures, unknowns


def no_lean_part(records, contents):
    by_id = {r["id"]: r for r in records}
    absent = sum(1 for r in records if r.get("citations") is None)

    def cites(r):
        c = r.get("citations")
        if c is None:
            c = (r.get("frontmatter") or {}).get("lean")
        return c or []

    formal = {r["id"] for r in records if cites(r)}
    rows, by_kind, char_tot = [], {}, {}
    totals = {"records": 0, "words": 0, "linked": 0, "isolated": 0, "unfinished": 0, "open": 0}
    hist_n = hist_w = 0
    for r in sorted(records, key=lambda r: r["id"]):
        if cites(r):
            continue
        c = contents[r["id"]]
        if not is_current(r):
            hist_n += 1
            hist_w += c["words"]
            continue
        rel = targets(r)
        to_formal = sorted({i for i, _, _ in rel if i in formal})
        known = sorted({i for i, _, _ in rel if i in by_id})
        ch = items.character(r, c)
        k = r.get("kind") or "?"
        e = by_kind.setdefault(k, {"records": 0, "words": 0, "linked": 0, "isolated": 0, "chars": {},
                                   "unfinished": 0, "open": 0, "claims": 0})
        e["records"] += 1
        e["words"] += c["words"]
        e["linked"] += 1 if to_formal else 0
        e["isolated"] += 0 if known else 1
        e["unfinished"] += 1 if c["counts"]["unfinished"] else 0
        e["open"] += 1 if c["counts"]["open_question"] else 0
        e["claims"] += c["counts"]["claim"]
        tally(e["chars"], ch)
        tally(char_tot, ch)
        totals["records"] += 1
        totals["words"] += c["words"]
        totals["linked"] += 1 if to_formal else 0
        totals["isolated"] += 0 if known else 1
        totals["unfinished"] += 1 if c["counts"]["unfinished"] else 0
        totals["open"] += 1 if c["counts"]["open_question"] else 0
        rows.append([{"card": r["id"]}, k, r.get("grade") or "", r.get("state") or "", c["words"], ch,
                     len(c["items"]), c["counts"]["claim"], c["counts"]["unfinished"],
                     c["counts"]["open_question"], c["counts"]["objection"], len(known), len(to_formal),
                     " ".join(to_formal[:6])])
    tables = [
        {"id": "no-lean-by-kind", "title": "Current cards that cite no Lean, by kind",
         "columns": ["kind", "cards", "words", "related to a card that cites Lean", "related to no card",
                     "with an unfinished item", "with an open question", "claim items", "what they mostly are"],
         "rows": [[k, e["records"], e["words"], e["linked"], e["isolated"], e["unfinished"], e["open"],
                   e["claims"], " ".join(f"{c}:{n}" for c, n in sorted(e["chars"].items()))]
                  for k, e in sorted(by_kind.items())],
         "note": "A card cites Lean when its `citations` list is not empty. What a card mostly is comes from its "
                 "kind and its marked items (text_items.character): a reading aid."},
        {"id": "no-lean-records", "title": "Current cards that cite no Lean",
         "columns": ["card", "kind", "grade", "state", "words", "mostly", "marked items", "claims", "unfinished",
                     "open questions", "objections", "related cards", "related cards citing Lean",
                     "those cards"],
         "rows": rows, "note": "Relations are counted in both directions. A relation to a formal card is the "
                               "only route by which a Lean-centred reading reaches this material."},
    ]
    n_cur = sum(1 for r in records if is_current(r))
    measures = [
        measure("no_lean_current_cards", totals["records"], "current cards",
                note=f"Of {n_cur}. Stage I left out the cards without Lean (467 then)."),
        measure("no_lean_current_words", totals["words"], "words"),
        measure("no_lean_related_to_formal_card", totals["linked"], "current cards",
                note="Have at least one relation, in either direction, to a card that cites Lean."),
        measure("no_lean_related_to_no_card", totals["isolated"], "current cards"),
        measure("no_lean_with_unfinished_item", totals["unfinished"], "current cards"),
        measure("no_lean_with_open_question", totals["open"], "current cards"),
        measure("no_lean_historical_records", hist_n, "historical records", note=f"{hist_w} words."),
    ] + [measure(f"no_lean_mostly_{c}", n, "current cards", note="By kind and marked items.")
         for c, n in sorted(char_tot.items())]
    unknowns = []
    if absent:
        unknowns.append({"what": "records whose snapshot line has no `citations` field",
                         "why": "read from frontmatter `lean` instead; the snapshot did not give the field",
                         "count": absent})
    unknowns.append({"what": "current cards without Lean whose character no rule decided",
                     "why": "no proof, claim, definition or example marker and a kind that does not say",
                     "count": char_tot.get("unclassified", 0)})
    return tables, measures, unknowns


# ------------------------------------------------------------------------------------------- 4. vocabulary

def vocab_part(records, blocks_of):
    by_id = {r["id"]: r for r in records}
    defs = {r["id"]: vocab.definitions(blocks_of[r["id"]]) for r in records if is_current(r)}
    v = vocab.build(records, blocks_of, defs)
    findings, tables, measures, unknowns = [], [], [], []

    def kinds_of(ids):
        k = {}
        for i in ids:
            tally(k, by_id[i].get("kind") or "?")
        return k

    term_rows = []
    for t, e in sorted(v["terms"].items(), key=lambda kv: (-len(kv[1]["concept_cards"]), kv[0])):
        term_rows.append([t, len(e["concept_cards"]), len(e["title_cards"]), len(e["defined_in"]),
                          e["historical"], " ".join(f"{k}:{n}" for k, n in sorted(e["kinds"].items())),
                          " ".join((e["concept_cards"] or e["defined_in"])[:5])])
    tables.append({"id": "vocabulary-terms", "title": "Terms in use",
                   "columns": ["term", "current cards listing it as a concept", "current titles containing it",
                               "current cards defining it in prose", "historical records listing it",
                               "kinds of the cards", "representative cards"],
                   "rows": term_rows, "note": "A term is a concept label as written, or a bold, italic or quoted "
                                              "term in a defining sentence. Spellings are not merged here."})
    cand = []
    for g in v["variants"]:
        ids = sorted({i for f in g["forms"] for i in g["cards"][f]})
        names = [common.member("name", f) for f in g["forms"]]
        findings.append(common.finding(
            STAGE, "lexical-variants", "naming", names,
            {"forms": {f: g["cards"][f] for f in g["forms"]}},
            f"{len(g['forms'])} spellings with one normal form are in use: " + ", ".join(
                f"“{f}” ({len(g['cards'][f])})" for f in g["forms"]) + ".",
            [{"what": f"“{f}”", "source": "concepts or a defining sentence of " + " ".join(g["cards"][f][:4]),
              "excerpt": f} for f in g["forms"][:6]],
            work="owner", group="naming:lexical-variants" + (":case-only" if g["only_case"] else ""),
            reach={"cards": len(ids), "names": len(g["forms"]), "kinds": kinds_of(ids)},
            at_risk="Nothing by rule if the forms name one concept; if they were kept apart on purpose, merging "
                    "the spelling merges the concepts. Not decided here."))
        cand.append(["lexical variants", " | ".join(g["forms"]), "", len(ids),
                     " ".join(f"{k}:{n}" for k, n in sorted(kinds_of(ids).items())), " ".join(ids[:6])])
    for c in v["coused"]:
        a, b = c["terms"]
        findings.append(common.finding(
            STAGE, "co-used-terms", "similarity", [common.member("name", a), common.member("name", b)],
            {"terms": c["terms"], "cards": c["cards"], "union": c["union"]},
            f"“{a}” and “{b}” are listed as concepts by nearly the same cards ({c['shared']} of {c['union']}).",
            [{"what": "cards listing both", "source": "concepts", "excerpt": " ".join(c["cards"][:8])}],
            work="specialist", group="naming:co-used-terms",
            reach={"cards": c["union"], "names": 2, "kinds": kinds_of(c["cards"])},
            at_risk="Co-occurrence is not synonymy: two labels can travel together because they are the two "
                    "sides of one distinction."))
        cand.append(["co-used terms", f"{a} | {b}", "", c["union"],
                     " ".join(f"{k}:{n}" for k, n in sorted(kinds_of(c["cards"]).items())),
                     " ".join(c["cards"][:6])])
    for c in v["collisions"]:
        p = c["pair"]
        findings.append(common.finding(
            STAGE, "term-glossed-differently", "naming",
            [common.member("name", c["forms"][0])] + [card(by_id[i]) for i in c["cards"]],
            {"term": c["norm"], "glosses": c["glosses"]},
            f"“{c['forms'][0]}” is defined in {len(c['cards'])} cards, and two of the defining sentences share "
            f"few words (overlap {c['overlap']}).",
            [{"what": f"defining sentence, line {x['line']}", "source": f"{x['card']}@"
              f"{by_id[x['card']].get('revision') or '?'}", "excerpt": x["gloss"][:320]} for x in p],
            work="specialist", group="naming:term-glossed-differently",
            reach={"cards": len(c["cards"]), "names": len(c["forms"]), "kinds": kinds_of(c["cards"])},
            at_risk="If the two sentences define different things under one word, a consolidation that keeps one "
                    "gloss loses the other concept. If they agree, one is a restatement. Textual evidence only."))
        cand.append(["differing glosses", " | ".join(c["forms"]), "", len(c["cards"]),
                     " ".join(f"{k}:{n}" for k, n in sorted(kinds_of(c["cards"]).items())),
                     " ".join(c["cards"][:6])])
    seen = set()
    for x in v["lean_names"]:
        key = (x["term"], x["decl"])
        if key in seen:
            continue
        seen.add(key)
        same = [y for y in v["lean_names"] if (y["term"], y["decl"]) == key]
        ids = sorted({y["card"] for y in same})
        findings.append(common.finding(
            STAGE, "prose-and-lean-name", "naming",
            [common.member("name", x["term"]), common.member("decl", x["decl"])],
            {"term": x["term"], "decl": x["decl"],
             "sentences": sorted(common.text_digest(y["gloss"], 12) for y in same)},
            f"The prose term “{x['term']}” is defined beside the Lean name `{x['decl']}` "
            f"(read as “{x['decl_words']}”).",
            [{"what": f"defining sentence, line {y['line']}" + ("" if y["cited"] else " (name not among the "
                                                                "card's citations)"),
              "source": f"{y['card']}@{by_id[y['card']].get('revision') or '?'}", "excerpt": y["gloss"][:320]}
             for y in same[:3]],
            work="owner", group="naming:prose-and-lean-name",
            reach={"cards": len(ids), "names": 1, "decls": 1, "kinds": kinds_of(ids)},
            at_risk="The Lean name in the sentence may be a result about the term rather than its definition; "
                    "check before treating the two as one name."))
        cand.append(["prose and Lean name", f"{x['term']} | {x['decl']}", "", len(ids),
                     " ".join(f"{k}:{n}" for k, n in sorted(kinds_of(ids).items())), " ".join(ids[:6])])
    tables.append({"id": "vocabulary-candidates", "title": "Vocabulary candidates",
                   "columns": ["candidate", "names in use", "proposed term", "affected cards", "kinds",
                               "representative cards"],
                   "rows": sorted(cand, key=lambda r: (r[0], -r[3], r[1])),
                   "note": "No term is proposed: this stage has no evidence for preferring one. Terminology is "
                           "decided by Will with advice."})
    tables.append({"id": "vocabulary-glosses", "title": "Terms defined in more than one current card",
                   "columns": ["term", "cards defining it", "least word overlap between two glosses",
                               "card A", "gloss A", "card B", "gloss B"],
                   "rows": [[" | ".join(c["forms"]), len(c["cards"]), c["overlap"], {"card": c["pair"][0]["card"]},
                             c["pair"][0]["gloss"][:300], {"card": c["pair"][1]["card"]},
                             c["pair"][1]["gloss"][:300]] for c in v["collisions"]],
                   "note": "Only pairs whose glosses share under half their words are listed."})
    n_def = sum(len(u) for u in v["defined"].values())
    measures += [
        measure("vocabulary_concept_labels", sum(1 for e in v["terms"].values() if e["concept_cards"]),
                "distinct labels on current cards"),
        measure("vocabulary_concept_labels_used_once",
                sum(1 for e in v["terms"].values() if len(e["concept_cards"]) == 1), "labels on one card only"),
        measure("vocabulary_prose_definitions", n_def, "defining sentences in current cards",
                note="Pattern matches (bold, italic or quoted term with a defining verb)."),
        measure("vocabulary_terms_defined_in_prose", len(v["defined"]), "distinct terms"),
        measure("vocabulary_lexical_variant_groups", len(v["variants"]), "groups",
                note=f"{sum(1 for g in v['variants'] if g['only_case'])} differ only in capitals."),
        measure("vocabulary_co_used_pairs", len(v["coused"]), "pairs of labels",
                note="Each on at least 4 cards, shared by at least four fifths of the cards with either."),
        measure("vocabulary_terms_glossed_differently", len(v["collisions"]), "terms"),
        measure("vocabulary_prose_and_lean_names", len(seen), "term and declaration pairs"),
    ]
    unknowns.append({"what": "defining sentences that name more than one definition-style Lean declaration",
                     "why": "which declaration defines the term cannot be told from the sentence",
                     "count": v["skipped_multi_decl"]})
    return findings, tables, measures, unknowns


# ---------------------------------------------------------------------------------------------- 5. repeats

def repeat_part(records, blocks_of):
    by_id = {r["id"]: r for r in records}
    current = [r for r in records if is_current(r)]
    paras = {r["id"]: repeat.paragraphs(r, blocks_of[r["id"]]) for r in current}
    rp = repeat.build(current, paras)
    findings, by_set = [], {}
    for c in rp["clusters"]:
        by_set.setdefault((c["how"], c["text"], tuple(c["cards"])), []).append(c)
    rows = []
    for (how, what, ids), cs in sorted(by_set.items()):
        cls = "identity" if how == "same" else "similarity"
        kind = ("same-" if how == "same" else "near-") + ("source-line" if what == "source lines" else "paragraph")
        words_all = sum(c["words_all"] for c in cs)
        words_once = sum(c["words_once"] for c in cs)
        said = ("the same text" if how == "same" else "nearly the same text")
        findings.append(common.finding(
            STAGE, kind, cls, [card(by_id[i]) for i in ids],
            {"paragraphs": sorted(d for c in cs for d in c["norm_digests"])},
            f"{len(ids)} cards carry {said} in {len(cs)} "
            f"{'source line' if what == 'source lines' else 'paragraph'}{'s' if len(cs) != 1 else ''} "
            f"({words_all} words in all, {words_once} if kept once). Same text, not a claim of same mathematics.",
            [{"what": ("identical after normalizing case, emphasis and spacing" if how == "same" else
                       f"four-word runs overlap; weakest link {c['min_score']}") + ", lines " +
              ", ".join(f"{i}:{line}" for i, line, _ in c["members"][:6]),
              "source": " ".join(f"{i}@{by_id[i].get('revision') or '?'}" for i in ids[:4]),
              "excerpt": c["excerpt"]} for c in cs[:3]],
            work="unexamined", group=f"repeat:{kind}" + (":widespread" if len(ids) >= 8 else ""),
            reach={"cards": len(ids), "paragraphs": sum(len(c["members"]) for c in cs), "words": words_all,
                   "words_once": words_once},
            at_risk="Each copy may differ in a qualification, a scope or the card it is said about. Keeping one "
                    "copy drops what the others said differently and what each card's reviews examined."))
        for c in cs:
            rows.append([how, c["text"], len(c["cards"]), len(c["members"]), c["variants"], c["words_all"],
                         c["words_once"], c["min_score"], " ".join(c["cards"][:8]), c["excerpt"][:160]])
    counts = rp["counts"]
    expo = [c for c in rp["clusters"] if c["text"] != "source lines"]
    src = [c for c in rp["clusters"] if c["text"] == "source lines"]
    same = [c for c in expo if c["how"] == "same"]
    near = [c for c in expo if c["how"] == "near"]
    tables = [
        {"id": "repeated-paragraphs", "title": "Paragraphs repeated across current cards",
         "columns": ["how", "what", "cards", "paragraphs", "distinct wordings", "words, every copy",
                     "words, kept once", "weakest overlap", "cards (first 8)", "opening words"],
         "rows": sorted(rows, key=lambda r: (-r[5], r[8], r[9])),
         "note": "what: exposition, or source lines (a Lean, Sources, Evidence, Standing or Review line repeated "
                 "from card to card), or mixed. same: equal after normalizing case, emphasis and spacing. "
                 f"near: four-word runs overlap at "
                 f"least {repeat.NEAR} (Jaccard), or at least {repeat.CONTAINED} of the shorter paragraph is in "
                 f"the longer. Paragraphs under {repeat.MIN_WORDS} words and migration boilerplate are not "
                 "compared."},
        {"id": "boilerplate-paragraphs", "title": "Migration boilerplate kept out of the comparison",
         "columns": ["family", "paragraphs", "words", "cards", "distinct wordings", "paragraphs whose wording "
                                                                                    "repeats exactly"],
         "rows": [[fam, b["paragraphs"], b["words"], b["cards"], b["distinct"], b["repeated"]]
                  for fam, b in sorted(rp["boilerplate"].items())],
         "note": "Paragraphs that start with a migration marker, and everything in the migration tail."},
    ]

    def total(cs, key):
        return sum(c[key] for c in cs)

    measures = [
        measure("paragraphs_current", counts["paragraphs"], "paragraphs and list entries",
                note=f"{counts['words']} words, in {len(current)} current cards."),
        measure("paragraphs_boilerplate", counts["boilerplate"], "paragraphs",
                note=f"{counts['boilerplate_words']} words of migration boilerplate, not compared."),
        measure("paragraphs_too_short_to_compare", counts["short"], "paragraphs",
                note=f"{counts['short_words']} words in paragraphs under {repeat.MIN_WORDS} words."),
        measure("paragraphs_compared", counts["compared"], "paragraphs",
                note=f"{counts['compared_words']} words; {counts['distinct_compared']} distinct wordings."),
        measure("repeated_paragraphs_same_text", sum(len(c["members"]) for c in same), "paragraphs",
                note=f"Exposition, in {len(same)} groups, across different cards. Repeated source lines are "
                     "counted separately below."),
        measure("repeated_words_same_text_every_copy", total(same, "words_all"), "words"),
        measure("repeated_words_same_text_kept_once", total(same, "words_once"), "words"),
        measure("repeated_paragraphs_near_text", sum(len(c["members"]) for c in near), "paragraphs",
                note=f"In {len(near)} groups; a group may also hold exact copies."),
        measure("repeated_words_near_text_every_copy", total(near, "words_all"), "words"),
        measure("repeated_words_near_text_kept_once", total(near, "words_once"), "words", status="estimate",
                note="The longest wording of each group, counted once."),
        measure("repeated_words_removable_if_kept_once",
                total(same, "words_all") - total(same, "words_once") + total(near, "words_all")
                - total(near, "words_once"), "words", status="estimate",
                note="Upper estimate of repeated text, not a reduction target: no copy has been validated as "
                     "replaceable."),
        measure("repeated_source_lines", sum(len(c["members"]) for c in src), "paragraphs",
                note=f"In {len(src)} groups: Lean, Sources, Evidence, Standing or Review lines repeated from card "
                     f"to card, the same or nearly the same. {total(src, 'words_all')} words in all, "
                     f"{total(src, 'words_once')} if each were kept once."),
        measure("repeated_paragraphs_within_one_card", counts["within_record_repeats"], "paragraphs",
                note="The same wording twice in one card; not a finding."),
    ]
    unknowns = [{"what": "paragraphs too short to compare", "why": f"under {repeat.MIN_WORDS} words",
                 "count": counts["short"]}]
    return findings, tables, measures, unknowns


# ------------------------------------------------------------------------------------------------- driver

def build(records, snapshot, inputs=None):
    """The stage's document and findings from the records of one snapshot. Pure: no clock, no file, no network."""
    records = sorted(records, key=lambda r: r["id"])
    unread = [r for r in records if not readable(r)]
    blocks_of = {r["id"]: md.blocks(r.get("body") if isinstance(r.get("body"), str) else "") for r in records}
    n_cur = sum(1 for r in records if is_current(r))
    measures = [
        measure("records", len(records), "records", note="Every record in the snapshot."),
        measure("records_current", n_cur, "current cards"),
        measure("records_historical", len(records) - n_cur, "records that are not current cards"),
        measure("records_unread", len(unread), "records", note="Body not read; counted, not analysed."),
    ]
    unknowns = []
    if unread:
        unknowns.append({"what": "records whose body the snapshot could not read",
                         "why": "; ".join(sorted({str(r.get("read", "no body")) for r in unread}))[:200],
                         "count": len(unread)})
    no_flag = sum(1 for r in records if "current" not in r)
    if no_flag:
        unknowns.append({"what": "records without a `current` field", "why": "treated as current cards",
                         "count": no_flag})
    part = residue_part(records, blocks_of)
    t1, m1, u1 = residue_tables(part, records)
    contents, t2, m2, u2 = contents_part(records, blocks_of)
    t3, m3, u3 = no_lean_part(records, contents)
    f4, t4, m4, u4 = vocab_part(records, blocks_of)
    f5, t5, m5, u5 = repeat_part(records, blocks_of)
    findings = part["findings"] + f4 + f5
    by_group = {}
    for f in findings:
        e = by_group.setdefault(f["group"], [0, {}, set()])
        e[0] += 1
        tally(e[1], f["work"])
        e[2] |= {m["key"] for m in f["members"] if m["type"] == "card"}
        e.append(0) if len(e) < 4 else None
        e[3] += (f.get("reach") or {}).get("cards", 0)
    cls_of = {f["group"]: f["class"] for f in findings}
    groups = {"id": "finding-groups", "title": "Findings by the choice they ask",
              "columns": ["group", "class", "findings", "cards", "work"],
              "rows": [[g, cls_of[g], n, len(cards) or reach, " ".join(f"{w}:{k}" for w, k in sorted(work.items()))]
                       for g, (n, work, cards, reach) in sorted(by_group.items())],
              "note": "One decision per group. mechanical: only source lines whose every pin is also in the "
                      "record's metadata. specialist: the reference stands for mathematics, or the question is a "
                      "Lexicographer's. owner: terminology."}
    doc = {"stage": STAGE, "snapshot": snapshot, "inputs": inputs or {},
           "measures": measures + m1 + m2 + m3 + m4 + m5,
           "tables": [groups] + t1 + t2 + t3 + t4 + t5,
           "unknowns": unknowns + u1 + u2 + u3 + u4 + u5,
           "method": {
               "rules": "fixed patterns in text_residue.py, text_items.py, text_vocab.py, text_repeat.py",
               "scope": "every record in records.jsonl; findings are raised for current cards only",
               "examples": list(EXAMPLES),
               "precision": HAND_CHECK}}
    return doc, findings


def file_digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return "sha256:" + h.hexdigest()


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit of the snapshot (default: the latest)")
    ap.add_argument("--out", help="output directory (default: map/<commit>/ under the data directory)")
    a = ap.parse_args(argv)
    commit = a.snapshot or common.latest_snapshot()
    if not commit:
        print(f"text: no snapshot under {common.data_root() / 'snapshot'}; run pull.py first", file=sys.stderr)
        return 2
    path = common.snapshot_dir(commit) / "records.jsonl"
    if not path.is_file():
        print(f"text: {path} is missing", file=sys.stderr)
        return 2
    records = common.read_jsonl(path)
    doc, findings = build(records, commit, {"records.jsonl": file_digest(path)})
    out = pathlib.Path(a.out) if a.out else common.map_dir(commit)
    common.write_json(out / "text.json", doc)
    n = common.write_jsonl(out / "findings" / "text.jsonl", findings)
    work = {}
    for f in findings:
        tally(work, f["work"])
    print(f"text: snapshot {commit}")
    for m in doc["measures"]:
        if m["name"].startswith(("records", "residue_current_cards_title_or_body_named", "residue_occurrences",
                                 "no_lean_current_cards", "vocabulary_lexical", "vocabulary_terms_glossed",
                                 "repeated_paragraphs_same", "repeated_paragraphs_near")):
            print(f"text: {m['name']} = {m['value']}")
    print(f"text: findings = {n} (" + ", ".join(f"{k} {v}" for k, v in sorted(work.items())) + ")")
    print(f"text: unknowns = {sum(u['count'] for u in doc['unknowns'])} in {len(doc['unknowns'])} kinds")
    print(f"text: wrote {out / 'text.json'} and {out / 'findings' / 'text.jsonl'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
