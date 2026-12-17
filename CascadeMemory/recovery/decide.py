"""The decision queue of the recovery map (CE-35, design §12 "Bring the decisions to us").

    python3 CascadeMemory/recovery/decide.py [--snapshot COMMIT] [--out DIR] [--first N] [--subjects DIR]

Reads every `findings/*.jsonl` in the map directory and the snapshot's `records.jsonl`, groups findings that ask the
same choice into decisions, and writes `decisions.json`: each decision with its question, the competing readings,
the evidence and its exact sources, what exists now and what each option would leave, who can act, and the order in
which to take them. Nothing is decided here and nothing is written anywhere else. A choice already made is read from
the three homes the contract names (a research record of kind `decision`, a subject's `legacy.json`, a sweep mark);
one whose grounds still match is carried as decided, one whose grounds changed is shown reopened with what changed.

Deterministic, standard library only: the same inputs give the same bytes. No sentence about mathematics is composed
here beyond fixed templates filled with what the findings say; where the findings give no basis, the output says so.
"""
import argparse
import heapq
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common as C  # noqa: E402

FIRST = 8          # size of the first group
PER_CLASS = 3      # at most this many of one class in the first group

# Which of the design's four rows a class is read by.
FAMILY = {"identity": "object", "conditional": "object", "similarity": "object", "naming": "naming",
          "placement": "treatment", "residue": "treatment", "evidence": "evidence", "accounting": "evidence",
          "release": "evidence"}
REACH_ORDER = ("cards", "decls", "callers", "subjects")   # the counts of things touched; words and the like do not order
WORK_RANK = {"unexamined": 0, "mechanical": 1, "specialist": 2, "owner": 3}
CLASS_TITLE = {"identity": "Same object", "conditional": "Conditional bridge", "similarity": "Alike in wording",
               "naming": "Name", "placement": "Placement", "residue": "Historical residue",
               "evidence": "Missing evidence", "accounting": "Accounting", "release": "Release effect"}
# The specialist a bounded question would go to (.claude/agents/cascade-*.md), and the question's fixed form.
ROLE = {"identity": ("Formalizer", "State both sides on the current build and say whether they are the same "
                                    "object, exactly; if not, give the smallest case that separates them."),
        "conditional": ("Formalizer", "State the bridge with its assumptions and check it; say which assumption "
                                      "fails in the smallest case where the two differ."),
        "similarity": ("Critic", "Find the smallest allowed case in which these differ, or say why there is none."),
        "naming": ("Lexicographer", "For each name, give the reading in use and one inference it licenses that "
                                    "the others do not."),
        "placement": ("Archivist", "Say where this material is already stated, and what would be lost if it "
                                   "moved there."),
        "residue": ("Archivist", "For each marked passage, say whether the historical reference does "
                                 "mathematical work, and if so which condition, result or example it stands for."),
        "evidence": ("Archivist", "Find the named missing source, or establish that it cannot be recovered."),
        "accounting": ("Archivist", "Say which of the counted categories this item belongs to, and on what "
                                    "evidence."),
        "release": ("Migration Assistant", "List the consumers this change reaches and what each would need.")}

# Questions. The facts in a question are the finding's own summary; what is added is only the choice the design's
# table puts to the reader for that class, with the members' names where the choice is between named things.
ASK = {
    "identity": "Are {these} the same object?",
    "conditional": "Is there a bridge between {these} under the stated assumptions, or are they different objects?",
    "similarity": "Are {these} the same object, or only alike?",
    "naming": "Which name should endure, and what would changing the others require?",
    "placement": "Incorporate it in an account, keep it separate, rewrite it, redirect it, remove it, or defer?",
    "residue": "Incorporate it in an account, keep it separate, rewrite it, redirect it, remove it, or defer?",
    "evidence": "Decide on what is there, ask a specialist a bounded question, or wait for the missing fact?",
    "accounting": "Decide now, ask a specialist a bounded question, or wait for a named missing fact?",
    "release": "Decide now, ask a specialist a bounded question, or wait for a named missing fact?",
}
MANY = {"object": "In each case: same object, different object, conditional bridge, or unresolved?",
        "naming": "In each case: which name should endure, and what would changing it require?",
        "treatment": "In each case: incorporate, keep separate, rewrite, redirect, remove, or defer?",
        "evidence": "For these cases: decide now, ask a specialist a bounded question, or wait for a named "
                    "missing fact?"}
EXAMINE = {"object": "Read the statements of each case side by side (elaborated types where there is Lean) and "
                     "say whether identity was checked exactly, holds under named assumptions, or is a likeness "
                     "of wording only.",
           "naming": "Collect each name's definition and two representative uses, and say whether the names are "
                     "synonyms, a collision, or adequate in different contexts.",
           "treatment": "Read the passages the evidence points to and say whether each does mathematical work.",
           "evidence": "Name the missing fact and who could supply it."}
LINE = re.compile(r"^[\s>*`-]*recovery-decision:\s*(d-[0-9a-f]+)\s+grounds=([0-9a-f]+)\s+choice=(\S+?)[`*\s]*$",
                  re.M)
SETTLING = {"legacy": ("incorporated",), "sweep": ("examined", "rejected")}


# ---------------------------------------------------------------- inputs

class Deviations:
    """What did not follow the contract, counted by (where, problem) with a few examples; never dropped silently."""

    def __init__(self):
        self.rows = {}

    def add(self, where, problem, example=None):
        r = self.rows.setdefault((where, problem), {"where": where, "problem": problem, "count": 0, "examples": []})
        r["count"] += 1
        if example is not None and len(r["examples"]) < 5 and example not in r["examples"]:
            r["examples"].append(str(example))

    def list(self):
        return [self.rows[k] for k in sorted(self.rows)]


def _file_digest(path):
    return C.text_digest(pathlib.Path(path).read_text(encoding="utf-8"))


def normalize(obj, where, dev):
    """One finding as the contract describes it, or None. Whatever had to be repaired is reported."""
    if not isinstance(obj, dict):
        dev.add(where, "a line that is not a JSON object")
        return None
    kind = obj.get("kind")
    if not isinstance(kind, str) or not kind:
        dev.add(where, "finding without a kind", obj.get("id"))
        return None
    members = []
    for m in obj.get("members") if isinstance(obj.get("members"), list) else []:
        if isinstance(m, dict) and m.get("type") is not None and m.get("key") is not None:
            if m["type"] not in C.MEMBER_TYPES:
                dev.add(where, f"member type {m['type']!r} is not in the contract", obj.get("id"))
            members.append({k: str(m[k]) for k in ("type", "key", "pin", "label") if m.get(k) not in (None, "")})
        else:
            dev.add(where, "a member without type and key", obj.get("id"))
    members.sort(key=lambda m: (m["type"], m["key"]))
    fid = obj.get("id")
    if not isinstance(fid, str) or not fid:
        fid = C.finding_id(kind, members)
        dev.add(where, "finding without an id (computed from kind and members)", fid)
    f = {"id": fid, "kind": kind, "members": members}
    f["stage"] = obj.get("stage") if isinstance(obj.get("stage"), str) else pathlib.Path(where).stem
    cls = obj.get("class")
    if cls not in C.CLASSES:
        dev.add(where, f"class {cls!r} is not in the contract (read as accounting)", fid)
        f["class_given"], cls = str(cls), "accounting"
    f["class"] = cls
    work = obj.get("work")
    if work not in C.WORK:
        dev.add(where, f"work {work!r} is not in the contract (read as unexamined)", fid)
        work = "unexamined"
    f["work"] = work
    grounds = obj.get("grounds")
    if not isinstance(grounds, dict) or not grounds:
        dev.add(where, "finding without grounds (a change in what it rests on cannot be detected)", fid)
        f["no_grounds"] = True
        grounds = grounds if isinstance(grounds, dict) else {}
    f["grounds"] = grounds
    f["grounds_digest"] = C.grounds_digest(grounds)
    if obj.get("grounds_digest") not in (None, f["grounds_digest"]):
        dev.add(where, "grounds_digest is not common.grounds_digest(grounds) (recomputed)", fid)
    f["summary"] = obj.get("summary") if isinstance(obj.get("summary"), str) else ""
    if not f["summary"]:
        dev.add(where, "finding without a summary", fid)
    f["evidence"] = []
    for e in obj.get("evidence") if isinstance(obj.get("evidence"), list) else []:
        if isinstance(e, dict):
            f["evidence"].append(e)
        else:
            dev.add(where, "an evidence item that is not an object", fid)
    group = obj.get("group")
    f["group"] = group if isinstance(group, str) and group else kind
    reach = {}
    for k, v in (obj.get("reach") if isinstance(obj.get("reach"), dict) else {}).items():
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            reach[k] = v
        elif isinstance(v, dict) and v and all(isinstance(x, (int, float)) and not isinstance(x, bool)
                                               for x in v.values()):
            dev.add(where, "a reach value that is a table of counts, not a count (shown as " + k
                    + ":<key>; left out of the ordering)", f"{fid}: {k}")
            for kk, x in v.items():
                reach[f"{k}:{kk}"] = x
        else:
            dev.add(where, "a reach value that is not a number (left out of the totals)", f"{fid}: {k}")
    if reach:
        f["reach"] = reach
    for k in ("at_risk", "example"):
        v = obj.get(k)
        if v:
            f[k] = v if isinstance(v, str) else C.canon(v)
    needs = obj.get("needs")
    if needs:
        f["needs"] = sorted({str(n) for n in (needs if isinstance(needs, list) else [needs])})
    if obj.get("recommend"):       # not in the contract: honoured where a stage states one, never inferred
        f["recommend"] = obj["recommend"]
    return f


def load_findings(mapdir, dev):
    out, seen, inputs = [], {}, {}
    fdir = pathlib.Path(mapdir) / "findings"
    for p in sorted(fdir.glob("*.jsonl")) if fdir.is_dir() else []:
        where = f"findings/{p.name}"
        text = p.read_text(encoding="utf-8")
        inputs[where] = C.text_digest(text)
        for n, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
            except ValueError:
                dev.add(where, "a line that is not JSON", f"line {n}")
                continue
            f = normalize(obj, where, dev)
            if f is None:
                continue
            if f["id"] in seen:
                dev.add(where, f"finding id already reported in {seen[f['id']]} (kept the first)", f["id"])
                continue
            seen[f["id"]] = where
            out.append(f)
    out.sort(key=lambda f: f["id"])
    return out, inputs


def load_records(snapdir, dev):
    """id -> the fields the queue uses; former ids; and the retained decision lines found in decision records."""
    recs, former, lines = {}, {}, []
    p = pathlib.Path(snapdir) / "records.jsonl"
    if not p.is_file():
        dev.add("records.jsonl", "not in the snapshot (no card can be resolved; no recorded choice can be read)")
        return recs, former, lines, None
    text = p.read_text(encoding="utf-8")
    for n, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            dev.add("records.jsonl", "a line that is not JSON", f"line {n}")
            continue
        rid = r.get("id")
        if not isinstance(rid, str):
            dev.add("records.jsonl", "a record without an id", f"line {n}")
            continue
        recs[rid] = {k: r[k] for k in ("title", "kind", "grade", "state", "current", "revision", "file", "read")
                     if k in r}
        if isinstance(r.get("maintained"), dict) and r["maintained"].get("card_revision_read"):
            recs[rid]["subject_read"] = str(r["maintained"]["card_revision_read"])
        for old in r.get("former_ids") or []:
            former.setdefault(str(old), rid)
        body = r.get("body") if isinstance(r.get("body"), str) else ""
        for m in LINE.finditer(body):
            row = {"decision": m.group(1), "grounds": m.group(2), "choice": m.group(3), "record": rid,
                   "revision": r.get("revision"), "kind": r.get("kind"), "current": r.get("current", True)}
            if r.get("kind") != "decision":
                dev.add("records.jsonl", "a recovery-decision line in a record that is not of kind decision "
                                         "(not read as a choice)", rid)
            elif r.get("current") is False:
                dev.add("records.jsonl", "a recovery-decision line in a decision record that is no longer current "
                                         "(not read as a choice)", rid)
            else:
                lines.append(row)
    lines.sort(key=lambda x: (x["decision"], x["record"], x["grounds"], x["choice"]))
    return recs, former, lines, C.text_digest(text)


def load_sweep(snapdir, dev):
    """fingerprint -> {state, note, by} from the snapshot's sweep.jsonl, read defensively: its shape is the
    server's, not this contract's."""
    marks = {}
    p = pathlib.Path(snapdir) / "sweep.jsonl"
    if not p.is_file():
        return marks, None
    text = p.read_text(encoding="utf-8")
    for n, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            dev.add("sweep.jsonl", "a line that is not JSON", f"line {n}")
            continue
        if not isinstance(r, dict) or not r.get("fingerprint"):
            continue
        led = r.get("ledger") if isinstance(r.get("ledger"), dict) else {}
        state = r.get("state") or led.get("state")
        if state not in ("promising", "examined", "rejected"):
            continue        # new and presented are not marks: nobody has said anything about the candidate
        ms = r.get("marks") or led.get("marks") or []
        last = ms[-1] if isinstance(ms, list) and ms and isinstance(ms[-1], dict) else {}
        marks[str(r["fingerprint"])] = {k: v for k, v in (("state", str(state)), ("note", last.get("note")),
                                                            ("by", last.get("by"))) if v}
    return marks, C.text_digest(text)


def load_legacy(subjects, dev):
    """card id -> [{subject, disposition, sections, source}] from every subject's legacy.json."""
    out, digests = {}, {}
    root = pathlib.Path(subjects)
    for p in sorted(root.glob("*/legacy.json")) if root.is_dir() else []:
        text = p.read_text(encoding="utf-8")
        try:
            cards = json.loads(text).get("cards") or {}
        except ValueError:
            dev.add(f"subjects/{p.parent.name}/legacy.json", "not JSON (no disposition read from it)")
            continue
        digests[f"subjects/{p.parent.name}/legacy.json"] = C.text_digest(text)
        for cid in sorted(cards):
            c = cards[cid] if isinstance(cards[cid], dict) else {}
            if c.get("disposition"):
                out.setdefault(cid, []).append({"subject": p.parent.name, "disposition": str(c["disposition"]),
                                                "sections": list(c.get("sections") or []),
                                                "source": f"CascadeMemory/subjects/{p.parent.name}/legacy.json"})
    return out, digests


def subjects_dir(snapdir):
    """The subjects as the pull pinned them (snapshot/<commit>/repo/…), else this checkout's."""
    pinned = pathlib.Path(snapdir) / "repo" / "CascadeMemory" / "subjects"
    return pinned if pinned.is_dir() else C.REPO / "CascadeMemory" / "subjects"


# ---------------------------------------------------------------- one decision

def _name(m, recs):
    """How a member is named in a question: its label, a card's title, else its key."""
    key = m["key"]
    rec = recs.get(key) if m["type"] == "card" else None
    text = m.get("label") or (rec or {}).get("title")
    if m["type"] == "card":
        return f"“{text}” ({key})" if text else f"card {key}"
    return text if text and text != key else key


def _these(names):
    if len(names) == 1:
        return names[0]
    if len(names) <= 3:
        return ", ".join(names[:-1]) + " and " + names[-1]
    return f"{names[0]}, {names[1]} and {len(names) - 2} others"


def _lcs(a, b):
    """The longest common subsequence of two word lists."""
    n, m = len(a), len(b)
    t = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        for j in range(m - 1, -1, -1):
            t[i][j] = t[i + 1][j + 1] + 1 if a[i] == b[j] else max(t[i + 1][j], t[i][j + 1])
    out, i, j = [], 0, 0
    while i < n and j < m:
        if a[i] == b[j]:
            out.append(a[i])
            i, j = i + 1, j + 1
        elif t[i + 1][j] >= t[i][j + 1]:
            i += 1
        else:
            j += 1
    return out


def _pattern(summaries):
    """What a set of one-sentence summaries has in common, word for word and in order, with … for what differs.
    None when they share too little to say anything. Nothing is added: every word is in every summary."""
    rows = [s.split() for s in summaries if s]
    if len(rows) < 2:
        return " ".join(rows[0]) if rows else None
    common = rows[0]
    for r in rows[1:]:
        common = _lcs(common, r)
        if len(common) < 4:
            return None
    out, i, gap = [], 0, False
    for tok in rows[0]:
        if i < len(common) and tok == common[i]:
            out.append(tok)
            i, gap = i + 1, False
        elif not gap:
            out.append("…")
            gap = True
    return " ".join(out)


def _cap(s):
    return s[:1].upper() + s[1:]


def _plural(n, word):
    return f"{n} {word}" if n == 1 else f"{n} {word}s"


def _count(kinds):
    names = {"card": "card", "decl": "declaration", "file": "file", "name": "name", "subject": "subject",
             "workspace": "workspace", "commission": "commission"}
    return ", ".join(_plural(kinds[t], names.get(t, t)) for t in sorted(kinds)) or "nothing named"


def members_of(fs, recs, former):
    """The distinct members of a group, each with what the snapshot knows of it."""
    seen = {}
    for f in fs:
        for m in f["members"]:
            k = (m["type"], m["key"])
            cur = seen.setdefault(k, dict(m))
            for extra in ("pin", "label"):
                if extra in m and extra not in cur:
                    cur[extra] = m[extra]
            if m.get("pin") and cur.get("pin") != m["pin"]:
                cur.setdefault("other_pins", [])
                if m["pin"] not in cur["other_pins"]:
                    cur["other_pins"].append(m["pin"])
    out = []
    for k in sorted(seen):
        m = seen[k]
        if "other_pins" in m:
            m["other_pins"].sort()
        if m["type"] == "card":
            rid = m["key"] if m["key"] in recs else former.get(m["key"])
            rec = recs.get(rid) if rid else None
            if rec is None:
                m["unread"] = "no record with this id in the snapshot"
            else:
                if rid != m["key"]:
                    m["now"] = rid
                for a in ("title", "kind", "state", "current", "revision", "file"):
                    if a in rec:
                        m[a] = rec[a]
                read = rec.get("read", "ok")
                if read != "ok":
                    m["unread"] = str(read)
        out.append(m)
    return out


def sum_reach(fs):
    """Reach over a group. Two findings on the same members describe the same reach and are counted once; what
    two different cases both reach cannot be told apart from the counts, so a sum over several cases is an upper
    bound and says so."""
    by_set = {}
    for f in fs:
        k = tuple((m["type"], m["key"]) for m in f["members"])
        r = by_set.setdefault(k, {})
        for name, v in (f.get("reach") or {}).items():
            r[name] = max(r.get(name, 0), v)
    total = {}
    for r in by_set.values():
        for name, v in r.items():
            total[name] = total.get(name, 0) + v
    with_reach = sum(1 for r in by_set.values() if r)
    if not total:
        basis = "no finding here reports its reach"
    elif with_reach <= 1:
        basis = "as the finding reports it"
    else:
        basis = (f"summed over {with_reach} cases, each set of members counted once; what two cases both reach "
                 "may be counted twice, so read these as upper bounds")
    return {k: total[k] for k in sorted(total)}, basis


def _slug(key):
    return re.sub(r"\s+", "_", key.strip())


def _reach_words(reach):
    return "reach: " + ", ".join(f"{k} {v:g}" for k, v in reach.items()) if reach else "reach not reported"


def readings_for(family, single, members, kinds, reach, role, missing):
    """The options a reader chooses between, each with what would exist afterwards (generated from members and
    reach, never from a guess about the mathematics)."""
    n = len(members)
    what = _count(kinds)
    rw = _reach_words(reach)
    if family == "object":
        return [
            ("same", "Same object",
             f"One statement of it remains and the others point to it ({what} now; {rw}). Which one remains is "
             "part of the choice."),
            ("different", "Different object",
             f"Everything named here ({what}) remains. The distinction is recorded with its separating case, so "
             "the likeness is not proposed again."),
            ("bridge", "Conditional bridge",
             f"Everything named here ({what}) remains, and a statement of the bridge names the assumptions under "
             "which they agree."),
            ("unresolved", "Unresolved",
             "Nothing changes. The question stays open and is carried with these sources."),
        ]
    if family == "naming":
        opts = []
        if single and 2 <= n <= 8:
            for m in members:
                opts.append((f"name:{_slug(m['key'])}", f"“{m.get('label') or m['key']}” endures",
                             f"The other {_plural(n - 1, 'name')} here would be replaced where used ({rw}). "
                             "Applying a rename is a separate, authorized change to sources, references and proofs."))
        else:
            opts.append(("one-name", "One name endures",
                         f"In each case one name is kept and the others are replaced where used ({rw}); the record "
                         "of the choice says which. Applying a rename is a separate, authorized change."))
        opts.append(("keep-distinct", "Keep the names apart",
                     "Every name stays where it is; the record says why each is adequate in its own context, or "
                     "that they name different things."))
        opts.append(("defer", "Defer", "Nothing changes. The names stay in use side by side."))
        return opts
    if family == "treatment":
        return [
            ("incorporate", "Incorporate",
             f"The material is stated in a maintained account at the passage it belongs to. What is named here "
             f"({what}) remains as the source it was taken from."),
            ("keep-separate", "Keep separate", f"What is named here ({what}) stays as it is, maintained on its own."),
            ("rewrite", "Rewrite",
             f"What is named here ({what}) stays. The passages the evidence points to are rewritten so that each "
             "says the condition, result or example it stands for."),
            ("redirect", "Redirect",
             f"What is named here ({what}) is replaced by a pointer to where the material now lives ({rw})."),
            ("remove", "Remove",
             "The marked material leaves current memory and stays recoverable in history at the pins shown."),
            ("defer", "Defer", "Nothing changes. The material stays where it is, marked as it is now."),
        ]
    wait = "; ".join(missing) if missing else "no missing fact is named by the findings"
    return [
        ("decide-now", "Decide now",
         f"The choice is recorded on the grounds as they stand, touching {what} ({rw})."),
        ("ask-specialist", "Ask a specialist a bounded question", f"{role[0]}: {role[1]}"),
        ("wait", "Wait for a named missing fact", f"Stays open until: {wait}."),
    ]


SUPPORT_ALIASES = {"same": "same", "same object": "same", "identity": "same", "different": "different",
                   "different object": "different", "bridge": "bridge", "conditional": "bridge",
                   "conditional bridge": "bridge", "unresolved": "unresolved"}


def _side(e, f, family, keys):
    """Which reading an evidence item speaks for: what the stage says (`supports`), else what the finding's class
    establishes for an object question; otherwise it is shown as bearing on the question without a side."""
    s = e.get("supports")
    if isinstance(s, str):
        s = s.strip()
        if s in keys:
            return s
        if SUPPORT_ALIASES.get(s.lower()) in keys:
            return SUPPORT_ALIASES[s.lower()]
    if family == "object" and f["work"] != "unexamined":
        return {"identity": "same", "conditional": "bridge"}.get(f["class"])
    return None


def recommend(family, fs, examined):
    """A recommendation only where the findings give a basis; the basis is named."""
    if not examined:
        return {"option": None, "text": "no recommendation: unexamined", "basis": []}
    stated = {}
    for f in examined:
        r = f.get("recommend")
        if isinstance(r, dict):
            r = r.get("option")
        if isinstance(r, str) and r:
            stated.setdefault(r, []).append(f["id"])
    tail = ""
    if len(examined) < len(fs):
        tail = (f" ({len(fs) - len(examined)} of {len(fs)} cases are unexamined; this covers the examined cases "
                "only.)")
    if len(stated) == 1:
        (opt, ids), = stated.items()
        return {"option": opt, "text": f"The stage that examined this recommends “{opt}”." + tail, "basis": ids}
    if len(stated) > 1:
        return {"option": None, "basis": sorted(i for ids in stated.values() for i in ids),
                "text": "no recommendation: the findings recommend differently ("
                        + ", ".join(f"{k}: {len(v)}" for k, v in sorted(stated.items())) + ")." + tail}
    if family != "object":
        return {"option": None, "basis": [],
                "text": "no recommendation: the findings say what was found but give no basis for preferring an "
                        "option." + tail}
    ident = [f["id"] for f in examined if f["class"] == "identity"]
    cond = [f["id"] for f in examined if f["class"] == "conditional"]
    ex = [f["id"] for f in examined if f.get("example")]
    if ident and ex:
        return {"option": None, "basis": sorted(set(ident + ex)),
                "text": "no recommendation: the findings conflict (exact identity is reported, and a "
                        "distinguishing example is at hand). Read both before anything is merged." + tail}
    if ex:
        return {"option": "different", "basis": ex,
                "text": "Different object: a distinguishing example is at hand." + tail}
    if ident and cond:
        return {"option": None, "basis": sorted(set(ident + cond)),
                "text": "no recommendation: some findings report exact identity, others agreement only under "
                        "assumptions." + tail}
    if ident and len(ident) == len(examined):
        return {"option": "same", "basis": ident,
                "text": "Same object: identity was checked exactly (each finding says how)." + tail}
    if ident:
        return {"option": None, "basis": ident,
                "text": "no recommendation: exact identity is reported for some cases and only a likeness for "
                        "others." + tail}
    if cond:
        return {"option": "bridge", "basis": cond,
                "text": "Conditional bridge: agreement is reported under stated assumptions, not outright." + tail}
    return {"option": "unresolved", "basis": [f["id"] for f in examined],
            "text": "Unresolved, and no merger on this evidence: a likeness of wording or shape never licenses "
                    "one. Identity, a bridge or a separating case has to be established first." + tail}


def build_decision(group, fs, recs, former, legacy, sweep):
    did = "d-" + C.digest(group, 12)
    examined = [f for f in fs if f["work"] != "unexamined"]
    basis = examined or fs
    tally = {}
    for f in basis:
        tally[f["class"]] = tally.get(f["class"], 0) + 1
    cls = sorted(tally, key=lambda c: (-tally[c], C.CLASSES.index(c)))[0]
    family = FAMILY[cls]
    kinds_seen = sorted({f["kind"] for f in fs})
    members = members_of(fs, recs, former)
    kinds = {}
    for m in members:
        kinds[m["type"]] = kinds.get(m["type"], 0) + 1
    reach, reach_basis = sum_reach(fs)
    single = len(fs) == 1 or len({tuple((m["type"], m["key"]) for m in f["members"]) for f in fs}) == 1

    # who can act: the strictest of the examined findings; an unread member means no machine may finish it
    work = max((f["work"] for f in fs), key=lambda w: WORK_RANK[w])
    unread = [m for m in members if m.get("unread")]
    rec = recommend(family, fs, examined)
    reason = None
    if work == "mechanical" and unread:
        work = "specialist"
        reason = ("would be mechanical, but " + _these([f"{m['type']} {m['key']}" for m in unread])
                  + " could not be read; someone has to read it before a machine finishes this")
    elif work == "mechanical" and rec["option"] is None and rec["text"].startswith("no recommendation: the findings"
                                                                                    " conflict"):
        work = "specialist"
        reason = "would be mechanical, but the findings conflict"
    elif work == "mechanical" and not any(f.get("recommend") for f in examined):
        reason = ("the findings mark this mechanical without saying what the machine would do; the stage that "
                  "reports it has to state the treatment before it is approved")
    role = ROLE[cls]

    # uncertainty: everything that is not known, said outright
    unc = []
    for m in unread:
        unc.append(f"{m['type']} {m['key']} was not read ({m['unread']}); nothing about it is settled by that")
    stale = [m for m in members if m["type"] == "card" and m.get("pin") and m.get("revision")
             and m["pin"] != m["revision"]]
    for m in stale:
        unc.append(f"card {m['key']}: the finding rests on revision {m['pin']}; the snapshot has {m['revision']}")
    n_unex = len(fs) - len(examined)
    if n_unex:
        unc.append(f"{n_unex} of {_plural(len(fs), 'case')} unexamined: no one has looked at "
                   + ("it" if len(fs) == 1 else "them") + " yet")
    if any(f.get("no_grounds") for f in fs):
        unc.append("a finding here carries no grounds, so a later change in what it rests on would go unnoticed")
    examples = []
    for f in fs:
        if f.get("example") and f["example"] not in [e["text"] for e in examples]:
            examples.append({"text": f["example"], "finding": f["id"]})
    if family == "object" and not examples:
        unc.append("no distinguishing example was found; that is not evidence that none exists")
    missing = [f"{m['type']} {m['key']} to be read ({m['unread']})" for m in unread]

    names = [_name(m, recs) for m in members]
    if single:
        ask = ASK[cls].format(these=_these(names) if len(names) >= 2 else "these")
        said = " ".join(dict.fromkeys(f["summary"] for f in fs if f["summary"]))
        question = f"{said} {ask}" if said else (f"{_cap(_these(names))}: {ask}" if names else ask)
        title = CLASS_TITLE[cls] + ": " + _these([m["key"] for m in members] or [group])
    else:
        # what every case shares says what the group is about
        sets = [{(m["type"], m["key"]) for m in f["members"]} for f in fs]
        shared = set.intersection(*sets)
        common = [m for m in members if (m["type"], m["key"]) in shared]
        about = (", all about " + _these([_name(m, recs) if m["type"] in ("card", "name", "decl")
                                           else f"{m['type']} {m['key']}" for m in common]) + ",") if common else ""
        shape = _pattern(sorted({f["summary"] for f in fs}))
        question = (f"{len(fs)} cases{about} ask the same choice" + (f": “{shape}” " if shape else
                                                                      f" ({_these(kinds_seen)}). ") + MANY[family])
        title = f"{CLASS_TITLE[cls]}: {group}"
    title = re.sub(r"\b([0-9a-f]{12})[0-9a-f]{8,}\b", r"\1…", title)

    opts = readings_for(family, single, members, kinds, reach, role, missing)
    keys = [o[0] for o in opts]
    sides = {k: [] for k in keys}
    unassigned = []
    for f in fs:
        for i, e in enumerate(f["evidence"]):
            ref = {"finding": f["id"], "n": i, "what": str(e.get("what") or ""), "source": str(e.get("source") or "")}
            if not ref["source"]:
                ref["source"] = "no source given"
            if f["work"] == "unexamined":
                ref["unexamined"] = True
            side = _side(e, f, family, keys)
            (sides[side] if side else unassigned).append(ref)
        if f.get("example") and "different" in sides:
            sides["different"].append({"finding": f["id"], "n": -1, "what": "distinguishing example",
                                       "source": f"finding {f['id']} ({f['stage']})"})
    readings = [{"key": k, "label": label, "after": after, "evidence": sides[k]} for k, label, after in opts]

    summaries = {}
    for f in fs:
        if f["summary"]:
            summaries[f["summary"]] = summaries.get(f["summary"], 0) + 1
    found = [{"summary": s, "count": summaries[s]} for s in sorted(summaries, key=lambda s: (-summaries[s], s))]
    lost = {}
    for f in fs:
        if f.get("at_risk"):
            lost.setdefault(f["at_risk"], []).append(f["id"])

    # cases, and what the other two homes already say about each
    cases, settled = [], 0
    for f in fs:
        c = {"id": f["id"], "stage": f["stage"], "kind": f["kind"], "class": f["class"], "work": f["work"],
             "grounds_digest": f["grounds_digest"]}
        held = []
        cards = [m["key"] for m in f["members"] if m["type"] == "card"]
        disp = {cid: legacy.get(cid) or legacy.get(former.get(cid, "")) or [] for cid in cards}
        fresh = {}
        for cid in cards:
            r = recs.get(cid) or recs.get(former.get(cid, "")) or {}
            read_at = r.get("subject_read")
            fresh[cid] = ("not recorded" if not read_at or not r.get("revision") else
                          "unchanged" if read_at == r["revision"] else "revised since")
            for d in disp[cid]:
                held.append({"home": "legacy", "member": cid, "choice": d["disposition"], "subject": d["subject"],
                             "sections": d["sections"], "source": d["source"], "card": fresh[cid],
                             **({"read_at": read_at} if read_at else {})})
        g = f["grounds"]
        fps = g.get("sweep") or g.get("sweep_fingerprint") or []
        for fp in sorted({str(x) for x in (fps if isinstance(fps, list) else [fps])}):
            if fp in sweep:
                held.append({"home": "sweep", "member": fp, "choice": sweep[fp]["state"], "source": "sweep.jsonl",
                             **{k: sweep[fp][k] for k in ("note", "by") if k in sweep[fp]}})
        if held:
            c["retained"] = held
        by_legacy = (f["class"] == "placement" and cards and all(
            fresh[cid] != "revised since" and any(d["disposition"] in SETTLING["legacy"] for d in disp[cid])
            for cid in cards))
        by_sweep = any(h["home"] == "sweep" and h["choice"] in SETTLING["sweep"] for h in held)
        if by_legacy or by_sweep:
            c["settled_by"] = "legacy" if by_legacy else "sweep"
            settled += 1
        cases.append(c)

    d = {"id": did, "group": group, "class": cls, "family": family, "kinds": kinds_seen, "title": title,
         "question": question, "found": found[:5], "found_more": max(0, len(found) - 5),
         "readings": readings, "evidence_unassigned": unassigned, "examples": examples,
         "recommendation": rec, "members": members,
         "members_shared": [] if single else [[m["type"], m["key"]] for m in common],
         "affected": {"members": {k: kinds[k] for k in sorted(kinds)}, "reach": reach, "reach_basis": reach_basis},
         "uncertainty": unc, "lost": [{"text": t, "findings": lost[t]} for t in sorted(lost)],
         "work": work, "cases": cases, "cases_settled": settled,
         "grounds": C.digest(sorted(f["grounds_digest"] for f in fs)),
         "needs": sorted({n for f in fs for n in f.get("needs", [])}),
         "urgent": bool(lost) or cls == "evidence"}
    classes = sorted({f["class"] for f in fs}, key=C.CLASSES.index)
    if len(classes) > 1:
        d["classes"] = classes
    if reason:
        d["work_reason"] = reason
    if work == "specialist":
        d["specialist"] = {"role": role[0], "question": (
            f"Read {_these([m['type'] + ' ' + m['key'] for m in unread])} and say whether the mechanical treatment "
            "still applies." if reason and unread else role[1])}
    if work == "unexamined":
        d["examine"] = f"{_plural(len(fs), 'case')} over {_count(kinds)}. {EXAMINE[family]}"
    d["options"] = keys
    d["record_line"] = f"recovery-decision: {did} grounds={d['grounds']} choice=<option>"
    return d


# ---------------------------------------------------------------- retained choices

class Earlier:
    """The per-finding grounds a recorded choice was made on, looked up in generated output only: this map
    directory's previous decisions.json, then the other map directories'."""

    def __init__(self, out):
        out = pathlib.Path(out)
        self.files = [out / "decisions.json"]
        if out.parent.is_dir():
            self.files += sorted(p for p in out.parent.glob("*/decisions.json") if p.parent != out)
        self.loaded = {}

    def _load(self, p):
        if p not in self.loaded:
            try:
                old = json.loads(p.read_text(encoding="utf-8"))
                self.loaded[p] = {d["id"]: d for d in old.get("decisions", []) if isinstance(d, dict) and "id" in d}
            except (OSError, ValueError, TypeError, KeyError):
                self.loaded[p] = {}
        return self.loaded[p]

    def cases(self, did, grounds):
        for i, p in enumerate(self.files):
            d = self._load(p).get(did)
            if not d:
                continue
            if d.get("grounds") == grounds:
                src = "the previous run in this map directory" if i == 0 else f"map {p.parent.name}"
                return {c["id"]: c["grounds_digest"] for c in d.get("cases", [])}, src
            e = (d.get("retained") or {}).get("earlier")
            if e and e.get("grounds") == grounds:
                return e["cases"], e["source"]
        return None, None


def apply_retained(decisions, lines, earlier, dev):
    by_id = {d["id"]: d for d in decisions}
    per = {}
    orphans = []
    for row in lines:
        if row["decision"] in by_id:
            per.setdefault(row["decision"], []).append(row)
        else:
            orphans.append({k: row[k] for k in ("decision", "grounds", "choice", "record", "revision") if row.get(k)})
    for d in decisions:
        rows = per.get(d["id"], [])
        d["status"] = "open"
        if rows:
            src = [{"record": r["record"], "revision": r["revision"], "choice": r["choice"], "grounds": r["grounds"],
                    "matches": r["grounds"] == d["grounds"]} for r in rows]
            match = sorted({r["choice"] for r in rows if r["grounds"] == d["grounds"]})
            ret = {"home": "record", "records": src}
            if len(match) == 1:
                d["status"], ret["choice"] = "decided", match[0]
                if match[0] not in d["options"]:
                    ret["note"] = f"the recorded choice “{match[0]}” is not one of the options generated here"
            elif len(match) > 1:
                d["status"] = "reopened"
                ret["changed"] = {"reason": "decision records disagree on the same grounds: " + ", ".join(match)}
            else:
                d["status"] = "reopened"
                old = sorted({(r["choice"], r["grounds"]) for r in rows})[-1]
                ret["choice"], ret["grounds"] = old
                was, source = earlier.cases(d["id"], old[1])
                now = {c["id"]: c["grounds_digest"] for c in d["cases"]}
                if was is None:
                    ret["changed"] = {"reason": "the grounds differ, and no generated map holds the findings the "
                                                "choice was made on, so the changed findings cannot be named; "
                                                "re-read every case"}
                else:
                    ret["earlier"] = {"grounds": old[1], "source": source, "cases": {k: was[k] for k in sorted(was)}}
                    ret["changed"] = {"changed": sorted(k for k in now if k in was and now[k] != was[k]),
                                      "added": sorted(k for k in now if k not in was),
                                      "removed": sorted(k for k in was if k not in now)}
            d["retained"] = ret
        elif d["cases"] and d["cases_settled"] == len(d["cases"]):
            homes = sorted({c["settled_by"] for c in d["cases"]})
            d["status"] = "decided"
            d["retained"] = {"home": "+".join(homes), "choice": "see cases",
                             "note": "every case is already settled where it lives (a subject's legacy.json or a "
                                     "sweep mark). Those homes record no grounds digest: a legacy disposition "
                                     "stops counting when the card is revised after the subject read it, and a "
                                     "sweep mark when the candidate's statements change"}
    return orphans


# ---------------------------------------------------------------- order

def order(decisions, finding_group, dev):
    """Open decisions in the order to take them: prerequisites before consequences, and within that, material at
    risk or missing evidence first (a prerequisite of such a decision inherits its place), then what unblocks the
    most, then reach: the records, declarations, callers and subjects a choice touches, with its members. Cycles
    among prerequisites are reported, not hidden; inside a cycle the other keys decide."""
    live = {d["id"]: d for d in decisions if d["status"] != "decided"}
    all_ids = {d["id"]: d for d in decisions}
    by_group = {d["group"]: d["id"] for d in decisions}
    pre = {i: set() for i in live}
    for d in decisions:
        waits, unknown = [], []
        for n in d["needs"]:
            t = n if n in all_ids else by_group.get(finding_group.get(n, n))
            if t is None:
                unknown.append(n)
            elif t != d["id"]:
                waits.append(t)
        d["waits_for"] = sorted({t for t in waits if t in live})
        d["needs_met"] = sorted({t for t in waits if t not in live})
        if unknown:
            d["needs_unknown"] = sorted(unknown)
            d["uncertainty"].append("it names a prerequisite that no finding or decision in this map answers to: "
                                    + ", ".join(sorted(unknown)))
        if d["id"] in live:
            pre[d["id"]] = set(d["waits_for"])
    post = {i: set() for i in live}
    for i, ps in pre.items():
        for p in ps:
            post[p].add(i)

    # strongly connected components (Tarjan, iterative), to report and to cut cycles
    index, low, comp, stack, on, counter = {}, {}, {}, [], set(), [0]
    for root in sorted(live):
        if root in index:
            continue
        work = [(root, iter(sorted(post[root])))]
        index[root] = low[root] = counter[0]
        counter[0] += 1
        stack.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            nxt = next(it, None)
            if nxt is None:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    members = []
                    while True:
                        w = stack.pop()
                        on.discard(w)
                        members.append(w)
                        if w == v:
                            break
                    for w in members:
                        comp[w] = v
            elif nxt not in index:
                index[nxt] = low[nxt] = counter[0]
                counter[0] += 1
                stack.append(nxt)
                on.add(nxt)
                work.append((nxt, iter(sorted(post[nxt]))))
            elif nxt in on:
                low[v] = min(low[v], index[nxt])
    groups = {}
    for i, c in comp.items():
        groups.setdefault(c, []).append(i)
    cycles = sorted(sorted(g) for g in groups.values() if len(g) > 1)
    for g in cycles:
        for i in g:
            live[i]["in_cycle"] = g
            live[i]["uncertainty"].append("its prerequisites form a cycle with " + ", ".join(x for x in g if x != i)
                                          + "; one of them has to be taken first without the others")
    for i in live:
        pre[i] = {p for p in pre[i] if comp[p] != comp[i]}
        post[i] = {p for p in post[i] if comp[p] != comp[i]}

    # transitive dependents, on the acyclic remainder
    down = {}

    def dependents(i):
        if i not in down:
            acc = set()
            for j in post[i]:
                acc.add(j)
                acc |= dependents(j)
            down[i] = acc
        return down[i]

    sys.setrecursionlimit(max(10000, len(live) * 4 + 1000))
    keyed = {}
    for i, d in live.items():
        dep = dependents(i)
        d["unblocks"] = len(dep)
        via = sorted(j for j in dep if live[j]["urgent"])
        if via and not d["urgent"]:
            d["urgent_via"] = via
        size = sum(d["affected"]["reach"].get(k, 0) for k in REACH_ORDER) + len(d["members"])
        keyed[i] = (0 if d["urgent"] or via else 1, -len(dep), -size, i)
    left = {i: len(pre[i]) for i in live}
    heap = [keyed[i] for i in live if left[i] == 0]
    heapq.heapify(heap)
    out = []
    while heap:
        i = heapq.heappop(heap)[3]
        out.append(i)
        for j in post[i]:
            left[j] -= 1
            if left[j] == 0:
                heapq.heappush(heap, keyed[j])
    for n, i in enumerate(out, 1):
        live[i]["position"] = n
    return out, cycles


def first_group(decisions, ordered, n, per_class=PER_CLASS):
    by_id = {d["id"]: d for d in decisions}
    first, taken = [], {}
    for i in ordered:
        d = by_id[i]
        if len(first) >= n:
            break
        if d["work"] == "unexamined" or taken.get(d["class"], 0) >= per_class:
            continue
        if any(p not in first for p in d["waits_for"] if not (d.get("in_cycle") and p in d["in_cycle"])):
            continue        # its prerequisite is not on the table yet
        first.append(i)
        taken[d["class"]] = taken.get(d["class"], 0) + 1
    return first


# ---------------------------------------------------------------- the whole

def build(mapdir, snapdir, subjects, first=FIRST, snapshot=None):
    dev = Deviations()
    findings, inputs = load_findings(mapdir, dev)
    recs, former, lines, rdig = load_records(snapdir, dev)
    sweep, sdig = load_sweep(snapdir, dev)
    legacy, ldig = load_legacy(subjects, dev)
    if rdig:
        inputs["records.jsonl"] = rdig
    if sdig:
        inputs["sweep.jsonl"] = sdig
    inputs.update(ldig)
    groups = {}
    for f in findings:
        groups.setdefault(f["group"], []).append(f)
    decisions = [build_decision(g, groups[g], recs, former, legacy, sweep) for g in sorted(groups)]
    decisions.sort(key=lambda d: d["id"])
    ids = {}
    for d in decisions:
        if d["id"] in ids:
            dev.add("decisions", "two group keys give the same decision id", f"{ids[d['id']]} / {d['group']}")
        ids[d["id"]] = d["group"]
    orphans = apply_retained(decisions, lines, Earlier(mapdir), dev)
    ordered, cycles = order(decisions, {f["id"]: f["group"] for f in findings}, dev)
    head = first_group(decisions, ordered, first)
    by_id = {d["id"]: d for d in decisions}
    queue = {w: [i for i in ordered if by_id[i]["work"] == w and i not in head]
             for w in ("mechanical", "specialist", "owner", "unexamined")}
    count = {w: sum(1 for i in ordered if by_id[i]["work"] == w) for w in queue}
    status = {s: sum(1 for d in decisions if d["status"] == s) for s in ("open", "decided", "reopened")}

    def m(name, value, note, unit="decisions"):
        return {"name": name, "value": value, "unit": unit, "status": "measured", "note": note}

    measures = [
        m("findings read", len(findings), "every line of every findings file in the map", "findings"),
        m("decisions", len(decisions), "findings that ask the same choice are one decision"),
        m("cases grouped under a shared decision", sum(len(d["cases"]) for d in decisions if len(d["cases"]) > 1),
          "findings in decisions that have more than one case", "findings"),
        m("open", status["open"], "no retained choice"),
        m("decided, carried unchanged", status["decided"], "a retained choice whose grounds still match"),
        m("reopened", status["reopened"], "a retained choice whose grounds changed"),
        m("mechanical work", count["mechanical"], "a machine can finish once approved"),
        m("specialist questions", count["specialist"], "a bounded question to a named role"),
        m("Owner decisions", count["owner"], "choices left to Will"),
        m("not yet examined", count["unexamined"], "every finding in the decision is unexamined"),
        m("first group", len(head), f"at most {first}, at most {PER_CLASS} of one class"),
        m("prerequisite cycles", len(cycles), "reported, not hidden", "cycles"),
    ]
    unknowns = []
    n_unread = sum(1 for d in decisions for mm in d["members"] if mm.get("unread"))
    if n_unread:
        unknowns.append({"what": "members of decisions that could not be read", "count": n_unread,
                         "why": "unread or absent in the snapshot; each is named in its decision"})
    if orphans:
        unknowns.append({"what": "recorded choices for decisions this map does not generate", "count": len(orphans),
                         "why": "the findings they were made on are no longer reported"})
    return {"stage": "decide", "snapshot": snapshot, "inputs": {k: inputs[k] for k in sorted(inputs)},
            "measures": measures, "tables": [], "unknowns": unknowns, "first_size": first,
            "first": head, "order": ordered, "queue": queue,
            "decided": sorted(d["id"] for d in decisions if d["status"] == "decided"),
            "reopened": [i for i in ordered if by_id[i]["status"] == "reopened"],
            "cycles": cycles, "orphan_choices": orphans, "deviations": dev.list(), "decisions": decisions}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot", help="memory commit (default: the latest snapshot)")
    ap.add_argument("--out", help="map directory (default: map/<commit>/ under the data directory)")
    ap.add_argument("--first", type=int, default=FIRST, help=f"size of the first group (default {FIRST})")
    ap.add_argument("--subjects", help="where the subjects' legacy.json files are (default: the snapshot's "
                                       "pinned copy, else this checkout)")
    a = ap.parse_args(argv)
    commit = a.snapshot or C.latest_snapshot()
    if not commit:
        print("no snapshot under", C.data_root(), file=sys.stderr)
        return 2
    out = pathlib.Path(a.out) if a.out else C.map_dir(commit)
    res = build(out, C.snapshot_dir(commit), a.subjects or subjects_dir(C.snapshot_dir(commit)), first=a.first,
                snapshot=commit)
    C.write_json(out / "decisions.json", res)
    for row in res["measures"]:
        print(f"{row['name']}: {row['value']}")
    if res["deviations"]:
        print(f"contract deviations: {sum(r['count'] for r in res['deviations'])} "
              f"({len(res['deviations'])} kinds; see decisions.json)")
    print(f"wrote {out / 'decisions.json'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
