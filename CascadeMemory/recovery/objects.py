#!/usr/bin/env python3
"""Recovery map, Lean-object stage (CE-35, design §12 "Start with mathematical objects").

    python3 CascadeMemory/recovery/objects.py [--snapshot COMMIT] [--out DIR] [--repo PATH] [--foundation PATH]

Reads the snapshot's records (what each card cites), the repository's Git history (every `.lean` blob reachable
from HEAD, the remote-tracking refs and the tags), the adopted foundation tree of this session and the maintained
subjects' `facts.json`. Writes `map/<commit>/objects.json`, `map/<commit>/objects.decls.jsonl` and
`map/<commit>/findings/objects.jsonl`. Read-only towards everything else; no network; deterministic.

The reader is textual (`lean_read.py`, `lean_index.py`). What that licenses:

  identity     only on exact evidence, and the finding says which: a `SameStatement` check elaborated with the
               subject's facts; the server sweep's elaborated statement key; elaborated signatures in `facts.json`;
               or identical normalized text whose every resolved reference names the same declaration ("textual
               identity; not elaborated").
  conditional  the same words about textual copies of definitions (the copies are named); the same conclusion from
               different hypotheses (the hypotheses are named); the sweep's instance relations. Always a candidate.
  similarity   shape or wording only, and every identity that could not be closed (a reference the reader could not
               resolve). A similarity never licenses a merger: its work is `specialist` or `unexamined`.
"""
import argparse
import hashlib
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common            # noqa: E402
import lean_cite as LC   # noqa: E402
import lean_group as LG  # noqa: E402
import lean_index as LI  # noqa: E402
import lean_read as LR   # noqa: E402

STAGE = "objects"
DEF_KINDS = ("def", "abbrev", "structure", "inductive", "class", "opaque", "axiom")
MIN_STATEMENT = 50          # characters of normalized statement below which identical text is not reported
MIN_DEFINITION = 30         # the same for a definition's signature + body (Stage I's thresholds)
MIN_CONCLUSION = 40
MAX_CLUSTER = 12            # larger clusters of "the same" are generic text, counted as unknown, not reported
EXCERPT = 240
TEXTUAL = "textual identity; not elaborated"


def excerpt(text, n=EXCERPT):
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[:n - 1] + "…"


def namespace(name):
    return name.rsplit(".", 1)[0] if "." in name else "(root)"


class Stage:
    def __init__(self, pop, records, sweep=None, expindex=None, facts=None, seed=42, log=lambda *a: None):
        self.pop, self.records, self.sweep, self.expindex = pop, records, sweep, expindex
        self.facts, self.seed, self.log = facts or {}, seed, log
        self.findings, self.unknowns, self.measures, self.tables = {}, [], [], []
        self.release = (pop.foundation_tag or "").split("-")[0] or None
        self._instances()
        self._versions()
        self._citations()
        self._liveness()
        self._recovered()
        self._identical_statements()
        self._copied_definitions()
        self._collisions()
        self._differing_hypotheses()
        self._changed_between_pins()
        self._evidence_findings()
        self._sweep_findings()
        self._account_boundaries()
        self._measure()

    # ---- population ---------------------------------------------------------------------------------------
    def _instances(self):
        pop, self.inst = self.pop, []
        for blob in sorted(pop.blobs):
            f = pop.blobs[blob]
            tier = next(t for t in LI.TIERS if t in f["tiers"])
            for i, d in enumerate(f["decls"]):
                if not d["name"]:
                    continue
                self.inst.append({"blob": blob, "i": i, "d": d, "tier": tier, "path": f["path"],
                                  "commit": f["commit"], "when": f["when"]})
        for rel in sorted(pop.adopted_files):
            for i, d in enumerate(pop.adopted_files[rel]["decls"]):
                if d["name"] and pop.adopted[d["name"]][1] is d:
                    self.inst.append({"blob": None, "i": i, "d": d, "tier": "adopted", "path": rel,
                                      "commit": None, "when": 0})
        self.at = {}
        for n, x in enumerate(self.inst):
            x["h"] = pop.hashes(x["d"], x["blob"])
            x["srefs"], x["brefs"], x["loose"] = pop.refs(x["d"], x["blob"])
            self.at[(x["blob"], x["i"] if x["blob"] else x["d"]["name"])] = n
        self.log(f"instances {len(self.inst)}")

    def research(self, x):
        return x["tier"] not in LI.OUTSIDE and x["tier"] != "adopted"

    def compared(self, x):
        """Does this instance enter the comparisons: adopted, or research Lean that is live (see `_liveness`)."""
        return x["tier"] == "adopted" or (x["live"] and x["tier"] not in LI.OUTSIDE)

    def _liveness(self):
        """An instance is live when its file content stands at HEAD or at the tip of an indexed ref, or a card
        cites it, or a live cited statement is stated over it. A superseded revision that no branch holds and no
        card speaks of is kept, counted and not compared: otherwise every statement would be found identical to
        its own earlier draft's neighbours."""
        tips = self.pop.tip_blobs()
        number = {id(x["d"]): n for n, x in enumerate(self.inst)}
        stack = []
        for r in self.rows:
            if "blob" in r:
                stack.append(self.at[(r["blob"], r["index"])])
            for b, i in r.get("cands") or ():
                stack.append(self.at[(b, i)])
        spoken = set()
        while stack:
            n = stack.pop()
            if n in spoken:
                continue
            spoken.add(n)
            x = self.inst[n]
            refs = list(x["srefs"].values()) + (list(x["brefs"].values()) if x["d"]["kind"] != "theorem" else [])
            stack.extend(number[id(r[3])] for r in refs if id(r[3]) in number)
        for n, x in enumerate(self.inst):
            x["live"] = x["blob"] is None or x["blob"] in tips or n in spoken
        for v in self.ver.values():
            v["live"] = any(self.inst[n]["live"] for n in v["insts"])

    def pin(self, x):
        if x["tier"] == "adopted":
            return f"adopted:{self.release}:{x['path']}"
        return f"{x['commit']}:{x['path']}"

    def _versions(self):
        """A version is a name with one content (`closed`): file copies and unchanged revisions are one version."""
        self.ver = {}
        for n, x in enumerate(self.inst):
            k = (x["d"]["name"], x["h"]["closed"])
            v = self.ver.setdefault(k, {"name": k[0], "closed": k[1], "kind": x["d"]["kind"], "insts": [],
                                        "tiers": set(), "s_uses": set(), "b_uses": set(), "cards": set()})
            v["insts"].append(n)
            v["tiers"].add(x["tier"])
            x["v"] = k
        for k, v in self.ver.items():
            v["rep"] = min(v["insts"], key=lambda n: (self.inst[n]["tier"] != "adopted", self.inst[n]["when"],
                                                       self.inst[n]["path"], self.inst[n]["blob"] or ""))
            v["tier"] = next(t for t in ("adopted",) + LI.TIERS if t in v["tiers"])
        self.used_in_stmt, self.used_in_body = {}, {}
        for x in self.inst:
            v = self.ver[x["v"]]
            for refs, mine, inverse in ((x["srefs"], v["s_uses"], self.used_in_stmt),
                                        (x["brefs"], v["b_uses"], self.used_in_body)):
                for r in refs.values():
                    h = self.pop.hashes(r[3], r[2] if r[0] == "X" else None)
                    if h is None:
                        continue
                    t = (r[1], h["closed"])
                    if t in self.ver and t != x["v"]:
                        mine.add(t)
                        inverse.setdefault(t, set()).add(x["v"])
        self.log(f"versions {len(self.ver)}")

    def vid(self, k):
        return f"{k[0]}@{k[1][:10]}"

    def rep(self, k):
        return self.inst[self.ver[k]["rep"]]

    def decl_member(self, k):
        x = self.rep(k)
        return common.member("decl", k[0], pin=self.pin(x), label=f"{x['d']['kind']} · {self.ver[k]['tier']}")

    def statement_evidence(self, k, what=None):
        x = self.rep(k)
        return {"what": what or k[0], "source": f"{self.pin(x)}#L{x['d']['line']}",
                "excerpt": excerpt(x["d"]["stmt_raw"])}

    # ---- citations ----------------------------------------------------------------------------------------
    def _citations(self):
        pop = self.pop
        lab = {name.split("/lab/", 1)[1]: c for name, c in pop.ref_list if "/lab/" in name}
        self.rows, self.card_vers, self.name_cards, self.card_current = [], {}, {}, {}
        self.duplicate_citations = 0
        for rec in self.records:
            card = rec["id"]
            self.card_current[card] = rec.get("current", True) is not False
            seen = set()
            for c in rec.get("citations") or []:
                key = LC.citation_fields(c)
                if key in seen:
                    self.duplicate_citations += 1
                    continue
                seen.add(key)
                row = LC.resolve(pop, card, c, lab)
                row["current"] = self.card_current[card]
                target = None
                if row["status"] == "adopted":
                    target = self.inst[self.at[(None, row["decl"])]]["v"]
                elif "blob" in row:
                    target = self.inst[self.at[(row["blob"], row["index"])]]["v"]
                elif row.get("cands"):
                    vs = {self.inst[self.at[(b, i)]]["v"] for b, i in row["cands"]}
                    row["candidate_versions"] = sorted(self.vid(v) for v in vs)
                    if len(vs) == 1 and row["cands_total"] <= 6 and row["status"] in LC.CANDIDATES:
                        target = next(iter(vs))
                        row["attributed"] = "the only version history holds"
                if target:
                    row["version"] = self.vid(target)
                    row["_v"] = target
                    self.ver[target]["cards"].add(card)
                    self.card_vers.setdefault(card, set()).add(target)
                self.name_cards.setdefault(row["decl"], set()).add(card)
                self.rows.append(row)
        self.rows.sort(key=lambda r: (r["card"], r["decl"], r.get("source") or "", r.get("build") or "",
                                      r.get("path") or ""))
        self.log(f"citations {len(self.rows)}")

    def cards_of(self, keys):
        cards = set()
        for k in keys:
            cards |= self.ver[k]["cards"]
        return cards

    def reach(self, keys, extra=None):
        """What a choice about these declarations touches: cards citing them or citing statements about them;
        callers by name (an old revision of a caller kept in history does not count twice); subjects holding them."""
        keys = list(keys)
        names = {k[0] for k in keys}
        callers, cards = set(), self.cards_of(keys)
        for k in keys:
            users = self.used_in_stmt.get(k, set())
            callers |= {u[0] for u in users | self.used_in_body.get(k, set())}
            cards |= self.cards_of(users)
        subjects = sorted(s for s, f in self.facts.items() if names & {d["name"] for d in f.get("decls", [])})
        r = {"cards": len(cards), "decls": len(names), "callers": len(callers - names), "subjects": len(subjects)}
        r.update(extra or {})
        return r

    def add(self, kind, cls, members, grounds, summary, evidence=(), **kw):
        if cls == "similarity" and kw.get("work") == "mechanical":
            raise ValueError("a similarity never licenses mechanical work")
        f = common.finding(STAGE, kind, cls, members, grounds, summary, evidence, **kw)
        if f["id"] in self.findings:
            raise ValueError(f"finding reported twice: {kind} {[m['key'] for m in f['members']]}")
        self.findings[f["id"]] = f
        return f

    # ---- verified recoveries ------------------------------------------------------------------------------
    def _recovered(self):
        """`recovers: X @ pin` beside `example : SameStatement (@new) (@X)`: the maintained subjects' own check."""
        pop = self.pop
        self.recovered_pairs = set()
        head = pop.git.tree(pop.head)
        module_subject, sig, source_ok = {}, {}, {}
        for s, f in sorted(self.facts.items()):
            for d in f.get("decls", []):
                module_subject.setdefault(d.get("module"), s)
                sig[d["name"]] = LR.norm((d.get("signature") or "")[len(d["name"]):])
            for path, digest in (f.get("sources") or {}).items():
                source_ok[path] = digest
        self.facts_sig = sig
        for path in sorted(head):
            if LI.tier_of_path(path) != "corpus" or head[path] not in pop.blobs:
                continue
            f = pop.blobs[head[path]]
            examples = " ¦ ".join(e["text"] for e in f["examples"])
            for i, d in enumerate(f["decls"]):
                m = re.match(r"\s*recovers:\s*(\S+)\s*@\s*(\S+)", d.get("doc") or "")
                if not m:
                    continue
                target, pin = m.group(1), m.group(2)
                short = d["name"].rsplit(".", 1)[-1]
                checked = re.search(r"SameStatement \( @ (?:\S+\.)?%s \) \( @ %s \)" % (re.escape(short),
                                                                                       re.escape(target)), examples)
                module = path[:-5].replace("/", ".")
                subject = module_subject.get(module)
                raw = pop.git.blobs([head[path]]).get(head[path], b"")
                fresh = source_ok.get(path) == hashlib.sha256(raw).hexdigest()
                me = self.inst[self.at[(head[path], i)]]
                tk = self._version_of_name(target, pin)
                verified = bool(checked and fresh)
                members = [self.decl_member(me["v"]),
                           self.decl_member(tk) if tk else common.member("decl", target, pin=pin, label="inherited")]
                if subject:
                    members.append(common.member("subject", subject))
                sigs_agree = sig.get(d["name"]) is not None and sig.get(d["name"]) == sig.get(target)
                grounds = {"basis": "SameStatement check elaborated with the subject's Lean" if verified else
                           "recovery claimed", "recovers": [d["name"], target, pin],
                           "statement": me["h"]["closed"], "facts_digest": (self.facts.get(subject) or {}).get("digest"),
                           "check_present": bool(checked), "facts_from_this_source": fresh,
                           "facts_signatures_agree": sigs_agree if target in sig else None}
                ev = [self.statement_evidence(me["v"]),
                      {"what": "check", "source": f"{pop.head}:{path}",
                       "excerpt": excerpt(checked.group(0)) if checked else "no SameStatement line found"}]
                if tk:
                    ev.append(self.statement_evidence(tk))
                if verified:
                    cls, work = "identity", "mechanical"
                    summary = (f"{d['name']} proves again the statement of {target}: Lean checked the two types equal "
                               f"(SameStatement, subject {subject or '?'} facts {grounds['facts_digest']}).")
                else:
                    cls, work = "conditional", "specialist"
                    why = "no SameStatement line beside it" if not checked else \
                        "the committed facts were not generated from this file"
                    summary = f"{d['name']} claims to recover {target}, unverified here: {why}."
                keys = [me["v"]] + ([tk] if tk else [])
                self.add("recovered-statement", cls, members, grounds, summary, ev, work=work,
                         group=f"recovered-statement:{subject or 'unknown'}", reach=self.reach(keys))
                self.recovered_pairs.add(frozenset((d["name"], target)))

    def _version_of_name(self, name, pin=None):
        """The version a pinned name denotes, if the population holds exactly that; else the adopted or newest."""
        if pin and pin.startswith("exp:"):
            commit = self.pop.git.commit(pin[4:])
            if commit:
                hits = LC._in_tree(self.pop, self.pop.git.tree(commit), name)
                if hits and hits[0][3] == "exact":
                    return self.inst[self.at[(hits[0][1], hits[0][2])]]["v"]
        if name in self.pop.adopted and not (pin or "").startswith("exp:"):
            return self.inst[self.at[(None, name)]]["v"]
        where = [self.at[w] for w in self.pop.by_name.get(name, ())]
        if where:
            return self.inst[max(where, key=lambda n: (self.inst[n]["when"], self.inst[n]["path"]))]["v"]
        return None

    # ---- same statement -----------------------------------------------------------------------------------
    def _clusters(self, insts, key):
        out = {}
        for n in insts:
            k = key(self.inst[n])
            if k:
                out.setdefault(k, []).append(n)
        return out

    @staticmethod
    def _components(pairs):
        """Union of names that share a key: [(name, key)] → sorted list of sorted name lists."""
        parent = {}

        def find(a):
            while parent.setdefault(a, a) != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        first = {}
        for name, k in sorted(pairs):
            find(name)
            if k in first:
                parent[find(name)] = find(first[k])
            else:
                first[k] = name
        comps = {}
        for name in parent:
            comps.setdefault(find(name), []).append(name)
        return sorted(sorted(c) for c in comps.values())

    def _group(self, kind, names):
        return kind + ":" + " ~ ".join(sorted({namespace(n) for n in names}))

    def _identical_statements(self):
        thms = [n for n, x in enumerate(self.inst) if x["d"]["kind"] == "theorem" and self.compared(x) and
                len(x["d"]["context"]) + len(x["d"]["stmt_norm"]) >= MIN_STATEMENT]
        self.oversized = {"identical-statement": 0, "copied-definition": 0, "differing-hypotheses": 0}
        self.identity_names = set()
        for closed, ns in sorted(self._clusters(thms, lambda x: x["h"]["closed"]).items()):
            names = sorted({self.inst[n]["d"]["name"] for n in ns})
            if len(names) < 2:
                continue
            if len(names) > MAX_CLUSTER:
                self.oversized["identical-statement"] += 1
                continue
            of = {}
            for n in ns:
                of.setdefault(self.inst[n]["d"]["name"], []).append(n)
            comps = self._components([(self.inst[n]["d"]["name"], self.inst[n]["h"]["same"]) for n in ns])
            for comp in comps:
                if len(comp) < 2 or frozenset(comp) in self.recovered_pairs:
                    continue
                self._identity_finding(comp, of, closed)
            if len(comps) > 1:
                self._over_copies_finding(names, of, closed, comps)

    def _identity_finding(self, names, of, closed):
        keys = [self.inst[of[n][0]]["v"] for n in names]
        loose = sorted({t for n in names for i in of[n] for t in self.inst[i]["loose"]})
        sigs = {self.facts_sig.get(n) for n in names}
        elaborated = None not in sigs and len(sigs) == 1
        verified = sorted(sorted(p) for p in self.recovered_pairs if p <= set(names))
        grounds = {"statement": closed, "same": sorted({self.inst[i]["h"]["same"] for n in names for i in of[n]}),
                   "names": names}
        if elaborated:
            cls, work = "identity", "mechanical"
            basis = "elaborated signatures in facts.json read the same, and the normalized text is identical"
        elif loose:
            cls, work = "similarity", "specialist"
            basis = "identical normalized text, classed down: " + ", ".join(loose[:6]) + \
                " not resolved through the file's imports, so the words may speak of different definitions"
            grounds["loose"] = loose
        else:
            cls, work = "identity", "mechanical"
            basis = "identical normalized statement, every resolved reference naming the same declaration (" + \
                TEXTUAL + ")"
        grounds["basis"] = basis
        if verified:
            grounds["verified_pairs"] = verified
        adopted = [n for n in names if "adopted" in self.ver[self.inst[of[n][0]]["v"]]["tiers"]]
        summary = (f"{len(names)} declarations state the same statement"
                   f"{' (one of them adopted)' if adopted and len(adopted) < len(names) else ''}: "
                   f"{', '.join(names[:4])}{'…' if len(names) > 4 else ''}. Basis: {basis}.")
        self.identity_names.add(frozenset(names))
        self.add("identical-statement", cls, [self.decl_member(k) for k in keys], grounds, summary,
                 [self.statement_evidence(k) for k in keys[:4]], work=work,
                 group=self._group("identical-statement", names), reach=self.reach(keys),
                 at_risk="Each name may be cited by cards and used by proofs; a proof kept under one name must stay "
                         "reachable from the others' citations." if cls == "identity" else None)

    def _over_copies_finding(self, names, of, closed, comps):
        keys = [self.inst[of[n][0]]["v"] for n in names]
        copies = self._differing_definitions([self.inst[of[c[0]][0]] for c in comps])
        loose = sorted({t for n in names for i in of[n] for t in self.inst[i]["loose"]})
        grounds = {"statement": closed, "names": names, "copied_definitions": copies,
                   "basis": "identical normalized statement over textual copies of definitions (" + TEXTUAL + ")"}
        cls = "similarity" if loose else "conditional"
        if loose:
            grounds["loose"] = loose
        pairs = "; ".join(" = ".join(c) for c in copies[:4]) or "the definitions under them"
        summary = (f"{len(names)} declarations state the same words about copies of definitions: "
                   f"{', '.join(names[:4])}{'…' if len(names) > 4 else ''}. They are one statement provided these "
                   f"are identified: {pairs}. Candidate ({TEXTUAL}).")
        self.add("identical-statement-over-copies", cls, [self.decl_member(k) for k in keys], grounds, summary,
                 [self.statement_evidence(k) for k in keys[:4]], work="specialist",
                 group=self._group("identical-statement-over-copies", names), reach=self.reach(keys),
                 at_risk="The copied definitions are separate declarations; identifying them is a choice of which "
                         "one stays.")

    def _differing_definitions(self, xs):
        """Definitions that differ in name between statements and agree in content: [[name, name, …]]."""
        by_content = {}
        for x in xs:
            for r in x["srefs"].values():
                if r[3]["kind"] == "theorem":
                    continue
                h = self.pop.hashes(r[3], r[2] if r[0] == "X" else None)
                if h:
                    by_content.setdefault(h["closed"], set()).add(r[1])
        return sorted(sorted(ns) for ns in by_content.values() if len(ns) > 1)

    # ---- definitions --------------------------------------------------------------------------------------
    def _copied_definitions(self):
        defs = [n for n, x in enumerate(self.inst) if x["d"]["kind"] in DEF_KINDS and
                self.compared(x) and
                len(x["d"]["stmt_norm"]) + len(LR.norm(x["d"]["body_raw"])) >= MIN_DEFINITION]
        self.copied_names = {}
        for closed, ns in sorted(self._clusters(defs, lambda x: x["h"]["closed"]).items()):
            names = sorted({self.inst[n]["d"]["name"] for n in ns})
            if len(names) < 2:
                continue
            if len(names) > MAX_CLUSTER:
                self.oversized["copied-definition"] += 1
                continue
            keys = [(n, closed) for n in names]
            kinds = sorted({self.ver[k]["kind"] for k in keys})
            loose = sorted({t for n in ns for t in self.inst[n]["loose"]})
            adopted = [k[0] for k in keys if "adopted" in self.ver[k]["tiers"]]
            types = [k for k in kinds if k in ("structure", "inductive", "class")]
            grounds = {"definition": closed, "names": names, "kinds": kinds}
            if loose:
                cls, work = "similarity", "specialist"
                basis = "identical normalized text, classed down: " + ", ".join(loose[:6]) + \
                    " not resolved through the file's imports"
                grounds["loose"] = loose
            else:
                cls, work = "identity", ("specialist" if types else "mechanical")
                basis = "identical normalized signature and body, references compared by content (" + TEXTUAL + ")"
                if types:
                    basis += "; as " + "/".join(types) + " declarations they elaborate to distinct types until " \
                             "one replaces the other"
            grounds["basis"] = basis
            summary = (f"One definition written {len(names)} times under different names"
                       f"{' (one of them adopted: ' + adopted[0] + ')' if adopted else ''}: "
                       f"{', '.join(names[:4])}{'…' if len(names) > 4 else ''}. Basis: {basis}.")
            for n in names:
                self.copied_names[n] = closed
            self.add("copied-definition", cls, [self.decl_member(k) for k in keys], grounds, summary,
                     [self.statement_evidence(keys[0]),
                      {"what": "body", "source": self.statement_evidence(keys[0])["source"],
                       "excerpt": excerpt(self.rep(keys[0])["d"]["body_raw"])}], work=work,
                     group=self._group("copied-definition", names), reach=self.reach(keys),
                     at_risk="Statements and cards speak of each copy by its own name; removing a copy breaks "
                             "them unless they are restated over the one kept.")

    def _spoken_definitions(self):
        """Definition versions the memory speaks of: cited themselves, or used in a cited statement."""
        live = set()
        for k, v in self.ver.items():
            if v["cards"]:
                if v["kind"] in DEF_KINDS:
                    live.add(k)
                live |= {u for u in v["s_uses"] if self.ver[u]["kind"] in DEF_KINDS}
        return live

    def _collisions(self):
        pop = self.pop
        live = self._spoken_definitions()
        # 1. one full name, different definitions, in different files
        by_name = {}
        for n, x in enumerate(self.inst):
            if x["d"]["kind"] in DEF_KINDS and self.compared(x):
                by_name.setdefault(x["d"]["name"], {}).setdefault(x["h"]["closed"], set()).add(
                    "adopted:" + x["path"] if x["tier"] == "adopted" else x["path"])
        cand = {name: hs for name, hs in by_name.items()
                if len(hs) > 1 and len({p for ps in hs.values() for p in ps}) > 1}
        coexist = self._coexisting(cand)
        self.full_collisions_never_coexisting = 0
        for name in sorted(cand):
            hs = cand[name]
            keys = sorted((name, h) for h in hs)
            cited = [k for k in keys if self.ver[k]["cards"]]
            shadows = any(p.startswith("adopted:") for ps in hs.values() for p in ps)
            together = coexist.get(name)
            if not (together or len(cited) > 1 or shadows):
                self.full_collisions_never_coexisting += 1
                continue
            members = [common.member("name", name, label="full name")]
            ev = []
            for k in keys[:6]:
                x = self.rep(k)
                key = "adopted:" + x["path"] if x["tier"] == "adopted" else x["path"]
                members.append(common.member("file", key, pin=self.pin(x), label=f"{name} as {k[1][:10]}"))
                ev.append({"what": f"{name} in {x['path']}", "source": f"{self.pin(x)}#L{x['d']['line']}",
                           "excerpt": excerpt(x["d"]["stmt_raw"] + " := " + x["d"]["body_raw"])})
            grounds = {"scope": "full name", "name": name, "definitions": sorted(hs),
                       "together_in": together and together[0], "shadows_adopted": shadows}
            where = f"both are in one tree ({together[0]})" if together else \
                ("cards cite more than one of them" if len(cited) > 1 else "one of them is the adopted definition")
            self.add("same-name-different-definition", "naming", members, grounds,
                     f"{name} names {len(hs)} different definitions in different files; {where}. "
                     f"Importing both fails, and a card citing the name does not say which it means.",
                     ev, work="specialist", group="same-name-different-definition:full-name",
                     reach=self.reach(keys, {"definitions": len(hs)}),
                     at_risk="Results proved about one definition read as results about the other.")
        # 2. one short name, different definitions under different namespaces, at least two of them spoken of
        by_short = {}
        for k, v in self.ver.items():
            if v["kind"] in DEF_KINDS and v["live"] and (v["tiers"] - set(LI.OUTSIDE)):
                by_short.setdefault(k[0].rsplit(".", 1)[-1], {}).setdefault(k[1], set()).add(k[0])
        self.short_collisions_not_live = 0
        for short in sorted(by_short):
            hs = by_short[short]
            if len(hs) < 2 or len({n for ns in hs.values() for n in ns}) < 2:
                continue
            live_hs = sorted(h for h in hs if any((n, h) in live for n in hs[h]))
            if len(live_hs) < 2:
                self.short_collisions_not_live += 1
                continue
            keys = sorted((n, h) for h in live_hs for n in hs[h] if (n, h) in live)
            if len({k[0] for k in keys}) < 2:
                continue                     # one full name with several live definitions: reported above
            keys = keys[:MAX_CLUSTER]
            members = [common.member("name", short, label="short name")] + \
                      [self.decl_member(k) for k in {k[0]: k for k in keys}.values()]
            grounds = {"scope": "short name across namespaces", "name": short,
                       "definitions": {k[0]: k[1] for k in keys}, "all_definitions": len(hs)}
            ev = [dict(self.statement_evidence(k), excerpt=excerpt(self.rep(k)["d"]["stmt_raw"] + " := " +
                                                                 self.rep(k)["d"]["body_raw"])) for k in keys[:5]]
            self.add("same-name-different-definition", "naming", members, grounds,
                     f"`{short}` is {len(hs)} different definitions under different namespaces; {len(live_hs)} of "
                     f"them are cited or used in cited statements ({', '.join(sorted({k[0] for k in keys})[:4])}). "
                     f"Cards that say `{short}` may mean different objects.",
                     ev, work="specialist",
                     group="same-name-different-definition:short-name:" +
                           ("notions" if any(self._takes_arguments(k) for k in keys) else "constants"),
                     reach=self.reach(keys, {"definitions": len(hs)}),
                     at_risk="A canonical definition has to be chosen, or bridges proved, before statements about "
                             "one are read as statements about another.")

    def _takes_arguments(self, k):
        """A structure, an inductive type, or a definition with parameters: a notion, as against a named constant
        (the data of one example). Read off the signature's text."""
        d = self.rep(k)["d"]
        if d["kind"] in ("structure", "inductive", "class"):
            return True
        parts = LR.split_conclusion(d["stmt_raw"])
        return bool(parts and (parts[0] or "→" in parts[1])) or (parts is None and "(" in d["stmt_raw"])

    def _coexisting(self, cand):
        """{name: (ref name, {content: path})} where two different definitions of one name sit in one tree, looking
        at HEAD and every indexed ref tip. The ref is named, not its commit: the finding does not change when an
        unrelated commit moves the tip."""
        pop = self.pop
        blob_names = {}
        for x in self.inst:
            if x["blob"] and x["d"]["name"] in cand and x["d"]["kind"] in DEF_KINDS and self.compared(x):
                blob_names.setdefault(x["blob"], []).append((x["d"]["name"], x["h"]["closed"]))
        out, seen_trees = {}, set()
        for ref, commit in pop.tips():
            tree = pop.git.tree(commit)
            sig = frozenset((p, b) for p, b in tree.items() if b in blob_names)
            if sig in seen_trees:
                continue
            seen_trees.add(sig)
            here = {}
            for p, b in sorted(sig):
                for name, h in blob_names[b]:
                    here.setdefault(name, {}).setdefault(h, p)
            for name, hs in here.items():
                if len(hs) > 1 and name not in out:
                    out[name] = (ref, hs)
        return out

    # ---- hypotheses ---------------------------------------------------------------------------------------
    def _differing_hypotheses(self):
        thms = [n for n, x in enumerate(self.inst) if x["d"]["kind"] == "theorem" and
                self.compared(x) and x["h"].get("concl_len", 0) >= MIN_CONCLUSION and
                x["h"].get("concl_refs", 0) >= 1]
        for concl, ns in sorted(self._clusters(thms, lambda x: x["h"]["concl_closed"]).items()):
            by_name = {}
            for n in ns:
                by_name.setdefault(self.inst[n]["d"]["name"], n)
            if len({self.inst[n]["h"]["closed"] for n in by_name.values()}) < 2 or len(by_name) < 2:
                continue
            if len(by_name) > MAX_CLUSTER:
                self.oversized["differing-hypotheses"] += 1
                continue
            names = sorted(by_name)
            keys = [self.inst[by_name[n]]["v"] for n in names]
            common_hyps = set.intersection(*({c for c, _ in self.inst[by_name[n]]["h"]["hyps"]} for n in names))
            differing, ev = {}, []
            for n in names:
                x = self.inst[by_name[n]]
                own = self._own_hypotheses(x, common_hyps)
                differing[n] = own
                ev.append({"what": f"{n}: hypotheses the others lack", "source": f"{self.pin(x)}#L{x['d']['line']}",
                           "excerpt": excerpt("; ".join(own) or "(none: it assumes least)")})
            x0 = self.inst[by_name[names[0]]]
            ev.insert(0, {"what": "shared conclusion", "source": f"{self.pin(x0)}#L{x0['d']['line']}",
                          "excerpt": excerpt(LR.split_conclusion(x0["d"]["stmt_raw"])[1])})
            loose = sorted({t for n in by_name.values() for t in self.inst[n]["loose"]})
            grounds = {"conclusion": concl, "statements": {n: self.inst[by_name[n]]["h"]["closed"] for n in names},
                       "basis": "identical normalized conclusion, references compared by content; hypotheses "
                                "compared as text (not elaborated)"}
            if loose:
                grounds["loose"] = loose
            weakest = [n for n in names if not differing[n]]
            summary = (f"{len(names)} declarations reach the same conclusion from different hypotheses: "
                       f"{', '.join(names[:4])}{'…' if len(names) > 4 else ''}. "
                       + (f"{weakest[0]} assumes nothing the others lack, so the others may be special cases of it. "
                          if weakest else "No one of them assumes least. ") + "Candidate, not elaborated.")
            self.add("differing-hypotheses", "similarity" if loose else "conditional",
                     [self.decl_member(k) for k in keys], grounds, summary, ev[:6], work="specialist",
                     group=self._group("differing-hypotheses", names), reach=self.reach(keys),
                     at_risk="A hypothesis that looks redundant may be what makes one of the proofs go through.")

    @staticmethod
    def _own_hypotheses(x, shared):
        return [raw for closed, raw in x["h"]["hyps"] if closed not in shared]

    # ---- pins ---------------------------------------------------------------------------------------------
    def _changed_between_pins(self):
        by_name = {}
        for r in self.rows:
            if "_v" in r and r["status"] in LC.RESOLVED and r["status"] != "adopted":
                by_name.setdefault(r["decl"], {}).setdefault(r["_v"], set()).add(r["card"])
        self.names_cited_at_several_versions = 0
        for name in sorted(by_name):
            vs = by_name[name]
            if len(vs) < 2:
                continue
            self.names_cited_at_several_versions += 1
            keys = sorted(vs)
            cards = sorted({c for cs in vs.values() for c in cs})
            self.add("statement-changed-between-pins", "evidence",
                     [common.member("name", name)] + [common.member("card", c) for c in cards],
                     {"name": name, "versions": {self.vid(k): sorted(vs[k]) for k in keys}},
                     f"{name} is cited at {len(keys)} pins where it reads differently; the citing cards "
                     f"({', '.join(cards[:5])}) do not all speak of the same statement.",
                     [dict(self.statement_evidence(k), what=f"{name} as cited by {', '.join(sorted(vs[k])[:3])}")
                      for k in keys[:4]], work="specialist", group="statement-changed-between-pins",
                     reach={"cards": len(cards), "decls": 1})

    # ---- evidence -----------------------------------------------------------------------------------------
    def _evidence_findings(self):
        by_card, by_ws, by_archive = {}, {}, {}
        for r in self.rows:
            if r["status"] in LC.MISSING:
                by_card.setdefault(r["card"], []).append(r)
            elif r["status"] == "workspace_only":
                by_ws.setdefault(r.get("workspace") or "?", []).append(r)
            elif r["status"] == "archive":
                by_archive.setdefault(r["source"], []).append(r)
        for card in sorted(by_card):
            rs = by_card[card]
            statuses = sorted({r["status"] for r in rs})
            names = sorted({r["decl"] for r in rs if r["decl"]})
            current = self.card_current.get(card, True)
            members = [common.member("card", card, label=None if current else "not current")] + \
                      [common.member("name", n) for n in names]
            grounds = {"citations": sorted([r["decl"], r.get("source"), r.get("build"), r.get("path"), r["status"]]
                                           for r in rs), "current": current}
            ev = [{"what": r["decl"] or "(no name)", "source": r.get("source") or r.get("build") or "no pin",
                   "excerpt": r["status"] + (f"; the name is in {r['found_elsewhere']} at that commit"
                                             if r.get("found_elsewhere") else "") +
                   (f"; history holds {r['cands_total']} declaration(s) of that name" if r.get("cands") else "")}
                  for r in rs[:6]]
            self.add("unresolved-citation", "evidence", members, grounds,
                     f"Card {card} cites {len(names)} declaration(s) that this repository and the adopted release "
                     f"do not hold where the card says ({', '.join(statuses)}): missing evidence, not a refutation.",
                     ev, work="specialist" if any(r.get("cands") or r.get("found_elsewhere") for r in rs)
                     else "unexamined",
                     group="unresolved-citation:" + "+".join(statuses) + ("" if current else ":not-current"),
                     reach={"cards": 1, "decls": len(names)},
                     at_risk="The card's formal grade rests on Lean that cannot be read from here.")
        for ws in sorted(by_ws):
            rs = by_ws[ws]
            cards = sorted({r["card"] for r in rs})
            names = sorted({r["decl"] for r in rs})
            copies = sorted({r["decl"] for r in rs if r.get("cands")})
            self.add("workspace-only-evidence", "evidence",
                     [common.member("workspace", ws)] + [common.member("card", c) for c in cards],
                     {"workspace": ws, "declarations": names, "copies_in_history": copies,
                      "builds": sorted({r.get("build") or "" for r in rs})},
                     f"{len(cards)} card(s) cite {len(names)} declaration(s) from workspace `{ws}`, which has no "
                     f"published branch in this repository"
                     + (f"; history holds a declaration of the same name for {len(copies)} of them, not checked "
                        f"to be the same text." if copies else "; nothing in history holds them."),
                     [{"what": r["decl"], "source": f"ws:{ws} {r.get('path') or ''}".strip(),
                       "excerpt": "copy by name in history" if r.get("cands") else "not in history"}
                      for r in rs[:6]], work="owner", group="workspace-only-evidence",
                     reach={"cards": len(cards), "decls": len(names)},
                     at_risk="A workspace can be edited or retired; the Lean exists nowhere else.")
        for src in sorted(by_archive):
            rs = by_archive[src]
            cards = sorted({r["card"] for r in rs})
            names = sorted({r["decl"] for r in rs})
            self.add("archive-only-evidence", "evidence",
                     [common.member("file", src)] + [common.member("card", c) for c in cards],
                     {"archive": src, "declarations": names,
                      "copies_in_history": sorted({r["decl"] for r in rs if r.get("cands")})},
                     f"{len(cards)} card(s) cite {len(names)} declaration(s) from an archived original ({src[:28]}…) "
                     f"that is not in Git.", [{"what": r["decl"], "source": src, "excerpt": r.get("path") or ""}
                                              for r in rs[:6]],
                     work="owner", group="archive-only-evidence", reach={"cards": len(cards), "decls": len(names)},
                     at_risk="The archived text is held on the research server only.")
        self._index_refused()

    def _index_refused(self):
        """Cited files the server's experimental index reports as refused or failed (snapshot `expindex.json`)."""
        self.index_refused = None
        if self.expindex is None:
            return
        refused = {}

        def walk(o):
            if isinstance(o, dict):
                path = o.get("path")
                bad = o.get("ok") is False or (o.get("error") and o.get("ok") is not True)
                if isinstance(path, str) and path.endswith(".lean") and bad:
                    refused.setdefault((str(o.get("source") or ""), path), str(o.get("error") or "refused"))
                for v in o.values():
                    walk(v)
            elif isinstance(o, list):
                for v in o:
                    walk(v)
        walk(self.expindex)
        self.index_refused = 0
        self.index_failures_listed = len(refused)
        cited, by_path = {}, {}
        for r in self.rows:
            if r.get("path"):
                cited.setdefault(r["path"], []).append(r)
        for (source, path), why in sorted(refused.items()):
            commit = source.replace("exp:", "")
            rs = [r for r in cited.get(path, []) if not commit or not r.get("commit") or
                  r["commit"].startswith(commit[:12]) or commit.startswith(r["commit"][:12])]
            if rs:
                e = by_path.setdefault(path, {"sources": {}, "rows": {}})
                e["sources"][source] = why
                for r in rs:
                    e["rows"][(r["card"], r["decl"])] = r
        for path in sorted(by_path):
            e = by_path[path]
            self.index_refused += 1
            cards = sorted({c for c, _ in e["rows"]})
            decls = sorted({d for _, d in e["rows"]})
            why = sorted(e["sources"].items())[0][1]
            policy = "research Lean and Python" in why or "not a research path" in why
            self.add("index-refused", "evidence",
                     [common.member("file", path, pin=sorted(e["sources"])[0] or None)] +
                     [common.member("card", c) for c in cards],
                     {"path": path, "sources": {k: v[:300] for k, v in sorted(e["sources"].items())},
                      "declarations": decls},
                     f"The server's experimental index does not hold {path} "
                     f"({'its path is outside the admitted research paths' if policy else 'it did not compile there'}"
                     f"); {len(cards)} card(s) cite {len(decls)} declaration(s) in it, so the structural tools and "
                     f"the sweep do not see their Lean.",
                     [{"what": "index error", "source": f"{k}:{path}", "excerpt": excerpt(v)}
                      for k, v in sorted(e["sources"].items())[:3]],
                     work="mechanical" if policy else "specialist",
                     group="index-refused:" + ("path not admitted" if policy else "did not compile"),
                     reach={"cards": len(cards), "decls": len(decls)})

    # ---- the server's sweep -------------------------------------------------------------------------------
    SWEEP = {  # sweep kind → (finding kind, class, work)
        "duplicate": ("identical-statement", "identity", "mechanical"),
        "experimental_in_adopted": ("identical-statement", "identity", "mechanical"),
        "equivalent": ("equivalent-statement", "conditional", "specialist"),
        "generalization": ("generalization", "conditional", "specialist"),
        "unused_assumption": ("unused-assumption", "conditional", "specialist"),
        "shared_proof": ("shared-proof", "similarity", "unexamined"),
        "repeated_construction": ("repeated-construction", "similarity", "unexamined"),
        "mathlib_shaped": ("mathlib-shaped", "similarity", "unexamined"),
        "answers_question": ("answers-question", "similarity", "unexamined"),
    }

    def _sweep_findings(self):
        """Carry the server's candidates as they are: fingerprint, state, members. Nothing is recomputed."""
        self.sweep_counts, self.sweep_merged = {}, 0
        if self.sweep is None:
            return
        for c in sorted(self.sweep, key=lambda c: str(c.get("fingerprint"))):
            kind = c.get("kind")
            if kind not in self.SWEEP or not c.get("fingerprint"):
                self.sweep_counts["(unrecognized)"] = self.sweep_counts.get("(unrecognized)", 0) + 1
                continue
            fkind, cls, work = self.SWEEP[kind]
            detail = c.get("detail") or {}
            state = c.get("state") or (c.get("ledger") or {}).get("state") or "new"
            names, members = [], {}
            for m in c.get("members") or []:
                name = m.get("name")
                if not name:
                    continue
                names.append(name)
                members.setdefault(name, common.member("decl", name, pin=m.get("corpus"), label=m.get("module")))
            if detail.get("question"):
                members["card:" + detail["question"]] = common.member("card", detail["question"], label="question")
            if not members:
                continue
            basis = "the server sweep's statement key (elaborated; equal up to binder names and instances)"
            all_defs = bool(detail.get("same_body_constants"))
            differs = self._printed_difference([m.get("type") for m in c.get("members") or []])
            if kind == "experimental_in_adopted" and not detail.get("exact"):
                fkind, cls, work = "special-case", "conditional", "specialist"
                basis = "the server sweep: the experimental statement is an instance of the adopted one"
            elif kind in ("duplicate", "experimental_in_adopted") and all_defs:
                fkind, cls, work = "copied-definition", "similarity", "specialist"
                basis = ("the server sweep: equal signatures and bodies that cite the same constants; the bodies "
                         "themselves are not compared")
            elif kind in ("duplicate", "experimental_in_adopted") and differs:
                cls, work = "conditional", "specialist"      # the key erases what the printed types show to differ
                basis += "; classed down, the printed types differ in " + " and ".join(differs)
            elif kind == "equivalent":
                basis = "the server sweep: each statement is an instance of the other"
            elif kind == "generalization":
                basis = "the server sweep: the specific statement is an instance of the general one"
            elif kind not in ("duplicate", "experimental_in_adopted"):
                basis = "the server sweep (" + kind + "): a structural lead, not a comparison of statements"
            grounds = {"sweep": {"fingerprint": c["fingerprint"], "kind": kind, "state": state,
                                 "statement_key": detail.get("statement_key")}, "basis": basis}
            for k in ("general", "specific", "extra_binders_of_specific", "binders", "common_refs", "constants"):
                if detail.get(k):
                    grounds["sweep"][k] = detail[k]
            self.sweep_counts[kind] = self.sweep_counts.get(kind, 0) + 1
            mlist = list(members.values())
            fid = common.finding_id(fkind, mlist)
            if fid in self.findings:                 # the text reader found the same set: one finding, both grounds
                f = self.findings[fid]
                f["grounds"]["sweep"] = grounds["sweep"]
                if f["class"] != "identity" and cls == "identity":
                    f["class"], f["work"] = "identity", "mechanical"
                    f["grounds"]["basis"] = basis + "; " + f["grounds"]["basis"]
                    f["summary"] += " The server's sweep finds the elaborated statements equal."
                elif f["class"] == "identity" and cls == "identity":
                    f["grounds"]["basis"] += "; and " + basis
                    f["summary"] += " The server's sweep finds the elaborated statements equal."
                f["grounds_digest"] = common.grounds_digest(f["grounds"])
                self.sweep_merged += 1
                continue
            hyp = common.finding_id("differing-hypotheses", mlist)
            if fkind in ("generalization", "equivalent-statement", "special-case") and hyp in self.findings:
                f = self.findings[hyp]               # the same pair the text reader reports: one question, asked once
                f["grounds"]["sweep"] = grounds["sweep"]
                f["class"] = "conditional"
                f["summary"] += " The server's sweep, on the elaborated statements, finds " + (
                    "each an instance of the other." if kind == "equivalent" else
                    f"{detail.get('specific')} an instance of {detail.get('general')}.")
                f["grounds_digest"] = common.grounds_digest(f["grounds"])
                self.sweep_merged += 1
                continue
            uniq = sorted(set(names))
            extra = detail.get("extra_binders_of_specific")
            summary = {
                "identical-statement": f"The server's sweep finds one statement under {len(uniq)} names",
                "copied-definition": f"The server's sweep finds {len(uniq)} definitions with one signature whose "
                                     f"bodies cite the same constants",
                "special-case": f"{detail.get('specific')} is an instance of the adopted {detail.get('general')}",
                "equivalent-statement": "Each of these statements follows from the other by instantiation",
                "generalization": f"{detail.get('specific')} is an instance of {detail.get('general')}"
                                  + (f"; the specific one has {len(extra)} binder(s) the general one does "
                                     f"without (positions {extra})" if extra else ""),
                "unused-assumption": f"The proof never uses {detail.get('binders')}",
                "shared-proof": f"{len(uniq)} theorems in different modules are proved from the same results",
                "repeated-construction": f"{len(uniq)} definitions in different modules are built from the same "
                                         f"constants",
                "mathlib-shaped": "An adopted statement that mentions no Cascade constant",
                "answers-question": f"Statements that mention every constant the question {detail.get('question')} "
                                    f"names",
            }[fkind] + f": {', '.join(uniq[:4])}{'…' if len(uniq) > 4 else ''}. Basis: {basis}. Sweep state: {state}."
            keys = [k for k in (self._version_of_name(n) for n in uniq) if k]
            ev = [{"what": m.get("name"), "source": str(m.get("corpus") or ""), "excerpt": excerpt(m.get("type"))}
                  for m in (c.get("members") or [])[:4] if m.get("type")]
            self.add(fkind, cls, mlist, grounds, summary, ev, work=work,
                     group=f"sweep:{kind}:{state}" if cls == "similarity" else self._group(fkind, uniq),
                     reach=self.reach(keys))

    @staticmethod
    def _printed_difference(types):
        """What the printed elaborated types of a sweep `duplicate` show to differ that its key erases: universe
        levels and instance arguments. [] when the text shows neither; ["…not in the snapshot"] when a type is
        missing, since then nothing can be said."""
        if not types or any(not t for t in types):
            return ["ways that cannot be checked (a printed type is not in the snapshot)"]
        sorts = {tuple(sorted(re.findall(r"\b(?:Type|Sort)(?: (?:u_\d+|\d+|\*|\(max [^)]*\)))?", t))) for t in types}
        insts = {tuple(sorted(re.sub(r"^inst[\w.@✝]* : ", "", x) for x in re.findall(r"\[([^\[\]]+)\]", t)))
                 for t in types}
        out = []
        if len(sorts) > 1:
            out.append("universe levels")
        if len(insts) > 1:
            out.append("instance arguments")
        return out

    # ---- provisional homes --------------------------------------------------------------------------------
    def objects_of(self, k):
        """{content of a definition: weight} a declaration version is about (Stage I's weights)."""
        v, out = self.ver[k], {}
        if v["kind"] in DEF_KINDS:
            out[k[1]] = 1.0
        for u in sorted(v["s_uses"]):
            if self.ver[u]["kind"] not in DEF_KINDS:
                continue
            out[u[1]] = 1.0
            second = set(self.ver[u]["s_uses"])
            if self.ver[u]["kind"] in ("def", "abbrev") and len(self.ver[u]["b_uses"]) < 40:
                second |= self.ver[u]["b_uses"]
            for w in sorted(second):
                if self.ver[w]["kind"] in DEF_KINDS and w != u:
                    out.setdefault(w[1], 0.5)
        return out

    def _account_boundaries(self):
        label = {}
        for k in sorted(self.ver, key=lambda k: ("adopted" not in self.ver[k]["tiers"], k)):
            label.setdefault(k[1], k)
        doc_freq, objs = {}, {}
        cited = sorted(k for k, v in self.ver.items() if v["cards"])
        for k in cited:
            objs[k] = self.objects_of(k)
            for o in objs[k]:
                doc_freq[o] = doc_freq.get(o, 0) + 1
        self.cited_without_object = sum(1 for k in cited if not objs[k])
        card_objects = {}
        for card, vs in self.card_vers.items():
            acc = {}
            for k in sorted(vs):
                for o, w in objs[k].items():
                    acc[o] = acc.get(o, 0.0) + w
            if acc:
                card_objects[card] = acc
        self.cards_without_object = sorted(set(self.card_vers) - set(card_objects))
        groups, V, adj = LG.groups(card_objects, doc_freq, len(cited), self.seed)
        self.groups = []
        for i, g in enumerate(groups):
            anchors = [label[o] for o, _ in g["anchors"] if o in label]
            gid = "g-" + common.digest([self.vid(a) for a in anchors[:3]] + g["cards"][:1], 8)
            self.groups.append(dict(g, id=gid, anchors_named=anchors, index=i))
        for g in self.groups:
            if len(g["cards"]) < 2:
                continue
            straddle = {c: self.groups[j]["id"] for c, (j, share) in sorted(g["straddlers"].items())}
            anchors = g["anchors_named"]
            members = [self.decl_member(a) for a in {a[0]: a for a in anchors[:3]}.values()] + \
                      [common.member("card", c, label="straddles " + straddle[c] if c in straddle else None)
                       for c in g["cards"]]
            names = [a[0] for a in anchors]
            self.add("account-boundary", "placement", members,
                     {"group": g["id"], "seed": self.seed, "cards": g["cards"],
                      "anchors": [self.vid(a) for a in anchors], "straddlers": straddle},
                     f"{len(g['cards'])} cards cite Lean about the same objects ({', '.join(names[:3])}): a "
                     f"provisional home, from one clustering setting (seed {self.seed}). {len(straddle)} of them "
                     f"sit as much with another group.",
                     [self.statement_evidence(a) for a in anchors[:3]], work="specialist",
                     group="account-boundary", reach={"cards": len(g["cards"]), "decls": len(names),
                                                      "straddlers": len(straddle)},
                     at_risk="Cards without Lean are in no group; a group is drawn from statements' vocabulary and "
                             "says nothing about what a card argues in prose.")

    # ---- output -------------------------------------------------------------------------------------------
    def _measure(self):
        M = self.measures

        def m(name, value, unit, note="", status="measured"):
            M.append({"name": name, "value": value, "unit": unit, "status": status, "note": note})

        pop, inst, ver = self.pop, self.inst, self.ver
        research = [x for x in inst if self.research(x)]
        hver = {k: v for k, v in ver.items() if v["tiers"] - set(LI.OUTSIDE) - {"adopted"}}
        rver = {k: v for k, v in hver.items() if v["live"]}
        m("research_versions_superseded", len(hver) - len(rver), "declaration versions",
          "earlier revisions that stand at no indexed ref tip and that no card cites: kept in objects.decls.jsonl, "
          "left out of the counts below and of every comparison")
        aver = {k: v for k, v in ver.items() if "adopted" in v["tiers"]}
        m("lean_blobs_indexed", len(pop.blobs), "blobs", "distinct .lean file contents reachable from HEAD, the "
          "remote-tracking refs and the tags")
        m("refs_indexed", len(pop.ref_list), "refs", "remote-tracking branches and tags; plus HEAD")
        m("lean_blobs_unread", len(pop.unread), "blobs", "could not be decoded or split")
        m("cited_commits_indexed", len(pop.pins), "commits", "commits the records cite that the repository holds")
        m("vendored_foundation_blobs", sum(1 for f in pop.blobs.values() if f["tiers"] == ["vendored"]), "blobs",
          "copies of a foundation tree kept in history (CASCADE/, NATIVE/LEAN): resolved for citations, left "
          "out of every comparison")
        m("tooling_blobs", sum(1 for f in pop.blobs.values() if f["tiers"] == ["tooling"]), "blobs",
          "fixtures and tests of the engineering code: indexed, left out of every comparison")
        m("adopted_files", len(pop.adopted_files), "files", f"NATIVE/LEAN of {pop.foundation_tag}",
          "measured" if pop.adopted_files else "unknown")
        for label, vs in (("adopted", aver), ("research", rver)):
            defs = [k for k, v in vs.items() if v["kind"] in DEF_KINDS]
            thms = [k for k, v in vs.items() if v["kind"] == "theorem"]
            proved = [k for k in thms if any(inst[n]["d"]["has_body"] and not inst[n]["d"]["sorry"]
                                             for n in vs[k]["insts"])]
            m(f"{label}_definitions", len(defs), "declaration versions",
              "a version is a name with one content: file copies and unchanged revisions count once; research "
              "versions are those live at HEAD or an indexed ref tip, or cited")
            m(f"{label}_definition_names", len({k[0] for k in defs}), "names")
            m(f"{label}_theorem_statements", len(thms), "declaration versions")
            m(f"{label}_theorem_names", len({k[0] for k in thms}), "names")
            m(f"{label}_proofs", len(proved), "declaration versions", "theorems with a proof body and no sorry")
            m(f"{label}_theorems_resting_on_sorry", len([k for k in thms if all(
                inst[n]["d"]["sorry"] for n in vs[k]["insts"])]), "declaration versions")
            m(f"{label}_unowned", len([k for k, v in vs.items() if not v["cards"]]), "declaration versions",
              "cited by no card (a candidate, not a verdict: a card may explain a result without citing it)")
            m(f"{label}_explained_once", len([k for k, v in vs.items() if len(v["cards"]) == 1]),
              "declaration versions")
            m(f"{label}_multiply_explained", len([k for k, v in vs.items() if len(v["cards"]) > 1]),
              "declaration versions", "cited by more than one card")
        m("research_declaration_instances", len(research), "declarations in files",
          "every named declaration in every indexed research blob, revisions and copies counted each time")
        for t in LI.TIERS:
            m(f"research_versions_{t}", len([k for k, v in rver.items() if v["tier"] == t]), "declaration versions")
        status = {}
        for r in self.rows:
            status[r["status"]] = status.get(r["status"], 0) + 1
        m("cards_read", len(self.records), "records")
        m("cards_citing_lean", len({r["card"] for r in self.rows}), "records")
        m("citations", len(self.rows), "citations", "one per (card, declaration, source, build, path)")
        m("citations_repeated_on_a_card", self.duplicate_citations, "citations", "exact repeats, counted once")
        for s in LC.STATUSES:
            m(f"citations_{s}", status.get(s, 0), "citations")
        m("citations_resolved", sum(status.get(s, 0) for s in LC.RESOLVED), "citations")
        m("citations_missing_evidence", sum(status.get(s, 0) for s in LC.MISSING), "citations",
          "the pin does not lead to the declaration: reported, never dropped")
        m("citations_not_in_git", sum(status.get(s, 0) for s in LC.ELSEWHERE), "citations",
          "workspace-only and archive-only Lean")
        m("citations_by_name_only", sum(status.get(s, 0) for s in LC.CANDIDATES), "citations",
          "no commit cited; history holds the name")
        m("cited_names", len(self.name_cards), "names")
        m("cited_names_with_no_lean_found", len({r["decl"] for r in self.rows if "_v" not in r} -
                                                 {r["decl"] for r in self.rows if "_v" in r}), "names")
        m("names_cited_at_several_versions", self.names_cited_at_several_versions, "names")
        m("cited_declarations_without_resolved_object", self.cited_without_object, "declaration versions",
          "the reader resolved no definition in the statement (Stage I counted 424)")
        m("cards_with_lean_in_no_group", len(self.cards_without_object), "records")
        m("object_groups", len([g for g in self.groups if len(g["cards"]) > 1]), "groups",
          f"Louvain on the 8-nearest-neighbour graph, seed {self.seed}: one setting", "estimate")
        m("cards_straddling_groups", sum(len(g["straddlers"]) for g in self.groups), "records", "", "estimate")
        m("same_full_name_different_definition_never_together", self.full_collisions_never_coexisting, "names",
          "different contents at different paths that no indexed tree holds together: moved and revised, not a "
          "collision")
        m("same_short_name_different_definition_not_spoken_of", self.short_collisions_not_live, "names",
          "short names with several definitions of which at most one is cited or used in a cited statement")
        by = {}
        for f in self.findings.values():
            by[(f["kind"], f["class"])] = by.get((f["kind"], f["class"]), 0) + 1
        for (kind, cls), n in sorted(by.items()):
            m(f"findings_{kind}_{cls}", n, "findings")
        if self.sweep is None:
            m("sweep_candidates_carried", None, "candidates", "sweep.jsonl is not in the snapshot", "unknown")
        else:
            m("sweep_candidates_carried", sum(v for k, v in self.sweep_counts.items() if k != "(unrecognized)"),
              "candidates", f"{self.sweep_merged} merged into a finding the text reader also made")
        if self.index_refused is None:
            m("cited_files_refused_by_index", None, "files", "expindex.json is not in the snapshot", "unknown")
        else:
            total = (self.expindex or {}).get("units_not_compiled") if isinstance(self.expindex, dict) else None
            m("cited_files_refused_by_index", self.index_refused, "files",
              f"of {self.index_failures_listed} failures the snapshot lists"
              + (f"; the server counts {total} and lists a capped number" if total else ""),
              "measured" if not total or total <= self.index_failures_listed else "estimate")
        # unknowns
        U = self.unknowns
        for s, u in sorted(pop.unread.items()):
            U.append({"what": f"blob {s[:12]} {u['path']}", "why": "unread: " + u["why"], "count": 1})
        empty = [f for f in pop.blobs.values() if not f["decls"] and not f["examples"]]
        U.append({"what": "indexed files in which the reader found no declaration",
                  "why": "import-only files, or a layout the reader does not split", "count": len(empty)})
        missing = {}
        for b in pop.blobs:
            for mod in pop.env(b)[1]:
                missing[mod] = missing.get(mod, 0) + 1
        U.append({"what": "imports of research modules not found in the tree at the importing file's commit",
                  "why": "their declarations are not resolved; statements using them keep the bare token",
                  "count": len(missing)})
        U.append({"what": "research declarations with a reference the reader could not close",
                  "why": "a token that a definition in the file's own imports answers to under a namespace the "
                         "declaration does not open, or any research definition when an import was not found; an "
                         "identity resting on such a declaration is classed down to similarity. Other unresolved "
                         "tokens (Mathlib, core, fields, local variables) are compared as written",
                  "count": sum(1 for x in research if x["loose"])})
        U.append({"what": "cited declarations with no resolved definition in the statement",
                  "why": "text-level reader: stated over Mathlib alone, or over names it could not resolve",
                  "count": self.cited_without_object})
        for kind, n in sorted(self.oversized.items()):
            U.append({"what": f"{kind}: clusters of more than {MAX_CLUSTER} names", "why": "generic text; not reported",
                      "count": n})
        U.append({"what": "anonymous instances and examples", "why": "no name to cite or compare",
                  "count": sum(f["anonymous_instances"] + len(f["examples"]) for f in pop.blobs.values())})
        if self.sweep is None:
            U.append({"what": "server sweep candidates", "why": "sweep.jsonl absent from the snapshot", "count": None})
        elif self.sweep_counts.get("(unrecognized)"):
            U.append({"what": "sweep rows of a kind this stage does not know", "why": "left out, counted",
                      "count": self.sweep_counts["(unrecognized)"]})
        if self.expindex is None:
            U.append({"what": "experimental-index refusals", "why": "expindex.json absent from the snapshot",
                      "count": None})
        U.append({"what": "elaborated identity outside the two maintained subjects and the sweep",
                  "why": "no Lean was run: textual identity is reported as textual", "count": None})

    def tables_(self):
        T = []
        status = {}
        for r in self.rows:
            k = (r["status"], bool(r["current"]))
            status[k] = status.get(k, 0) + 1
        cls = lambda s: ("resolved" if s in LC.RESOLVED else "by name only" if s in LC.CANDIDATES else
                         "missing evidence" if s in LC.MISSING else "not in Git")
        T.append({"id": "citation-resolution", "title": "What the cited Lean resolves to",
                  "columns": ["status", "class", "citations of current cards", "citations of other records"],
                  "rows": [[s, cls(s), status.get((s, True), 0), status.get((s, False), 0)] for s in LC.STATUSES],
                  "note": "One status per (card, citation). Missing evidence is reported, never dropped."})
        by = {}
        for f in self.findings.values():
            k = (f["kind"], f["class"], f["work"])
            by[k] = by.get(k, 0) + 1
        T.append({"id": "findings", "title": "Findings by kind, class and work",
                  "columns": ["kind", "class", "work", "findings"],
                  "rows": [[k[0], k[1], k[2], n] for k, n in sorted(by.items())],
                  "note": "identity: exact evidence, named in each finding. conditional and similarity: candidates."})
        tiers = {}
        for k, v in self.ver.items():
            kind = "definition" if v["kind"] in DEF_KINDS else "theorem" if v["kind"] == "theorem" else v["kind"]
            c = tiers.setdefault((v["tier"], kind), [0, 0])
            c[0] += 1
            c[1] += bool(v["cards"])
        T.append({"id": "declarations-by-tier", "title": "Declaration versions by tier",
                  "columns": ["tier", "kind", "versions", "cited by a card"],
                  "rows": [[t, k, c[0], c[1]] for (t, k), c in sorted(tiers.items())],
                  "note": "adopted: the release. corpus: CascadeMemory/Corpus. inherited: unchanged copies under "
                          "CascadeMemory/Inherited. experimental: commission Lean in history. vendored: copies of "
                          "a foundation tree in history."})
        used = []
        for k, v in self.ver.items():
            if v["kind"] in DEF_KINDS and (v["tiers"] - set(LI.OUTSIDE)):
                users = self.used_in_stmt.get(k, set())
                if users:
                    cards = self.cards_of(users | {k})
                    used.append([{"decl": k[0]}, v["tier"], len(users), len({namespace(u[0]) for u in users}),
                                 len(cards), len(self.used_in_body.get(k, set()))])
        used.sort(key=lambda r: (-r[2], r[0]["decl"]))
        T.append({"id": "most-used-definitions", "title": "Definitions most statements are about",
                  "columns": ["definition", "tier", "statements using it", "namespaces", "cards", "proofs using it"],
                  "rows": used[:60], "note": "Counted over declaration versions; the full table is `definitions`."})
        T.append({"id": "object-groups", "title": "Provisional object groups",
                  "columns": ["group", "cards", "straddling", "objects"],
                  "rows": [[g["id"], len(g["cards"]), len(g["straddlers"]),
                            ", ".join(a[0] for a in g["anchors_named"][:4])] for g in self.groups
                           if len(g["cards"]) > 1],
                  "note": f"One clustering setting, seed {self.seed}. A lead on boundaries, not a boundary."})
        return T

    def declarations(self):
        """Every version, one row each: the complete list goes to `objects.decls.jsonl`."""
        out = []
        for k in sorted(self.ver):
            v = self.ver[k]
            x = self.rep(k)
            d = x["d"]
            sites = sorted({(self.inst[n]["path"], self.inst[n]["commit"] or f"adopted:{self.release}",
                             self.inst[n]["blob"] or "") for n in v["insts"]})
            row = {"id": self.vid(k), "name": k[0], "namespace": namespace(k[0]), "kind": v["kind"],
                   "tier": v["tier"], "tiers": sorted(v["tiers"]), "content": k[1],
                   "statement": excerpt(d["stmt_raw"], 2000), "statement_hash": d["stmt_hash"],
                   "same": sorted({self.inst[n]["h"]["same"] for n in v["insts"]}),
                   "file": x["path"], "pin": self.pin(x), "line": d["line"], "sites": len(sites),
                   "proof": (None if v["kind"] != "theorem" else "sorry" if d["sorry"] else
                             "proved" if d["has_body"] else "none"),
                   "uses": sorted({u[0] for u in v["s_uses"] if self.ver[u]["kind"] in DEF_KINDS}),
                   "uses_results": sorted({u[0] for u in v["s_uses"] if self.ver[u]["kind"] not in DEF_KINDS}),
                   "proof_uses": len(v["b_uses"]), "cited_by": sorted(v["cards"]), "live": v["live"]}
            if x["loose"]:
                row["unresolved"] = x["loose"]
            out.append(row)
        return out

    def definitions(self):
        """For each definition anything uses or cites: where it is used, who cites results about it, what calls it."""
        out = []
        for k in sorted(self.ver):
            v = self.ver[k]
            if v["kind"] not in DEF_KINDS or not (v["tiers"] - set(LI.OUTSIDE)):
                continue
            users = self.used_in_stmt.get(k, set())
            callers = self.used_in_body.get(k, set())
            if not (users or callers or v["cards"]):
                continue
            by_ns = {}
            for u in users:
                by_ns[namespace(u[0])] = by_ns.get(namespace(u[0]), 0) + 1
            about = sorted(self.cards_of(users))
            out.append({"id": self.vid(k), "name": k[0], "tier": v["tier"], "statements_using": len(users),
                        "namespaces": dict(sorted(by_ns.items())), "cited_by": sorted(v["cards"]),
                        "cards_citing_results_about_it": about, "callers": len(callers - users),
                        "users": sorted(self.vid(u) for u in users)[:12],
                        "copy_of": self.copied_names.get(k[0]) and k[1]})
        return out

    def adopted_consumers(self):
        """§13's consumer side for mathematical names: which research declarations and cards depend on each
        adopted name."""
        out = []
        for k in sorted(self.ver):
            v = self.ver[k]
            if "adopted" not in v["tiers"]:
                continue
            outside = set(LI.OUTSIDE) | {"adopted"}
            s = {u for u in self.used_in_stmt.get(k, set()) if self.ver[u]["tiers"] - outside}
            b = {u for u in self.used_in_body.get(k, set()) if self.ver[u]["tiers"] - outside}
            if not (s or b or v["cards"]):
                continue
            out.append({"name": k[0], "kind": v["kind"], "cited_by": sorted(v["cards"]),
                        "research_statements": len(s), "research_proofs": len(b - s),
                        "research_namespaces": sorted({namespace(u[0]) for u in s | b})[:40],
                        "cards_through_research": sorted(self.cards_of(s | b) - v["cards"]),
                        "corpus": sorted(u[0] for u in s | b if "corpus" in self.ver[u]["tiers"])[:40]})
        return out

    def citation_rows(self):
        out = []
        for r in self.rows:
            row = {k: v for k, v in r.items() if k not in ("_v", "cands", "index") and v is not None}
            if r.get("cands"):
                row["candidates"] = [{"path": self.pop.blobs[b]["path"], "commit": self.pop.blobs[b]["commit"]}
                                     for b, i in r["cands"]]
            out.append(row)
        return out


def load_facts(repo):
    facts = {}
    for p in sorted(pathlib.Path(repo).glob("CascadeMemory/subjects/*/facts.json")):
        try:
            facts[p.parent.name] = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            facts[p.parent.name] = {"unread": True}
    return facts


def run(snapshot, out=None, repo=None, foundation=None, seed=42, log=print):
    from replay_inputs import SCHEMA, foundation_dir

    snap = common.snapshot_dir(snapshot)
    pin_doc = common.pins(snapshot) if (snap / "pins.json").is_file() else {}
    retained = pin_doc.get("schema") == SCHEMA
    if not retained and repo is None:
        raise ValueError("older snapshots require an explicit --repo for an exploratory objects run")
    facts_root = pathlib.Path(repo) if repo else snap / "repo"
    pinned = pin_doc["repository"]["cited_commits"] if retained and repo is None else None
    repo = pathlib.Path(repo) if repo else snap / "history.git"
    records = common.read_jsonl(snap / "records.jsonl")
    sweep = common.read_jsonl(snap / "sweep.jsonl") if (snap / "sweep.jsonl").exists() else None
    expindex = None
    if (snap / "expindex.json").exists():
        expindex = json.loads((snap / "expindex.json").read_text(encoding="utf-8"))
    elif (snap / "lab_status.json").exists():        # the server's own status carries the index's failures
        status = json.loads((snap / "lab_status.json").read_text(encoding="utf-8"))
        expindex = (status.get("structural_index") or {}).get("experimental")
    root = (None if foundation == "none" else pathlib.Path(foundation)) if foundation else (
        foundation_dir(snap, pin_doc) if retained else None)
    tag = root.name if root else None
    pins = set()
    for rec in records:
        for c in rec.get("citations") or []:
            _, source, build, _, _ = LC.citation_fields(c)
            m = LC.HEX.match(source if source.startswith("exp:") else build if not source else "")
            if m:
                pins.add(m.group(1))
    pop = LI.Population(LI.Git(repo, pinned), root, tag, pins=pins, log=log)
    facts = load_facts(facts_root)
    st = Stage(pop, records, sweep, expindex, facts, seed, log)
    out = pathlib.Path(out) if out else common.map_dir(snapshot)
    decls = st.declarations()
    inputs = {
        "records": common.text_digest((snap / "records.jsonl").read_text(encoding="utf-8")),
        "sweep": common.digest(sweep) if sweep is not None else None,
        "expindex": common.digest(expindex) if expindex is not None else None,
        "lean_blobs": common.digest(sorted((s, f["paths"]) for s, f in pop.blobs.items())),
        "refs": {"count": len(pop.ref_list), "digest": common.digest(pop.ref_list),
                 "families": _families(pop.ref_list)},
        "head_lean_tree": common.digest(sorted(pop.git.tree(pop.head).items())),
        "foundation": {"tag": tag, "files": len(pop.adopted_files),
                       "digest": common.digest(sorted((p, f["sha256"]) for p, f in pop.adopted_files.items()))},
        "facts": {s: f.get("digest") for s, f in sorted(facts.items())},
        "reader": LR.READER, "seed": seed,
    }
    cited_or_def = [d for d in decls if d["cited_by"] or (d["kind"] in DEF_KINDS and
                                                          set(d["tiers"]) - set(LI.OUTSIDE))]
    nowhere = {}
    for r in st.rows:
        if "_v" not in r:
            e = nowhere.setdefault(r["decl"], {"name": r["decl"], "statuses": set(), "cited_by": set()})
            e["statuses"].add(r["status"])
            e["cited_by"].add(r["card"])
    doc = {
        "stage": STAGE, "snapshot": snapshot, "inputs": inputs, "measures": st.measures, "tables": st.tables_(),
        "unknowns": st.unknowns,
        "declarations": cited_or_def,
        "cited_without_lean": [{"name": e["name"], "tier": _tier_of_statuses(e["statuses"]),
                                "statuses": sorted(e["statuses"]), "cited_by": sorted(e["cited_by"])}
                               for _, e in sorted(nowhere.items())],
        "citations": st.citation_rows(),
        "definitions": st.definitions(),
        "adopted_consumers": st.adopted_consumers(),
        "groups": [{"id": g["id"], "cards": g["cards"], "anchors": [a[0] for a in g["anchors_named"]],
                    "straddlers": {c: st.groups[j]["id"] for c, (j, s) in sorted(g["straddlers"].items())}}
                   for g in st.groups],
        "cards_in_no_group": st.cards_without_object,
    }
    common.write_json(out / "objects.json", doc)
    common.write_jsonl(out / "objects.decls.jsonl", decls)
    n = common.write_jsonl(out / "findings" / "objects.jsonl", list(st.findings.values()))
    counts = {"declarations": len(decls), "citations": len(st.rows), "findings": n}
    for mm in st.measures:
        if mm["name"].startswith(("citations_resolved", "citations_missing", "citations_not_in_git",
                                  "citations_by_name", "research_definitions", "research_theorem_statements",
                                  "adopted_definitions", "adopted_theorem_statements", "lean_blobs_indexed",
                                  "findings_")):
            counts[mm["name"]] = mm["value"]
    return counts


def _families(refs):
    fam = {}
    for name, _ in refs:
        parts = name.split("/")
        key = "/".join(parts[:4]) if parts[1] == "remotes" and len(parts) > 4 else "/".join(parts[:3])
        fam[key] = fam.get(key, 0) + 1
    return dict(sorted(fam.items()))


def _tier_of_statuses(statuses):
    if "workspace_only" in statuses:
        return "workspace-only"
    if "archive" in statuses:
        return "archive"
    if statuses & set(LC.CANDIDATES):
        return "named, no pin"
    return "unresolved"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot")
    ap.add_argument("--out")
    ap.add_argument("--repo")
    ap.add_argument("--foundation")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args(argv)
    snapshot = a.snapshot or common.latest_snapshot()
    if not snapshot or not (common.snapshot_dir(snapshot) / "records.jsonl").exists():
        print("objects: no snapshot with records.jsonl (run pull.py, or pass --snapshot)", file=sys.stderr)
        return 2
    sys.setrecursionlimit(20000)
    counts = run(snapshot, a.out, a.repo, a.foundation, a.seed,
                 log=(lambda *x: None) if a.quiet else (lambda *x: print("objects:", *x, file=sys.stderr)))
    for k, v in counts.items():
        print(f"{k}: {v}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
