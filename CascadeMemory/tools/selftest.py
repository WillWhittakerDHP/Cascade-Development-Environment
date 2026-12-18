#!/usr/bin/env python3
"""selftest.py — exercise the memory tool on a throwaway copy of the real subjects.  No Lean, no network.

Checks the behaviour the tool promises: the committed views are current; one home per statement is enforced; an
unproved statement is refused; a contributed item appears at its passage and a repeat is refused; a partial answer
leaves its residue and a full answer leaves the live list; withdrawing a declaration reaches its dependents and
spares independent results; a changed definition is reported for statements that still read the same; a review is
marked as outrun when its passage changes; a revision carries its own base, says what became of every earlier
commitment, records who contributed, ties a review to the version examined, keeps an objection visible, and enacts
exactly what was settled.

    python3 CascadeMemory/tools/selftest.py [SUBJECT]        (default: withdrawal)

The tool's behaviours are the same for every subject, and the scenarios that edit an account (contributing, answering,
impact, changed definitions, reviews, revisions) are written against the passages, items and statements of
`withdrawal`.  Naming another subject runs what does not depend on them, on that subject: its views are current,
a second home and an unproved statement are refused in it, and the cross-subject and seeding behaviours hold.  The
rest is reported as skipped, not as passed.
"""
import filecmp, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MEM = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(MEM, ".."))
WRITTEN_FOR = "withdrawal"                # the subject whose passages, items and statements the editing scenarios name
SUBJECT = sys.argv[1] if len(sys.argv) > 1 else WRITTEN_FOR
if not os.path.exists(os.path.join(MEM, "subjects", SUBJECT, "subject.json")):
    sys.exit(f"no subject '{SUBJECT}' under CascadeMemory/subjects/")
failures, skipped = [], []


def skip(what):
    skipped.append(what)
    print(f"skip  {what}: written against the passages, items and statements of `{WRITTEN_FOR}`; run without a subject")


def run(tmp, *args, expect=0):
    p = subprocess.run([sys.executable, "-I", os.path.join(tmp, "CascadeMemory", "memory.py"), *args],
                       capture_output=True, text=True)
    out = p.stdout + p.stderr
    if (p.returncode != 0) != (expect != 0):
        failures.append(f"`{' '.join(args)}` exited {p.returncode}, expected {'failure' if expect else 'success'}:\n{out[-600:]}")
    return out


# What a Lab workspace does to the tool: the tree's files belong to another user, so their mode cannot be changed
# ("nochmod"); and a write can stop part-way ("stop:<end of a tree path>").
HINDER = r"""
import os, runpy, shutil, sys
mode, script = sys.argv[1], sys.argv[2]
sys.argv = sys.argv[2:]
def refuse(*a, **k):
    raise PermissionError(1, "Operation not permitted")
if mode == "nochmod":
    os.chmod = refuse
else:
    real, tail = shutil.copyfile, mode[5:]
    def copyfile(src, dst, **k):
        if str(dst).endswith(tail) and "revisions" not in str(dst):
            refuse()
        return real(src, dst, **k)
    shutil.copyfile = copyfile
runpy.run_path(script, run_name="__main__")
"""


def hindered(tmp, mode, *args, expect=0):
    p = subprocess.run([sys.executable, "-I", "-c", HINDER, mode, os.path.join(tmp, "CascadeMemory", "memory.py"), *args],
                       capture_output=True, text=True)
    out = p.stdout + p.stderr
    if (p.returncode != 0) != (expect != 0):
        failures.append(f"`{' '.join(args)}` ({mode}) exited {p.returncode}, expected {'failure' if expect else 'success'}:\n{out[-600:]}")
    return out


def check(name, cond, detail=""):
    print(("ok    " if cond else "FAIL  ") + name)
    if not cond:
        failures.append(name + (": " + detail[-600:] if detail else ""))


def fresh():
    tmp = tempfile.mkdtemp(prefix="memory-selftest-")
    # a lab branch may carry an open revision; the behaviours are tested on the tree as it stands, without it
    shutil.copytree(MEM, os.path.join(tmp, "CascadeMemory"), ignore=shutil.ignore_patterns("build", "__pycache__", "revisions"))
    shutil.copy(os.path.join(ROOT, "VERSIONS.json"), tmp)
    return tmp


def path(tmp, *parts):
    return os.path.join(tmp, "CascadeMemory", "subjects", SUBJECT, *parts)


def read(tmp, *parts):
    with open(path(tmp, *parts), encoding="utf-8") as f:
        return f.read()


def cross_subject():
    """One statement, one home in the whole memory; another subject shows it with {{use …}} and is reached from it."""
    ids = sorted(x for x in os.listdir(os.path.join(MEM, "subjects")) if os.path.isdir(os.path.join(MEM, "subjects", x)))
    found = None
    for user in ids:                                  # a subject that shows a statement whose home is in another
        text = open(os.path.join(MEM, "subjects", user, "account.md"), encoding="utf-8").read()
        for line in text.split("\n"):
            if line.strip().startswith("{{use "):
                found = (user, line.strip()[len("{{use "):-2].split()[-1]); break
        if found:
            break
    if not found:
        print("skip  no subject shows a statement of another: cross-subject behaviours not exercised")
        return
    user, name = found
    owner = next(o for o in ids if o != user and any(
        l.strip().startswith("{{lean ") and name in l.strip()[7:-2].split()
        for l in open(os.path.join(MEM, "subjects", o, "account.md"), encoding="utf-8").read().split("\n")))
    acct = lambda tmp, s: os.path.join(tmp, "CascadeMemory", "subjects", s, "account.md")

    out = run(fresh_tmp := fresh(), "impact", owner, name)
    check("withdrawing a statement reaches the passage of another subject that shows it",
          "In the subject" in out and f"shows {name}" in out, out)
    cards = open(os.path.join(fresh_tmp, "CascadeMemory", "subjects", "cards.md"), encoding="utf-8").read()
    one = next(iter(json.load(open(os.path.join(fresh_tmp, "CascadeMemory", "subjects", user, "legacy.json")))["cards"]))
    check("the card index says where an inherited card is now treated", f"`{one}`" in cards, cards[:300])
    legacy = json.load(open(os.path.join(fresh_tmp, "CascadeMemory", "subjects", user, "legacy.json")))["cards"]
    run(fresh_tmp, "build", "all")
    index = json.load(open(os.path.join(fresh_tmp, "CascadeMemory", "subjects", "cards.json"), encoding="utf-8"))["cards"]
    mine = [t for t in index.get(one, {}).get("treated", []) if t["subject"] == user]
    check("the same dispositions are generated for programs, with the disposition as recorded",
          len(mine) == 1 and mine[0]["disposition"] == legacy[one]["disposition"]
          and [x["id"] for x in mine[0]["sections"]] == legacy[one].get("sections", []), json.dumps(index.get(one))[:400])

    # the revision of a card that a subject read is recorded by subject and by card (#455)
    sub = lambda s, f: os.path.join(fresh_tmp, "CascadeMemory", "subjects", s, f)
    get = lambda s, f: json.load(open(sub(s, f), encoding="utf-8"))
    def put(s, f, card, entry):
        j = get(s, f)
        j["cards"][card] = entry
        json.dump(j, open(sub(s, f), "w", encoding="utf-8"))
    was = get(user, "seed.json")["cards"][one]
    check("the card index gives, for each subject, the revision of the card that subject read",
          was["revision"] and mine[0].get("card_revision") == was["revision"] and index[one]["card_revision"] == was["revision"],
          json.dumps(index.get(one))[:400])
    put(owner, "seed.json", one, dict(was, revision="0" * 16, read={"store": "edition:trial", "on": "2026-01-01"}))
    put(owner, "legacy.json", one, {"disposition": "outside", "sections": [], "note": "Selftest: read and set aside."})
    run(fresh_tmp, "build", "all")
    entry = json.load(open(os.path.join(fresh_tmp, "CascadeMemory", "subjects", "cards.json"), encoding="utf-8"))["cards"][one]
    rep = json.loads(run(fresh_tmp, "sources", "all", "--json"))
    rows = {r["subject"]: r for r in rep["sources"] if r["card"] == one}
    check("two subjects that read one card at different revisions each keep their own, and the index names no single one",
          entry["card_revision"] is None
          and {t["subject"]: t["card_revision"] for t in entry["treated"]} == {user: was["revision"], owner: "0" * 16}
          and rows[user]["source_revision"] == was["revision"] and rows[owner]["source_revision"] == "0" * 16
          and rows[owner]["read"] == {"store": "edition:trial", "on": "2026-01-01", "recorded": "for this card"}
          and rows[owner]["disposition"] == "outside" and rows[user]["sections"] == legacy[one].get("sections", [])
          and rep["summary"]["read_at_more_than_one_revision"] == [one], json.dumps(entry)[:300] + json.dumps(rows)[:600])
    put(owner, "legacy.json", "zzzz9999", {"disposition": "outside", "sections": [], "note": "Selftest: never pulled."})
    rep = json.loads(run(fresh_tmp, "sources", owner, "--json"))
    row = next(r for r in rep["sources"] if r["card"] == "zzzz9999")
    out = run(fresh_tmp, "sources", owner)
    check("a card disposed of with no recorded read is listed as NOT READ",
          row["state"] == "NOT READ" and row["source_revision"] is None and row["read"] is None
          and rep["summary"]["not_read"] == 1 and "zzzz9999  " in out and "NOT READ: " in out, json.dumps(row) + out[-500:])
    shutil.rmtree(fresh_tmp)

    tmp = fresh()                                     # the home is removed: the other subject's use has nothing to point at
    lines = open(acct(tmp, owner), encoding="utf-8").read().split("\n")
    for i, l in enumerate(lines):
        if l.strip().startswith("{{lean ") and name in l.strip()[7:-2].split():
            rest = [x for x in l.strip()[7:-2].split() if x != name]
            lines[i] = "{{lean " + " ".join(rest) + "}}" if rest else ""
    open(acct(tmp, owner), "w", encoding="utf-8").write("\n".join(lines))
    out = run(tmp, "check", user, expect=1)
    check("a statement shown from another subject must have a home somewhere", "has no home in any subject" in out, out)
    shutil.rmtree(tmp)

    tmp = fresh()                                     # a second home, in the other subject
    open(acct(tmp, user), "a", encoding="utf-8").write("\n\n## Duplicate {#dup}\n\n{{lean " + name + "}}\n")
    out = run(tmp, "check", "all", expect=1)
    check("a second home in another subject is refused", "has two homes" in out, out)
    shutil.rmtree(tmp)
    shared_meaning(user, owner)


def shared_meaning(user, owner):
    """`changes` follows what a statement means into the subject that owns what it is stated with (#453): nothing is
    reported when nothing changed, and a definition changed in the owning subject is reported for the user's statements.
    The earlier facts are named three ways: a file inside a tree of subjects, a file on its own, a Git revision."""
    tmp = fresh()
    sub = lambda *p: os.path.join(tmp, "CascadeMemory", "subjects", *p)
    facts = {s: json.load(open(sub(s, "facts.json"), encoding="utf-8")) for s in (user, owner)}
    table = {d["name"]: d for d in facts[user]["decls"]}
    table.update({d["name"]: d for d in facts[owner]["decls"] if d.get("origin") == "subject"})

    def stated_with(n):
        seen, todo = set(), [n]
        while todo:
            d = table.get(todo.pop()) or {}
            for r in (d.get("srefs", d.get("refs", [])) if d.get("kind") == "theorem" else d.get("refs", [])):
                if r in table and r not in seen:
                    seen.add(r); todo.append(r)
        return seen
    mine = {d["name"]: stated_with(d["name"]) for d in facts[user]["decls"]
            if d.get("origin") == "subject" and d.get("kind") == "theorem"}
    copies = [d["name"] for d in facts[user]["decls"] if d.get("origin") != "subject" and d.get("kind") != "theorem"
              and table[d["name"]].get("origin") == "subject"]
    if not copies:
        print(f"skip  {user} states nothing with a definition of {owner}: shared meaning not exercised")
        shutil.rmtree(tmp)
        return
    target = max(sorted(copies), key=lambda c: sum(c in w for w in mine.values()))
    reached = sorted(n for n, w in mine.items() if target in w)
    spared = sorted(n for n, w in mine.items() if target not in w)

    earlier = os.path.join(tmp, "earlier", "subjects")                 # a tree of subjects, as a revision's base is
    for s in (user, owner):
        os.makedirs(os.path.join(earlier, s))
        for f in ("subject.json", "facts.json"):
            shutil.copyfile(sub(s, f), os.path.join(earlier, s, f))
    alone = os.path.join(tmp, "earlier-facts.json")                    # the same file with nothing beside it
    shutil.copyfile(sub(user, "facts.json"), alone)
    git = lambda *a: subprocess.check_output(["git", "-C", tmp, "-c", "user.name=Test", "-c", "user.email=test@example.org", *a],
                                             stderr=subprocess.STDOUT)
    git("init", "-q")
    git("add", "-f", sub(user, "facts.json"), sub(owner, "facts.json"))
    git("commit", "-qm", "facts")
    ways = {"its file in a tree": os.path.join(earlier, user, "facts.json"), "its file alone": alone, "a Git revision": "HEAD",
            "its own committed file": sub(user, "facts.json")}
    lines = lambda out: [l for l in out.split("\n") if l.startswith(("meaning ", "definition ", "statement "))]
    outs = {w: run(tmp, "changes", user, "--against", a) for w, a in ways.items()}
    check(f"a subject stated with another's declarations ({user}) reports no change of meaning against its own facts",
          not any(lines(o) for o in outs.values()), "\n".join(f"{w}: {lines(o)[:3]}" for w, o in outs.items()))

    for s in (user, owner):                                            # as if the owner's definition had been changed
        for d in facts[s]["decls"]:                                    # and both subjects' facts regenerated
            if d["name"] == target:
                d["body"] = "selftest"
        json.dump(facts[s], open(sub(s, "facts.json"), "w", encoding="utf-8"))
    del ways["its own committed file"]
    outs = {w: run(tmp, "changes", user, "--against", a) for w, a in ways.items()}
    good = lambda o: (f"definition  {target} " in o and all(f"meaning     {n} " in o for n in reached)
                      and not any(f"meaning     {n} " in o for n in spared))
    check(f"a definition changed in the subject that owns it ({target.split('.')[-1]}) is reported for the "
          f"{len(reached)} statements of the other subject stated with it, and for no other",
          reached and spared and all(good(o) for o in outs.values()),
          "\n".join(f"{w}: {lines(o)[:8]}" for w, o in outs.items() if not good(o)))
    shutil.rmtree(tmp)


def seeding():
    """Seeding against a stand-in for the Lab: the store actually read is recorded, and a failed read keeps what an
    earlier read gave and says so."""
    import http.server, threading
    state = {"store": None, "fail": set(), "fail_sources": set()}

    class Lab(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def do_POST(self):
            body = json.loads(self.rfile.read(int(self.headers.get("content-length") or 0)) or b"{}")
            tool = self.path.rsplit("/", 1)[-1]
            cid = body.get("id")
            if tool == "research_status":
                out = {"ok": True, "result": {"head": "abcdef0123456789abcdef0123456789abcdef01"}}
            elif cid in state["fail"] or (body.get("section") == "sources" and cid in state["fail_sources"]):
                out = {"ok": False, "error": "research memory refused (503): not answering"}
            elif body.get("section") == "sources":
                out = {"ok": True, "result": {"origin_commissions": ["A001"], "lean": [
                    {"decl": "Selftest.Decl." + cid, "source": "exp:" + "1" * 40, "path": "Research/S.lean"}]}}
            else:
                out = {"ok": True, "result": {"record": {"title": "Card " + cid, "kind": "finding", "grade": "formal",
                                                         "revision": "rev-" + cid, "version": "1.0.1", "inbound": []}}}
            if out["ok"] and state["store"]:
                out["result"]["store"] = state["store"]
            raw = json.dumps(out).encode()
            self.send_response(200); self.send_header("content-type", "application/json")
            self.send_header("content-length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Lab)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    env = {k: v for k, v in os.environ.items() if k.lower() not in ("http_proxy", "https_proxy", "all_proxy")}
    env.update(CASCADE_LAB_URL=f"http://127.0.0.1:{srv.server_address[1]}", CASCADE_LAB_TOKEN="selftest",
               NO_PROXY="127.0.0.1", no_proxy="127.0.0.1")

    def seed(tmp, *args):
        p = subprocess.run([sys.executable, "-I", os.path.join(tmp, "CascadeMemory", "memory.py"), "seed", "trial", *args],
                           capture_output=True, text=True, env=env)
        return p.returncode, p.stdout + p.stderr
    tmp = fresh()
    run(tmp, "new", "trial", "--title", "Trial")
    sp = os.path.join(tmp, "CascadeMemory", "subjects", "trial", "seed.json")
    load = lambda: json.load(open(sp, encoding="utf-8"))
    code, out = seed(tmp, "--card", "aaaaaaaa", "--card", "bbbbbbbb")
    s = load()
    check("a seed records the store it read and the production head",
          code == 0 and s["cards"]["aaaaaaaa"]["read"]["store"] == "production" and s["read"]["production_head"].startswith("abcdef")
          and s["memory"].startswith("production research memory at abcdef012345"), out + json.dumps(s)[:400])
    state["fail"] = {"aaaaaaaa"}
    state["fail_sources"] = {"bbbbbbbb"}
    code, out = seed(tmp)
    s = load()
    a, b = s["cards"].get("aaaaaaaa", {}), s["cards"].get("bbbbbbbb", {})
    check("a card that cannot be read again keeps its earlier entry and cited Lean, marked unread, and the seed fails loudly",
          code == 1 and a.get("title") == "Card aaaaaaaa" and len(a.get("lean", [])) == 1 and "unread" in a
          and "NOT READ" in out, out + json.dumps(a))
    check("a card whose sources cannot be read keeps the cited Lean of the earlier read",
          len(b.get("lean", [])) == 1 and "unread_sources" in b and "unread" not in b, json.dumps(b))
    rows = {r["card"]: r for r in json.loads(run(tmp, "sources", "trial", "--json"))["sources"]}
    check("the sources of a subject say which revision was read, from which store, and what could not be read again",
          rows["aaaaaaaa"]["state"] == "read earlier" and rows["aaaaaaaa"]["source_revision"] == "rev-aaaaaaaa"
          and rows["bbbbbbbb"]["state"] == "read" and "unread_sources" in rows["bbbbbbbb"]
          and rows["bbbbbbbb"]["read"]["store"] == "production" and rows["bbbbbbbb"]["read"]["recorded"] == "for this card"
          and rows["bbbbbbbb"]["disposition"] is None, json.dumps(rows))
    out = run(tmp, "check", "trial", expect=1)
    errors = [l for l in out.split("\n") if l.startswith("ERROR:")]
    check("the check reports seed entries that come from an earlier read, as warnings",
          sum("could not be read on" in l for l in out.split("\n") if l.startswith("warning:")) == 2, out)
    # the subject was made a moment ago: it fails the check for having no facts and no dispositions, and for nothing else
    check("and fails only for what a new subject lacks: its facts and a disposition for each seed card",
          len(errors) == 3 and sum("has no disposition" in l for l in errors) == 2
          and sum("facts.json is missing" in l for l in errors) == 1, out)
    state["fail"], state["fail_sources"], state["store"] = set(), set(), "edition:lifts"
    code, out = seed(tmp, "--commission", "C001", "--card", "cccccccc")
    s = load()
    check("a read routed to a working edition is recorded as that edition, never as production",
          code == 0 and s["cards"]["cccccccc"]["read"]["store"] == "edition:lifts" and "production" not in s["memory"]
          and "working edition lifts" in s["memory"] and "unread" not in s["cards"]["aaaaaaaa"], out + s.get("memory", ""))
    state["fail"] = {"dddddddd"}
    code, out = seed(tmp, "--commission", "C001", "--card", "dddddddd")
    check("a new card that cannot be read is not added, and says so", code == 1 and "dddddddd" not in load()["cards"]
          and "not added" in out, out)
    srv.shutdown()
    shutil.rmtree(tmp)


def revising():
    """A revision: its own base in the tree, every earlier commitment accounted for, contributions attributed,
    reviews at a known version, dissent kept, and an enactment of exactly what was settled."""
    rev = lambda tmp, *a, **k: run(tmp, "revision", *a, **k)
    status = lambda tmp: json.loads(rev(tmp, "status", "--json"))
    acct = lambda tmp: read(tmp, "account.md")
    row = lambda rep, key: next((r for r in rep["commitments"] if r["key"] == key), {"status": ["absent"]})
    passage = lambda rep, sec: next((x for x in rep["subjects"][SUBJECT]["passages"] if x["section"] == sec), {})
    views = lambda tmp: {os.path.relpath(os.path.join(d, f), tmp): open(os.path.join(d, f), "rb").read()
                         for d, _, fs in os.walk(os.path.join(tmp, "CascadeMemory", "subjects")) for f in fs
                         if "views" in d or d.endswith("subjects")}

    tmp = fresh()
    check("a tree without a revision says so", "no revision in this tree" in rev(tmp, "status"))
    before = views(tmp)
    out = rev(tmp, "begin", "trial-rev", "--subjects", SUBJECT, "--commission", "C001", "--who", "lead", "--base", "0" * 40,
              "--question", "Would the replacement still answer our earlier questions?")
    base = os.path.join(tmp, "CascadeMemory", "revisions", "trial-rev", "base")
    check("begin keeps the base of every subject and of the Lean in the tree",
          filecmp.cmp(os.path.join(base, "subjects", SUBJECT, "account.md"), path(tmp, "account.md"), shallow=False)
          and os.path.exists(os.path.join(base, "lean", "CascadeMemory", "Corpus", "Withdrawal", "Core.lean")), out)
    rep = status(tmp)
    n = rep["summary"]
    check("on an untouched tree every earlier commitment is kept and nothing has changed",
          n["kept"] > 100 and not any(n[k] for k in n if k != "kept") and not rep["lean"]
          and not any(s["passages"] or s["cards"] for s in rep["subjects"].values()), json.dumps(n))
    check("a second revision in the same tree is refused", "one at a time" in rev(tmp, "begin", "other", "--subjects", SUBJECT,
                                                                                "--question", "q", "--who", "lead", expect=1))
    run(tmp, "build", "all")
    check("an open revision leaves the generated views and the card index exactly as they were", views(tmp) == before)
    check("an open revision cannot be closed as if it were settled", "provisional" in rev(tmp, "close", "trial-rev", expect=1))

    # contributions: by a command with --who, and by hand
    run(tmp, "amend", SUBJECT, "instance-ties-unbuilt", "Selftest: the question, reworded by a critic.", "--who", "critic-1")
    text = acct(tmp).replace("{#criterion}", "{#criterion}\n\nA provisional sentence written by hand.", 1).split("\n")
    i = text.index("> [!open] recognizing-completeness")
    j = next(k for k in range(i, len(text)) if not text[k].startswith(">"))
    open(path(tmp, "account.md"), "w").write("\n".join(text[:i] + text[j:]))
    rep = status(tmp)
    p, q = passage(rep, "exclusion"), passage(rep, "criterion")
    check("a contribution made with a command is attributed in the revision's log",
          p.get("change") == "changed" and p.get("contributors") == ["critic-1"] and not p.get("unrecorded"), json.dumps(p))
    check("a direct edit shows as changed, with no recorded contributor",
          q.get("change") == "changed" and q.get("contributors") == [] and q.get("unrecorded"), json.dumps(q))
    check("an item reworded is reported as reworded", row(rep, f"item {SUBJECT}/instance-ties-unbuilt")["status"] == ["reworded"])
    out = rev(tmp, "status", "--commitments")
    gone = row(rep, f"item {SUBJECT}/recognizing-completeness")
    check("an open question that was removed is reported as gone",
          gone["status"] == ["gone"] and any(l.strip().startswith("gone") and "recognizing-completeness" in l for l in out.split("\n")), out[:800])
    rev(tmp, "note", "trial-rev", "Selftest: the weighted case is half done.", "--section", "criterion", "--who", "lead")
    out = rev(tmp, "status")
    check("a note of unfinished work is shown to whoever comes next", "the weighted case is half done" in out and "§criterion" in out, out[-600:])

    # examine and review at a known version; dissent; independence
    out = run(tmp, "examine", SUBJECT, "exclusion")
    at = next(l.split()[1] for l in out.split("\n") if l.startswith("version "))
    check("examine gives the passage at its version with what changed against the base",
          "reworded by a critic" in out and "critic-1 amend" in out and "Reviews of this passage" in out and "+> Selftest" in out, out[-900:])
    out = run(tmp, "review", SUBJECT, "exclusion", "--by", "critic-2", "--at", "0123456789abcdef", "--verdict", "accept", "--note", "n", expect=1)
    check("a review at a version the passage no longer has is refused", "does not read as it did" in out
          and "critic-2" not in read(tmp, "reviews.json"), out)
    out = run(tmp, "review", SUBJECT, "exclusion", "--by", "critic-2", "--at", at, "--verdict", "object", "--return", "RET-7",
              "--note", "Selftest objection: the rewording drops a hypothesis.")
    oid = out.split("--answer ")[1].split()[0]
    mine = [r for r in json.load(open(path(tmp, "reviews.json")))["reviews"] if r["by"] == "critic-2"]
    check("a review at the current version is recorded with its return", len(mine) == 1 and mine[0]["return"] == "RET-7"
          and mine[0]["digest"] == at and "independent" not in mine[0], json.dumps(mine))
    out = run(tmp, "review", SUBJECT, "exclusion", "--by", "critic-1", "--at", at, "--verdict", "accept", "--note", "my own repair")
    own = [r for r in json.load(open(path(tmp, "reviews.json")))["reviews"] if r["by"] == "critic-1"]
    check("a review by someone who contributed to the passage is recorded as not independent",
          "NOT independent" in out and own[0].get("independent") is False, out)
    run(tmp, "build", SUBJECT)
    out = run(tmp, "check", SUBJECT)
    check("an objection stays visible in the check, the lists and the status",
          "is unanswered" in out and "unanswered objection" in read(tmp, "views", "lists.md") and "UNANSWERED OBJECTION" in rev(tmp, "status"), out[-500:])

    # settle, then enact exactly that
    rev(tmp, "settle", "trial-rev", SUBJECT, "exclusion", "--by", "lead", "--at", at)
    provisional = acct(tmp).replace("reworded by a critic.", "reworded by a critic, then edited again.")
    open(path(tmp, "account.md"), "w").write(provisional)
    out = rev(tmp, "enact", "trial-rev", "--by", "archivist", expect=1)
    check("a passage edited after it was settled is refused as a conflict, and nothing is applied",
          "changed after it was settled" in out and acct(tmp) == provisional, out[-700:])
    rev(tmp, "settle", "trial-rev", SUBJECT, "exclusion", "--by", "lead")
    out = rev(tmp, "enact", "trial-rev", "--by", "archivist")
    now, was = acct(tmp), open(os.path.join(base, "subjects", SUBJECT, "account.md"), encoding="utf-8").read()
    check("enacting applies the settled passage and returns the others to their base text",
          "then edited again" in now and "provisional sentence" not in now and "> [!open] recognizing-completeness" in now
          and now.replace("Selftest: the question, reworded by a critic, then edited again.", "") != now
          and len(now.split("\n")) < len(was.split("\n")) + 2, out[-600:])
    kept = open(os.path.join(tmp, "CascadeMemory", "revisions", "trial-rev", "provisional", "subjects", SUBJECT, "account.md")).read()
    check("the text that was not enacted stays recoverable, and the open objection is reported and kept",
          kept == provisional and "UNANSWERED OBJECTIONS ON SETTLED PASSAGES" in out
          and any(r["by"] == "critic-2" for r in json.load(open(path(tmp, "reviews.json")))["reviews"]), out[:900])
    out = run(tmp, "check", "all")
    check("the enacted tree passes the check and still shows the objection", "FAILED" not in out and "is unanswered" in out, out[-500:])
    run(tmp, "review", SUBJECT, "exclusion", "--by", "lead", "--answer", oid, "--note", "Selftest: the hypothesis is restored.")
    answered = [r for r in json.load(open(path(tmp, "reviews.json")))["reviews"] if r["by"] == "critic-2"]
    check("an answered objection leaves the warnings and stays on the record",
          "is unanswered" not in run(tmp, "check", SUBJECT) and [r.get("answered", {}).get("by") for r in answered] == ["lead"],
          json.dumps(answered))
    check("a tree that carries a revision is refused for main", "before it" in rev(tmp, "status", "--require-none", expect=1))
    rev(tmp, "reopen", "trial-rev", "--by", "lead")
    back = [r.get("answered", {}).get("by") for r in json.load(open(path(tmp, "reviews.json")))["reviews"] if r["by"] == "critic-2"]
    check("reopening brings the provisional text back and keeps what was recorded since", acct(tmp) == provisional and back == ["lead"])

    # in a Lab workspace: no file's mode can be changed, and an enactment that stops part-way is found and undone
    rdir = os.path.join(tmp, "CascadeMemory", "revisions", "trial-rev")
    kept_copy = lambda: open(os.path.join(rdir, "provisional", "subjects", SUBJECT, "account.md"), encoding="utf-8").read()
    out = hindered(tmp, "nochmod", "revision", "enact", "trial-rev", "--by", "archivist")
    check("an enactment succeeds where the tree's files cannot have their mode changed", "Enacted." in out and acct(tmp) == now, out[-600:])
    hindered(tmp, "nochmod", "revision", "reopen", "trial-rev", "--by", "lead")
    check("and so does reopening it", acct(tmp) == provisional and not os.path.exists(os.path.join(rdir, "provisional")))
    out = hindered(tmp, "stop:" + os.path.join("subjects", SUBJECT, "legacy.json"), "revision", "enact", "trial-rev", "--by", "archivist", expect=1)
    rep = status(tmp)
    check("an enactment that stops part-way leaves the text from before it whole, and the status says what happened",
          acct(tmp) == now and kept_copy() == provisional and rep["revision"]["state"] == "open"
          and rep["revision"]["interrupted_enactment"] is True and "ENACTMENT INTERRUPTED" in rev(tmp, "status"), out[-600:])
    out = rev(tmp, "enact", "trial-rev", "--by", "archivist", expect=1) + rev(tmp, "enact", "trial-rev", "--by", "archivist", "--dry-run", expect=1)
    check("a second enactment over it is refused, dry run included, and the kept text is not overwritten",
          out.count("stopped part-way") == 2 and kept_copy() == provisional and acct(tmp) == now, out[-600:])
    open(path(tmp, "account.md"), "a").write("\nEdited after the stop.\n")
    out = rev(tmp, "reopen", "trial-rev", "--by", "lead", expect=1)
    check("an account edited after the stop is not overwritten by bringing the text back", "edited after" in out and kept_copy() == provisional, out[-400:])
    open(path(tmp, "account.md"), "w").write(now)
    out = rev(tmp, "reopen", "trial-rev", "--by", "lead")
    rep = status(tmp)
    check("reopening undoes it: the tree reads as before the enactment and the revision is whole again",
          acct(tmp) == provisional and not os.path.exists(os.path.join(rdir, "provisional")) and not os.path.exists(os.path.join(rdir, "staged"))
          and rep["revision"]["interrupted_enactment"] is False and "ENACTMENT INTERRUPTED" not in rev(tmp, "status"), out[-400:])
    rev(tmp, "enact", "trial-rev", "--by", "archivist")
    check("and the enactment then gives what an undisturbed one gave", acct(tmp) == now)
    blocked = lambda: rev(tmp, "close", "trial-rev", expect=1)
    check("close keeps partial work without Git", "Revision retained" in blocked() and kept_copy() == provisional)
    def git(*args):
        return subprocess.check_output(["git", "-C", tmp, *args], stderr=subprocess.STDOUT)
    git("init", "-q")
    git("add", "-f", "CascadeMemory/revisions")
    git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "preserve")
    check("a local commit alone is insufficient", "fetched remote" in blocked() and kept_copy() == provisional)
    with tempfile.TemporaryDirectory() as remote:
        git("init", "--bare", "-q", remote)
        git("remote", "add", "origin", remote)
        git("push", "origin", "HEAD:refs/heads/lab/trial")
        spare = os.path.join(rdir, "late-note")
        with open(spare, "w") as f:
            f.write("objection")
        check("an untracked note prevents close", "late-note" in blocked() and os.path.isfile(spare))
        os.unlink(spare)
        copy = os.path.join(rdir, "provisional", "subjects", SUBJECT, "account.md")
        with open(copy, "a") as f:
            f.write("late edit")
        check("late provisional edit survives close", "unpublished edit" in blocked() and kept_copy().endswith("late edit"))
        with open(copy, "w", encoding="utf-8") as f:
            f.write(provisional)
        out = rev(tmp, "close", "trial-rev")
        check("saved text recoverable from reported commit", git("rev-parse", "HEAD").decode().strip() in out
              and git("show", "origin/lab/trial:" + os.path.relpath(copy, tmp)).decode() == provisional)
    check("close removes the revision directory, and the tree may go to main",
          not os.path.exists(os.path.join(tmp, "CascadeMemory", "revisions")) and "no revision" in rev(tmp, "status", "--require-none"))
    shutil.rmtree(tmp)

    # Lean is carried whole: stale facts stop an enactment; a changed meaning under an unsettled passage is a conflict
    tmp = fresh()
    rev(tmp, "begin", "lean-rev", "--subjects", SUBJECT, "--commission", "C001", "--who", "lead", "--question", "q")
    core = os.path.join("CascadeMemory", "Corpus", "Withdrawal", "Core.lean")
    open(os.path.join(tmp, core), "a").write("\n-- selftest\n")
    rev(tmp, "claim", "lean-rev", "--file", core, "--who", "formalizer-1", "--note", "a comment")
    rep = status(tmp)
    check("a changed Lean file, who signed it and the facts it makes stale are reported",
          [(f["path"], f["contributors"]) for f in rep["lean"]] == [(core, ["formalizer-1"])]
          and rep["subjects"][SUBJECT]["stale_facts"], json.dumps(rep["lean"]))
    out = run(tmp, "review", SUBJECT, "criterion", "--by", "formalizer-1", "--note", "after my own Lean")
    check("a review by whoever signed the Lean a passage states is recorded as not independent", "NOT independent" in out, out)
    out = rev(tmp, "enact", "lean-rev", "--by", "archivist", expect=1)
    check("an enactment whose result fails the check says what fails and applies nothing", "CHECK FAILS" in out and "facts" in out, out[-500:])
    shutil.copy(os.path.join(tmp, "CascadeMemory", "revisions", "lean-rev", "base", "lean", core), os.path.join(tmp, core))
    facts = json.load(open(path(tmp, "facts.json")))
    for d in facts["decls"]:
        if d["name"].endswith(".MinComplete"):
            d["body"] = "selftest"                      # as if the definition had been changed and the facts regenerated
    json.dump(facts, open(path(tmp, "facts.json"), "w"))
    rep = status(tmp)
    check("a definition changed under statements that read the same is reported as a change of meaning, here and in the "
          "subject that shows it", "meaning changed" in row(rep, "statement Corpus.Withdrawal.survives_iff")["status"]
          and row(rep, "statement Corpus.Withdrawal.MinComplete")["status"] == ["reworded"]
          and row(rep, "statement Corpus.Withdrawal.grounds_sdiff")["status"] == ["kept"]
          and any(x["subject"] != SUBJECT for x in rep["reach"]), json.dumps(rep["summary"]) + json.dumps(rep["reach"])[:300])
    was = acct(tmp)
    out = rev(tmp, "enact", "lean-rev", "--by", "archivist", expect=1)
    check("a statement whose meaning changed under a passage that was not settled is returned for judgment",
          "CONFLICT FOR JUDGMENT" in out and "§objects-family" in out and "--accept" in out, out[-700:])
    out = rev(tmp, "enact", "lean-rev", "--by", "archivist", "--accept", "all")
    check("once accepted, an enactment with nothing settled leaves the account byte for byte as it was", acct(tmp) == was, out[-400:])
    shutil.rmtree(tmp)

    # everything settled: the enacted account is the revision's, byte for byte; a settled removal and a card
    tmp = fresh()
    rev(tmp, "begin", "all-rev", "--subjects", SUBJECT, "--commission", "C001", "--who", "lead", "--question", "q")
    run(tmp, "add", SUBJECT, "--kind", "open", "--section", "criterion", "--id", "selftest-new", "Selftest: a new question.", "--who", "teacher-1")
    card = next(iter(json.load(open(path(tmp, "seed.json")))["cards"]))
    run(tmp, "dispose", SUBJECT, card, "--as", "partly", "--sections", "criterion", "--note", "Selftest residue.", "--who", "archivist")
    open(path(tmp, "account.md"), "a").write("\n## Selftest passage {#selftest-passage}\n\nNew in the revision.\n")
    provisional = acct(tmp)
    out = rev(tmp, "enact", "all-rev", "--by", "archivist", "--dry-run")
    check("a dry run shows what would return to the base and changes nothing",
          "§selftest-passage (new, left out)" in out and f"card {card}" in out and acct(tmp) == provisional, out[:600])
    run(tmp, "amend", SUBJECT, "instance-ties-unbuilt", "--section", "criterion", "--who", "teacher-1")
    provisional = acct(tmp)
    rev(tmp, "settle", "all-rev", SUBJECT, "exclusion", "--by", "lead")
    out = rev(tmp, "enact", "all-rev", "--by", "archivist", expect=1)
    check("an item moved out of a settled passage into one that is not settled is not lost silently",
          "would be lost by this enactment" in out and "instance-ties-unbuilt" in out and acct(tmp) == provisional, out[-600:])
    rev(tmp, "settle", "all-rev", SUBJECT, "--all", "--by", "lead")
    rev(tmp, "enact", "all-rev", "--by", "archivist")
    check("with everything settled the enacted account and dispositions are the revision's own",
          acct(tmp) == provisional and json.load(open(path(tmp, "legacy.json")))["cards"][card]["note"] == "Selftest residue.")
    shutil.rmtree(tmp)


def main():
    subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "continuity_test.py")], check=True)
    # 1. the committed views are what the sources generate
    tmp = fresh()
    out = run(tmp, "build", "all")
    sub_dir = os.path.join(tmp, "CascadeMemory", "subjects")
    made = [os.path.join(s, "views", f) for s in sorted(os.listdir(sub_dir)) if os.path.isdir(os.path.join(sub_dir, s, "views"))
            for f in os.listdir(os.path.join(sub_dir, s, "views"))] + ["README.md", "cards.md", "cards.json", "index.html"]
    stale = [f for f in made if not os.path.exists(os.path.join(MEM, "subjects", f))
             or not filecmp.cmp(os.path.join(MEM, "subjects", f), os.path.join(sub_dir, f), shallow=False)]
    check("build succeeds and the committed views of every subject are current", "FAILED" not in out and not stale,
          out + "\nnot current: " + ", ".join(stale) + "\n(run `memory.py build all` and commit the views)")

    # 2. one home per statement
    S = json.load(open(path(tmp, "facts.json")))
    acct = read(tmp, "account.md")
    first = next(l for l in acct.split("\n") if l.strip().startswith("{{lean "))
    open(path(tmp, "account.md"), "a").write("\n\n## Duplicate {#dup}\n\n" + first + "\n")
    out = run(tmp, "check", SUBJECT, expect=1)
    check("a second home for a statement is refused", "has two homes" in out, out)
    shutil.rmtree(tmp)

    # 3. an unproved statement is refused
    tmp = fresh()
    homed = first.strip()[len("{{lean "):-2].split()[0]
    for d in S["decls"]:
        if d["name"].endswith("." + homed) or d["name"] == homed:
            d["axioms"] = ["sorryAx"]
    json.dump(S, open(path(tmp, "facts.json"), "w"))
    out = run(tmp, "check", SUBJECT, expect=1)
    check("a statement resting on sorry is refused", "depends on sorry" in out, out)
    shutil.rmtree(tmp)

    if SUBJECT == WRITTEN_FOR:
        contributing()
    else:
        skip("contributing and answering items, dispositions, impact, changed definitions, reviews")
    cross_subject()
    seeding()
    if SUBJECT == WRITTEN_FOR:
        revising()
    else:
        skip("revisions")

    print(f"\n{'FAILED' if failures else 'passed'}: {len(failures)} failure(s)"
          + (f"; {len(skipped)} group(s) of behaviours not exercised on `{SUBJECT}`" if skipped else ""))
    for f in failures:
        print(" -", f)
    sys.exit(1 if failures else 0)


def contributing():
    """Contribute, answer, dispose; impact; a changed definition; a review outrun by an edit."""
    # 4. contribute, repeat, answer in part, answer in full
    tmp = fresh()
    text = "Selftest question: does the criterion have a form for weighted premises?"
    sec = "criterion"
    out = run(tmp, "add", SUBJECT, "--kind", "open", "--section", sec, "--id", "selftest-q", text)
    run(tmp, "build", SUBJECT)
    lists = read(tmp, "views", "lists.md")
    check("a contributed open item appears in the lists and at its passage",
          "selftest-q" in lists and "selftest-q" in run(tmp, "show", SUBJECT, "--view", "investigation", "--section", sec), out)
    check("it is absent from the mathematics reading", "selftest-q" not in read(tmp, "views", "mathematics.md"))
    out = run(tmp, "add", SUBJECT, "--kind", "open", "--section", sec, "--id", "other-id", text, expect=1)
    check("the same item offered again is refused with its location", "already recorded" in out and "selftest-q" in out, out)
    out = run(tmp, "answer", SUBJECT, "selftest-q", "--by", "survives_iff", "--residue", "Selftest residue: the weighted form is open.")
    run(tmp, "build", SUBJECT)
    lists = read(tmp, "views", "lists.md")
    check("a partial answer keeps the residue and names what settled the rest",
          "Selftest residue" in lists and "Settled in part by `survives_iff`" in lists and "weighted premises?" not in lists, out + lists[:800])
    out = run(tmp, "answer", SUBJECT, "selftest-q", "--by", "survives_iff")
    run(tmp, "build", SUBJECT)
    check("a full answer removes the item from the live lists", "selftest-q" not in read(tmp, "views", "lists.md"), out)

    # 4b. improve an item where it is; place one after another; record what became of a card
    tf = os.path.join(tmp, "item.txt")
    open(tf, "w").write("Selftest item: is `MinComplete` needed, or only used?\n")
    first = next(l.split("] ")[1].strip() for l in read(tmp, "account.md").split("\n") if l.startswith("> [!open]"))
    out = run(tmp, "add", SUBJECT, "--kind", "open", "--after", first, "--id", "selftest-a", "--text-file", tf)
    acct = read(tmp, "account.md").split("\n")
    i = acct.index("> [!open] " + first)
    j = acct.index("> [!open] selftest-a")
    check("an item given in a file is placed directly after the block named",
          j > i and not any(l.startswith("> [!") for l in acct[i + 1:j]), out)
    out = run(tmp, "amend", SUBJECT, "selftest-a", "--id", "selftest-b", "--kind", "argued", "--grounds", "survives_iff",
              "--section", sec, "Selftest item, reworded.")
    run(tmp, "build", SUBJECT)
    shown = run(tmp, "show", SUBJECT, "--view", "investigation", "--section", sec)
    check("an amended item keeps one place under its new name, kind and wording",
          "selftest-b" in shown and "reworded" in shown and "Rests on" in shown
          and "selftest-a" not in read(tmp, "account.md") and "0 errors" in run(tmp, "check", SUBJECT), out + shown[-600:])
    card = next(iter(json.load(open(path(tmp, "seed.json")))["cards"]))
    out = run(tmp, "dispose", SUBJECT, card, "--as", "partly", expect=1)
    out2 = run(tmp, "dispose", SUBJECT, card, "--as", "partly", "--sections", sec, "--note", "Selftest residue stays with the card.")
    legacy = json.load(open(path(tmp, "legacy.json")))["cards"][card]
    check("a card's disposition is recorded, and a partial one must name its residue",
          "residue" in out and legacy == {"disposition": "partly", "sections": [sec], "note": "Selftest residue stays with the card."}
          and "0 errors" in run(tmp, "check", SUBJECT), out + out2)

    # 5. withdrawal reaches dependents and spares independent results
    out = run(tmp, "impact", SUBJECT, "minComplete_of_finite")
    dep, _, stands = out.partition("stated results stand without them")
    check("withdrawing the finite source of completeness reaches the finite corollaries",
          "exclusion_survives_iff_finite" in dep and "resolution_survives_iff_finite" in dep, out)
    check("and spares the general criterion and the infinite counterexample",
          "survives_iff" in stands and "survives_fails_infinite" in stands and "exclusion_survives_iff_finite" not in stands, out)

    # 6. a changed definition is reported for statements that read the same
    old = json.load(open(path(tmp, "facts.json")))
    for d in old["decls"]:
        if d["name"].endswith(".MinComplete"):
            d["body"] = 1
    json.dump(old, open(os.path.join(tmp, "old-facts.json"), "w"))
    out = run(tmp, "changes", SUBJECT, "--against", os.path.join(tmp, "old-facts.json"))
    check("a changed definition is reported, with the statements whose meaning moved",
          "definition  Corpus.Withdrawal.MinComplete" in out and "meaning     Corpus.Withdrawal.survives_iff" in out
          and "meaning     Corpus.Withdrawal.grounds_sdiff" not in out, out[:1500])

    # 7. a review is outrun when its passage changes
    run(tmp, "review", SUBJECT, sec, "--by", "selftest", "--note", "read against the Lean")
    out = run(tmp, "check", SUBJECT)
    mine = lambda o: [l for l in o.split("\n") if "by selftest (" in l and "examined an earlier version" in l]
    check("a fresh review is current", not mine(out), out)
    acct = read(tmp, "account.md").replace("{#" + sec + "}", "{#" + sec + "}\n\nA sentence added after the review.", 1)
    open(path(tmp, "account.md"), "w").write(acct)
    out = run(tmp, "check", SUBJECT)
    check("editing the passage marks the review as outrun", bool(mine(out)), out)
    lines = read(tmp, "account.md").split("\n")
    top = next(i for i, l in enumerate(lines) if l.startswith("## ") and any(
        m.startswith("### ") for m in lines[i + 1:next((j for j in range(i + 1, len(lines)) if lines[j].startswith("## ")), len(lines))]))
    parent = lines[top].split("{#")[1].rstrip("}")
    run(tmp, "review", SUBJECT, parent, "--by", "selftest, second reader", "--note", "with its subsections")
    sub = next(i for i in range(top + 1, len(lines)) if lines[i].startswith("### "))
    lines.insert(sub + 1, "\nA sentence added to a subsection after the review.")
    open(path(tmp, "account.md"), "w").write("\n".join(lines))
    states = {r["section"]: r for r in json.load(open(path(tmp, "reviews.json")))["reviews"]}
    out = run(tmp, "show", SUBJECT, "--view", "lists")
    line = next((l for l in out.split("\n") if l.startswith(f"- §{parent} ")), "")
    check("a review of a section is outrun by a change in one of its subsections, and keeps its reviewer's full name",
          states[parent]["by"] == "selftest, second reader" and "current" not in line.split("·")[4] and line != "", line or out[-400:])
    shutil.rmtree(tmp)


if __name__ == "__main__":
    main()
