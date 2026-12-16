#!/usr/bin/env python3
"""selftest.py — exercise the memory tool on a throwaway copy of the real subjects.  No Lean, no network.

Checks the behaviour the tool promises: the committed views are current; one home per statement is enforced; an
unproved statement is refused; a contributed item appears at its passage and a repeat is refused; a partial answer
leaves its residue and a full answer leaves the live list; withdrawing a declaration reaches its dependents and
spares independent results; a changed definition is reported for statements that still read the same; a review is
marked as outrun when its passage changes.

    python3 Research/Memory/tools/selftest.py [SUBJECT]        (default: withdrawal)
"""
import filecmp, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MEM = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(MEM, "..", ".."))
SUBJECT = sys.argv[1] if len(sys.argv) > 1 else "withdrawal"
failures = []


def run(tmp, *args, expect=0):
    p = subprocess.run([sys.executable, "-I", os.path.join(tmp, "Research", "Memory", "memory.py"), *args],
                       capture_output=True, text=True)
    out = p.stdout + p.stderr
    if (p.returncode != 0) != (expect != 0):
        failures.append(f"`{' '.join(args)}` exited {p.returncode}, expected {'failure' if expect else 'success'}:\n{out[-600:]}")
    return out


def check(name, cond, detail=""):
    print(("ok    " if cond else "FAIL  ") + name)
    if not cond:
        failures.append(name + (": " + detail[-600:] if detail else ""))


def fresh():
    tmp = tempfile.mkdtemp(prefix="memory-selftest-")
    shutil.copytree(MEM, os.path.join(tmp, "Research", "Memory"), ignore=shutil.ignore_patterns("build", "__pycache__"))
    shutil.copy(os.path.join(ROOT, "VERSIONS.json"), tmp)
    return tmp


def path(tmp, *parts):
    return os.path.join(tmp, "Research", "Memory", "subjects", SUBJECT, *parts)


def read(tmp, *parts):
    with open(path(tmp, *parts), encoding="utf-8") as f:
        return f.read()


def main():
    # 1. the committed views are what the sources generate
    tmp = fresh()
    out = run(tmp, "build", "all")
    views = os.path.join(MEM, "subjects", SUBJECT, "views")
    same = os.path.isdir(views) and all(
        filecmp.cmp(os.path.join(views, f), path(tmp, "views", f), shallow=False) for f in os.listdir(path(tmp, "views")))
    check("build succeeds and the committed views are current", "FAILED" not in out and same,
          out + "\n(run `memory.py build all` and commit the views)")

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

    print(f"\n{'FAILED' if failures else 'passed'}: {len(failures)} failure(s)")
    for f in failures:
        print(" -", f)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
