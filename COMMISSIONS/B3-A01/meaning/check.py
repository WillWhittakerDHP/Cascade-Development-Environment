"""Finite Phase A comparisons. From any directory run python3 -I -B path/to/check.py."""

import argparse
from functools import partial
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "CascadeLab"))
from cascadelab.finite.relational import field, well_typed


YES, NO, BOTH, EMPTY = {"yes"}, {"no"}, {"yes", "no"}, set()


def atom(relation, *terms):
    return ["rel", relation, list(terms)]


def equivalent(left, right):
    return ["and", ["imp", left, right], ["imp", right, left]]


def check(label, arity, tables, restrictions, question, expected, *, spec_dir):
    spec = {
        "arity": arity,
        "const_sort": {name: 0 for name in tables[0]["const"]},
        "family": {"listed": {"tables": tables, "constraints": restrictions}},
        "question": {"presup": "tt", "body": question},
    }
    if not well_typed(spec):
        raise ValueError(f"{label}: ill-typed formula")
    result = field(spec)
    if set(result["possible"]) != expected:
        raise AssertionError((label, result, expected))
    if spec_dir is not None:
        identifier = label.split()[0]
        (spec_dir / f"{identifier}.json").write_text(json.dumps(spec) + "\n")
    print(f"{label}: {result['outcome']} {result['possible']}, {result['members']} cases")


def structure(run):
    # Same four vertices, explicit edges. Each layout has one branch feeding an outlet.
    inlet, junction, left, right = range(4)
    vertices = [inlet, junction, left, right]
    plan, installed = 0, 1
    arity = {plan: [0, 0], installed: [0, 0]}
    tables = []
    for drawn, built in product((left, right), repeat=2):
        tables.append({
            "dom": {0: vertices},
            "const": {v: v for v in vertices},
            "holds": {
                plan: [[inlet, junction], [junction, drawn]],
                installed: [[inlet, junction], [junction, built]],
            },
        })

    def path_to_left(relation):
        middle = {"x": 0}
        return ["ex", 0, 0, ["and", atom(relation, {"c": inlet}, middle),
                              atom(relation, middle, {"c": left})]]

    p, a = path_to_left(plan), path_to_left(installed)
    match = equivalent(p, a)
    for label, evidence, question, expected in [
        ("S1 drawing specifies left", [p], p, YES),
        ("S2 same drawing, installed reaches left", [p], a, BOTH),
        ("S3 same drawing, installation conforms on this route", [p], match, BOTH),
        ("S4 independent trace to right, conforms", [p, ["not", a]], match, NO),
        ("S5 independent trace to left, conforms", [p, a], match, YES),
        ("S6 conformance required for admission, conforms", [p, match], match, YES),
        ("S7 same admission rule with adverse trace", [p, match, ["not", a]], match, EMPTY),
        ("S8 crossed layouts, left on drawing", [["not", match]], p, BOTH),
        ("S9 crossed layouts, installed reaches left", [["not", match]], a, BOTH),
        ("S10 crossed layouts, conforms", [["not", match]], match, NO),
    ]:
        run(label, arity, tables, evidence, question, expected)


def state_and_reference(run):
    # Two distinct, de-energized valves of the same independently given type.
    # Design requires both closed. A reliable position record names one via a description.
    target, other, record_description = 0, 1, 2
    requires_closed, actually_closed = 0, 1
    arity = {requires_closed: [0], actually_closed: [0]}
    tables = []
    for closed0, closed1, denotation in product((False, True), (False, True), (target, other)):
        closed = [[v] for v, is_closed in enumerate((closed0, closed1)) if is_closed]
        tables.append({
            "dom": {0: [target, other]},
            "const": {target: target, other: other, record_description: denotation},
            "holds": {requires_closed: [[target], [other]], actually_closed: closed},
        })
    target_term, report_term = {"c": target}, {"c": record_description}
    closed = atom(actually_closed, target_term)
    intended = atom(requires_closed, target_term)
    saw_open = ["not", atom(actually_closed, report_term)]
    same = ["eq", report_term, target_term]
    for label, evidence, question, expected in [
        ("V1 specified condition", [], intended, YES),
        ("V2 conformity from type and regime alone", [], equivalent(intended, closed), BOTH),
        ("V3 open observed, uncertain which valve, target closed", [saw_open], closed, BOTH),
        ("V4 open observed at target, target conforms", [saw_open, same], equivalent(intended, closed), NO),
        ("V5 open observed at other valve, target closed", [saw_open, ["not", same]], closed, BOTH),
    ]:
        run(label, arity, tables, evidence, question, expected)


def all_restrictions():
    # Enumerate all Boolean meanings p, q and base families on four situations.
    cases = range(4)
    patterns = list(product((False, True), repeat=len(cases)))
    families = [tuple(i for i in cases if bits[i]) for bits in patterns]
    for p, q, base in product(patterns, patterns, families):
        agrees = all(p[i] == q[i] for i in base)
        preserves = all({p[i] for i in sub} == {q[i] for i in sub}
                        for sub in families if set(sub).issubset(base))
        if agrees != preserves:
            raise AssertionError((p, q, base))
    print("All restrictions iff pointwise agreement: 4096 combinations checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec-dir", type=Path, help="also write the 15 Lab inputs here")
    spec_dir = parser.parse_args().spec_dir
    if spec_dir is not None:
        spec_dir.mkdir(parents=True, exist_ok=True)
    run = partial(check, spec_dir=spec_dir)
    structure(run)
    state_and_reference(run)
    all_restrictions()
