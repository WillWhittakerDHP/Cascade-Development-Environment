"""Lean adapter for N's relational setting (`Cascade.Answer.RelationalAsk`), outside N.

A small typed spec (JSON-compatible dict) is converted to an exact Lean term and asked through
N's public entry `Cascade.askWith` (default: `AskPolicy.default` with the requested open-tuple
allowance) or the setting value `Setting.relational.askWith`.  The full reply is printed: verdict
(`outcome`, `possible`) and route label, or the refusal with every route and reason.  Optionally a
kernel-checked theorem is emitted that the semantic verdict of the declared family equals the
answer (`Cascade.ask_sound_relational`, the equation proved by `decide`).

Spec:
  arity       {rel: [sort, ...]}                         relation symbols and argument sorts
  const_sort  {const: sort}                              sorts of constant names
  family      {"interval": {dom:{sort:[elts]}, const:{c:elt}, known:{rel:[[elts]]},
                            open:[[rel,[elts]]], constraints:[F]}}
           or {"listed": {tables:[{dom,const,holds}], constraints:[F]}}
  question    {presup: F, body: F}
  allowance   open-tuple allowance (N default 16)
Formula F: "tt" | "ff" | ["not",F] | ["and",F,G] | ["or",F,G] | ["imp",F,G] (written .or (.not F) G)
         | ["rel", r, [T..]] | ["eq", T, U] | ["ex", x, s, F] | ["all", x, s, F]
Term T: {"c": k} constant name | {"x": k} variable.
Nothing here re-implements N's semantics; `cascadelab.finite.relational` is the independent check.
"""
import json

PRELUDE = r'''
open Cascade Cascade.Answer Cascade.Language Lean

def labDecline : Decline → Json
  | .malformed w => Json.mkObj [("reason", "malformed"), ("what", w)]
  | .outOfScope w => Json.mkObj [("reason", "outOfScope"), ("what", w)]
  | .unsupported w => Json.mkObj [("reason", "unsupported"), ("what", w)]
  | .missingMeaning w => Json.mkObj [("reason", "missingMeaning"), ("what", w)]
  | .outsideClass w => Json.mkObj [("reason", "outsideClass"), ("why", w)]
  | .resource s a => Json.mkObj [("reason", "resource"), ("stage", s), ("allowance", a)]

def labOut {ι : Type} (label : ι → String) : Out ι Verdict → Json
  | .answered v r => Json.mkObj [("answer", Cascade.Json.outcomeJson (.verdict v)), ("route", label r)]
  | .refused (.invalid d) => Json.mkObj [("refusal", Json.mkObj [("refused", "invalid"), ("decline", labDecline d)])]
  | .refused (.allDeclined tried) => Json.mkObj [("refusal", Json.mkObj [("refused", "allDeclined"),
      ("tried", Json.arr (tried.map fun (r, d) => Json.mkObj [("route", label r), ("decline", labDecline d)]).toArray)])]

def labReply : Reply → Json
  | .relational o => Json.mkObj [("setting", "relational"), ("out", labOut RelationalRoute.label o)]
  | .supplied o => Json.mkObj [("setting", "supplied"), ("out", labOut SuppliedRoute.label o)]
  | .polar o => Json.mkObj [("setting", "polar"), ("out", labOut PolarRoute.label o)]
  | _ => Json.mkObj [("setting", "other")]
'''


def _nat_fun(m, default, render):
    """Lean `fun k => match k with | i => … | _ => default` from {int: value}."""
    if not m:
        return f"fun _ => {default}"
    arms = " ".join(f"| {int(k)} => {render(v)}" for k, v in sorted(m.items(), key=lambda kv: int(kv[0])))
    return f"fun (k : ℕ) => match k with {arms} | _ => {default}"


def _list(xs):
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def term(t):
    if "c" in t:
        return f"(.const {int(t['c'])})"
    return f"(.var {int(t['x'])})"


def formula(f, S="σ"):
    if f == "tt":
        return ".tt"
    if f == "ff":
        return ".ff"
    op = f[0]
    if op == "not":
        return f"(.not {formula(f[1])})"
    if op in ("and", "or"):
        return f"(.{op} {formula(f[1])} {formula(f[2])})"
    if op == "imp":
        return f"(.or (.not {formula(f[1])}) {formula(f[2])})"
    if op == "rel":
        return f"(.rel ({int(f[1])} : ℕ) [{', '.join(term(t) for t in f[2])}])"
    if op == "eq":
        return f"(.eq {term(f[1])} {term(f[2])})"
    if op in ("ex", "all"):
        return f"(.{op} {int(f[1])} ({int(f[2])} : ℕ) {formula(f[3])})"
    raise ValueError(f"unknown formula {op}")


def table(t):
    dom = _nat_fun(t.get("dom", {}), "[]", _list)
    const = _nat_fun(t.get("const", {}), "none", lambda v: f"some {int(v)}")
    holds = _nat_fun(t.get("holds", {}), "[]", lambda tl: "[" + ", ".join(_list(x) for x in tl) + "]")
    return f"⟨{dom}, {const}, {holds}⟩"


def ask_term(spec):
    from ..finite.relational import validate_spec
    validate_spec(spec)          # no coercion: invalid values are rejected, never int()-ed
    ar = _nat_fun(spec["arity"], "[]", _list)
    cs = _nat_fun(spec.get("const_sort", {}), "none", lambda v: f"some {int(v)}")
    fam = spec["family"]
    if "interval" in fam:
        v = fam["interval"]
        known = table({"dom": v.get("dom", {}), "const": v.get("const", {}), "holds": v.get("known", {})})
        opn = "[" + ", ".join(f"(({int(r)} : ℕ), {_list(es)})" for r, es in v.get("open", [])) + "]"
        cons = "[" + ", ".join(formula(c) for c in v.get("constraints", [])) + "]"
        famt = f".interval ⟨{known}, {opn}, {cons}⟩"
    else:
        L = fam["listed"]
        tabs = "[" + ", ".join(table(t) for t in L["tables"]) + "]"
        cons = "[" + ", ".join(formula(c) for c in L.get("constraints", [])) + "]"
        famt = f".listed ⟨{tabs}, {cons}⟩"
    q = spec["question"]
    return ar, cs, famt, f"⟨{formula(q.get('presup', 'tt'))}, {formula(q['body'])}⟩"


TRACE_PRELUDE = r'''
def labRouteOut : RouteOut Verdict → Json
  | .answer v => Json.mkObj [("answer", Cascade.Json.outcomeJson (.verdict v))]
  | .decline d => Json.mkObj [("decline", labDecline d)]
'''


def _defs(spec, name):
    """The Lean definitions of one spec under `name` (its ask, arity, constant sorts and policy)."""
    ar, cs, famt, q = ask_term(spec)
    allowance = int(spec.get("allowance", 16))
    return [f"def {name}Ar : ℕ → List ℕ := {ar}",
            f"def {name}Cs : ℕ → Option ℕ := {cs}",
            f"def {name} : RelationalAsk := ⟨{name}Ar, {name}Cs, {famt}, {q}⟩",
            f"def {name}Policy : AskPolicy := {{ AskPolicy.default with openTuples := {allowance} }}"]


def lean_batch_source(specs, prefix="q"):
    """One Lean file asking many specs through `Cascade.askWith`, the prelude written once. Each reply is printed as
    `LAB {"i": <index>, "reply": <labReply>}` (CascadeLab 1.9.0, for `relational-fuzz`; replaces the critic
    script's string surgery on the prelude and the `LAB ` marker)."""
    lines = ["import Cascade.Ask", "import Cascade.Json", PRELUDE]
    for i, sp in enumerate(specs):
        n = f"{prefix}{i}"
        lines += _defs(sp, n)
        lines.append(f'#eval IO.println ("LAB " ++ (Json.mkObj [("i", {i}), ("reply", labReply '
                     f'(Cascade.askWith {n}Policy (.relational {n})))]).compress)')
    return "\n".join(lines) + "\n"


def lean_source(spec, name="labAsk", entry="askWith", kernel_check=None, trace=False):
    """Lean source asking the spec through N.  kernel_check: None or (outcome_lean, route_lean).

    trace=True additionally prints `LAB {"trace": …}`: first N's own setting validation
    (`validateRelational`); only if it passes, each registered route's exec (listed, extremal,
    implication, enumerated under the allowance) with answer or decline reason, in registry order.
    This exposes declines of routes tried before the answering one.  It is evaluation of N's exec
    functions, not a new route, and an exec output is never reported for an invalid input.
    (Contributed by the CL-01 T2 Lab-arm investigator; validation gate added after their own
    friction report showed an exec 'answer' on an ill-typed input.)"""
    allowance = int(spec.get("allowance", 16))
    lines = ["import Cascade.Ask", "import Cascade.Json", PRELUDE] + _defs(spec, name)
    if entry == "ask":
        if allowance != 16:
            raise ValueError("entry 'ask' uses AskPolicy.default (open-tuple allowance 16); use askWith for another allowance")
        lines.append(f'#eval IO.println ("LAB " ++ (labReply (Cascade.ask (.relational {name}))).compress)')
    elif entry == "askWith":
        lines.append(f'#eval IO.println ("LAB " ++ (labReply (Cascade.askWith {name}Policy (.relational {name}))).compress)')
    elif entry == "setting":
        lines.append(f'#eval IO.println ("LAB " ++ (Json.mkObj [("setting", "relational"), ("out", labOut RelationalRoute.label (Setting.relational.askWith ⟨{allowance}⟩ {name}))]).compress)')
    else:
        raise ValueError(entry)
    if trace:
        lines.insert(3, TRACE_PRELUDE)
        routes = (f'Json.arr #['
                  f'Json.mkObj [("route", "relational/listed"), ("out", labRouteOut (relationalListedExec {name}))], '
                  f'Json.mkObj [("route", "relational/extremal"), ("out", labRouteOut (relationalExtremalExec {name}))], '
                  f'Json.mkObj [("route", "relational/implication"), ("out", labRouteOut (relationalImplicationExec {name}))], '
                  f'Json.mkObj [("route", "relational/enumerated"), ("out", labRouteOut (relationalEnumeratedExec {allowance} {name}))]]')
        lines.append(f'#eval IO.println ("LAB " ++ (Json.mkObj [("trace", match validateRelational {name} with'
                     + '\n  | some d => Json.mkObj [("validation", labDecline d), ("routes", "not run: input invalid")]'
                     + f'\n  | none => Json.mkObj [("validation", "ok"), ("routes", {routes})])]).compress)')
    if kernel_check:
        lines += kernel_snippet(name, *kernel_check)
    return "\n".join(lines) + "\n"


def kernel_snippet(name, v, r):
    """Lean lines proving, for a RelationalAsk `name` and policy `namePolicy` already defined, that the
    reply is `answered v r` (decide +kernel on the setting reply — `Reply` has no DecidableEq) and hence
    that the semantic verdict of the declared family is `v` (N's `askWith_sound_relational`).  Reusable
    in hand-written files; with AskPolicy.default, `Cascade.ask (.relational name)` is the same reply."""
    # The dispatcher's reply under the same policy, decided in the kernel; then N's soundness
    # theorem turns it into a statement about the declared family (no Lab definitions involved).
    return [
            f"theorem {name}_out : AskSetting.relational.ask {name}Policy {name} = .answered ({v}) {r} := by decide +kernel",
            f"theorem {name}_answer : Cascade.askWith {name}Policy (.relational {name}) = .relational (.answered ({v}) {r}) :=",
            f"  congrArg Reply.relational {name}_out",
            f"theorem {name}_semantic : {name}.q.verdict {name}.family.denote = ({v}) :=",
            f"  (Cascade.askWith_sound_relational {name}_answer).symm",
            f'#print axioms {name}_semantic',
        ]


def verdict_lean(outcome, possible=()):
    """Lean `Verdict` term for kernel_check."""
    if outcome == "noAdmissible":
        return ".noAdmissible"
    if outcome == "determined":
        return f".determined .{possible[0]}"
    flags = ["true" if a in possible else "false" for a in ("yes", "no", "inapplicable")]
    return f".underdetermined ⟨{', '.join(flags)}⟩"


ROUTE_LEAN = {"relational/listed": ".listed", "relational/extremal": ".extremal",
              "relational/implication": ".implication", "relational/enumerated": ".enumerated"}
