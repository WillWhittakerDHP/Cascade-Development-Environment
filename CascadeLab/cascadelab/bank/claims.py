"""What a claim is about (CascadeLab 1.20.0): comparing the `claim_record`s of draws, cases and applications.

A `claim_record` is a research card's id, or a Lean declaration at the statement digest it had when cited, written
`Cascade.Some.name@<32 hex digits>`. It is never rewritten: names move, so two references are compared when they are
read, through a resolver the caller installs with `use` (the bank service installs the corpus's shared resolver). A
reference is followed to another name by its definition-closure digest, which an application keeps beside it.

`may_be_same` is what exposure and eligibility ask. It is False only when the two are settled to be different
mathematics. A reused or ambiguous name, a declaration the resolver cannot follow, a missing resolver, and a card
beside a declaration are all unsettled, and an unsettled match never makes an exposed family independent.
"""
import re

DECLARATION = re.compile(r"^(?P<name>[^\s@{},*]{1,300})@(?P<digest>[0-9a-f]{32})$")
MAX = 340
_resolver = None
_closures = {}
_cards = {}


def use(resolver, closures=None):
    """Install the resolver: an object with `same(a, b)` -> True, False or None, and `resolve(name, digests=...)`.
    None removes it. `closures`: reference -> the closure digest it was cited at, where that is recorded."""
    global _resolver, _closures
    _resolver, _closures = resolver, closures or {}


def cards(ids):
    """`ids` are ids one research card has had (a dated id before its key): compare them as one."""
    ids = [i for i in ids if isinstance(i, str)]
    for i in ids:
        _cards.setdefault(i, set()).update(ids)


def parse(ref, closure=None):
    """The cited declaration, or None for a research card's id. `closure`: the closure digest this citation of it keeps."""
    m = DECLARATION.match(ref) if isinstance(ref, str) else None
    closure = closure or _closures.get(ref) if m else None
    return {"name": m["name"], "digests": [m["digest"], *([closure] if closure else [])]} if m else None


def may_be_same(a, b):
    if not a or not b:
        return False                       # no claim named: nothing to compare (the draw says so)
    if a == b or b in _cards.get(a, ()):
        return True
    x, y = parse(a), parse(b)
    if x is None and y is None:
        return False                       # two cards
    if x is None or y is None or _resolver is None:
        return True
    return _resolver.same(x, y) is not False


def now(ref, closure=None):
    """What a cited declaration is now, for display; None for a card."""
    x = parse(ref, closure)
    if x is None:
        return None
    if _resolver is None:
        return {"status": "unresolved", "why": "no resolver is installed"}
    r = _resolver.resolve(x["name"], digests=x["digests"])
    return {k: v for k, v in r.items() if k != "asked"}
