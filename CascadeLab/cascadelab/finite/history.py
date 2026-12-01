"""Finite labelled, deterministic, possibly partial update systems; logs, keys and observations.

Generic bounded instruments, not Book III semantics.  A *system* is a list of states and, for each
label, a partial map state → state (None = disabled).  A *key* is a map state → observation key.
What counts as an observation of a run is a parameter (`obs`):

  "trace"       whether each successive label was enabled (the run stops at the first disabled one)
  "final_key"   the key of the final state (with the trace)
  "each_key"    the key after every step (with the trace)

Two independently organized decision methods for "do states a and b give the same observations on
every finite word?":
  words_agree   explicit enumeration of all words up to length L (transparent; bounded)
  pairs_agree   breadth-first exploration of the product of state pairs (exact for all finite words
                on finite systems; returns a shortest distinguishing word as witness)
and a third, structural test for whole-key preservation:
  key_update_exists   does each label induce a well-defined partial update on keys
                      (the one-step descent test of the recovered transport probe, generalized)
Relations among them are *not* assumed: `cross_check` runs them side by side and reports any
disagreement with witnesses.  For words of length ≤ |S|² the enumeration is complete for pairs
(a standard product-reachability bound); that is a proof obligation stated here, not a theorem
checked by the Lab.
"""
import itertools
import random
from collections import deque

OBS = ("trace", "final_key", "each_key")


class System:
    def __init__(self, n_states, moves, labels=None):
        self.n = n_states
        self.moves = [tuple(m) for m in moves]          # moves[label][state] -> state | None
        self.labels = labels or [f"l{i}" for i in range(len(moves))]

    def step(self, s, a):
        return None if s is None else self.moves[a][s]

    def to_json(self):
        return {"n_states": self.n, "moves": [list(m) for m in self.moves], "labels": self.labels}

    @staticmethod
    def from_json(j):
        validate_system(j)
        return System(j["n_states"], j["moves"], j.get("labels"))


class SystemError_(ValueError):
    """Invalid system or key map (CL-02 critique I6): never evaluated as some other system."""


def _nat(x):
    return isinstance(x, int) and not isinstance(x, bool) and x >= 0


def validate_system(j, keys=None):
    if not isinstance(j, dict) or not _nat(j.get("n_states")):
        raise SystemError_("n_states must be a natural number")
    n, mv = j["n_states"], j.get("moves")
    if not isinstance(mv, list) or not all(isinstance(m, list) and len(m) == n for m in mv):
        raise SystemError_("moves must be a list of per-label lists of length n_states")
    for a, m in enumerate(mv):
        for s, t in enumerate(m):
            if t is not None and not (_nat(t) and t < n):
                raise SystemError_(f"moves[{a}][{s}] = {t!r}: target must be null or a natural < n_states")
    if keys is not None and (not isinstance(keys, list) or len(keys) != n):
        raise SystemError_("keys must be a list of length n_states")


def observe(sys_, keys, s, word, obs):
    """Observation sequence of running `word` from `s`."""
    out = []
    if obs == "each_key":
        out.append(("k", keys[s]))
    for a in word:
        t = sys_.step(s, a)
        if t is None:
            out.append(("disabled", a))
            return tuple(out)
        out.append(("ok", a))
        s = t
        if obs == "each_key":
            out.append(("k", keys[s]))
    if obs == "final_key":
        out.append(("k", keys[s]))
    return tuple(out)


def words(n_labels, max_len):
    for L in range(max_len + 1):
        yield from itertools.product(range(n_labels), repeat=L)


def words_agree(sys_, keys, a, b, obs, max_len):
    for w in words(len(sys_.moves), max_len):
        if observe(sys_, keys, a, w, obs) != observe(sys_, keys, b, w, obs):
            return False, list(w)
    return True, None


def pairs_agree(sys_, keys, a, b, obs):
    """Product exploration; returns (agree, shortest distinguishing word or None)."""
    def local_diff(x, y):
        if obs in ("final_key", "each_key") and keys[x] != keys[y]:
            return True
        return False
    start = (a, b)
    parent = {start: None}
    q = deque([start])
    while q:
        x, y = q.popleft()
        if local_diff(x, y):
            return False, _path(parent, (x, y))
        for lab in range(len(sys_.moves)):
            u, v = sys_.moves[lab][x], sys_.moves[lab][y]
            if (u is None) != (v is None):
                return False, _path(parent, (x, y)) + [lab]
            if u is not None and (u, v) not in parent:
                parent[(u, v)] = ((x, y), lab)
                q.append((u, v))
    return True, None


def _path(parent, node):
    w = []
    while parent[node] is not None:
        node, lab = parent[node]
        w.append(lab)
    return list(reversed(w))


def key_classes_agree(sys_, keys, obs, method="pairs", max_len=None, group=None):
    """Do all pairs of states with equal keys give equal observations on every word?

    `group` (0.1.1): optional separate grouping map state -> class.  When given, pairs are formed
    from states with equal `group` and observed through `keys`; this is the question "does the
    supplied key `group` preserve the observation `keys` (enabledness + key of the current state)?"
    Default None keeps 0.1.0 behaviour (group = keys)."""
    grp = keys if group is None else group
    for a in range(sys_.n):
        for b in range(a + 1, sys_.n):
            if grp[a] != grp[b]:
                continue
            if method == "pairs":
                ok, w = pairs_agree(sys_, keys, a, b, obs)
            else:
                ok, w = words_agree(sys_, keys, a, b, obs, max_len if max_len is not None else sys_.n ** 2)
            if not ok:
                return False, {"states": [a, b], "word": w}
    return True, None


def coarsest_partition(sys_, keys):
    """(0.1.1) Coarsest partition of states refining `keys` such that equivalent states have the
    same enabled labels and equivalent successors (Moore partition refinement; no word enumeration).
    Returns (blocks, rounds) with blocks as sorted lists of states and `rounds` the number of
    refinement rounds until no block split (round 0 = the partition by `keys`)."""
    cls = {s: keys[s] for s in range(sys_.n)}
    rounds = 0
    while True:
        ids = {}
        sig = {}
        for s in range(sys_.n):
            t = (cls[s],) + tuple(None if m[s] is None else ("ok", cls[m[s]]) for m in sys_.moves)
            sig[s] = ids.setdefault(t, len(ids))
        if len(set(sig.values())) == len(set(cls.values())):
            break
        cls = sig
        rounds += 1
    blocks = {}
    for s in range(sys_.n):
        blocks.setdefault(cls[s], []).append(s)
    return sorted(blocks.values()), rounds


def key_update_exists(sys_, keys):
    """Each label induces a well-defined partial map on keys (enabledness included)."""
    for lab, m in enumerate(sys_.moves):
        upd = {}
        for s in range(sys_.n):
            ans = None if m[s] is None else keys[m[s]]
            if keys[s] in upd and upd[keys[s]] != ans:
                return False, {"label": lab, "key": keys[s]}
            upd[keys[s]] = ans
    return True, None


def consistent_states(sys_, keys, init, word, record, obs):
    """States reachable from `init` whose run of `word` produced exactly `record`; with final states."""
    out = []
    for s in init:
        if observe(sys_, keys, s, word, obs) == tuple(record):
            t = s
            for a in word:
                t = sys_.step(t, a)
                if t is None:
                    break
            out.append({"start": s, "end": t})
    return out


def random_system(seed, n_states, n_labels, p_disabled=0.2, n_keys=2):
    rng = random.Random(seed)
    moves = [[None if rng.random() < p_disabled else rng.randrange(n_states) for _ in range(n_states)]
             for _ in range(n_labels)]
    keys = [rng.randrange(n_keys) for _ in range(n_states)]
    return System(n_states, moves), keys


def cross_check(sys_, keys, obs, max_len=None, word_cap=200_000):
    """Run the methods side by side; report agreement and any witness disagreement."""
    p_ok, p_w = key_classes_agree(sys_, keys, obs, "pairs")
    L = max_len if max_len is not None else sys_.n ** 2
    k = max(1, len(sys_.moves))
    while L > 0 and (k ** (L + 1)) > word_cap:      # keep enumeration bounded; say so
        L -= 1
    w_ok, w_w = key_classes_agree(sys_, keys, obs, "words", L)
    res = {"obs": obs, "pairs": [p_ok, p_w], "words": [w_ok, w_w], "word_bound": L,
           "word_bound_complete": L >= sys_.n ** 2,
           "note": None if L >= sys_.n ** 2 else "word enumeration truncated below |S|^2: its 'agree' is bounded evidence only"}
    if obs == "final_key":
        d_ok, d_w = key_update_exists(sys_, keys)
        res["descent"] = [d_ok, d_w]
    complete = L >= sys_.n ** 2
    same = (p_ok == w_ok) and (obs != "final_key" or p_ok == res["descent"][0])
    if same:
        res["agree"], res["status"] = True, "agree" if complete else "agree (word method bounded)"
    elif not complete and p_ok is False and w_ok is True:
        # the word method stopped below the bound where the pair method's witness lives: a cap, not a disagreement
        res["agree"], res["status"] = None, "not_compared (word enumeration truncated below the pair witness)"
    else:
        res["agree"], res["status"] = False, "disagree"
    return res


def listed_spec_from_runs(runs, n_states, question_state, time_len):
    """Encode candidate runs as an N relational *listed* family (one table per run).

    Signature: sort 0 = time points 0..time_len, sort 1 = states; relation 0 `At(t, s)` of arity
    [0, 1]; constants c_t = time t (t ≤ time_len), constant time_len+1+s = state s.  Question: is the
    final state `question_state`?  Equivalence hypothesis (stated, not proved): the family of tables
    corresponds one-to-one with the given runs, each table holding exactly At(t, run[t]).
    """
    const_sort = {t: 0 for t in range(time_len + 1)}
    const = {t: t for t in range(time_len + 1)}
    for s in range(n_states):
        const_sort[time_len + 1 + s] = 1
        const[time_len + 1 + s] = 100 + s
    dom = {0: list(range(time_len + 1)), 1: [100 + s for s in range(n_states)]}
    tables = []
    for run in runs:
        holds = {0: [[t, 100 + st] for t, st in enumerate(run)]}
        tables.append({"dom": dom, "const": const, "holds": holds})
    body = ["rel", 0, [{"c": time_len}, {"c": time_len + 1 + question_state}]]
    return {"arity": {0: [0, 1]}, "const_sort": const_sort,
            "family": {"listed": {"tables": tables, "constraints": []}},
            "question": {"presup": "tt", "body": body}}
