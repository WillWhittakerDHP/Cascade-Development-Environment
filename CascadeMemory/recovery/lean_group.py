"""Provisional object groups for the recovery map (CE-35): cards whose cited Lean speaks of the same definitions.

The method is CE-25 Stage I's (`structure.py`, `compare.py`), restated without third-party code so that it runs
anywhere and gives the same answer every time: a card is a vector over the definitions its cited statements use
(weight 1, and ½ for the definitions those definitions' signatures use), weighted by inverse document frequency;
cards are joined to their 8 nearest neighbours by cosine similarity (≥ 0.15); the graph is partitioned by the
Louvain method with a fixed order derived from one seed. One setting, as in Stage I: a group is a lead on where an
account's boundary might run, never a finding that it runs there.
"""
import hashlib
import math

K_NEAREST = 8
MIN_SIMILARITY = 0.15
MAX_POSTING = 300           # a definition used by more cards than this joins nothing (it is everywhere)
STRADDLE_SHARE = 0.35       # a card with this share of its neighbour weight in one other group straddles


def idf(doc_freq, n_docs):
    return {o: round(math.log((n_docs + 1) / (c + 1)), 6) for o, c in doc_freq.items()}


def vectors(card_objects, weights):
    """{card: {object: weight}} → the same, idf-weighted, without empty vectors."""
    out = {}
    for card in sorted(card_objects):
        v = {o: round(w * weights.get(o, 0.0), 6) for o, w in sorted(card_objects[card].items())}
        v = {o: w for o, w in v.items() if w > 0}
        if v:
            out[card] = v
    return out


def similarities(V):
    norms = {c: math.sqrt(sum(w * w for w in v.values())) for c, v in V.items()}
    posting = {}
    for c in sorted(V):
        for o, w in V[c].items():
            posting.setdefault(o, []).append((c, w))
    sim = {}
    for c in sorted(V):
        acc = {}
        for o, w in sorted(V[c].items()):
            if len(posting[o]) > MAX_POSTING:
                continue
            for d, w2 in posting[o]:
                if d != c:
                    acc[d] = acc.get(d, 0.0) + w * w2
        sim[c] = {d: round(s / (norms[c] * norms[d]), 6) for d, s in acc.items()}
    return sim


def knn_graph(sim):
    adj = {c: {} for c in sim}
    for c in sorted(sim):
        for d, s in sorted(sim[c].items(), key=lambda x: (-x[1], x[0]))[:K_NEAREST]:
            if s >= MIN_SIMILARITY:
                w = max(adj[c].get(d, 0.0), s)
                adj[c][d] = w
                adj[d][c] = w
    return adj


def _order(nodes, seed):
    return sorted(nodes, key=lambda n: hashlib.sha256(f"{seed}:{n}".encode()).hexdigest())


def _one_level(graph, seed):
    degree = {u: sum(nb.values()) for u, nb in graph.items()}
    m2 = sum(degree.values())
    com = {u: u for u in graph}
    total = dict(degree)
    if m2 <= 0:
        return com, False
    improved, moved = False, True
    order = _order(graph, seed)
    while moved:
        moved = False
        for u in order:
            cu = com[u]
            k_in = {}
            for v, w in graph[u].items():
                if v != u:
                    k_in[com[v]] = k_in.get(com[v], 0.0) + w
            total[cu] -= degree[u]
            best, best_gain = cu, k_in.get(cu, 0.0) - total[cu] * degree[u] / m2
            for c in sorted(k_in):
                gain = k_in[c] - total[c] * degree[u] / m2
                if gain > best_gain + 1e-9:
                    best, best_gain = c, gain
            total[best] += degree[u]
            if best != cu:
                com[u] = best
                moved = improved = True
    return com, improved


def louvain(adj, seed=42):
    """Communities of a weighted graph {u: {v: w}}, each a sorted list; largest first, then by first member."""
    graph = {u: dict(nb) for u, nb in adj.items()}
    members = {u: [u] for u in graph}
    while True:
        com, improved = _one_level(graph, seed)
        if not improved:
            break
        merged, renamed = {}, {}
        for u in sorted(com):
            merged.setdefault(com[u], []).extend(members[u])
        for c, ms in merged.items():
            renamed[c] = min(ms)
        new = {renamed[c]: {} for c in merged}
        for u in sorted(graph):
            cu = renamed[com[u]]
            for v, w in sorted(graph[u].items()):
                cv = renamed[com[v]]
                new[cu][cv] = new[cu].get(cv, 0.0) + w
        graph, members = new, {renamed[c]: ms for c, ms in merged.items()}
    return sorted((sorted(ms) for ms in members.values()), key=lambda ms: (-len(ms), ms[0]))


def groups(card_objects, doc_freq, n_docs, seed=42):
    """→ (groups, V, adj): groups is a list of {cards, anchors[(object, weight)], straddlers{card: (group index,
    share)}}; a card with no usable object is in no group (the caller counts it)."""
    V = vectors(card_objects, idf(doc_freq, n_docs))
    adj = knn_graph(similarities(V))
    parts = louvain(adj, seed)
    of = {c: i for i, ms in enumerate(parts) for c in ms}
    out = []
    for i, ms in enumerate(parts):
        mass = {}
        for c in ms:
            for o, w in V[c].items():
                mass[o] = mass.get(o, 0.0) + w
        anchors = sorted(mass.items(), key=lambda x: (-round(x[1], 6), x[0]))[:5]
        straddle = {}
        for c in ms:
            by = {}
            for d, w in adj[c].items():
                by[of[d]] = by.get(of[d], 0.0) + w
            tot = sum(by.values())
            other = sorted(((w, g) for g, w in by.items() if g != i), key=lambda x: (-x[0], x[1]))
            if tot > 0 and other and other[0][0] / tot >= STRADDLE_SHARE:
                straddle[c] = (other[0][1], round(other[0][0] / tot, 3))
        out.append({"cards": ms, "anchors": [(o, round(w, 4)) for o, w in anchors], "straddlers": straddle})
    return out, V, adj
