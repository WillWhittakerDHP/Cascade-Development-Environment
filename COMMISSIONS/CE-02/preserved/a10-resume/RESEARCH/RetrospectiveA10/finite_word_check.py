from collections import Counter
from itertools import product

alphabets = ["ab", "bc", "ca"]
def words(alphabet, max_length):
    return ["".join(w) for length in range(max_length + 1) for w in product(alphabet, repeat=length)]

def canonical_cycle_test(local):
    counts = {}
    vertices = set()
    edges = set()
    for alpha, word in zip(alphabets, local):
        local_counts = Counter(word)
        for char in alpha:
            if counts.setdefault(char, local_counts[char]) != local_counts[char]:
                return "count"
        seen = Counter()
        previous = None
        for char in word:
            seen[char] += 1
            current = (char, seen[char])
            vertices.add(current)
            if previous is not None:
                edges.add((previous, current))
            previous = current
    while vertices:
        ready = {v for v in vertices if all(dst != v for _, dst in edges)}
        if not ready:
            return "cycle"
        vertices -= ready
        edges = {(src,dst) for src,dst in edges if src not in ready}
    return "join"

def project(w):
    return tuple("".join(c for c in w if c in a) for a in alphabets)

# Every global letter is seen in precisely two components: 2|w|=sum |w_i|<=6.
brute = {project(w) for w in words("abc", 3)}
results = Counter()
for local in product(*(words(a, 2) for a in alphabets)):
    verdict = canonical_cycle_test(local)
    assert (verdict == "join") == (local in brute), local
    results[verdict] += 1
print("cases", sum(results.values()), "statuses", sorted(results.items()))
