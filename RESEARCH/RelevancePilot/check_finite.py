from itertools import product

# Rows are profiles of kinds, columns are retained tests. The mask for T is bitwise OR.
checked = 0
for rows in product(range(8), repeat=3):
    signatures = [0] * 8
    for T in range(8):
        for k in range(3):
            if T & (1 << k):
                signatures[T] |= rows[k]
    reachable = set(signatures)
    for B in range(8):
        compatible = [row for row in rows if (row | B) == B]
        greatest = 0
        for row in compatible:
            greatest |= row
        assert (B in reachable) == (greatest == B)
        assert (B in signatures[1:]) == (bool(compatible) and greatest == B)
    for target in range(8):
        values = {}
        for T, view in enumerate(signatures):
            values.setdefault(view, set()).add(bool(T & target))
        decodable = all(len(v) == 1 for v in values.values())
        negative_union = signatures[7 ^ target]
        cover = all(rows[k] & ~negative_union for k in range(3) if target & (1 << k))
        assert decodable == cover
        checked += 1
print(f"{checked} incidence/target pairs; absence, presence and decodability agree.")
