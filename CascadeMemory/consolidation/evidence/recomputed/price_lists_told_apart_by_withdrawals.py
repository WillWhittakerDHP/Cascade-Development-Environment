"""States of the withdrawal-only record on the example Cascade.Answer.Field.Repricing.DoubleWithdrawal.account
(costs 2, w0+w1+w2, w0+w1+w3; three answers).  Prices matter only through min(w,3) (DoubleWithdrawal.equiv_iff),
so 4^4 = 256 price lists represent all.  For h = 0..4: classes of price lists with the same field after every
withdrawal of at most h reports (withdraw = price 0)."""
from itertools import product, combinations
def field(w):
    k = (2, w[0]+w[1]+w[2], w[0]+w[1]+w[3]); m = min(k)
    return frozenset(i for i in range(3) if k[i] == m)
W = list(product(range(4), repeat=4))
print("overwrite classes", len(W))
for h in range(5):
    subs = [s for r in range(h+1) for s in combinations(range(4), r)]
    print("withdrawals of at most", h, ":", len({tuple(field([0 if i in s else x for i, x in enumerate(w)]) for s in subs) for w in W}))
