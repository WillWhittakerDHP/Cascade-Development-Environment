"""e2e `probe` step: the python_script sandbox's libraries (deploy step 20), run as a research job would.
numpy, sympy and networkx (CE-02 step 8); hypothesis and z3 (CE-18 item 5): one shrinking property test and one
finite solver query. Prints one JSON line."""
import json, numpy, sympy, networkx, hypothesis, z3
from hypothesis import find, given, settings, strategies as st

S = settings(database=None, derandomize=True)       # no .hypothesis/ example database in the workspace
# Shrinking: the least list whose sorted form has adjacent equal entries.
shrunk = find(st.lists(st.integers(0, 3)), lambda xs: any(a == b for a, b in zip(sorted(xs), sorted(xs)[1:])), settings=S)


@settings(database=None, derandomize=True, max_examples=200)
@given(st.lists(st.integers()))
def reverse_twice(xs):
    assert list(reversed(list(reversed(xs)))) == xs


reverse_twice()


def colour_c5(k):
    """Is the 5-cycle k-colourable? A witness if so."""
    c = [z3.Int(f"c{i}") for i in range(5)]
    s = z3.Solver()
    s.add([z3.And(0 <= x, x < k) for x in c] + [c[i] != c[(i + 1) % 5] for i in range(5)])
    r = s.check()
    return str(r), ([s.model()[x].as_long() for x in c] if r == z3.sat else None)


print(json.dumps({"versions": {"numpy": numpy.__version__, "sympy": sympy.__version__, "networkx": networkx.__version__,
                               "hypothesis": hypothesis.__version__, "z3": z3.get_version_string()},
                  "shrunk": shrunk, "c5_3": colour_c5(3), "c5_2": colour_c5(2)}))
