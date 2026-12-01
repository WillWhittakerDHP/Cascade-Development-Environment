/- Negative control for `scripts/check_books.py` rule B5 (outside every library target): a would-be technical
   module, carrying no book tag, that reaches the route contract (and an organization module) must be rejected:
   `python3 -I scripts/check_books.py .lake/graph.tsv --source controls/NegUntaggedRoute.lean --layer technical`
   fails. -/
import Cascade.Answer.Contract
import Cascade.Org
