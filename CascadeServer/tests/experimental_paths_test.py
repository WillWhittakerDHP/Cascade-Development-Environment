"""Which research paths experimental-source reads admit (issue #261).
    python3 CascadeServer/tests/experimental_paths_test.py"""
import importlib.util, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import inspect as I  # noqa: E402

ok = {"COMMISSIONS/RR-13/Ch9Relations.lean", "COMMISSIONS/B3-A07/attribution/Attribution.lean",
      "CascadeMemory/Answer/A.lean", "RECEIPTS/verify/Lead.lean.json", "RECOVERIES/B1-A03/Lead.lean", "RECOVERIES/RR-13/x.lean",
      "Research/RR13/ShrinkComplete.lean", "Research/B1A06/ScopeConverse.lean", "CriticRR13/Ch10.lean",
      "Critic/Probes.lean", "FormalRR13/A.lean", "Lead.lean", "COMMISSIONS/RR-13/check.py",
      "Research/SQL/halves/exp.json", "Research/SQL/halves/results/run.json", "Research/SQL/halves/q.sql",
      "Research/SQL/halves/code.py"}
no = {"RESEARCH/records/R-20261201-example.md", "RESEARCH/gen9-recovery/records/A/G9R-A-09-example.md",
      "COMMISSIONS/B1-A03/README.md", "COMMISSIONS/B1-A03/REVIEW.md", "CascadeMemory/README.md", "RECEIPTS/notes.md",
      "CascadeMemory/recovery/X.lean", "ledger/state.lean", "COMMISSIONS/RR-13/INPUTS/case.lean", "Research/CASE_BANK/x.lean", "README.md",
      "sources/BookIII/x.lean", "Research/.hidden/x.lean", "COMMISSIONS/notacommission/x.lean",
      "Research/RR13/notes.md", "CascadeServer/x.py", "RECOVERIES/B1-A03/ledger/x.lean",
      "RESEARCH/records/x.lean", "RESEARCH/records/sub/x.md", "RESEARCH/library/x.md", "RESEARCH/gen9-recovery/x.md",
      "RESEARCH/gen9-recovery/records/INPUTS/x.md", "RESEARCH/records/.x.md", "RESEARCH/register-recovery/x.md",
      "Research/SQL/x.json", "Research/RR13/x.json", "Research/SQL/h/db.sqlite", "Research/SQL/INPUTS/x.json"}
bad = [p for p in ok if not I.allowed_experimental_file(p)] + [p for p in no if I.allowed_experimental_file(p)]
print("\n".join(f"FAIL {p}" for p in bad) or "PASS research paths admitted; protected and non-research paths refused")
sys.exit(1 if bad else 0)
