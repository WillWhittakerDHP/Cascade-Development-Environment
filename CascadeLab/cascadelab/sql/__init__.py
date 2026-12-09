"""`cascadelab sql`: SQL experiments over finite situations (CE-12).

An experiment (`CASCADELAB-SQL-1`, a JSON file under Research/SQL/<name>/) declares a finite situation, database
realizations of it, steps that change it, observations at checkpoints, comparisons and interpretations. Running it
executes every realization in SQLite and keeps every raw result; comparisons are made only through the structure,
cell equality and interpretations the file names. See `core.py` for the format and `COMMISSIONS/CE-12/BRIEF.md`
for the contract.

    from cascadelab.sql import core, explore
    result = core.run_path("Research/SQL/x/exp.json")
"""
