# Measurements of `Cascade.ask`

A measurement package beside the library: it imports the built library from `../LEAN` and changes
nothing in it.  `Bench.lean`, `Bench2.lean` and `Bench4.lean` generate inputs deterministically from a
row's parameters (families of descriptions and organizations: fans, coupled chains, cycles, trees,
cliques, flat and partitioned organizations, `which` questions) and time the whole `Cascade.ask`, the
strict policy and the relevance closure; `Bench6.lean` asks the joint questions of the supply analysis.

```sh
cd LEAN && lake build && cd ../BENCH
lake build bench bench2 bench4 bench6
python3 -I run.py results/measurements.jsonl      # appends; one process per row, 120 s timeout
python3 -I tabulate.py results/measurements.jsonl > results/MEASUREMENTS.md
```

`results/` holds the measurements quoted in `BOOK/technical/09_limits_and_open_questions.md` (`measurements.jsonl`,
tabulated in `MEASUREMENTS.md`) and an earlier run of the same timed programs, before the `wide 4 50`–`400` rows were added (`measurements_earlier.jsonl`): 2 cores, one
process per row under a 5 GB address-space cap.  Times are observations on these inputs and this
machine, not bounds.  `bench6` reports a per-call median that the compiler may make meaningless (the
pure call can be evaluated once outside the loop); only its whole-process wall time is quoted.

## Validation

`BenchValid.lean` (`benchvalid FAMILY N PATH`) times input validation on generated organizations: the
core's `Cascade.Input.checkWF`, the counted check `Combined.Public.wfC` with its derived count and its
stage counts, validation once and reuse (`orgOKC` once, `declOKC` per question), and, for comparison, a
fixed-round table check (`n` height rounds and `n` bitmap rounds) reproduced from its definitions.  The
families are listed in the file's header; a name ending in `shuf` renumbers the blobs so that the
organization is in no index order.

```sh
cd LEAN && lake build Combined.Public && cd ../BENCH
lake build benchvalid
python3 -I run_valid.py results/validation.jsonl          # one process per row, 120 s timeout, 5 GB cap
python3 -I tabulate_valid.py results/validation.jsonl > results/VALIDATION.md
```
