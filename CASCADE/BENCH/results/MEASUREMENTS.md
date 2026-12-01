# Whole-`ask` measurements

Run 2026-11-30T14:46:56Z → 2026-11-30T14:50:06Z, 2 CPUs, x86_64.  One process per row under a 5 GB address-space cap and a 120 s timeout.  Times are the harness's own (median of its samples, or total over its repetitions divided by the repetitions), in milliseconds; `process` rows are whole-process wall seconds.  Observations, not bounds.

| harness row | path | result | time |
|---|---|---|---|
| `bench fan 16 16` | ask[default] | underdet(y,n) by polarOneDescription | 0.00595 ms |
| `bench fan 16 16` | ask[strict] | underdet(y,n) by polarOneDescription | 0.0083 ms |
| `bench fan 16 16` | closure(unbudgeted) | verdict (underdet(y,n)) | 0.659 ms |
| `bench fan 16 16` | process | rc 0 | 0.07 s |
| `bench fan 256 256` | ask[default] | underdet(y,n) by polarOneDescription | 0.0599 ms |
| `bench fan 256 256` | ask[strict] | underdet(y,n) by polarOneDescription | 0.0436 ms |
| `bench fan 256 256` | closure(unbudgeted) | verdict (underdet(y,n)) | 763 ms |
| `bench fan 256 256` | process | rc 0 | 0.86 s |
| `bench coupled 64 64` | ask[default] | underdet(y,n) by polarClosure | 3.59 ms |
| `bench coupled 64 64` | ask[strict] | underdet(y,n) by polarClosure | 4.07 ms |
| `bench coupled 64 64` | closure(unbudgeted) | verdict (underdet(y,n)) | 24.1 ms |
| `bench coupled 64 64` | process | rc 0 | 0.33 s |
| `bench coupled 256 256` | ask[default] | underdet(y,n) by polarClosure | 1.3e+03 ms |
| `bench coupled 256 256` | ask[strict] | underdet(y,n) by polarClosure | 167 ms |
| `bench coupled 256 256` | closure(unbudgeted) | verdict (underdet(y,n)) | 1.14e+03 ms |
| `bench coupled 256 256` | process | rc 0 | 8.93 s |
| `bench attr 8 8` | ask[default] | underdet(y,n) by polarClosure | 4.79 ms |
| `bench attr 8 8` | ask[strict] | underdet(y,n) by polarClosure | 4.78 ms |
| `bench attr 8 8` | closure(unbudgeted) | verdict (underdet(y,n)) | 24.3 ms |
| `bench attr 8 8` | process | rc 0 | 0.37 s |
| `bench attr 12 12` | ask[default] | underdet(y,n) by polarClosure | 1.62e+03 ms |
| `bench attr 12 12` | ask[strict] | underdet(y,n) by polarClosure | 1.61e+03 ms |
| `bench attr 12 12` | closure(unbudgeted) | verdict (underdet(y,n)) | 1.51e+03 ms |
| `bench attr 12 12` | process | rc 0 | 8.08 s |
| `bench attrref 6 6` | reference(unbudgeted) | verdict (underdet(y,n)) | 163 ms |
| `bench attrref 6 6` | process | rc 0 | 0.21 s |
| `bench chain 800 3` | ask[default] | underdet(y,n) by polarClosure | 5.33 ms |
| `bench chain 800 3` | ask[strict] | underdet(y,n) by polarClosure | 4.24 ms |
| `bench chain 800 3` | closure(unbudgeted) | verdict (underdet(y,n)) | 63.3 ms |
| `bench chain 800 3` | process | rc 0 | 0.4 s |
| `bench cycle 800 3` | ask[default] | underdet(y,n) by polarClosure | 5.01 ms |
| `bench cycle 800 3` | ask[strict] | underdet(y,n) by polarClosure | 4.9 ms |
| `bench cycle 800 3` | closure(unbudgeted) | verdict (underdet(y,n)) | 71.4 ms |
| `bench cycle 800 3` | process | rc 0 | 0.42 s |
| `bench treedfs 127 3` | ask[default] | underdet(y,n) by polarClosure | 2.07 ms |
| `bench treedfs 127 3` | ask[strict] | underdet(y,n) by polarClosure | 2.22 ms |
| `bench treedfs 127 3` | closure(unbudgeted) | verdict (underdet(y,n)) | 9.54 ms |
| `bench treedfs 127 3` | process | rc 0 | 0.19 s |
| `bench clique 8 8` | ask[default] | underdet(y,n) by polarClosure | 1.11e+03 ms |
| `bench clique 8 8` | ask[strict] | underdet(y,n) by polarClosure | 1.1e+03 ms |
| `bench clique 8 8` | closure(unbudgeted) | verdict (underdet(y,n)) | 1.2e+03 ms |
| `bench clique 8 8` | process | rc 0 | 5.73 s |
| `bench clique 9 8` | ask[default] | noAdmissible by polarClosure | 1.94e+03 ms |
| `bench clique 9 8` | ask[strict] | noAdmissible by polarClosure | 1.73e+03 ms |
| `bench clique 9 8` | closure(unbudgeted) | verdict (noAdmissible) | 1.77e+03 ms |
| `bench clique 9 8` | process | rc 0 | 9.02 s |
| `bench wide 4 50` | validation |  | 0.0289 ms |
| `bench wide 4 50` | validation: table-based check `wfC` |  | 26.1 ms |
| `bench wide 4 50` | ask[default] | underdet(y,n) by polarOneDescription | 0.0103 ms |
| `bench wide 4 50` | process | rc 0 | 0.18 s |
| `bench wide 4 100` | validation |  | 0.039 ms |
| `bench wide 4 100` | validation: table-based check `wfC` |  | 151 ms |
| `bench wide 4 100` | ask[default] | underdet(y,n) by polarOneDescription | 0.0166 ms |
| `bench wide 4 100` | process | rc 0 | 0.85 s |
| `bench wide 4 200` | validation |  | 0.0826 ms |
| `bench wide 4 200` | validation: table-based check `wfC` |  | 1.11e+03 ms |
| `bench wide 4 200` | ask[default] | underdet(y,n) by polarOneDescription | 0.0236 ms |
| `bench wide 4 200` | process | rc 0 | 1.17 s |
| `bench wide 4 400` | validation |  | 0.219 ms |
| `bench wide 4 400` | validation: table-based check `wfC` |  | 7.97e+03 ms |
| `bench wide 4 400` | ask[default] | underdet(y,n) by polarOneDescription | 0.049 ms |
| `bench wide 4 400` | process | rc 0 | 8.02 s |
| `bench wide 4 1600` | process | rc timeout | 120.1 s |
| `bench which 10 10` | ask[default] | which[10] yes-possible=10 by whichStatus | 0.23 ms |
| `bench which 10 10` | process | rc 0 | 0.06 s |
| `bench4 part 800 0` | checks | True | 64.6 ms |
| `bench4 part 800 0` | ask[default] | underdet(y,n) by polarOneDescription | 77.5 ms |
| `bench4 part 800 0` | ask[default,q2] | underdet(y,n) by polarMentioned | 167 ms |
| `bench4 part 800 0` | process | rc 0 | 3.62 s |
| `bench4 part 3200 0` | checks | True | 1.55e+03 ms |
| `bench4 part 3200 0` | ask[default] | underdet(y,n) by polarOneDescription | 1.06e+03 ms |
| `bench4 part 3200 0` | ask[default,q2] | underdet(y,n) by polarMentioned | 2.04e+03 ms |
| `bench4 part 3200 0` | process | rc 0 | 11.2 s |
| `bench4 partsame 3200 0` | checks | True | 1.37 ms |
| `bench4 partsame 3200 0` | ask[default] | underdet(y,n) by polarOneDescription | 2.23 ms |
| `bench4 partsame 3200 0` | ask[default,q2] | underdet(y,n) by polarMentioned | 4.45 ms |
| `bench4 partsame 3200 0` | process | rc 0 | 0.15 s |
| `bench4 deep 3200 0` | checks | True | 1.23 ms |
| `bench4 deep 3200 0` | ask[default] | underdet(y,n) by polarOneDescription | 52.8 ms |
| `bench4 deep 3200 0` | ask[default,q2] | underdet(y,n) by polarMentioned | 3.32 ms |
| `bench4 deep 3200 0` | process | rc 0 | 0.44 s |
| `bench4 deepcycle 3200 0` | checks | False | 0.878 ms |
| `bench4 deepcycle 3200 0` | ask[default] | refused Cascade.Answer.Refusal.invalid (Cascade.Answer.Decline.malform | 1.15 ms |
| `bench4 deepcycle 3200 0` | ask[default,q2] | refused Cascade.Answer.Refusal.invalid (Cascade.Answer.Decline.malform | 1.13 ms |
| `bench4 deepcycle 3200 0` | process | rc 0 | 0.13 s |
| `bench4 fanmu 0 3200` | checks | False | 349 ms |
| `bench4 fanmu 0 3200` | ask[default] | refused Cascade.Answer.Refusal.invalid (Cascade.Answer.Decline.malform | 180 ms |
| `bench4 fanmu 0 3200` | ask[default,q2] | refused Cascade.Answer.Refusal.invalid (Cascade.Answer.Decline.malform | 240 ms |
| `bench4 fanmu 0 3200` | process | rc 0 | 5.45 s |
| `bench4 which 32 32` | ask[default] | which[32] yes-possible=32 statuses-hash=8697668290197358389 by whichSt | 65.4 ms |
| `bench4 which 32 32` | process | rc 0 | 0.48 s |
| `bench4 whichcoupled 32 32` | ask[default] | which[32] yes-possible=32 statuses-hash=8697668290197358389 by whichSt | 114 ms |
| `bench4 whichcoupled 32 32` | ask[strict] | which[32] yes-possible=32 statuses-hash=8697668290197358389 by whichSt | 84.6 ms |
| `bench4 whichcoupled 32 32` | process | rc 0 | 1.25 s |
| `bench2 wideask 4 1000` |  | underdet(y,n) by polarOneDescription | 0.868 ms |
| `bench2 wideask 4 1000` | process | rc 0 | 0.83 s |
| `bench2 wideask 4 10000` |  | underdet(y,n) by polarOneDescription | 7.96 ms |
| `bench2 wideask 4 10000` | process | rc 0 | 0.14 s |

## Joint adequacy through `Cascade.ask`

| input | reply | whole process, 20 calls |
|---|---|---|
| `idle_unsupplied` | answered Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative | 0.95 s |
| `packaged` | answered Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative | 0.09 s |
| `two_slots_ff` | refused | 0.08 s |
| `two_slots_tt` | answered Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative | 0.08 s |
| `conservative` | refused | 0.1 s |
| `missing_meaning` | refused | 0.09 s |

The per-call median printed by `bench6` is not reported: the compiler may evaluate the pure call once outside the timing loop, so only the whole-process wall time is a trustworthy upper bound.
