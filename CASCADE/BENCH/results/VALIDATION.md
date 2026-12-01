# Validation measurements

Run 2026-11-30T18:30:49Z → 2026-11-30T18:38:22Z, 2 CPUs, x86_64, other agents sharing the machine.  One process per row under a 5 GB address-space cap and a 120 s timeout (`run_valid.py`).  Times in milliseconds: the median of the in-process samples, then the range of the samples and the first (cold) sample.  `work` is the derived model-P count of the counted check.  Observations on these inputs and this machine, not bounds.

| family | N | n | s | path | result | work | median ms | samples (range) | notes |
|---|---|---|---|---|---|---|---|---|---|
| `flat` | 50 | 51 | 50 | core | True |  | 0.0149 | 0.0137–0.0327 (cold 0.0327, 7 samples) |  |
| `flat` | 50 | 51 | 50 | table | True | 2321 | 0.022 | 0.0208–0.0377 (cold 0.0377, 7 samples) | ordered True, parted False, height rounds 0; work: order 309, labels 254, two-label test 305, acyclicity+disjointness 2, atomic sort 1438, declarations 11 |
| `flat` | 50 | 51 | 50 | reuse | True | 2321 | 0.0201 |  | org once 0.0206 ms (work 2309); declarations per question 0.000175 ms (work 11) |
| `flat` | 50 | 51 | 50 | fixed | True | 725201 | 33.7 | 25.4–50.6 (cold 45.7, 7 samples) | work: heights 18158, bitmaps 673662, pairs 5254, atomic pairs 27504 |
| `flat` | 100 | 101 | 100 | core | True |  | 0.032 | 0.0254–4.08 (cold 0.0421, 7 samples) |  |
| `flat` | 100 | 101 | 100 | table | True | 4909 | 0.0398 | 0.0381–0.0738 (cold 0.0593, 7 samples) | ordered True, parted False, height rounds 0; work: order 609, labels 504, two-label test 605, acyclicity+disjointness 2, atomic sort 3176, declarations 11 |
| `flat` | 100 | 101 | 100 | reuse | True | 4909 | 0.0389 |  | org once 0.0394 ms (work 4897); declarations per question 0.000189 ms (work 11) |
| `flat` | 100 | 101 | 100 | fixed | True | 5395351 | 192 | 177–218 (cold 177, 7 samples) | work: heights 71308, bitmaps 5192312, pairs 20504, atomic pairs 110004 |
| `flat` | 200 | 201 | 200 | core | True |  | 0.0475 | 0.0462–0.0995 (cold 0.0638, 7 samples) |  |
| `flat` | 200 | 201 | 200 | table | True | 10385 | 0.0757 | 0.075–0.0975 (cold 0.0975, 7 samples) | ordered True, parted False, height rounds 0; work: order 1209, labels 1004, two-label test 1205, acyclicity+disjointness 2, atomic sort 6952, declarations 11 |
| `flat` | 200 | 201 | 200 | reuse | True | 10385 | 0.0835 |  | org once 0.0873 ms (work 10373); declarations per question 0.000192 ms (work 11) |
| `flat` | 200 | 201 | 200 | fixed | True | 41570651 | 1.57e+03 | 1.38e+03–1.66e+03 (cold 1.58e+03, 7 samples) | work: heights 282608, bitmaps 40764612, pairs 81004, atomic pairs 440004 |
| `flat` | 400 | 401 | 400 | core | True |  | 0.103 | 0.0914–0.111 (cold 0.108, 7 samples) |  |
| `flat` | 400 | 401 | 400 | table | True | 21937 | 0.161 | 0.157–0.19 (cold 0.19, 7 samples) | ordered True, parted False, height rounds 0; work: order 2409, labels 2004, two-label test 2405, acyclicity+disjointness 2, atomic sort 15104, declarations 11 |
| `flat` | 400 | 401 | 400 | reuse | True | 21937 | 0.176 |  | org once 0.17 ms (work 21925); declarations per question 0.000192 ms (work 11) |
| `flat` | 400 | 401 | 400 | fixed | True | 326261251 | 1.24e+04 | 1.24e+04–1.24e+04 (cold 1.24e+04, 1 samples) | work: heights 1125208, bitmaps 323049212, pairs 322004, atomic pairs 1760004 |
| `flat` | 800 | 801 | 800 | core | True |  | 0.326 | 0.284–0.347 (cold 0.332, 7 samples) |  |
| `flat` | 800 | 801 | 800 | table | True | 46241 | 0.429 | 0.36–9.98 (cold 0.443, 7 samples) | ordered True, parted False, height rounds 0; work: order 4809, labels 4004, two-label test 4805, acyclicity+disjointness 2, atomic sort 32608, declarations 11 |
| `flat` | 800 | 801 | 800 | reuse | True | 46241 | 0.35 |  | org once 0.35 ms (work 46229); declarations per question 0.00026 ms (work 11) |
| `flat` | 800 |  |  | fixed | rc timeout |  |  | wall 120.11 s |  |
| `flatpart` | 100 | 101 | 100 | core | True |  | 42.7 | 31–61 (cold 61, 7 samples) |  |
| `flatpart` | 100 | 101 | 100 | table | True | 6737 | 0.0476 | 0.0471–0.0861 (cold 0.0755, 7 samples) | ordered True, parted True, height rounds 0; work: order 609, labels 504, two-label test 108, acyclicity+disjointness 2327, atomic sort 3176, declarations 11 |
| `flatpart` | 400 | 401 | 400 | core | True |  | 3.06e+03 | 3.06e+03–3.06e+03 (cold 3.06e+03, 1 samples) |  |
| `flatpart` | 400 | 401 | 400 | table | True | 29165 | 0.341 | 0.285–0.372 (cold 0.353, 7 samples) | ordered True, parted True, height rounds 0; work: order 2409, labels 2004, two-label test 408, acyclicity+disjointness 9227, atomic sort 15104, declarations 11 |
| `flatpart` | 800 | 801 | 800 | core | True |  | 2.55e+04 | 2.55e+04–2.55e+04 (cold 2.55e+04, 1 samples) |  |
| `flatpart` | 800 | 801 | 800 | table | True | 60669 | 0.418 | 0.39–8.47 (cold 0.525, 7 samples) | ordered True, parted True, height rounds 0; work: order 4809, labels 4004, two-label test 808, acyclicity+disjointness 18427, atomic sort 32608, declarations 11 |
| `flatpart` | 100 | 101 | 100 | fixed | True | 9434551 | 176 | 128–257 (cold 226, 7 samples) | work: heights 71308, bitmaps 5192312, pairs 4059704, atomic pairs 110004 |
| `flatpart` | 200 | 201 | 200 | fixed | True | 73729051 | 1.48e+03 | 1.31e+03–1.56e+03 (cold 1.48e+03, 7 samples) | work: heights 282608, bitmaps 40764612, pairs 32239404, atomic pairs 440004 |
| `deep` | 100 | 100 | 99 | core | True |  | 0.0196 | 0.0189–0.0351 (cold 0.0351, 7 samples) |  |
| `deep` | 100 | 100 | 99 | table | True | 2022 | 0.0254 | 0.0249–0.052 (cold 0.052, 7 samples) | ordered True, parted False, height rounds 0; work: order 603, labels 499, two-label test 599, acyclicity+disjointness 2, atomic sort 306, declarations 11 |
| `deep` | 100 | 100 | 99 | reuse | True | 2022 | 0.0255 |  | org once 0.0279 ms (work 2010); declarations per question 0.000196 ms (work 11) |
| `deep` | 400 | 400 | 399 | core | True |  | 0.0705 | 0.0693–0.0926 (cold 0.087, 7 samples) |  |
| `deep` | 400 | 400 | 399 | table | True | 8022 | 0.0966 | 0.0939–0.134 (cold 0.12, 7 samples) | ordered True, parted False, height rounds 0; work: order 2403, labels 1999, two-label test 2399, acyclicity+disjointness 2, atomic sort 1206, declarations 11 |
| `deep` | 400 | 400 | 399 | reuse | True | 8022 | 0.0956 |  | org once 0.0972 ms (work 8010); declarations per question 0.000204 ms (work 11) |
| `deep` | 1600 | 1600 | 1599 | core | True |  | 0.288 | 0.275–6.07 (cold 6.07, 7 samples) |  |
| `deep` | 1600 | 1600 | 1599 | table | True | 32022 | 0.406 | 0.371–1.17 (cold 0.41, 7 samples) | ordered True, parted False, height rounds 0; work: order 9603, labels 7999, two-label test 9599, acyclicity+disjointness 2, atomic sort 4806, declarations 11 |
| `deep` | 1600 | 1600 | 1599 | reuse | True | 32022 | 0.397 |  | org once 0.385 ms (work 32010); declarations per question 0.000216 ms (work 11) |
| `deep` | 3200 | 3200 | 3199 | core | True |  | 0.605 | 0.578–14 (cold 14, 7 samples) |  |
| `deep` | 3200 | 3200 | 3199 | table | True | 64022 | 1.17 | 0.897–3.98 (cold 3.98, 7 samples) | ordered True, parted False, height rounds 0; work: order 19203, labels 15999, two-label test 19199, acyclicity+disjointness 2, atomic sort 9606, declarations 11 |
| `deep` | 3200 | 3200 | 3199 | reuse | True | 64022 | 0.806 |  | org once 0.908 ms (work 64010); declarations per question 0.000182 ms (work 11) |
| `deep` | 100 | 100 | 99 | fixed | True | 5112514 | 169 | 125–247 (cold 169, 7 samples) | work: heights 69902, bitmaps 5040003, pairs 697, atomic pairs 701 |
| `deep` | 200 | 200 | 199 | fixed | True | 40445014 | 1.32e+03 | 1.07e+03–1.47e+03 (cold 1.07e+03, 7 samples) | work: heights 279802, bitmaps 40160003, pairs 1397, atomic pairs 1401 |
| `deep` | 400 | 400 | 399 | fixed | True | 321770014 | 9.89e+03 | 9.89e+03–9.89e+03 (cold 9.89e+03, 1 samples) | work: heights 1119602, bitmaps 320640003, pairs 2797, atomic pairs 2801 |
| `deepshuf` | 100 | 100 | 99 | core | True |  | 0.021 | 0.0203–0.0388 (cold 0.0388, 7 samples) |  |
| `deepshuf` | 100 | 100 | 99 | table | True | 82479 | 1.15 | 1.03–3.3 (cold 1.15, 7 samples) | ordered False, parted False, height rounds 100; work: order 242, labels 499, two-label test 599, acyclicity+disjointness 80820, atomic sort 306, declarations 11 |
| `deepshuf` | 400 | 400 | 399 | core | True |  | 0.077 | 0.0743–0.0947 (cold 0.0947, 7 samples) |  |
| `deepshuf` | 400 | 400 | 399 | table | True | 1291769 | 20.9 | 18.6–41.2 (cold 27.3, 7 samples) | ordered False, parted False, height rounds 400; work: order 928, labels 1999, two-label test 2399, acyclicity+disjointness 1285224, atomic sort 1206, declarations 11 |
| `deepshuf` | 800 | 800 | 799 | core | True |  | 0.162 | 0.147–2.58 (cold 0.203, 7 samples) |  |
| `deepshuf` | 800 | 800 | 799 | table | True | 5139890 | 86.2 | 77.9–111 (cold 82.1, 7 samples) | ordered False, parted False, height rounds 800; work: order 1820, labels 3999, two-label test 4799, acyclicity+disjointness 5126853, atomic sort 2406, declarations 11 |
| `deepshuf` | 1600 | 1600 | 1599 | core | True |  | 0.339 | 0.301–3.32 (cold 0.361, 7 samples) |  |
| `deepshuf` | 1600 | 1600 | 1599 | table | True | 20521195 | 480 | 373–594 (cold 594, 7 samples) | ordered False, parted False, height rounds 1600; work: order 3432, labels 7999, two-label test 9599, acyclicity+disjointness 20495346, atomic sort 4806, declarations 11 |
| `comb` | 50 | 100 | 98 | core | True |  | 70.6 | 57.3–120 (cold 82, 7 samples) |  |
| `comb` | 100 | 200 | 198 | core | True |  | 1.31e+03 | 1.16e+03–1.67e+03 (cold 1.31e+03, 7 samples) |  |
| `comb` | 200 | 400 | 398 | core | True |  | 1.42e+04 | 1.42e+04–1.42e+04 (cold 1.42e+04, 1 samples) |  |
| `comb` | 50 | 100 | 98 | table | True | 70406 | 0.358 | 0.342–0.442 (cold 0.442, 7 samples) | ordered True, parted True, height rounds 0; work: order 601, labels 497, two-label test 107, acyclicity+disjointness 67574, atomic sort 1614, declarations 11 |
| `comb` | 100 | 200 | 198 | table | True | 276096 | 1.32 | 1.28–1.39 (cold 1.39, 7 samples) | ordered True, parted True, height rounds 0; work: order 1201, labels 997, two-label test 207, acyclicity+disjointness 270174, atomic sort 3504, declarations 11 |
| `comb` | 200 | 400 | 398 | table | True | 1092774 | 9.14 | 5.14–13.4 (cold 13.4, 7 samples) | ordered True, parted True, height rounds 0; work: order 2401, labels 1997, two-label test 407, acyclicity+disjointness 1080374, atomic sort 7582, declarations 11 |
| `comb` | 400 | 800 | 798 | table | True | 4346728 | 35.2 | 22.3–42.9 (cold 37.3, 7 samples) | ordered True, parted True, height rounds 0; work: order 4801, labels 3997, two-label test 807, acyclicity+disjointness 4320774, atomic sort 16336, declarations 11 |
| `comb` | 50 | 100 | 98 | fixed | True | 5149343 | 102 | 91.1–164 (cold 121, 7 samples) | work: heights 69502, bitmaps 4999603, pairs 40481, atomic pairs 38551 |
| `wide` | 5 | 31 | 30 | core | True |  | 0.184 | 0.163–3.98 (cold 0.184, 7 samples) |  |
| `wide` | 5 | 31 | 30 | table | True | 3390 | 0.0496 | 0.0372–0.082 (cold 0.082, 7 samples) | ordered True, parted True, height rounds 0; work: order 189, labels 154, two-label test 38, acyclicity+disjointness 2337, atomic sort 659, declarations 11 |
| `wide` | 10 | 111 | 110 | core | True |  | 8.51 | 4.8–9.28 (cold 8.94, 7 samples) |  |
| `wide` | 10 | 111 | 110 | table | True | 18407 | 0.115 | 0.111–0.166 (cold 0.166, 7 samples) | ordered True, parted True, height rounds 0; work: order 669, labels 554, two-label test 118, acyclicity+disjointness 13847, atomic sort 3206, declarations 11 |
| `wide` | 20 | 421 | 420 | core | True |  | 171 | 144–257 (cold 257, 7 samples) |  |
| `wide` | 20 | 421 | 420 | table | True | 114705 | 0.667 | 0.65–0.75 (cold 0.75, 7 samples) | ordered True, parted True, height rounds 0; work: order 2529, labels 2104, two-label test 428, acyclicity+disjointness 94467, atomic sort 15164, declarations 11 |
| `wide` | 28 | 813 | 812 | core | True |  | 1.07e+03 | 1.04e+03–1.16e+03 (cold 1.05e+03, 7 samples) |  |
| `wide` | 28 | 813 | 812 | table | True | 289145 | 2.17 | 1.78–10.1 (cold 6.32, 7 samples) | ordered True, parted True, height rounds 0; work: order 4881, labels 4064, two-label test 820, acyclicity+disjointness 247379, atomic sort 31988, declarations 11 |
| `wide` | 5 | 31 | 30 | fixed | True | 170291 | 7.67 | 4.69–8.77 (cold 4.74, 7 samples) | work: heights 6698, bitmaps 152802, pairs 3014, atomic pairs 7394 |
| `wide` | 10 | 111 | 110 | fixed | True | 7132031 | 194 | 186–207 (cold 186, 7 samples) | work: heights 86138, bitmaps 6887442, pairs 43074, atomic pairs 114034 |
| `diamond` | 5 | 23 | 38 | core | True |  | 0.431 | 0.391–4.54 (cold 0.462, 7 samples) |  |
| `diamond` | 10 | 43 | 78 | core | True |  | 70.9 | 62.4–96.3 (cold 83.3, 7 samples) |  |
| `diamond` | 14 | 59 | 110 | core | True |  | 2.22e+03 | 2.22e+03–2.22e+03 (cold 2.22e+03, 1 samples) |  |
| `diamond` | 18 | 75 | 142 | core | True |  | 3.94e+04 | 3.94e+04–3.94e+04 (cold 3.94e+04, 1 samples) |  |
| `diamond` | 5 | 23 | 38 | table | True | 4147 | 0.0279 | 0.0263–0.0559 (cold 0.0559, 7 samples) | ordered True, parted True, height rounds 0; work: order 173, labels 146, two-label test 30, acyclicity+disjointness 3659, atomic sort 126, declarations 11 |
| `diamond` | 10 | 43 | 78 | table | True | 14207 | 0.101 | 0.0947–0.15 (cold 0.13, 7 samples) | ordered True, parted True, height rounds 0; work: order 333, labels 286, two-label test 50, acyclicity+disjointness 13339, atomic sort 186, declarations 11 |
| `diamond` | 20 | 83 | 158 | table | True | 52327 | 0.255 | 0.239–0.323 (cold 0.323, 7 samples) | ordered True, parted True, height rounds 0; work: order 653, labels 566, two-label test 90, acyclicity+disjointness 50699, atomic sort 306, declarations 11 |
| `diamond` | 50 | 203 | 398 | table | True | 310687 | 1.53 | 1.43–13.5 (cold 1.43, 7 samples) | ordered True, parted True, height rounds 0; work: order 1613, labels 1406, two-label test 210, acyclicity+disjointness 306779, atomic sort 666, declarations 11 |
| `diamond` | 100 | 403 | 798 | table | True | 1221287 | 15.1 | 9.4–43.6 (cold 17.9, 7 samples) | ordered True, parted True, height rounds 0; work: order 3213, labels 2806, two-label test 410, acyclicity+disjointness 1213579, atomic sort 1266, declarations 11 |
| `diamond` | 5 | 23 | 38 | fixed | True | 104815 | 2.41 | 2.21–5.51 (cold 5.51, 7 samples) | work: heights 5154, bitmaps 98282, pairs 490, atomic pairs 522 |
| `diamond` | 10 | 43 | 78 | fixed | True | 699035 | 32.9 | 29.7–51.3 (cold 32.6, 7 samples) | work: heights 19094, bitmaps 677382, pairs 950, atomic pairs 902 |
| `diamondshuf` | 10 | 43 | 78 | table | True | 21487 | 0.168 | 0.16–0.233 (cold 0.233, 7 samples) | ordered False, parted True, height rounds 12; work: order 132, labels 286, two-label test 50, acyclicity+disjointness 20820, atomic sort 186, declarations 11 |
| `diamondshuf` | 50 | 203 | 398 | table | True | 467788 | 3.42 | 3.27–8.93 (cold 3.42, 7 samples) | ordered False, parted True, height rounds 52; work: order 554, labels 1406, two-label test 654, acyclicity+disjointness 464495, atomic sort 666, declarations 11 |
| `diamondshuf` | 100 | 403 | 798 | table | True | 1835807 | 13.5 | 12.6–21.6 (cold 12.9, 7 samples) | ordered False, parted True, height rounds 102; work: order 906, labels 2806, two-label test 1656, acyclicity+disjointness 1829160, atomic sort 1266, declarations 11 |
| `diamondbad` | 10 | 43 | 78 | core | False |  | 15.6 | 14.9–26.3 (cold 15.2, 7 samples) |  |
| `diamondbad` | 14 | 59 | 110 | core | False |  | 442 | 423–464 (cold 423, 7 samples) |  |
| `diamondbad` | 10 | 43 | 78 | table | False | 13725 | 0.0759 | 0.0709–0.0953 (cold 0.0953, 7 samples) | ordered True, parted True, height rounds 0; work: order 333, labels 286, two-label test 50, acyclicity+disjointness 12857, atomic sort 186, declarations 11 |
| `diamondbad` | 50 | 203 | 398 | table | False | 308365 | 1.43 | 1.4–1.57 (cold 1.45, 7 samples) | ordered True, parted True, height rounds 0; work: order 1613, labels 1406, two-label test 210, acyclicity+disjointness 304457, atomic sort 666, declarations 11 |
| `diamondbad` | 100 | 403 | 798 | table | False | 1216665 | 5.51 | 5.39–5.89 (cold 5.89, 7 samples) | ordered True, parted True, height rounds 0; work: order 3213, labels 2806, two-label test 410, acyclicity+disjointness 1208957, atomic sort 1266, declarations 11 |
| `fanmu` | 400 | 401 | 400 | core | False |  | 0.161 | 0.141–0.453 (cold 0.453, 7 samples) |  |
| `fanmu` | 400 | 401 | 400 | table | False | 20344 | 0.237 | 0.222–0.284 (cold 0.276, 7 samples) | ordered True, parted False, height rounds 0; work: order 2409, labels 2004, two-label test 2405, acyclicity+disjointness 2, atomic sort 13511, declarations 11 |
| `fanmu` | 800 | 801 | 800 | core | False |  | 0.402 | 0.232–0.605 (cold 0.306, 7 samples) |  |
| `fanmu` | 800 | 801 | 800 | table | False | 43048 | 0.341 | 0.321–1.16 (cold 0.415, 7 samples) | ordered True, parted False, height rounds 0; work: order 4809, labels 4004, two-label test 4805, acyclicity+disjointness 2, atomic sort 29415, declarations 11 |
| `scope` | 400 | 401 | 400 | core | False |  | 0.0963 | 0.0914–0.134 (cold 0.134, 7 samples) |  |
| `scope` | 400 | 401 | 400 | table | False | 21942 | 0.162 | 0.159–0.189 (cold 0.189, 7 samples) | ordered True, parted False, height rounds 0; work: order 2409, labels 2004, two-label test 2405, acyclicity+disjointness 2, atomic sort 15104, declarations 16 |
| `scope` | 800 | 801 | 800 | core | False |  | 0.188 | 0.181–0.239 (cold 0.239, 7 samples) |  |
| `scope` | 800 | 801 | 800 | table | False | 46246 | 0.347 | 0.325–0.44 (cold 0.44, 7 samples) | ordered True, parted False, height rounds 0; work: order 4809, labels 4004, two-label test 4805, acyclicity+disjointness 2, atomic sort 32608, declarations 16 |
| `deepcycle` | 100 | 100 | 100 | core | False |  | 0.0133 | 0.0121–0.0339 (cold 0.0339, 7 samples) |  |
| `deepcycle` | 100 | 100 | 100 | table | False | 83532 | 1.12 | 1.02–1.22 (cold 1.14, 7 samples) | ordered False, parted False, height rounds 101; work: order 604, labels 501, two-label test 601, acyclicity+disjointness 81510, atomic sort 303, declarations 11 |
| `deepcycle` | 400 | 400 | 400 | core | False |  | 0.059 | 0.0447–0.153 (cold 0.153, 7 samples) |  |
| `deepcycle` | 400 | 400 | 400 | table | False | 1294032 | 20.8 | 18.2–24.8 (cold 20.8, 7 samples) | ordered False, parted False, height rounds 401; work: order 2404, labels 2001, two-label test 2401, acyclicity+disjointness 1286010, atomic sort 1203, declarations 11 |
| `deepcycle` | 800 | 800 | 800 | core | False |  | 0.128 | 0.0861–0.164 (cold 0.155, 7 samples) |  |
| `deepcycle` | 800 | 800 | 800 | table | False | 5148032 | 65.6 | 64.2–70 (cold 70, 7 samples) | ordered False, parted False, height rounds 801; work: order 4804, labels 4001, two-label test 4801, acyclicity+disjointness 5132010, atomic sort 2403, declarations 11 |
| `deepcycle` | 100 | 100 | 100 | fixed | False | 5152328 | 96 | 93.3–155 (cold 109, 7 samples) | work: heights 70302, bitmaps 5080403, pairs 701, atomic pairs 301 |
| `diamondcycle` | 3 | 15 | 24 | core | False |  | 0.301 | 0.283–0.32 (cold 0.319, 7 samples) |  |
| `diamondcycle` | 4 | 19 | 32 | core | False |  | 4.32 | 4.3–4.5 (cold 4.4, 7 samples) |  |
| `diamondcycle` | 5 | 23 | 40 | core | False |  | 68.8 | 68.8–70.9 (cold 68.8, 7 samples) |  |
| `diamondcycle` | 3 | 15 | 24 | table | False | 2910 | 0.0385 | 0.038–0.1 (cold 0.1, 7 samples) | ordered False, parted True, height rounds 16; work: order 104, labels 94, two-label test 22, acyclicity+disjointness 2611, atomic sort 66, declarations 11 |
| `diamondcycle` | 5 | 23 | 40 | table | False | 6670 | 0.0847 | 0.0825–0.134 (cold 0.134, 7 samples) | ordered False, parted True, height rounds 24; work: order 168, labels 150, two-label test 30, acyclicity+disjointness 6219, atomic sort 90, declarations 11 |
| `diamondcycle` | 20 | 83 | 160 | table | False | 83830 | 0.997 | 0.961–5.05 (cold 0.997, 7 samples) | ordered False, parted True, height rounds 84; work: order 648, labels 570, two-label test 90, acyclicity+disjointness 82239, atomic sort 270, declarations 11 |
| `diamondcycle` | 50 | 203 | 400 | table | False | 497350 | 10.1 | 6.26–25.9 (cold 6.26, 7 samples) | ordered False, parted True, height rounds 204; work: order 1608, labels 1410, two-label test 210, acyclicity+disjointness 493479, atomic sort 630, declarations 11 |

## Across processes (three runs of the same row)

| family | N | path | medians ms (per process) | mean | stdev |
|---|---|---|---|---|---|
| `flat` | 400 | table | 0.17, 0.166, 0.165 | 0.167 | 0.0024 |
| `deep` | 3200 | table | 0.81, 0.854, 0.786 | 0.817 | 0.034 |
| `diamond` | 50 | table | 1.44, 1.53, 1.49 | 1.49 | 0.045 |
| `deepshuf` | 800 | table | 89.8, 95.7, 106 | 97.1 | 8.1 |
| `flat` | 400 | core | 0.0924, 0.0938, 0.0929 | 0.093 | 0.00073 |
