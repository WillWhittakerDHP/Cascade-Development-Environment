# D3 Stage 1: fixed query sheet (written and committed before any query was run)

*Decision sheet D3, §8. This sheet is the pre-registration: it is committed before any instrument is tried, so the git history shows that the queries came first. The results go in `STAGE1.md`.*

## Instruments in scope (no new network egress)

| Id | Instrument | Searches | Input |
|---|---|---|---|
| N | `find_related_mathlib_results` | Mathlib names | name fragment |
| S | `search_theorems match="name"` | names, Cascade and Mathlib | name fragment |
| T | `search_theorems match="statement"` / `"docstring"` | Cascade statements and docstrings (served index) | words |
| L | Lean `exact?` / `apply?` / `rw?` | Mathlib and Cascade as imported, by unification | an isolated goal |
| D | `lab dir duplicates` / `dir compare` | Cascade, structurally | named pairs |

## Two questions, scored separately

- **(a) Recognition.** Given only what the investigator knew in Cascade's own vocabulary, does the instrument lead to the mathematics? Score: answer in the top 10 (yes/no) and its rank.
- **(b) Retrieval once recognized.** Given the goal restated in Mathlib's vocabulary (the well-informed ceiling query), does the instrument find the lemma? Score: found (yes/no), what came back, and seconds.

## Fixtures (known answers from the two proof-reuse runs, C and G, 5–6 Dec 2026)

### F1 — interval core of `Cascade.DescriptionCount.choice_count_interval`
Known answer: `Set.Icc_add_Icc`. Run G found it; Run C recorded a negative.

- (a) What the investigator knew: the achievable counts of `true`s among independently chosen Boolean values form a contiguous range from `cntR all` to `cntR any`, built position by position.
  - T: `"count interval"`, `"achievable count"`
  - N: `"count_interval"`, `"Icc_add"`
- (b) Ceiling:
  - L: the goal `∀ a b c d : ℕ, Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d)`, with `exact?`, after importing `Mathlib.Algebra.Order.Group.Pointwise.Interval`.
  - N/S: `"Icc_add_Icc"`.

### F2 — the uniqueness step of `Cascade.DescriptionCount.exact_functional`
Known answer: `List.Pairwise.eq_of_mem_iff`. Run C's note: `exact?` returned the local helper, which shadowed the Mathlib lemma.

- (a) Knew: two strictly increasing lists with the same members are equal.
  - T: `"Pairwise mem"`
  - N: `"eq_of_mem_iff"`, `"sorted_eq"`
- (b) Ceiling:
  - L: the goal `∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂`, with `exact?`.
    - First run with only Mathlib imported.
    - Then with `Cascade.DescriptionCount` also imported, to test shadowing.
  - N: `"Pairwise.eq_of_mem_iff"`.

### F3 — the factorization family (`Organization.Occurrence.factors_iff` and four others)
Known answer: `Function.factorsThrough_iff`, `Function.FactorsThrough`.

- (a) Knew: a function determined by the observations factors through the observation map.
  - T: `"factors"`, `"descends"`
  - N: `"factors"`, `"FactorsThrough"`
- (b) Ceiling:
  - L: the goal `∀ {α β γ : Type} [Nonempty γ] (f : α → β) (g : α → γ), (∃ e : β → γ, g = e ∘ f) ↔ ∀ a b, f a = f b → g a = g b`, with `exact?`, then `apply?`.
  - N: `"factorsThrough_iff"`.

### F4 — internal duplicate: `Inquiry.lawsBelow` and `Cascade.Reference.callsBelow`
Known answer: identical definitions.

- (a) Knew: "the laws below a formula" (name search on `lawsBelow` alone).
  - T: `"lawsBelow"` statement search.
  - S: `"Below"`.
- (b) Ceiling:
  - D: `dir duplicates --named-only --pair Inquiry.lawsBelow Cascade.Reference.callsBelow`.

## Rules

- Every query is run exactly as written above. Any further query is added after this sheet and labelled as such.
- A miss records the method and the scope searched. It is never treated as evidence that the answer is absent.
- Stage 2 (a blind commission) is proposed only if Stage 1 shows an instrument that differs on (a).
