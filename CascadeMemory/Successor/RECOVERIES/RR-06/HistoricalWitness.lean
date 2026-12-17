import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# BookIIR.Realize — existential signatures of an open holder, abstractly

**Status: Book II Phase A research (commission of 29 Nov 2026, "Relevance and Organizational
Inference").  Nothing here mentions Book I or Book II vocabulary; it is the finite combinatorics
that every signature encoding below relies on.**

Fix a list `F` of *tests* (later: the local formulas a claim reads at one holder), an evaluation
`ev i t` of test `i` on a *kind* `t` (later: a kind of portion), and a list `K` of the kinds that
are **possible** for an anonymous portion.  The portions directly in an open holder realize a
finite (possibly empty) list `T` of kinds.  Its **existential signature** records, for each test,
whether *some* realized kind passes it; separately, whether `T` is empty.

## Main results
* `realizable_iff` — **realizability**.  A signature `b` with presence bit `e` is realized by some
  `T ⊆ K` iff: `e = false` forces `b = 0`; and if `e = true`, the set `A_b` of possible kinds that
  pass *no* test `b` marks false is nonempty and contains a witness for every test `b` marks
  true.  The realizing set can always be taken to be `A_b` itself (`realizes_compatSet`): **one
  representative per kind compatible with `b` suffices**, and nothing about any question is used.
* `realCond_iff_profiles` — the condition depends on `K` only through its set of **profiles**
  (the sublist of tests a kind passes): kinds with the same profile are interchangeable.
* `hsig_append` — signatures of a union are pointwise joins: the realizable nonempty signatures
  are closed under join (`realizable_join`).  Existential signatures can never express an
  *exclusive* alternative between portions, nor counting (`count_not_signature`).
* `hsig_coarsest` — relative to the fixed tests `F`, the signature is the coarsest view that
  determines every single test; `cowitness_needs_conjunction` shows that a test list without the
  conjunction cannot see a shared witness.
* `absorb_any` — the absorption pass used to shrink the monotone DNF of the realizability axiom
  is exact.
-/

namespace BookIIR

section Signatures
variable {ι κ : Type} (ev : ι → κ → Bool) (F : List ι)

/-- The existential signature of a list of realized kinds, read as a function on tests. -/
def hsig (T : List κ) (i : ι) : Bool := T.any (ev i)

/-- `t` is **compatible** with the signature `b`: every test of `F` that `t` passes is marked. -/
def compatB (b : ι → Bool) (t : κ) : Bool := F.all (fun i => !ev i t || b i)

theorem compatB_iff {b : ι → Bool} {t : κ} :
    compatB ev F b t = true ↔ ∀ i ∈ F, ev i t = true → b i = true := by
  simp only [compatB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases ev i t <;> simp

/-- `T` **realizes** presence `e` and signature `b` over the possible kinds `K`. -/
def Realizes (K : List κ) (e : Bool) (b : ι → Bool) (T : List κ) : Prop :=
  (∀ t ∈ T, t ∈ K) ∧ (T ≠ [] ↔ e = true) ∧ ∀ i ∈ F, (b i = true ↔ ∃ t ∈ T, ev i t = true)

/-- The **realizability condition** (no set of kinds is mentioned). -/
def RealCond (K : List κ) (e : Bool) (b : ι → Bool) : Prop :=
  (e = false → ∀ i ∈ F, b i = false) ∧
  (e = true → (∃ t ∈ K, compatB ev F b t = true) ∧
    ∀ i ∈ F, b i = true → ∃ t ∈ K, compatB ev F b t = true ∧ ev i t = true)

/-- The compatible kinds `A_b`. -/
def compatSet (K : List κ) (b : ι → Bool) : List κ := K.filter (compatB ev F b)

theorem realizes_compatSet {K : List κ} {b : ι → Bool} (h : RealCond ev F K true b) :
    Realizes ev F K true b (compatSet ev F K b) := by
  obtain ⟨-, h2⟩ := h
  obtain ⟨⟨t0, ht0, hc0⟩, hw⟩ := h2 rfl
  refine ⟨fun t ht => (List.mem_filter.1 ht).1, ?_, fun i hi => ⟨fun hb => ?_, ?_⟩⟩
  · simp only [iff_true]; intro e
    have : t0 ∈ compatSet ev F K b := List.mem_filter.2 ⟨ht0, hc0⟩
    rw [e] at this; cases this
  · obtain ⟨t, ht, hc, he⟩ := hw i hi hb
    exact ⟨t, List.mem_filter.2 ⟨ht, hc⟩, he⟩
  · rintro ⟨t, ht, he⟩
    exact (compatB_iff ev F).1 (List.mem_filter.1 ht).2 i hi he

/-- **Realizability of a signature** — the key lemma of the signature compiler. -/
theorem realizable_iff (K : List κ) (e : Bool) (b : ι → Bool) :
    (∃ T, Realizes ev F K e b T) ↔ RealCond ev F K e b := by
  constructor
  · rintro ⟨T, hK, hne, hb⟩
    refine ⟨fun he i hi => ?_, fun he => ?_⟩
    · have hT : T = [] := by
        by_contra hT; rw [he] at hne; exact absurd (hne.1 hT) (by simp)
      subst hT
      cases hbi : b i
      · rfl
      · obtain ⟨t, ht, -⟩ := (hb i hi).1 hbi; cases ht
    · have hT : T ≠ [] := hne.2 he
      have hc : ∀ t ∈ T, compatB ev F b t = true := fun t ht =>
        (compatB_iff ev F).2 fun i hi hev => (hb i hi).2 ⟨t, ht, hev⟩
      obtain ⟨t0, ht0⟩ := List.exists_mem_of_ne_nil T hT
      refine ⟨⟨t0, hK t0 ht0, hc t0 ht0⟩, fun i hi hbi => ?_⟩
      obtain ⟨t, ht, hev⟩ := (hb i hi).1 hbi
      exact ⟨t, hK t ht, hc t ht, hev⟩
  · intro h
    cases e with
    | false =>
      refine ⟨[], ?_, ?_, ?_⟩
      · intro t ht; simp at ht
      · simp
      · intro i hi; simp [h.1 rfl i hi]
    | true => exact ⟨_, realizes_compatSet ev F h⟩

/-- Every realized set lies inside `A_b`. -/
theorem realizes_sub_compatSet {K : List κ} {e : Bool} {b : ι → Bool} {T : List κ}
    (h : Realizes ev F K e b T) : ∀ t ∈ T, t ∈ compatSet ev F K b := fun t ht =>
  List.mem_filter.2 ⟨h.1 t ht, (compatB_iff ev F).2 fun i hi hev => (h.2.2 i hi).2 ⟨t, ht, hev⟩⟩

/-- A realization fixes `b` on the tests: `b` is the signature of `T`. -/
theorem realizes_hsig {K : List κ} {e : Bool} {b : ι → Bool} {T : List κ}
    (h : Realizes ev F K e b T) : ∀ i ∈ F, b i = hsig ev T i := by
  intro i hi
  have := h.2.2 i hi
  unfold hsig
  apply Bool.eq_iff_iff.2
  rw [this, List.any_eq_true]

/-! ### Profiles: kinds with the same profile are interchangeable -/

/-- The **profile** of a kind: the sublist of tests it passes. -/
def prof (t : κ) : List ι := F.filter (fun i => ev i t)

theorem mem_prof {t : κ} {i : ι} : i ∈ prof ev F t ↔ i ∈ F ∧ ev i t = true := by
  simp [prof]

theorem compatB_iff_prof {b : ι → Bool} {t : κ} :
    compatB ev F b t = true ↔ ∀ i ∈ prof ev F t, b i = true := by
  rw [compatB_iff]
  exact ⟨fun h i hi => h i ((mem_prof ev F).1 hi).1 ((mem_prof ev F).1 hi).2,
    fun h i hi he => h i ((mem_prof ev F).2 ⟨hi, he⟩)⟩

/-- The realizability condition read off a list of profiles `S` only. -/
def ProfCond (S : List (List ι)) (e : Bool) (b : ι → Bool) : Prop :=
  (e = false → ∀ i ∈ F, b i = false) ∧
  (e = true → (∃ s ∈ S, ∀ j ∈ s, b j = true) ∧
    ∀ i ∈ F, b i = true → ∃ s ∈ S, i ∈ s ∧ ∀ j ∈ s, b j = true)

/-- **The condition depends only on the profiles**: for any `S` whose members are exactly the
profiles of the possible kinds. -/
theorem realCond_iff_profiles {K : List κ} {S : List (List ι)}
    (hS : ∀ s, s ∈ S ↔ ∃ t ∈ K, prof ev F t = s) (e : Bool) (b : ι → Bool) :
    RealCond ev F K e b ↔ ProfCond F S e b := by
  unfold RealCond ProfCond
  refine and_congr Iff.rfl (imp_congr_right fun _ => and_congr ?_ ?_)
  · constructor
    · rintro ⟨t, ht, hc⟩
      exact ⟨_, (hS _).2 ⟨t, ht, rfl⟩, (compatB_iff_prof ev F).1 hc⟩
    · rintro ⟨s, hs, hb⟩
      obtain ⟨t, ht, rfl⟩ := (hS s).1 hs
      exact ⟨t, ht, (compatB_iff_prof ev F).2 hb⟩
  · refine forall_congr' fun i => forall_congr' fun hi => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨t, ht, hc, he⟩
      exact ⟨_, (hS _).2 ⟨t, ht, rfl⟩, (mem_prof ev F).2 ⟨hi, he⟩, (compatB_iff_prof ev F).1 hc⟩
    · rintro ⟨s, hs, his, hb⟩
      obtain ⟨t, ht, rfl⟩ := (hS s).1 hs
      exact ⟨t, ht, (compatB_iff_prof ev F).2 hb, ((mem_prof ev F).1 his).2⟩

/-! ### Joins, union closure and what signatures cannot express -/

theorem hsig_append (T T' : List κ) (i : ι) : hsig ev (T ++ T') i = (hsig ev T i || hsig ev T' i) := by
  simp [hsig, List.any_append]

/-- **Realizable nonempty signatures are closed under join.** -/
theorem realizable_join {K : List κ} {b b' : ι → Bool} {T T' : List κ}
    (h : Realizes ev F K true b T) (h' : Realizes ev F K true b' T') :
    Realizes ev F K true (fun i => b i || b' i) (T ++ T') := by
  refine ⟨fun t ht => ?_, ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · exact h.1 t ht
    · exact h'.1 t ht
  · simp only [iff_true]; intro e
    have := h.2.1.2 rfl; simp_all
  · rw [Bool.or_eq_true, (h.2.2 i hi), (h'.2.2 i hi)]
    simp only [List.mem_append]
    constructor
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · exact ⟨t, Or.inl ht, he⟩
      · exact ⟨t, Or.inr ht, he⟩
    · rintro ⟨t, ht | ht, he⟩
      · exact Or.inl ⟨t, ht, he⟩
      · exact Or.inr ⟨t, ht, he⟩

/-- **Counting is not a function of the signature**: one portion of a kind and two portions of
the same kind have the same signature for every test list, yet differ on "at most one portion
passes test `i`".  (Uniqueness needs data beyond existential signatures.) -/
theorem count_not_signature (t : κ) (i : ι) (hi : ev i t = true) :
    (∀ j, hsig ev [t] j = hsig ev [t, t] j) ∧
    ([t].countP (ev i) ≤ 1) ∧ ¬ ([t, t].countP (ev i) ≤ 1) := by
  refine ⟨fun j => by simp [hsig], by simp [hi], by simp [hi]⟩

/-- **Relative coarseness.**  Any view `β` of holder contents that determines every single test
of `F` determines the whole signature on `F`.  (Coarsest relative to these tests only — not
relative to every formula, proof cost or physical fact.) -/
theorem hsig_coarsest {V : Type} (β : List κ → V)
    (hβ : ∀ i ∈ F, ∀ T T', β T = β T' → hsig ev T i = hsig ev T' i) :
    ∀ T T', β T = β T' → ∀ i ∈ F, hsig ev T i = hsig ev T' i :=
  fun T T' h i hi => hβ i hi T T' h

end Signatures

/-- **A shared witness is invisible to separate tests.**  Kinds are pairs of Booleans
(`A`, `B`).  Two holder contents — `A` on one portion and `B` on another, versus one portion
carrying both — have the same signature over `[A, B]`, but differ on the conjunction test. -/
theorem cowitness_needs_conjunction :
    let ev : Fin 3 → Bool × Bool → Bool := fun i t =>
      if i = 0 then t.1 else if i = 1 then t.2 else t.1 && t.2
    (∀ i ∈ [(0 : Fin 3), 1], hsig ev [(true, false), (false, true)] i = hsig ev [(true, true)] i) ∧
    hsig ev [(true, false), (false, true)] 2 = false ∧ hsig ev [(true, true)] 2 = true := by
  decide

/-- **Quantifier polarity.**  "Every `A` is `B`" is decided by the test `A ∧ ¬B`; the union
signature over `[A, B]` cannot see it: `{A∧¬B, A∧B}`-type contents versus `{A∧B, ¬A∧¬B}`… here,
contents `[(A,¬B), (¬A,B)]` and `[(A,B), (¬A,B)]` agree on `[A, B]` and disagree on `A ∧ ¬B`. -/
theorem universal_needs_counterexample_test :
    let ev : Fin 3 → Bool × Bool → Bool := fun i t =>
      if i = 0 then t.1 else if i = 1 then t.2 else t.1 && !t.2
    (∀ i ∈ [(0 : Fin 3), 1], hsig ev [(true, false), (false, true)] i = hsig ev [(true, true), (false, true)] i) ∧
    hsig ev [(true, false), (false, true)] 2 = true ∧ hsig ev [(true, true), (false, true)] 2 = false := by
  decide

/-! ## Absorption of a monotone DNF

The realizability axiom is a monotone DNF over the flags: a disjunction, over profiles `s`, of
"every flag of `s` is set".  A term absorbed by a smaller term can be dropped.  `absorb` does this
in one insertion pass whose invariant is exactly DNF equivalence, so no well-foundedness argument
or minimality claim is needed. -/

section Absorb
variable {α : Type} [DecidableEq α]

/-- `s ⊆ s'` as a Boolean. -/
def subB (s s' : List α) : Bool := s.all (fun a => decide (a ∈ s'))

theorem subB_iff {s s' : List α} : subB s s' = true ↔ ∀ a ∈ s, a ∈ s' := by simp [subB]

/-- Insert a term: skip it if a kept term is below it, else keep it and drop the kept terms above it. -/
def absorbIns (acc : List (List α)) (s : List α) : List (List α) :=
  if acc.any (fun a => subB a s) then acc else s :: acc.filter (fun a => !subB s a)

def absorb (S : List (List α)) : List (List α) := S.foldl absorbIns []

variable (b : α → Bool)

/-- A term is satisfied by the flags `b`. -/
def termB (s : List α) : Bool := s.all b

theorem termB_mono {s s' : List α} (h : subB s s' = true) (h' : termB b s' = true) :
    termB b s = true := by
  simp only [termB, List.all_eq_true] at h' ⊢
  exact fun a ha => h' a ((subB_iff).1 h a ha)

theorem absorbIns_any (acc : List (List α)) (s : List α) :
    (absorbIns acc s).any (termB b) = (acc.any (termB b) || termB b s) := by
  unfold absorbIns
  split
  · rename_i hsub
    obtain ⟨a, ha, has⟩ := List.any_eq_true.1 hsub
    cases hs : termB b s
    · simp
    · have : termB b a = true := termB_mono b has hs
      simp only [Bool.or_true]; exact List.any_eq_true.2 ⟨a, ha, this⟩
  · simp only [List.any_cons]
    cases hs : termB b s
    · simp only [Bool.false_or, Bool.or_false]
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨a, ⟨ha, -⟩, h⟩; exact ⟨a, ha, h⟩
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ⟨ha, ?_⟩, h⟩
        cases hsa : subB s a
        · rfl
        · rw [termB_mono b hsa h] at hs; cases hs
    · simp

theorem absorb_foldl_any : ∀ (S acc : List (List α)),
    (S.foldl absorbIns acc).any (termB b) = (acc.any (termB b) || S.any (termB b))
  | [], acc => by simp
  | s :: S, acc => by
    simp only [List.foldl_cons, List.any_cons]
    rw [absorb_foldl_any S (absorbIns acc s), absorbIns_any]
    cases acc.any (termB b) <;> cases termB b s <;> simp

/-- **Absorption is exact** for every assignment of the flags. -/
theorem absorb_any (S : List (List α)) : (absorb S).any (termB b) = S.any (termB b) := by
  simp [absorb, absorb_foldl_any]

end Absorb
end BookIIR


/-!
# BookIIS.Witness — the small-witness bound for existential signatures

**Status: Book II Phase A research (commission of 29 Nov 2026).  It extends
`BookIIR.Realize` (imported unmodified) with new theorems; nothing there is changed.**

The review of the 29 Nov return proposed, as a deduction it did not check, that a realizable
signature with present anonymous contents needs at most `max 1 (#positive tests)` witness kinds.
This module proves it under the actual `BookIIR.Realize` hypotheses and records its limits.

* `small_realizes` — **the bound**: if `RealCond ev F K true b`, then `smallT ev F K b` (one
  compatible kind per positive test, found by search in `K`; one compatible kind for presence
  when no test is positive) realizes `b`, and its length is at most
  `max 1 (F.filter b).length`.  It is computed by `List.find?`, not by enumerating subsets.
* `small_tight` — the bound is attained: with pairwise exclusive tests every realization has at
  least as many kinds as positive tests.
* `present_needs_compatible` (F3) — presence with no positive test still needs a kind that passes
  no test; `unrealizable_marginals` — a flag pattern each of whose tests is separately realizable
  can be jointly unrealizable (the shared witness scope matters).
* `realCond_iff_witnessFn` — the realizability condition is exactly the existence of a
  **witness function** (one kind for presence, one per positive test); this is the semantic basis
  for a solve-time witness-variable encoding with `|positive tests| + 1` kind variables instead of
  a compile-time profile enumeration.
* **Limits** (`bound_not_counting`): the bound is about kinds, not portions; a minimal realizer has
  one portion per kind, so it says nothing about counting or identity, which the signature does not
  determine (`BookIIR.count_not_signature`).  Incidence is outside `Realize` altogether.
-/

namespace BookIIS.Witness
open BookIIR

variable {ι κ : Type} (ev : ι → κ → Bool) (F : List ι)

/-- A compatible witness for test `i`, found in `K`. -/
def witOf (K : List κ) (b : ι → Bool) (i : ι) : Option κ :=
  K.find? (fun t => compatB ev F b t && ev i t)

/-- A compatible kind (for presence). -/
def presOf (K : List κ) (b : ι → Bool) : Option κ := K.find? (compatB ev F b)

/-- **The small realizer.** -/
def smallT (K : List κ) (b : ι → Bool) : List κ :=
  if (F.filter b).isEmpty then (presOf ev F K b).toList else (F.filter b).filterMap (witOf ev F K b)

variable {ev F}

theorem witOf_spec {K : List κ} {b : ι → Bool} {i : ι} {t : κ} (h : witOf ev F K b i = some t) :
    t ∈ K ∧ compatB ev F b t = true ∧ ev i t = true := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

theorem presOf_spec {K : List κ} {b : ι → Bool} {t : κ} (h : presOf ev F K b = some t) :
    t ∈ K ∧ compatB ev F b t = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem smallT_spec {K : List κ} {b : ι → Bool} {t : κ} (ht : t ∈ smallT ev F K b) :
    t ∈ K ∧ compatB ev F b t = true := by
  unfold smallT at ht
  split at ht
  · cases hp : presOf ev F K b with
    | none => rw [hp] at ht; simp at ht
    | some t' => rw [hp] at ht; simp at ht; subst ht; exact presOf_spec hp
  · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 ht
    exact ⟨(witOf_spec hi).1, (witOf_spec hi).2.1⟩

/-- **The small-witness bound.** -/
theorem small_realizes {K : List κ} {b : ι → Bool} (h : RealCond ev F K true b) :
    Realizes ev F K true b (smallT ev F K b) ∧ (smallT ev F K b).length ≤ max 1 (F.filter b).length := by
  obtain ⟨-, h2⟩ := h
  obtain ⟨⟨t0, ht0, hc0⟩, hw⟩ := h2 rfl
  have hwit : ∀ i ∈ F, b i = true → ∃ t, witOf ev F K b i = some t := by
    intro i hi hb
    obtain ⟨t, ht, hc, he⟩ := hw i hi hb
    cases hx : witOf ev F K b i with
    | some t' => exact ⟨t', rfl⟩
    | none =>
      have := List.find?_eq_none.1 hx t ht
      simp [hc, he] at this
  refine ⟨⟨fun t ht => (smallT_spec ht).1, ?_, fun i hi => ⟨fun hb => ?_, ?_⟩⟩, ?_⟩
  · simp only [iff_true]
    unfold smallT
    split
    · cases hp : presOf ev F K b with
      | some t => simp
      | none =>
        have := List.find?_eq_none.1 hp t0 ht0
        simp [hc0] at this
    · rename_i hne
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil (F.filter b) (by simpa using hne)
      obtain ⟨hiF, hbi⟩ := List.mem_filter.1 hi
      obtain ⟨t, ht⟩ := hwit i hiF hbi
      intro hnil
      have : t ∈ (F.filter b).filterMap (witOf ev F K b) := List.mem_filterMap.2 ⟨i, hi, ht⟩
      rw [hnil] at this; cases this
  · have hin : i ∈ F.filter b := List.mem_filter.2 ⟨hi, hb⟩
    obtain ⟨t, ht⟩ := hwit i hi hb
    refine ⟨t, ?_, (witOf_spec ht).2.2⟩
    unfold smallT
    rw [if_neg (by intro he; rw [List.isEmpty_iff] at he; rw [he] at hin; cases hin)]
    exact List.mem_filterMap.2 ⟨i, hin, ht⟩
  · rintro ⟨t, ht, he⟩
    exact (compatB_iff ev F).1 (smallT_spec ht).2 i hi he
  · unfold smallT
    split
    · exact le_trans (by cases presOf ev F K b <;> simp) (le_max_left _ _)
    · exact le_trans (List.length_filterMap_le _ _) (le_max_right _ _)

/-- **The bound is attained**: three pairwise exclusive tests, all marked true. -/
theorem small_tight :
    ∀ T : List (Fin 3), Realizes (fun i t => decide (i = t)) [0, 1, 2] [0, 1, 2] true (fun _ => true) T →
      3 ≤ T.length := by
  intro T hT
  have hsub : ([0, 1, 2] : List (Fin 3)) ⊆ T := by
    intro i hi
    obtain ⟨t, ht, he⟩ := (hT.2.2 i hi).1 rfl
    simp only [decide_eq_true_eq] at he; subst he; exact ht
  have := (List.Nodup.subperm (by decide) hsub).length_le
  simpa using this

/-- **F3**: presence with no positive test still needs a kind passing no test. -/
theorem present_needs_compatible (K : List κ) :
    (∃ T, Realizes ev F K true (fun _ => false) T) ↔ ∃ t ∈ K, ∀ i ∈ F, ev i t = false := by
  rw [realizable_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨⟨t, ht, hc⟩, -⟩ := h rfl
    refine ⟨t, ht, fun i hi => ?_⟩
    have := (compatB_iff ev F).1 hc i hi
    cases he : ev i t
    · rfl
    · exact absurd (this he) (by decide)
  · rintro ⟨t, ht, hall⟩
    refine ⟨fun h => by simp at h, fun _ => ⟨⟨t, ht, (compatB_iff ev F).2 fun i hi he => ?_⟩,
      fun i _ hb => by simp at hb⟩⟩
    rw [hall i hi] at he; exact absurd he (by decide)

/-- **Separately realizable, jointly unrealizable**: tests `A`, `B`, `A∧B` over kinds `Bool × Bool`;
the pattern `A = false, B = true, A∧B = true` is realizable for each single test but not jointly. -/
theorem unrealizable_marginals :
    let ev : Fin 3 → Bool × Bool → Bool := fun i t =>
      if i = 0 then t.1 else if i = 1 then t.2 else t.1 && t.2
    let K : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
    let b : Fin 3 → Bool := fun i => i ≠ 0
    (∀ i : Fin 3, RealCond ev [i] K true b) ∧ ¬ RealCond ev [0, 1, 2] K true b := by
  intro ev K b
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [RealCond, compatB, ev, K, b]
  · simp [RealCond, compatB, ev, K, b]

/-- **The witness-function form of realizability.** -/
theorem realCond_iff_witnessFn (K : List κ) (b : ι → Bool) :
    RealCond ev F K true b ↔
      ∃ (w₀ : κ) (w : ι → κ), w₀ ∈ K ∧ compatB ev F b w₀ = true ∧
        ∀ i ∈ F, b i = true → w i ∈ K ∧ compatB ev F b (w i) = true ∧ ev i (w i) = true := by
  classical
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨⟨t0, ht0, hc0⟩, hw⟩ := h rfl
    refine ⟨t0, fun i => if hb : i ∈ F ∧ b i = true then Classical.choose (hw i hb.1 hb.2) else t0,
      ht0, hc0, fun i hi hb => ?_⟩
    simp only [dif_pos (And.intro hi hb)]
    exact Classical.choose_spec (hw i hi hb)
  · rintro ⟨w₀, w, h0, hc0, hw⟩
    exact ⟨fun h => by simp at h, fun _ =>
      ⟨⟨w₀, h0, hc0⟩, fun i hi hb => ⟨w i, (hw i hi hb).1, (hw i hi hb).2.1, (hw i hi hb).2.2⟩⟩⟩

/-- **Limit**: a smallest realizer has one portion per kind; the signature of `[t]` and `[t, t]`
agree while a count differs (`BookIIR.count_not_signature`), so no realizer size certifies a
counting or identity claim. -/
theorem bound_not_counting (t : κ) (i : ι) (hi : ev i t = true) :
    (∀ j, hsig ev [t] j = hsig ev [t, t] j) ∧ ¬ ([t, t].countP (ev i) ≤ 1) :=
  ⟨(count_not_signature ev t i hi).1, (count_not_signature ev t i hi).2.2⟩

end BookIIS.Witness
