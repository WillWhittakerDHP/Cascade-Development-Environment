import Cascade.Answer.Contract
import Cascade.Answer.Unary

/-!
# Cascade.DescriptionCount — counting declared descriptions

**What is counted.**  `countOf I φ W` is the number of **declared descriptions** `x < I.nDesc`
such that the formula `φ`, with its bound description `v 0` read as `x`, holds in the
interpretation `W`.  It is a count of descriptions — of indices of the input's description table —
and nothing else:

* it is **not a number of bearers**: two descriptions that refer to the same furnace both count,
  so a description count of 2 is compatible with one furnace
  (`Cascade.DescriptionCount.Examples.two_descriptions_one_bearer`);
* it is **not a census of candidates**: a candidate bearer is one possible referent of a
  description, which need not be its referent in a given admissible interpretation, and whose
  existence is not asserted by being a candidate
  (`Cascade.DescriptionCount.Examples.candidates_are_not_present_bearers`);
* a number of **distinct bearers present in an admissible interpretation** would need an account
  of co-reference (a quotient of descriptions by identity of referent), of presence and existence,
  and of bearers that no description refers to (`Cascade.unreferred_invisible`).  That account is
  not developed in these books; no theorem here is about it.

`PossibleCount I φ k` says that some admissible interpretation has description count `k`.

**Results.**

* **The interval theorem** (`possibleCount_interval`).  On a free family that passes the global
  guard, with an acyclic organization and a unary reference formula `φ`, the possible description
  counts are exactly the interval `[countLo I φ, countHi I φ]`: `countLo` counts the descriptions
  all of whose candidates satisfy `φ`, `countHi` those some of whose candidates do.  Its
  combinatorial core is `choice_count_interval`.
* **Polar quantifiers are threshold predicates of the count** (`someQ_iff_count`,
  `allQ_iff_count`), but the polar verdicts do not determine the possible counts
  (`Cascade.DescriptionCount.Examples.polar_does_not_determine_count`).
* **Outside the class the interval is wrong.**  Correlations — a constraint coupling two
  descriptions, attributes of a shared bearer — break it
  (`Cascade.DescriptionCount.Examples.interval_wrong_when_coupled`).
* **Two exact procedures** (`possibleCounts`, through `Cascade.Answer.dispatch`): the interval
  procedure on its class, and an enumeration over the answer sets of the `which` family
  (`Inquiry.whichFamily`) for any well-formed input, capped in the number of descriptions and
  in the states of each search.  Both are proved against `Exact`, which fixes the published
  representation: the possible counts **in increasing order, without repetition, each at most
  `nDesc`** (`Exact`, `exact_functional`).

**Status in the language.**  The description count is a mathematical development and a pair of
certified procedures for researchers.  It is **not** a question of `Cascade.ask`: `Cascade.Ask` has
no counting constructor, and no question of the reference language asks "how many things?".
-/

namespace Cascade.DescriptionCount
open Cascade Cascade.Answer Cascade.FinHigraph

/-! ## Counting along `List.range` -/

/-- The number of `x < n` satisfying `p`. -/
def cntR (p : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter p).length

theorem cntR_zero (p : Nat → Bool) : cntR p 0 = 0 := rfl

theorem cntR_succ (p : Nat → Bool) (n : Nat) :
    cntR p (n + 1) = cntR p n + if p n then 1 else 0 := by
  unfold cntR
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : p n <;> simp [h]

theorem cntR_congr {p p' : Nat → Bool} : ∀ n, (∀ x < n, p x = p' x) → cntR p n = cntR p' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [cntR_succ, cntR_succ, cntR_congr n (fun x hx => h x (by omega)), h n (by omega)]

theorem cntR_le (p : Nat → Bool) : ∀ n, cntR p n ≤ n
  | 0 => le_rfl
  | n + 1 => by rw [cntR_succ]; have := cntR_le p n; split <;> omega

theorem cntR_mono {p p' : Nat → Bool} :
    ∀ n, (∀ x < n, p x = true → p' x = true) → cntR p n ≤ cntR p' n
  | 0, _ => le_rfl
  | n + 1, h => by
    rw [cntR_succ, cntR_succ]
    have := cntR_mono n (fun x hx => h x (by omega))
    cases hp : p n
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [h n (by omega) hp]; omega

-- REUSE whole-goal probe: Cascade.DescriptionCount.choice_count_interval
set_option maxHeartbeats 80000 in
#time example {β : Type} [Inhabited β] (C : Nat → List β) (p : β → Bool) :
    ∀ n, (∀ x < n, C x ≠ []) → ∀ k,
      (∃ ρ : Nat → β, (∀ x < n, ρ x ∈ C x) ∧ cntR (fun x => p (ρ x)) n = k) ↔
        cntR (fun x => (C x).all p) n ≤ k ∧ k ≤ cntR (fun x => (C x).any p) n := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.DescriptionCount.choice_count_interval
/-- **The interval lemma.**  Choosing one value per position from nonempty candidate lists, the
achievable numbers of positions whose value satisfies `p` are exactly `[lo, hi]`, where `lo`
counts positions all of whose candidates satisfy `p` and `hi` those some of whose do. -/
theorem choice_count_interval {β : Type} [Inhabited β] (C : Nat → List β) (p : β → Bool) :
    ∀ n, (∀ x < n, C x ≠ []) → ∀ k,
      (∃ ρ : Nat → β, (∀ x < n, ρ x ∈ C x) ∧ cntR (fun x => p (ρ x)) n = k) ↔
        cntR (fun x => (C x).all p) n ≤ k ∧ k ≤ cntR (fun x => (C x).any p) n
  | 0, _, k => by
    simp only [cntR_zero]
    constructor
    · rintro ⟨_, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨_, h2⟩
      exact ⟨fun _ => default, fun _ h => absurd h (Nat.not_lt_zero _), by omega⟩
  | n + 1, hne, k => by
    have hne' : ∀ x < n, C x ≠ [] := fun x hx => hne x (by omega)
    have ih := choice_count_interval C p n hne'
    obtain ⟨c0, cs0, e0⟩ := List.exists_cons_of_ne_nil (hne n (by omega))
    simp only [cntR_succ]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have h1 := (ih (cntR (fun x => p (ρ x)) n)).mp ⟨ρ, fun x hx => hρ x (by omega), rfl⟩
      have hm := hρ n (by omega)
      by_cases ha : (C n).all p = true
      · have : p (ρ n) = true := List.all_eq_true.mp ha _ hm
        have hy : (C n).any p = true := List.any_eq_true.mpr ⟨_, hm, this⟩
        simp only [ha, hy, this, ↓reduceIte]; omega
      · by_cases hy : (C n).any p = true
        · simp only [Bool.not_eq_true] at ha
          simp only [ha, hy, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        · have : p (ρ n) = false := by
            by_contra hc
            exact hy (List.any_eq_true.mpr ⟨_, hm, by simpa using hc⟩)
          simp only [Bool.not_eq_true] at ha hy
          simp only [ha, hy, this, Bool.false_eq_true, ↓reduceIte]; omega
    · intro hk
      -- choose the value at position n, then the rest by the induction hypothesis
      have hlohi := cntR_mono (p := fun x => (C x).all p) (p' := fun x => (C x).any p) n
        (fun x hx hall => by
          obtain ⟨c, cs, e⟩ := List.exists_cons_of_ne_nil (hne' x hx)
          rw [e] at hall ⊢
          simp only [List.all_cons, Bool.and_eq_true] at hall
          simp [hall.1])
      classical
      let extend (ρ : Nat → β) (c : β) : Nat → β := fun x => if x = n then c else ρ x
      have hext : ∀ ρ c, cntR (fun x => p (extend ρ c x)) n = cntR (fun x => p (ρ x)) n :=
        fun ρ c => cntR_congr n (fun x hx => by simp [extend, Nat.ne_of_lt hx])
      have build : ∀ c ∈ C n, ∀ j, (cntR (fun x => (C x).all p) n ≤ j ∧
          j ≤ cntR (fun x => (C x).any p) n) →
          ∃ ρ : Nat → β, (∀ x < n + 1, ρ x ∈ C x) ∧
            cntR (fun x => p (ρ x)) n + (if p (ρ n) then 1 else 0) = j + (if p c then 1 else 0) := by
        intro c hc j hj
        obtain ⟨ρ, hρ, hcnt⟩ := (ih j).mpr hj
        refine ⟨extend ρ c, fun x hx => ?_, ?_⟩
        · by_cases hxn : x = n
          · subst hxn; simp [extend, hc]
          · simp only [extend, hxn, ↓reduceIte]; exact hρ x (by omega)
        · rw [hext, hcnt]; simp [extend]
      by_cases ha : (C n).all p = true
      · have hy : (C n).any p = true := List.any_eq_true.mpr ⟨c0, by rw [e0]; simp,
          List.all_eq_true.mp ha _ (by rw [e0]; simp)⟩
        simp only [ha, hy, ↓reduceIte] at hk
        have hc0 : p c0 = true := List.all_eq_true.mp ha _ (by rw [e0]; simp)
        obtain ⟨ρ, hρ, h⟩ := build c0 (by rw [e0]; simp) (k - 1) ⟨by omega, by omega⟩
        refine ⟨ρ, hρ, ?_⟩
        rw [h, hc0]; simp; omega
      · simp only [Bool.not_eq_true] at ha
        by_cases hy : (C n).any p = true
        · simp only [ha, hy, Bool.false_eq_true, ↓reduceIte] at hk
          obtain ⟨ct, hct, hpt⟩ := List.any_eq_true.mp hy
          obtain ⟨cf, hcf, hpf⟩ : ∃ c ∈ C n, p c = false := by
            by_contra hcon
            push_neg at hcon
            have : (C n).all p = true := List.all_eq_true.mpr (fun c hc => by
              have := hcon c hc; simpa using this)
            rw [ha] at this; cases this
          by_cases hkhi : k ≤ cntR (fun x => (C x).any p) n
          · obtain ⟨ρ, hρ, h⟩ := build cf hcf k ⟨by omega, hkhi⟩
            refine ⟨ρ, hρ, ?_⟩; rw [h, hpf]; simp
          · obtain ⟨ρ, hρ, h⟩ := build ct hct (k - 1) ⟨by omega, by omega⟩
            refine ⟨ρ, hρ, ?_⟩; rw [h, hpt]; simp; omega
        · simp only [Bool.not_eq_true] at hy
          simp only [ha, hy, Bool.false_eq_true, ↓reduceIte] at hk
          have hc0 : p c0 = false := by
            by_contra hcon
            have : (C n).any p = true := List.any_eq_true.mpr ⟨c0, by rw [e0]; simp, by simpa using hcon⟩
            rw [hy] at this; cases this
          obtain ⟨ρ, hρ, h⟩ := build c0 (by rw [e0]; simp) k ⟨by omega, by omega⟩
          refine ⟨ρ, hρ, ?_⟩; rw [h, hc0]; simp

/-! ## The description count -/

open Classical in
/-- The number of declared descriptions satisfying `φ` (bound description `v 0`) in an
interpretation.  A count of descriptions, not of bearers. -/
noncomputable def countOf (I : Input) (φ : Fml) (W : World) : Nat :=
  cntR (fun x => decide (fsem I W I.laws [x] φ)) I.nDesc

/-- `k` is a possible description count: some admissible interpretation has count `k`. -/
def PossibleCount (I : Input) (φ : Fml) (k : Nat) : Prop :=
  ∃ W, Admissible I W ∧ countOf I φ W = k

theorem countOf_le (I : Input) (φ : Fml) (W : World) : countOf I φ W ≤ I.nDesc := cntR_le _ _

/-! ## The interval theorem on free families -/

/-- Descriptions all of whose candidates satisfy `φ`. -/
def countLo (I : Input) (φ : Fml) : Nat := cntR (fun x => (I.candOf x).all (uev I.org · φ)) I.nDesc
/-- Descriptions some of whose candidates satisfy `φ`. -/
def countHi (I : Input) (φ : Fml) : Nat := cntR (fun x => (I.candOf x).any (uev I.org · φ)) I.nDesc

/-- **Possible counts on a free family form the interval `[countLo, countHi]`.** -/
theorem possibleCount_interval {I : Input} {φ : Fml} (hf : freeFamily I = true) (hg : globalGuard I = true)
    (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) (k : Nat) :
    PossibleCount I φ k ↔ countLo I φ ≤ k ∧ k ≤ countHi I φ := by
  have hne : ∀ x < I.nDesc, I.candOf x ≠ [] := by
    intro x hx
    unfold Input.candOf; simp only [hx, ↓reduceIte]; exact globalGuard_spec hg x hx
  have hev : ∀ (W : World) x, @decide (fsem I W I.laws [x] φ) (Classical.propDecidable _) =
      uev I.org (W.ref x) φ := by
    intro W x
    have e := (fsem_usem I W I.laws x [] φ hu).trans (uev_iff I.org hc _ φ hu).symm
    by_cases hx : fsem I W I.laws [x] φ
    · rw [@decide_eq_true _ (Classical.propDecidable _) hx]; exact (e.mp hx).symm
    · rw [@decide_eq_false _ (Classical.propDecidable _) hx]
      cases hu' : uev I.org (W.ref x) φ
      · rfl
      · exact absurd (e.mpr hu') hx
  unfold countLo countHi
  rw [← choice_count_interval (fun x => I.candOf x) (fun c => uev I.org c φ) I.nDesc hne k]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨W.ref, fun x _ => hW.dom x, ?_⟩
    unfold countOf
    exact cntR_congr _ (fun x _ => by rw [hev])
  · rintro ⟨ρ, hρ, rfl⟩
    let W : World := ⟨fun d => if d < I.nDesc then ρ d else none, fun _ => true, fun _ _ => false⟩
    refine ⟨W, (admissible_freeFamily_iff hf W).mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
    · by_cases hd : d < I.nDesc
      · simp only [W, hd, ↓reduceIte]; exact hρ d hd
      · simp only [W, hd, ↓reduceIte]; unfold Input.candOf; simp [hd]
    · unfold countOf
      exact cntR_congr _ (fun x hx => by rw [hev]; simp [W, hx])


/-! ## Polar quantifiers as threshold predicates of the count -/

theorem someQ_iff_count (I : Input) (φ : Fml) (W : World) :
    fsem I W I.laws [] (.someQ .tt φ) ↔ 1 ≤ countOf I φ W := by
  rw [fsem]
  unfold countOf cntR
  constructor
  · rintro ⟨x, hx, -, hφ⟩
    apply List.length_pos_of_mem (a := x)
    simp [List.mem_filter, hx, hφ]
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    refine ⟨x, hx.1, ?_, hx.2⟩
    rw [fsem]; trivial

theorem allQ_iff_count (I : Input) (φ : Fml) (W : World) :
    fsem I W I.laws [] (.allQ .tt φ) ↔ countOf I φ W = I.nDesc := by
  rw [fsem]
  have htt : ∀ x, fsem I W I.laws [x] .tt := fun x => by rw [fsem]; trivial
  unfold countOf cntR
  constructor
  · intro h
    rw [List.filter_eq_self.mpr (fun x hx => by
      simp only [decide_eq_true_eq]; exact h x (List.mem_range.mp hx) (htt x))]
    simp
  · intro h x hx _
    have hall := List.length_filter_eq_length_iff.mp (by rw [h]; simp)
    have := hall x (List.mem_range.mpr hx)
    simpa using this


/-! ## The published answer and its representation contract -/

/-- A description-count question: an input and a formula in the bound description `v 0`. -/
structure CountQuestion where
  I : Input
  φ : Fml

/-- The possible description counts, or the verdict that the family is empty. -/
inductive CountAnswer where
  | noAdmissible
  /-- the possible description counts, increasing, without repetitions -/
  | possible (ks : List Nat)
  deriving Repr, DecidableEq

/-- **The exact contract.**  `noAdmissible` exactly when the admissible family is empty;
otherwise the list holds exactly the possible description counts, strictly increasing, each at
most the number of declared descriptions. -/
def Exact (a : CountQuestion) : CountAnswer → Prop
  | .noAdmissible => ¬ ∃ W, Admissible a.I W
  | .possible ks => (∃ W, Admissible a.I W) ∧ (∀ k, PossibleCount a.I a.φ k ↔ k ∈ ks) ∧
      ks.Pairwise (· < ·) ∧ ∀ k ∈ ks, k ≤ a.I.nDesc

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {l l' : List Nat} (h : l.Pairwise (· < ·))
    (h' : l'.Pairwise (· < ·)) (hm : ∀ k, k ∈ l ↔ k ∈ l') : l = l' := by
  have hn : l.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  have hn' : l'.Nodup := h'.imp (fun hab => Nat.ne_of_lt hab)
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hn hn').mpr hm
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (Nat.lt_trans hab hba) (Nat.lt_irrefl a)) h h' hp

-- REUSE whole-goal probe: Cascade.DescriptionCount.exact_functional
set_option maxHeartbeats 80000 in
#time example (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.DescriptionCount.exact_functional
/-- **The representation is canonical**: a description-count question has exactly one exact
answer. -/
theorem exact_functional (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  cases x with
  | noAdmissible =>
    cases y with
    | noAdmissible => rfl
    | possible ks => exact absurd hy.1 hx
  | possible ks =>
    cases y with
    | noAdmissible => exact absurd hx.1 hy
    | possible ks' =>
      congr 1
      exact eq_of_pairwise_lt_of_mem_iff hx.2.2.1 hy.2.2.1
        (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))

/-- The canonical list of a set of counts bounded by `n`: `0 … n`, filtered. -/
def canon (n : Nat) (mem : Nat → Bool) : List Nat := (List.range (n + 1)).filter mem

theorem canon_pairwise (n : Nat) (mem : Nat → Bool) : (canon n mem).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem canon_le {n : Nat} {mem : Nat → Bool} {k : Nat} (h : k ∈ canon n mem) : k ≤ n := by
  simp only [canon, List.mem_filter, List.mem_range] at h; omega

theorem mem_canon {n : Nat} {mem : Nat → Bool} {k : Nat} : k ∈ canon n mem ↔ k ≤ n ∧ mem k = true := by
  simp only [canon, List.mem_filter, List.mem_range, Nat.lt_succ_iff]

/-! ## The interval procedure -/

/-- The interval procedure: the global guard, then the canonical list of `[countLo, countHi]`. -/
def intervalCounts (a : CountQuestion) : RouteOut CountAnswer :=
  if globalGuardFast a.I then
    let lo := countLo a.I a.φ
    let hi := countHi a.I a.φ
    .answer (.possible (canon a.I.nDesc (fun k => decide (lo ≤ k ∧ k ≤ hi))))
  else .answer .noAdmissible

theorem intervalCounts_exact (a : CountQuestion) (v : CountAnswer)
    (hp : freeFamily a.I = true ∧ a.I.org.H.acyclicCheck = true ∧ uf a.φ = true)
    (h : intervalCounts a = .answer v) : Exact a v := by
  obtain ⟨hf, hc, hu⟩ := hp
  unfold intervalCounts at h
  rw [globalGuardFast_eq] at h
  cases hg : globalGuard a.I with
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte, RouteOut.answer.injEq] at h
    subst h; exact noAdmissible_of_globalGuard_false hg
  | true =>
    simp only [hg, ↓reduceIte, RouteOut.answer.injEq] at h
    subst h
    refine ⟨freeFamily_admissible_of_guard hf hg, fun k => ?_, canon_pairwise _ _,
      fun k hk => canon_le hk⟩
    rw [possibleCount_interval hf hg hc hu k, mem_canon]
    simp only [decide_eq_true_eq]
    constructor
    · intro hk
      refine ⟨?_, hk⟩
      have := cntR_le (fun x => (a.I.candOf x).any (uev a.I.org · a.φ)) a.I.nDesc
      unfold countHi at hk; omega
    · exact fun h => h.2

/-! ## The enumeration over the `which` family -/

/-- A subset of `range n` characterized by a predicate has the predicate's count as length. -/
theorem length_of_char {n : Nat} {S : List Nat} (hS : S.Sublist (List.range n))
    (p : Nat → Bool) (h : ∀ x < n, (x ∈ S ↔ p x = true)) : S.length = cntR p n := by
  unfold cntR
  have hnd : S.Nodup := (List.nodup_range).sublist hS
  have hnd' : ((List.range n).filter p).Nodup := (List.nodup_range).filter _
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup hnd hnd']
  intro x
  simp only [List.mem_filter, List.mem_range]
  constructor
  · intro hx
    have hxn : x < n := List.mem_range.mp (hS.subset hx)
    exact ⟨hxn, (h x hxn).mp hx⟩
  · rintro ⟨hxn, hp⟩; exact (h x hxn).mpr hp

-- REUSE whole-goal probe: Cascade.DescriptionCount.whichHolds_tt_iff
set_option maxHeartbeats 80000 in
#time example (I : Input) (φ : Fml) (W : World) (x : Nat) :
    Inquiry.WhichHolds I .tt φ W x ↔ x < I.nDesc ∧ fsem I W I.laws [x] φ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.DescriptionCount.whichHolds_tt_iff
theorem whichHolds_tt_iff (I : Input) (φ : Fml) (W : World) (x : Nat) :
    Inquiry.WhichHolds I .tt φ W x ↔ x < I.nDesc ∧ fsem I W I.laws [x] φ := by
  unfold Inquiry.WhichHolds
  have : fsem I W I.laws [x] .tt := by rw [fsem]; trivial
  simp [this]

/-- Possible counts read from a `which` family: sizes of the subsets reported `yes`-possible. -/
def familySizes (n : Nat) (fam : List (List Nat × Outcome)) : List Nat :=
  canon n (fun k => fam.any (fun e => (Inquiry.outPoss e.2).has .yes && e.1.length == k))

/-- The enumeration procedure: one reference search per subset of the declared descriptions
(`2 ^ nDesc` searches), refused above `cap` descriptions; each search holds at most `states`
frontier states.  Neither number bounds time. -/
def familyCounts (cap states : Nat) (a : CountQuestion) : RouteOut CountAnswer :=
  match Inquiry.whichFamily a.I .tt a.φ (List.range a.I.nDesc) cap (some states) with
  | none => .decline (.resource "description-count enumeration: declared descriptions above the cap" cap)
  | some fam =>
    if fam.all (fun e => Inquiry.isVerdict e.2) then
      let ks := familySizes a.I.nDesc fam
      if ks.isEmpty then .answer .noAdmissible else .answer (.possible ks)
    else .decline (.resource "description-count enumeration: a subset search reached the state allowance" states)

theorem familyCounts_exact (cap states : Nat) (a : CountQuestion) (v : CountAnswer)
    (hp : a.I.checkWF = true ∧ Inquiry.whichOK a.I .tt a.φ = true)
    (h : familyCounts cap states a = .answer v) : Exact a v := by
  obtain ⟨hwf, hw⟩ := hp
  unfold familyCounts at h
  split at h
  · cases h
  · rename_i fam hfam
    split at h
    · rename_i hall
      have hC : ∀ W x, Admissible a.I W → Inquiry.WhichHolds a.I .tt a.φ W x →
          x ∈ List.range a.I.nDesc := fun W x _ hx => List.mem_range.mpr hx.1
      obtain ⟨hsound, hcomplete⟩ := Inquiry.whichFamily_correct a.I .tt a.φ hwf hw hfam hall hC
      have hsub : ∀ e ∈ fam, e.1.Sublist (List.range a.I.nDesc) := by
        unfold Inquiry.whichFamily at hfam
        split at hfam
        · cases hfam
          intro e he
          obtain ⟨S, hS, rfl⟩ := List.mem_map.mp he
          exact List.mem_sublists.mp hS
        · cases hfam
      have hcount : ∀ W, Admissible a.I W → ∀ e ∈ fam,
          (∀ x < a.I.nDesc, (x ∈ e.1 ↔ Inquiry.WhichHolds a.I .tt a.φ W x)) →
          e.1.length = countOf a.I a.φ W := by
        intro W _ e he hx
        unfold countOf
        classical
        refine length_of_char (hsub e he) _ (fun x hxn => ?_)
        rw [hx x hxn, whichHolds_tt_iff]; simp [hxn]
      have key : ∀ k, PossibleCount a.I a.φ k ↔ k ∈ familySizes a.I.nDesc fam := by
        intro k
        simp only [familySizes, canon, List.mem_filter, List.mem_range, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨W, hW, rfl⟩
          obtain ⟨e, he, hy, hx⟩ := hcomplete W hW
          refine ⟨by have := countOf_le a.I a.φ W; omega, e, he, hy, hcount W hW e he hx⟩
        · rintro ⟨_, e, he, hy, hl⟩
          obtain ⟨W, hW, hx⟩ := hsound e he hy
          exact ⟨W, hW, by rw [← hl, hcount W hW e he hx]⟩
      dsimp only at h
      split at h
      · rename_i hemp
        simp only [RouteOut.answer.injEq] at h; subst h
        rintro ⟨W, hW⟩
        have := (key _).mp ⟨W, hW, rfl⟩
        rw [List.isEmpty_iff] at hemp; rw [hemp] at this; simp at this
      · simp only [RouteOut.answer.injEq] at h; subst h
        rename_i hne
        refine ⟨?_, key, canon_pairwise _ _, fun k hk => canon_le hk⟩
        obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (by simpa using hne)
        obtain ⟨W, hW, _⟩ := (key k).mpr hk
        exact ⟨W, hW⟩
    · cases h

/-! ## The two procedures, dispatched -/

/-- The two certified procedures, named. -/
inductive Method where
  | interval
  | whichFamily
  deriving DecidableEq, Repr

/-- The interval procedure as a certified route. -/
def intervalRoute : Route Method CountQuestion CountAnswer Exact where
  id := .interval
  Pre := fun a => freeFamily a.I = true ∧ a.I.org.H.acyclicCheck = true ∧ uf a.φ = true
  cls := fun a => freeFamily a.I && a.I.org.H.acyclicCheck && uf a.φ
  cls_sound := fun a h => by simpa [Bool.and_eq_true, and_assoc] using h
  exec := intervalCounts
  agree := intervalCounts_exact

/-- The enumeration procedure as a certified route. -/
def familyRoute (cap states : Nat) : Route Method CountQuestion CountAnswer Exact where
  id := .whichFamily
  Pre := fun a => a.I.checkWF = true ∧ Inquiry.whichOK a.I .tt a.φ = true
  cls := fun a => a.I.checkWF && Inquiry.whichOK a.I .tt a.φ
  cls_sound := fun a h => by simpa [Bool.and_eq_true] using h
  exec := familyCounts cap states
  agree := familyCounts_exact cap states

def validate (a : CountQuestion) : Option Decline :=
  if a.I.checkWF then
    if Inquiry.whichOK a.I .tt a.φ then none
    else some (.outOfScope "the counted formula must be scoped with one bound description v 0")
  else some (.malformed "input not well formed (Cascade.Input.checkWF)")

/-- **The possible description counts**: the interval procedure where it applies, otherwise the
enumeration with at most `cap` descriptions and `states` frontier states per search.  A count of
declared descriptions, not of bearers; not a question of `Cascade.ask`. -/
def possibleCounts (cap states : Nat) (a : CountQuestion) : Out Method CountAnswer :=
  dispatch validate [intervalRoute, familyRoute cap states] a

/-- **Exactness of the published answer.** -/
theorem possibleCounts_exact {cap states : Nat} {a : CountQuestion} {v : CountAnswer} {m : Method}
    (h : possibleCounts cap states a = .answered v m) : Exact a v :=
  dispatch_sound h

/-- Whichever procedure answers, the answer is the same (the contract is functional). -/
theorem possibleCounts_agree {cap states cap' states' : Nat} {a : CountQuestion}
    {v w : CountAnswer} {m m' : Method}
    (h : possibleCounts cap states a = .answered v m)
    (h' : dispatch validate [familyRoute cap' states'] a = .answered w m') : v = w :=
  answers_agree exact_functional h h'

end Cascade.DescriptionCount
