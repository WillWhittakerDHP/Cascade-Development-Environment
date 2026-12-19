import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Determination
import Mathlib.Data.Finset.Basic
import Mathlib.Order.WellFounded

/-!
# Book I · Sufficient admissible evidence (1March06, Inquiry B)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. Imports
`Determination`; it is not modified.

## Question

Given a stated class of admissible readouts, which readouts or finite combinations settle a query
on the current family? r6 shows that without a class the question is trivial: the query's own
indicator is the coarsest determining record (`Determination.indicator_coarsest`).

## Account

* **The class is declared before the query.** Readouts are indexed by `ι`, with
  `obs : ι → σ → V`. The class is a parameter of every definition; no definition mentions a query
  when forming it. `indicator_in_class_trivial` records why: if the class contains the query's
  indicator, a one-readout option settles it by construction, so an audit must reject a class whose
  only warrant for including a readout is that it answers the query.
* **Settling.** A finite option `J : Finset ι` settles `φ` on `F` when the combined readout of `J`
  determines `φ` on `F` (`Settles`, via r6 `DeterminesOn`). Equivalently, every yes-account and
  no-account of `F` are separated by some readout in `J` (`settles_iff_separates`). Settling is
  monotone in the option (`settles_mono`) and in the family (`settles_restrict`).
* **Existence and minimality.** If some finite option settles, an inclusion-minimal one exists
  (`exists_minimal`). Minimal options can be several and incomparable, with no readout equal to the
  query's indicator (`incomparable_minimal_options`; narrow control: its two minimal options differ
  only by two readouts with the same values, so it shows incomparability of *options*, not of
  information; the nondegenerate demonstration is `Population.probe_options`). On an empty family every query is settled by
  the empty option (inherited `determinesOn_empty`); minimality claims are meaningful only on
  inhabited families.
* **Uniqueness.** Two sufficient conditions justify a unique minimal option: closure of settling
  options under intersection (`minimal_unique_of_inter_closed`), and the case where the readouts
  that are individually *necessary* already settle (`necessary_unique_minimal`).
* **Jointly sufficient.** Two admissible readouts can settle a query that neither settles alone
  (`pair_settles_neither_alone`).
* **Discriminators.** On a family with mixed answers, a settling option contains a discriminator: a
  readout separating a surviving yes-account from a surviving no-account
  (`discriminator_of_settles_mixed`). If some yes/no pair agrees on every admissible readout, no
  option settles (`no_option_of_indistinguishable`); that obstruction is returned in place of the
  indicator.
* **In the class versus performable.** A separate predicate `Perform` marks the readouts the
  evidence permits us to perform. The class can contain a discriminator while no performable
  option settles (`discriminator_not_performable`; narrow control: its discriminator is the query's
  indicator, so it shows only that performability is a separate premise; the nondegenerate
  demonstration is `Population.probe_obstruction`). Mathematics selects among *declared* readouts;
  it does not make a readout performable.

No axiom, `sorry` or placeholder is used.
-/

universe u v w

namespace CascadeGen9.BookI.Evidence

open Cascade.QuestionStatus CascadeGen9.BookI.Determination

variable {σ : Type u} {ι : Type v} {V : Type w}

/-- The combined readout of a finite option. -/
def comb (obs : ι → σ → V) (J : Finset ι) : σ → (J → V) := fun s i => obs i.1 s

/-- A finite option of admissible readouts settles `φ` on `F`. -/
def Settles (F : σ → Prop) (obs : ι → σ → V) (φ : σ → Prop) (J : Finset ι) : Prop :=
  DeterminesOn F (comb obs J) φ

/-- An inclusion-minimal settling option. -/
def MinimalSettles (F : σ → Prop) (obs : ι → σ → V) (φ : σ → Prop) (J : Finset ι) : Prop :=
  Settles F obs φ J ∧ ∀ K, K ⊂ J → ¬ Settles F obs φ K

/-- **Settling is separation.** -/
theorem settles_iff_separates {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop} {J : Finset ι} :
    Settles F obs φ J ↔
      ∀ s t, F s → F t → φ s → ¬ φ t → ∃ i ∈ J, obs i s ≠ obs i t := by
  unfold Settles
  rw [determinesOn_iff]
  constructor
  · intro h s t hs ht hφ hψ
    by_contra hall
    push Not at hall
    have he : comb obs J s = comb obs J t := funext fun i => hall i.1 i.2
    exact hψ ((h s t hs ht he).mp hφ)
  · intro h s t hs ht he
    have key : ∀ a b, F a → F b → comb obs J a = comb obs J b → φ a → φ b := by
      intro a b ha hb hab hφ
      by_contra hψ
      obtain ⟨i, hi, hne⟩ := h a b ha hb hφ hψ
      exact hne (congrFun hab ⟨i, hi⟩)
    exact ⟨key s t hs ht he, key t s ht hs he.symm⟩

theorem settles_mono {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop} {J K : Finset ι}
    (hJK : J ⊆ K) (h : Settles F obs φ J) : Settles F obs φ K := by
  rw [settles_iff_separates] at h ⊢
  intro s t hs ht hφ hψ
  obtain ⟨i, hi, hne⟩ := h s t hs ht hφ hψ
  exact ⟨i, hJK hi, hne⟩

theorem settles_restrict {F G : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop} {J : Finset ι}
    (hGF : G ≤ F) (h : Settles F obs φ J) : Settles G obs φ J :=
  determinesOn_mono hGF h

/-- **Smuggling control.** If the class contains the query's indicator, one readout settles it, by
construction. -/
theorem indicator_in_class_trivial [DecidablePred (fun _ : ι => True)] (F : σ → Prop)
    (φ : σ → Prop) [DecidablePred φ] (obs : ι → σ → Bool) (i : ι)
    (hi : ∀ s, obs i s = decide (φ s)) : Settles F obs φ {i} := by
  rw [settles_iff_separates]
  intro s t _ _ hφ hψ
  refine ⟨i, Finset.mem_singleton_self i, ?_⟩
  rw [hi, hi]; simp [hφ, hψ]

/-! ## Existence, minimality, uniqueness -/

/-- **A minimal settling option exists below any settling option.** -/
theorem exists_minimal {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop} {J : Finset ι}
    (h : Settles F obs φ J) : ∃ K ⊆ J, MinimalSettles F obs φ K := by
  classical
  obtain ⟨K, ⟨hKJ, hK⟩, hmin⟩ := (wellFounded_lt (α := Finset ι)).has_min
    {K | K ⊆ J ∧ Settles F obs φ K} ⟨J, subset_rfl, h⟩
  exact ⟨K, hKJ, hK, fun K' hK'K hS => hmin K' ⟨(hK'K.1).trans hKJ, hS⟩ hK'K⟩

/-- **Uniqueness from intersection-closure.** -/
theorem minimal_unique_of_inter_closed [DecidableEq ι] {F : σ → Prop} {obs : ι → σ → V}
    {φ : σ → Prop}
    (hcl : ∀ J K, Settles F obs φ J → Settles F obs φ K → Settles F obs φ (J ∩ K))
    {J K : Finset ι} (hJ : MinimalSettles F obs φ J) (hK : MinimalSettles F obs φ K) : J = K := by
  have hJK : J ⊆ K := by
    by_contra hn
    have hss : J ∩ K ⊂ J := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun he => hn (he ▸ Finset.inter_subset_right)⟩
    exact hJ.2 _ hss (hcl J K hJ.1 hK.1)
  have hKJ : K ⊆ J := by
    by_contra hn
    have hss : K ∩ J ⊂ K := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun he => hn (he ▸ Finset.inter_subset_right)⟩
    exact hK.2 _ hss (hcl K J hK.1 hJ.1)
  exact Finset.Subset.antisymm hJK hKJ

/-- A readout is necessary when the rest of the full class cannot settle without it. -/
def Necessary [Fintype ι] [DecidableEq ι] (F : σ → Prop) (obs : ι → σ → V) (φ : σ → Prop)
    (i : ι) : Prop :=
  ¬ Settles F obs φ (Finset.univ.erase i)

/-- **Every settling option contains every necessary readout.** -/
theorem necessary_mem [Fintype ι] [DecidableEq ι] {F : σ → Prop} {obs : ι → σ → V}
    {φ : σ → Prop} {J : Finset ι} (hJ : Settles F obs φ J) {i : ι} (hi : Necessary F obs φ i) :
    i ∈ J := by
  by_contra hn
  exact hi (settles_mono (fun j hj => Finset.mem_erase.2 ⟨fun he => hn (he ▸ hj), Finset.mem_univ j⟩) hJ)

/-- **Uniqueness from necessity.** If the necessary readouts already settle the query, they form
the unique minimal settling option. -/
theorem necessary_unique_minimal [Fintype ι] [DecidableEq ι] {F : σ → Prop} {obs : ι → σ → V}
    {φ : σ → Prop} [DecidablePred (Necessary F obs φ)]
    (hN : Settles F obs φ (Finset.univ.filter (Necessary F obs φ))) {J : Finset ι}
    (hJ : MinimalSettles F obs φ J) : J = Finset.univ.filter (Necessary F obs φ) := by
  have hsub : Finset.univ.filter (Necessary F obs φ) ⊆ J := fun i hi =>
    necessary_mem hJ.1 (Finset.mem_filter.1 hi).2
  by_contra hne
  exact hJ.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne h.symm⟩) hN

/-- **Several incomparable minimal options, none containing the query's indicator.** Accounts
`Bool × Bool`; query "the coordinates agree". Readouts: `0` and `2` are two instruments on the first
coordinate, `1` on the second. No readout is the query's indicator. Options `{0, 1}` and `{2, 1}`
are both minimal and incomparable. (Revision after review finding R-F1a: the first example used the
query's indicator as a readout.) **Scope (1March07 release review):** readouts `0` and `2` are
duplicate instruments with identical values, so the two options carry the same information; this
control establishes incomparability of options under inclusion only. See `Population.probe_options`
for incomparable minimal options carrying different information. -/
theorem incomparable_minimal_options :
    let F : Bool × Bool → Prop := fun _ => True
    let obs : Fin 3 → Bool × Bool → Bool := fun i s => if i = 1 then s.2 else s.1
    let φ : Bool × Bool → Prop := fun s => s.1 = s.2
    (∀ i, ∃ s t, obs i s = obs i t ∧ φ s ∧ ¬ φ t) ∧
      MinimalSettles F obs φ {0, 1} ∧ MinimalSettles F obs φ {2, 1} ∧
      ¬ ({0, 1} : Finset (Fin 3)) ⊆ {2, 1} ∧ ¬ ({2, 1} : Finset (Fin 3)) ⊆ {0, 1} := by
  intro F obs φ
  have blocked : ∀ (J : Finset (Fin 3)) (s t : Bool × Bool), φ s → ¬ φ t →
      (∀ i ∈ J, obs i s = obs i t) → ¬ Settles F obs φ J := fun J s t hφ hψ h hS => by
    obtain ⟨i, hi, hne⟩ := settles_iff_separates.1 hS s t trivial trivial hφ hψ
    exact hne (h i hi)
  have pairs : ∀ a : Fin 3, a ≠ 1 → Settles F obs φ {a, 1} := by
    intro a ha
    rw [settles_iff_separates]
    rintro ⟨x, y⟩ ⟨x', y'⟩ - - hφ hψ
    simp only [φ] at hφ hψ
    subst hφ
    by_cases hx : x = x'
    · subst hx; exact ⟨1, by simp, by simp [obs]; exact hψ⟩
    · exact ⟨a, by simp, by simp [obs, ha]; exact hx⟩
  have no_single : ∀ a : Fin 3, ¬ Settles F obs φ {a} := by
    intro a
    by_cases ha : a = 1
    · subst ha; exact blocked _ (true, true) (false, true) rfl (by simp [φ])
        (by intro i hi; rw [Finset.mem_singleton] at hi; subst hi; rfl)
    · exact blocked _ (true, true) (true, false) rfl (by simp [φ])
        (by intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [obs, ha])
  have sub_pair : ∀ (K : Finset (Fin 3)) (x y : Fin 3), K ⊂ {x, y} → K ⊆ {x} ∨ K ⊆ {y} := by
    intro K x y hK
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · exact absurd (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) hK.2
      · left; intro z hz
        rcases Finset.mem_insert.1 (hK.1 hz) with rfl | h
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton] at h; subst h; exact absurd hz hy
    · right; intro z hz
      rcases Finset.mem_insert.1 (hK.1 hz) with rfl | h
      · exact absurd hz hx
      · exact h
  have minimal : ∀ a : Fin 3, a ≠ 1 → MinimalSettles F obs φ {a, 1} := fun a ha =>
    ⟨pairs a ha, fun K hK hS => by
      rcases sub_pair K a 1 hK with h | h
      · exact no_single a (settles_mono h hS)
      · exact no_single 1 (settles_mono h hS)⟩
  refine ⟨fun i => ?_, minimal 0 (by decide), minimal 2 (by decide), by decide, by decide⟩
  by_cases hi : i = 1
  · exact ⟨(true, true), (false, true), by simp [obs, hi], rfl, by simp [φ]⟩
  · exact ⟨(true, true), (true, false), by simp [obs, hi], rfl, by simp [φ]⟩

/-- **A pair settles what neither member settles alone** (the r6 coordinates example as an
admissible class of two readouts). -/
theorem pair_settles_neither_alone :
    let F : Bool × Bool → Prop := fun _ => True
    let obs : Bool → Bool × Bool → Bool := fun i s => if i then s.1 else s.2
    let φ : Bool × Bool → Prop := fun s => s.1 ≠ s.2
    ¬ Settles F obs φ {true} ∧ ¬ Settles F obs φ {false} ∧ Settles F obs φ {true, false} := by
  intro F obs φ
  refine ⟨?_, ?_, ?_⟩
  · rw [settles_iff_separates]; intro h
    obtain ⟨i, hi, hne⟩ := h (true, false) (true, true) trivial trivial (by simp [φ]) (by simp [φ])
    rw [Finset.mem_singleton] at hi; subst hi; exact hne rfl
  · rw [settles_iff_separates]; intro h
    obtain ⟨i, hi, hne⟩ := h (false, true) (true, true) trivial trivial (by simp [φ]) (by simp [φ])
    rw [Finset.mem_singleton] at hi; subst hi; exact hne rfl
  · rw [settles_iff_separates]
    rintro ⟨a, b⟩ ⟨c, d⟩ - - hφ hψ
    simp only [φ, ne_eq, not_not] at hφ hψ
    subst hψ
    by_cases hac : a = c
    · subst hac; exact ⟨false, by simp, by simp [obs]; exact fun h => hφ h.symm⟩
    · exact ⟨true, by simp, by simp [obs]; exact hac⟩

/-! ## Discriminators and obstruction -/

/-- **A settling option on a mixed family contains a discriminator.** -/
theorem discriminator_of_settles_mixed {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop}
    {J : Finset ι} (hS : Settles F obs φ J) (hm : MixedAnswers F φ) :
    ∃ i ∈ J, ∃ s t, F s ∧ φ s ∧ F t ∧ ¬ φ t ∧ obs i s ≠ obs i t := by
  obtain ⟨⟨s, hs, hφ⟩, ⟨t, ht, hψ⟩⟩ := hm
  obtain ⟨i, hi, hne⟩ := settles_iff_separates.1 hS s t hs ht hφ hψ
  exact ⟨i, hi, s, t, hs, hφ, ht, hψ, hne⟩

/-- **Obstruction.** If some surviving yes-account and no-account agree on every admissible
readout, no option settles the query. -/
theorem no_option_of_indistinguishable {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop}
    {s t : σ} (hs : F s) (ht : F t) (hφ : φ s) (hψ : ¬ φ t) (hsame : ∀ i, obs i s = obs i t) :
    ∀ J, ¬ Settles F obs φ J := by
  intro J hJ
  obtain ⟨i, -, hne⟩ := settles_iff_separates.1 hJ s t hs ht hφ hψ
  exact hne (hsame i)

/-- **Full-class criterion.** For a finite class, the whole class settles exactly when no surviving
yes/no pair is indistinguishable by every readout. -/
theorem univ_settles_iff [Fintype ι] {F : σ → Prop} {obs : ι → σ → V} {φ : σ → Prop} :
    Settles F obs φ Finset.univ ↔
      ¬ ∃ s t, F s ∧ F t ∧ φ s ∧ ¬ φ t ∧ ∀ i, obs i s = obs i t := by
  constructor
  · rintro h ⟨s, t, hs, ht, hφ, hψ, hsame⟩
    exact no_option_of_indistinguishable hs ht hφ hψ hsame _ h
  · intro h
    rw [settles_iff_separates]
    intro s t hs ht hφ hψ
    by_contra hall
    push Not at hall
    exact h ⟨s, t, hs, ht, hφ, hψ, fun i => hall i (Finset.mem_univ i)⟩

/-- Settling restricted to performable readouts. -/
def PerformableSettles (Perform : ι → Prop) (F : σ → Prop) (obs : ι → σ → V) (φ : σ → Prop)
    (J : Finset ι) : Prop :=
  (∀ i ∈ J, Perform i) ∧ Settles F obs φ J

/-- **In the class is not performable.** The class contains a discriminator (readout `true`),
which the evidence does not permit; the performable readout (`false`) cannot settle; no performable
option settles. **Scope (1March07 release review):** the discriminator here is the query's own
indicator, so this control shows only that performability is a premise separate from membership in the
class; `Population.probe_obstruction` is the nondegenerate obstruction. -/
theorem discriminator_not_performable :
    let F : Bool → Prop := fun _ => True
    let obs : Bool → Bool → Bool := fun i s => if i then s else false
    let Perform : Bool → Prop := fun i => i = false
    let φ : Bool → Prop := fun s => s = true
    Settles F obs φ {true} ∧ ∀ J, ¬ PerformableSettles Perform F obs φ J := by
  intro F obs Perform φ
  refine ⟨?_, fun J ⟨hP, hS⟩ => ?_⟩
  · rw [settles_iff_separates]
    intro s t _ _ hφ hψ
    exact ⟨true, Finset.mem_singleton_self _, by simp only [obs, ite_true]; rw [hφ]; exact fun h => hψ h.symm⟩
  · obtain ⟨i, hi, hne⟩ := settles_iff_separates.1 hS true false trivial trivial rfl (by simp [φ])
    have := hP i hi
    simp only [Perform] at this
    subst this
    exact hne rfl

end CascadeGen9.BookI.Evidence
