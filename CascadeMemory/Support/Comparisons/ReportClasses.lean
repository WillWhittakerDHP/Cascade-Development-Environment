import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Resolution
import Cascade.Answer.Scope

/-!
# The families left open by a report of possible answers

A question over a catalogue of premises has, at each retained set, its possible answers.  Fix them at some retained
sets. If any question has them, the families of sets that warrant one answer `a` form an interval class
(`warranting_reported_eq_interval`).  A set lies in its lower end as soon as each other answer is excluded by some run
below it.

A scope report gives the answer with all premises, with the warranted ones, with those not added, and with each
unwarranted one left out, as far as these runs are made, answered and shown (`answeredRuns`).  Where an answer stands
for one set of possible answers, the questions with `n` premises and a given report have their families in one such
class (`exists_warranting_mem_reported`).

The families of the questions of one setting need not form an interval class: those of the relational questions with
twenty recorded premises that a bounded enumeration answers `yes` do not
(`Cascade.AskScoped.ScopeReport.EnumeratedFamilies.not_forall_exists_interval`).  Listed relational questions realize
the whole class, for every report (`Cascade.AskScoped.ScopeReport.ListedFamilies.families_eq_reported`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Family.UpperSets.Boundary (Interval)
open Cascade.Support (fam_anti)
open Withdrawal (Warranting isUpperSet_warranting)

variable {A P : Type}

/-- The families of sets warranting `a`, for the questions whose possible answers at each `R ∈ 𝓡` are `ρ R`. -/
def ReportedFamilies (𝓡 : Set (Set P)) (ρ : Set P → Set A) (a : A) : Set (Set (Set P)) :=
  {V | ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
    (∀ R ∈ 𝓡, q '' Support.fam base prem R = ρ R) ∧ Warranting (fun m b => q m = b) base prem a = V}

theorem warranting_reported_eq_interval {𝓡 : Set (Set P)} {ρ : Set P → Set A} {a : A}
    (h : (ReportedFamilies 𝓡 ρ a).Nonempty) :
    ReportedFamilies 𝓡 ρ a =
      Interval {K | ∀ x ≠ a, ∃ R ∈ 𝓡, R ⊆ K ∧ x ∉ ρ R} {K | ∀ R ∈ 𝓡, K ⊆ R → ρ R ⊆ {a}} := by
  have hanti : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ⊆ R' → ρ R' ⊆ ρ R := by
    obtain ⟨_, M, base, prem, q, hρ, -⟩ := h
    intro R hR R' hR' hle
    rw [← hρ R hR, ← hρ R' hR']
    exact Set.image_mono (fam_anti hle)
  ext V
  constructor
  · rintro ⟨M, base, prem, q, hρ, rfl⟩
    refine ⟨isUpperSet_warranting _, fun K hK m hm => ?_, fun K hK R hR hle => ?_⟩
    · by_contra hne
      obtain ⟨R, hR, hle, hx⟩ := hK (q m) hne
      exact hx (hρ R hR ▸ ⟨m, fam_anti hle hm, rfl⟩)
    · rw [← hρ R hR]
      rintro _ ⟨m, hm, rfl⟩
      exact hK m (fam_anti hle hm)
  · rintro ⟨hV, hL, hH⟩
    refine ⟨Set P × A, {m | (∀ R ∈ 𝓡, R ⊆ m.1 → m.2 ∈ ρ R) ∧ (m.1 ∈ V → m.2 = a)}, fun p m => p ∈ m.1, Prod.snd,
      fun R hR => Set.ext fun x => ⟨?_, fun hx => ?_⟩, Set.ext fun K => ⟨fun hK => ?_, fun hK m hm => ?_⟩⟩
    · rintro ⟨m, hm, rfl⟩
      exact hm.1.1 R hR fun p hp => hm.2 p hp
    · exact ⟨(R, x), ⟨⟨fun R' hR' hle => hanti R' hR' R hR hle hx, fun hRV => hH hRV R hR subset_rfl hx⟩,
        fun _ hp => hp⟩, rfl⟩
    · by_contra hKV
      have hn : ¬ ∀ x ≠ a, ∃ R ∈ 𝓡, R ⊆ K ∧ x ∉ ρ R := fun h => hKV (hL h)
      push Not at hn
      obtain ⟨x, hx, hR⟩ := hn
      exact hx (hK (K, x) ⟨⟨hR, fun h => absurd h hKV⟩, fun _ hp => hp⟩)
    · exact hm.1.2 (hV (fun p hp => hm.2 p hp) hK)

section ScopeReport
open Answer

/-- The runs whose answer a scope report shows, each given by the premises it keeps.  A refused run (`notAnalysed`,
`notRun`, `noAnswer`) is not among them. -/
def answeredRuns {ι A : Type} (tags : List Status) (r : ScopeReport ι A) : Set (ℕ → Bool) :=
  {K | (K = fun _ => true) ∧ r.scope ≠ .noAnswer ∨
    K = warrantedSet tags ∧ (r.scope = .warranted ∨ ∃ b, r.scope = .dependsOnUnclassified b) ∨
    K = unaddedSet tags ∧ (∃ b, r.scope = .restsOnAdded b ∨ r.scope = .dependsOnUnclassified b) ∨
    ∃ i, K = allBut i ∧ ((i, .dispensable) ∈ r.ablations ∨ ∃ b, (i, .needed b) ∈ r.ablations)}

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S} {p : S.Policy} {tags : List Status}

theorem exists_correct_of_answeredRuns {q₀ : S.Q} {K : ℕ → Bool}
    (hK : K ∈ answeredRuns tags (Setting.askScoped C p q₀ tags)) :
    ∃ c, ∀ q, Setting.askScoped C p q tags = Setting.askScoped C p q₀ tags → S.Correct (C.keep q K) c := by
  cases h : S.askWith p q₀ with
  | refused w => simp [answeredRuns, Setting.askScoped, h] at hK
  | answered a i =>
    have hr {q} (e : Setting.askScoped C p q tags = Setting.askScoped C p q₀ tags) : S.askWith p q = .answered a i := by
      rw [← Setting.askScoped_reply (C := C) (tags := tags), e, Setting.askScoped_reply, h]
    rcases hK with ⟨rfl, -⟩ | ⟨rfl, hs | ⟨b, hs⟩⟩ | ⟨rfl, b, hs | hs⟩ | ⟨j, rfl, hs | ⟨b, hs⟩⟩
    · exact ⟨a, fun q e => by rw [C.keep_all]; exact Setting.askWith_sound (hr e)⟩
    · exact ⟨a, fun q e => (Setting.scope_warranted (hr e) (e ▸ hs)).2⟩
    · exact ⟨b, fun q e => (Setting.scope_dependsOnUnclassified (hr e) (e ▸ hs)).2.2.1⟩
    · exact ⟨b, fun q e => (Setting.scope_restsOnAdded (hr e) (e ▸ hs)).2.2⟩
    · exact ⟨a, fun q e => (Setting.scope_dependsOnUnclassified (hr e) (e ▸ hs)).2.2.2.1⟩
    · exact ⟨a, fun q e => (Setting.ablation_dispensable (hr e) (e ▸ hs)).2.2⟩
    · exact ⟨b, fun q e => (Setting.ablation_needed (hr e) (e ▸ hs)).2.2.2⟩

theorem exists_warranting_mem_reported {M : S.Q → Type} {base : ∀ q, Set (M q)} {prem : ∀ q, ℕ → M q → Prop}
    {ask : ∀ q, M q → A} {enc : Set A → S.A} (inj : Function.Injective enc)
    (correct : ∀ q K c, S.Correct (C.keep q K) c ↔
      c = enc (ask q '' Support.fam (base q) (prem q) {i | i < C.size q ∧ K i = true}))
    (n : ℕ) (r : ScopeReport S.Id S.A) :
    ∃ ρ : Set (Fin n) → Set A, ∀ q, C.size q = n → Setting.askScoped C p q tags = r → ∀ a,
      Warranting (fun m b => ask q m = b) (base q) (fun i : Fin n => prem q i) a ∈
        ReportedFamilies ((fun K : ℕ → Bool => {i : Fin n | K i = true}) '' answeredRuns tags r) ρ a := by
  by_cases h0 : ∃ q, C.size q = n ∧ Setting.askScoped C p q tags = r
  swap
  · exact ⟨fun _ => ∅, fun q hn hq => absurd ⟨q, hn, hq⟩ h0⟩
  obtain ⟨q₀, hn₀, rfl⟩ := h0
  have key q (hn : C.size q = n) (K : ℕ → Bool) :
      Support.fam (base q) (prem q) {i | i < C.size q ∧ K i = true} =
        Support.fam (base q) (fun i : Fin n => prem q i) {i | K i = true} := by
    subst hn
    ext m
    simp [Support.fam, Fin.forall_iff]
  refine ⟨fun R => ask q₀ '' Support.fam (base q₀) (fun i : Fin n => prem q₀ i) R, fun q hn hq a =>
    ⟨M q, base q, fun i => prem q i, ask q, ?_, rfl⟩⟩
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨c, hc⟩ := exists_correct_of_answeredRuns (C := C) (p := p) hK
  have := inj (((correct q K c).1 (hc q hq)).symm.trans ((correct q₀ K c).1 (hc q₀ rfl)))
  rwa [key q hn, key q₀ hn₀] at this

end ScopeReport

end Cascade.Support.Comparisons
