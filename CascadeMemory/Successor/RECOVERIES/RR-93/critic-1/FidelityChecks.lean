import Cascade.Answer.Readings

/-!
# RR-93 critic-1: fidelity checks for RR-92 K0 items

Each section names the K0 item whose wording it tests.  Nothing here is new mathematics; these
checks only test whether a claim as worded follows from the cited definitions and declarations.
-/

namespace RR93Critic
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

/-! ## K0-08: forcing happens at the very member where the answer is possible. -/
theorem pointwise_forced_same_member {S : Space X Sig A} (hp : S.Pointwise) {a : A} {x : X}
    (hb : S.base x) {σ : Sig} (hw : S.within x σ) (hc : S.cons x σ) (he : S.ans x σ = a) :
    ∀ σ', S.within x σ' → S.cons x σ' ∧ S.ans x σ' = a := by
  intro σ' hw'
  obtain ⟨h1, h2⟩ := hp x hb σ σ' hw hw'
  exact ⟨h1.mp hc, (h2 hc).symm.trans he⟩

/-! ## K0-09: every relative reading of `exThree` has field {yes, no}. -/
theorem exThree_field (M : Fin 3 → Bool) : exThree.field M = {Ans.yes, Ans.no} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩
    by_cases hx : x = 1
    · subst hx; right; rfl
    · left; simp [exThree, hx]
  · rintro (rfl | rfl)
    · exact ⟨0, trivial, Or.inl (by decide), by simp [exThree]⟩
    · exact ⟨1, trivial, Or.inl (by decide), by simp [exThree]⟩

/-! ## K0-10: vacuity when some stratum member admits no reading within its contract. -/
theorem vacuous {S : Space X Sig A} {x : X} (hb : S.base x) (hn : ∀ σ, ¬ S.within x σ) :
    (∀ M, ¬ S.Relative M) ∧ S.Invariant ∧ ∀ a, S.Forced a :=
  ⟨fun M hM => hn _ (hM x hb), fun M _ hM _ => absurd (hM x hb) (hn _),
   fun _ => ⟨x, hb, fun σ hw => absurd hw (hn σ)⟩⟩

/-! ## K0-11 / K0-17: the "other value" reading of `exDiffer` gives the empty field. -/
theorem exDiffer_other_field : exDiffer.field (fun x => !x) = ∅ := by
  ext u
  rw [field_mem_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, -, hc, -⟩
  cases x <;> simp [exDiffer] at hc

/-! ## K0-12: family-fixed invariance holds vacuously in `exFixed`. -/
theorem exFixed_fixedInvariant : exFixed.FixedInvariant :=
  fun σ _ h _ => absurd h (fixed_may_not_exist.2 σ)

/-! ## K0-13: the negated-hidden-bit reading of `exHidden` empties the family. -/
theorem exHidden_negHidden_empty : exHidden.family (fun x => !x.2) = ∅ := by
  ext x
  simp only [family, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hc⟩
  cases h : x.2 <;> simp [exHidden, h] at hc

/-! ## K0-16: every relative reading of `exSelf` answers {true, false}. -/
theorem exSelf_relative_field (M : Bool → Bool) (hM : exSelf.Relative M) :
    exSelf.field M = {true, false} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩; cases x <;> simp [exSelf]
  · rintro (rfl | rfl)
    · exact ⟨true, trivial, hM true trivial, rfl⟩
    · exact ⟨false, trivial, hM false trivial, rfl⟩

/-! ## K0-15: uniform ⇒ family-fixed holds for every observation … -/
theorem uniform_fixed {Y : Type} {S : Space X Sig A} (π : X → Y) (h : S.UniformInvariant π) :
    S.FixedInvariant :=
  fun σ σ' hσ hσ' => h _ _ (fixed_relative hσ) (fixed_relative hσ') (fixed_factors π σ)
    (fixed_factors π σ')

/-- … but it is NOT strict for every observation: through a constant observation the two
notions coincide. -/
theorem uniform_const_iff (S : Space X Sig A) :
    S.UniformInvariant (fun _ : X => ()) ↔ S.FixedInvariant := by
  constructor
  · exact uniform_fixed _
  · rintro h M M' hM hM' ⟨g, hg⟩ ⟨g', hg'⟩
    have e1 : M = fun _ => g () := funext hg
    have e2 : M' = fun _ => g' () := funext hg'
    subst e1; subst e2
    exact h _ _ hM hM'

/-- Strictness for SOME observation is available from the library (degenerately, π = id). -/
theorem exDiffer_strict_id : exDiffer.FixedInvariant ∧ ¬ exDiffer.UniformInvariant id := by
  refine ⟨fixedInvariant_not_invariant.1, fun h => fixedInvariant_not_invariant.2 ?_⟩
  exact fun M M' hM hM' => h M M' hM hM' ⟨M, fun _ => rfl⟩ ⟨M', fun _ => rfl⟩

/-! ## K0-18: "some verdict is shared by every relative reading" ↔ invariance needs the converse
lemma `verdict_congr`, which K0-18 does not cite. -/
theorem exists_shared_verdict_iff {S : Space X Sig Ans} :
    (∃ v, ∀ M, S.Relative M → S.verdict M = v) ↔ S.Invariant := by
  constructor
  · rintro ⟨v, h⟩; exact invariant_of_verdicts h
  · intro hi
    by_cases hex : ∃ M, S.Relative M
    · obtain ⟨M0, hM0⟩ := hex
      exact ⟨S.verdict M0, fun M hM => verdict_congr (hi M M0 hM hM0)⟩
    · exact ⟨.noAdmissible, fun M hM => absurd ⟨M, hM⟩ hex⟩

end RR93Critic
