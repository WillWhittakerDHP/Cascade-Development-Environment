import Cascade.Observation
import CascadeMemory.Withdrawal.Resolution

/-!
# How the premise sets for different answers constrain each other

For a question `q` with one answer in each situation, `Cascade.Withdrawal.Warranting` at `fun m a => q m = a` gives the
premise sets that leave no answer but `a`.  These families are upward closed, and a set warranting two answers is
inconsistent and warrants all; with at least two answers there is no other coupling (`exists_warranting_iff`).

If all the premises are consistent together, one set found to warrant `b` shows that no set warrants another answer
(`warranting_eq_empty_of_ne`).  But no menu of comparisons is certain in advance to settle whether `S` warrants `a`, if
it reports only which sets warrant another answer `b`, or only which sets resolve the question: even the full reports
leave this open (`not_resolves_other_answer`, `not_resolves_resolution`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Cascade.Withdrawal (Warranting isUpperSet_warranting)
open Cascade.Observation (Resolves)

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

theorem exists_warranting_iff [Nontrivial A] (U : A → Set (Set P)) :
    (∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A), Warranting (fun m a => q m = a) base prem = U) ↔
      (∀ a, IsUpperSet (U a)) ∧ ∀ a b, a ≠ b → ∀ S ∈ U a, S ∈ U b → ∀ c, S ∈ U c := by
  constructor
  · rintro ⟨M, base, prem, q, rfl⟩
    refine ⟨fun _ => isUpperSet_warranting _, fun a b hab S ha hb c m hm => (hab ((ha m hm).symm.trans (hb m hm))).elim⟩
  · rintro ⟨hU, h⟩
    refine ⟨A × Set P, {x | ∀ c, c ≠ x.1 → x.2 ∉ U c}, fun p x => p ∈ x.2, Prod.fst, funext fun b => Set.ext fun S =>
      ⟨fun hS => ?_, fun hS x hx => by_contra fun hb => hx.1 b (Ne.symm hb) (hU b hx.2 hS)⟩⟩
    by_contra hb
    obtain ⟨a, hab, ha⟩ : ∃ a, a ≠ b ∧ ∀ c, c ≠ a → S ∉ U c := by
      by_cases hc : ∃ a, S ∈ U a
      · obtain ⟨a, ha⟩ := hc
        exact ⟨a, fun e => hb (e ▸ ha), fun c hca hc => hb (h c a hca S hc ha b)⟩
      · obtain ⟨a, ha⟩ := exists_ne b
        exact ⟨a, ha, fun c _ hS => hc ⟨c, hS⟩⟩
    exact hab (hS (a, S) ⟨ha, fun _ hp => hp⟩)

theorem warranting_eq_empty_of_ne (hc : (fam base prem Set.univ).Nonempty) {a b : A} (hab : a ≠ b)
    {S : Set P} (hS : S ∈ Warranting (fun m a => q m = a) base prem b) :
    Warranting (fun m a => q m = a) base prem a = ∅ := by
  obtain ⟨m, hm⟩ := hc
  refine Set.eq_empty_of_forall_notMem fun T hT => hab ?_
  exact (hT m (fam_anti (Set.subset_univ _) hm)).symm.trans (hS m (fam_anti (Set.subset_univ _) hm))

/-- The families of premise sets warranting each answer, for the questions whose premises are consistent together. -/
def ConsistentFamilies (A P : Type) : Set (A → Set (Set P)) :=
  {U | ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
    (fam base prem Set.univ).Nonempty ∧ Warranting (fun m a => q m = a) base prem = U}

private theorem mem_consistent {B : Set A} (hB : B.Nonempty) :
    (fun a => {_S : Set P | B ⊆ {a}}) ∈ ConsistentFamilies A P := by
  refine ⟨A, B, fun _ _ => True, id, hB.mono fun a ha => ⟨ha, fun _ _ => trivial⟩, funext fun a => Set.ext fun S => ?_⟩
  exact ⟨fun h b hb => h b ⟨hb, fun _ _ => trivial⟩, fun h b hb => h hb.1⟩

theorem not_resolves_other_answer {a b : A} (hab : a ≠ b) (S : Set P) :
    ¬ Resolves (ConsistentFamilies A P) (fun U => U b) (fun U => S ∈ U a) := fun h => by
  have := h _ (mem_consistent (Set.singleton_nonempty a)) _ (mem_consistent (Set.insert_nonempty a {b}))
    (by simp [hab])
  simp [hab.symm] at this

theorem not_resolves_resolution {a b : A} (hab : a ≠ b) (S : Set P) :
    ¬ Resolves (ConsistentFamilies A P) (fun U => ⋃ c, U c) (fun U => S ∈ U a) := fun h => by
  have := h _ (mem_consistent (Set.singleton_nonempty a)) _ (mem_consistent (Set.singleton_nonempty b))
    (by ext; simp)
  simp [hab.symm] at this

end Cascade.Support.Comparisons
