import CascadeMemory.Matching.Assignment
import Mathlib.Data.Set.Card
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Tauto

/-!
# What coverage says about matching

Two selections of two members each have a matching exactly when coverage holds in both directions; at three members it
need not (`Organization.Lift.Bicover.bicover_no_matching`), and no first-order formula defines matching for selections
of every finite size (`Cascade.Organization.Lift.MatchingUndefinable.matchLift_not_definable`). A matching followed by
a coverage in both directions need not even contain an assignment. Of one factor taken alone, a composite matching
forces its outer coverage and nothing more. A composite assignment forces the same of the first factor; of the second
it forces, when there is a source, only that it relates some pair.
-/

set_option autoImplicit false

namespace Cascade.Matching
open _root_.Organization.Lift

variable {A B C : Type}

theorem matching_iff_cov_of_two {R : A → B → Prop} {U : Set A} {V : Set B} (hU : U.ncard = 2) (hV : V.ncard = 2) :
    Matching R U V ↔ Cov R U V ∧ CovR R U V := by
  refine ⟨fun h => ⟨cov_of_assignment (assignment_of_matching h), covR_of_matching h⟩, fun ⟨h, h'⟩ => ?_⟩
  classical
  obtain ⟨a, a', ha, rfl⟩ := Set.ncard_eq_two.1 hU
  obtain ⟨b, b', hb, rfl⟩ := Set.ncard_eq_two.1 hV
  have key : ∀ c c', c ≠ c' → ({b, b'} : Set B) = {c, c'} → R a c → R a' c' → Matching R {a, a'} {b, b'} := by
    intro c c' hc e r r'
    rw [e]
    refine ⟨fun x => if x.1 = a then ⟨c, .inl rfl⟩ else ⟨c', .inr rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩ <;> simp [Subtype.ext_iff, ha.symm, hc, hc.symm]
    · rintro ⟨y, rfl | rfl⟩
      exacts [⟨⟨a, .inl rfl⟩, by simp⟩, ⟨⟨a', .inr rfl⟩, by simp [ha.symm]⟩]
    · rintro ⟨x, rfl | rfl⟩
      exacts [by simpa using r, by simpa [ha.symm] using r']
  have h1 := h a (.inl rfl)
  have h2 := h a' (.inr rfl)
  have h3 := h' b (.inl rfl)
  have h4 := h' b' (.inr rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] at h1 h2 h3 h4
  have k1 := key b b' hb rfl
  have k2 := key b' b hb.symm (Set.pair_comm _ _)
  tauto

theorem matching_bicover_not_assignment :
    Matching (@Eq (Fin 3)) Set.univ Set.univ ∧ Cov Bicover.R Set.univ Set.univ ∧ CovR Bicover.R Set.univ Set.univ ∧
      ¬ Assignment (compVia Eq Bicover.R Set.univ) Set.univ Set.univ := by
  refine ⟨⟨id, Function.bijective_id, fun _ => rfl⟩, Bicover.bicover_no_matching.1, Bicover.bicover_no_matching.2.1,
    fun h => Bicover.no_injective_matching ?_⟩
  obtain ⟨f, hf, h⟩ := assignment_univ_iff.1 h
  exact ⟨f, hf, fun a => let ⟨_, _, e, r⟩ := h a; e ▸ r⟩

theorem cov_tfae_composite {R : A → B → Prop} {U : Set A} {V : Set B} : List.TFAE [Cov R U V,
    ∃ (C : Type) (S : B → C → Prop) (W : Set C), Matching (compVia R S V) U W,
    ∃ (C : Type) (S : B → C → Prop) (W : Set C), Assignment (compVia R S V) U W] := by
  tfae_have 1 → 2 := fun h => ⟨A, conv R, U, id, Function.bijective_id, fun a =>
    let ⟨b, hb, r⟩ := h a a.2; ⟨b, hb, r, r⟩⟩
  tfae_have 2 → 3 := fun ⟨C, S, W, h⟩ => ⟨C, S, W, assignment_of_matching h⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, h⟩ a ha =>
    let ⟨_, _, b, hb, r, _⟩ := cov_of_assignment h a ha; ⟨b, hb, r⟩
  tfae_finish

theorem covR_iff_composite_matching {S : B → C → Prop} {V : Set B} {W : Set C} :
    CovR S V W ↔ ∃ (A : Type) (R : A → B → Prop) (U : Set A), Matching (compVia R S V) U W :=
  ⟨fun h => ⟨C, conv S, W, id, Function.bijective_id, fun c => let ⟨b, hb, s⟩ := h c c.2; ⟨b, hb, s, s⟩⟩,
    fun ⟨_, _, _, h⟩ c hc => let ⟨_, _, b, hb, _, s⟩ := covR_of_matching h c hc; ⟨b, hb, s⟩⟩

theorem ex_iff_composite_assignment {S : B → C → Prop} {V : Set B} {W : Set C} :
    Ex S V W ↔ ∃ (A : Type) (R : A → B → Prop) (U : Set A), U.Nonempty ∧ Assignment (compVia R S V) U W :=
  ⟨fun ⟨b, hb, c, hc, s⟩ => ⟨Unit, fun _ x => x = b, Set.univ, ⟨(), trivial⟩, fun _ => ⟨c, hc⟩,
      fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨b, hb, rfl, s⟩⟩,
    fun ⟨_, _, _, ⟨a, ha⟩, h⟩ => let ⟨c, hc, b, hb, _, s⟩ := cov_of_assignment h a ha; ⟨b, hb, c, hc, s⟩⟩

end Cascade.Matching
