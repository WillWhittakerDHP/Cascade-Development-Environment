import CascadeMemory.Support.Relevance.DeterminingSets
import CascadeMemory.Support.Relevance.GraftMixing
import CascadeMemory.DescriptionCount.Intervals.FlipConnectedSets

/-!
# Families whose members are joined by single changes

If any two members of a family are joined inside it by steps that each change one coordinate on which those two
members differ, then the single flips of every question determine it. They lie in every determining set
(`flip_mem_of_determines`), and over finitely many coordinates they are the relevant coordinates. A graft-closed
family over finitely many coordinates is of this kind, and `{00, 01, 11}` is too without being graft-closed
(`Limits.directlyJoined`, `Limits.not_graftClosed`). With the first bit as the question its only flip is the first
coordinate (`Limits.flip0`, `Limits.not_flip1`). A family of Boolean vectors of this kind is flip-connected
(`DirectlyJoined.flipConnected`), so its counts are gap-free (`count_image_ordConnected_of_flipConnected`), but
flip-connection alone does not make the relevant coordinates flips (`Limits.path_relevant_not_flip`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Relation DescriptionCount.Intervals

variable {ι β : Type*} {D : Set (ι → β)}

/-- Any two members `x`, `y` are joined by a path in `D` whose steps each change one coordinate, on which `x` and `y`
differ. -/
def DirectlyJoined (D : Set (ι → β)) : Prop := ∀ x ∈ D, ∀ y ∈ D,
  ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → u j = v j) x y

theorem DirectlyJoined.determines_flip {ι β γ : Type} {D : Set (ι → β)} (hD : DirectlyJoined D)
    (f : (ι → β) → γ) : Determines D f {i | Flip D f i} := by
  intro x hx y hy ha
  have h := hD x hx y hy
  suffices ∀ z, ReflTransGen _ x z → f x = f z from this y h
  intro z hz
  induction hz with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hu, hv, i, hi, hj⟩ := h
    exact ih.trans (by_contra fun hne => hi (ha i ⟨_, hu, _, hv, hj, hne⟩))

theorem DirectlyJoined.pRelevant_iff_flip {ι β γ : Type} {D : Set (ι → β)} [Finite ι] (hD : DirectlyJoined D)
    (f : (ι → β) → γ) (i : ι) : PRelevant D f i ↔ Flip D f i := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ i, PRelevant D f i → Flip D f i := (unique_minDet_tfae.out 1 2).2 (hD.determines_flip f)
  exact ⟨h i,
    pRelevant_of_flip Finset.univ (by simpa using determines_univ)⟩

theorem directlyJoined_of_graftClosed [Finite ι] [DecidableEq ι] (hD : GraftClosed D) : DirectlyJoined D := by
  have := Fintype.ofFinite ι
  intro x hx y hy
  suffices ∀ s : Finset ι, ReflTransGen _ x (s.piecewise y x) by simpa using this Finset.univ
  intro s
  have hm := graftClosed_iff_piecewise.1 hD x hx y hy
  induction s using Finset.induction_on with
  | empty => simpa using ReflTransGen.refl
  | insert a s _ ih =>
    by_cases h : x a = y a
    · rwa [Finset.piecewise_insert, Function.update_eq_self_iff.2]
      by_cases ha : a ∈ s <;> simp [ha, h]
    · exact ih.tail ⟨hm s, hm _, a, h, fun j hj => by simp [hj]⟩

theorem DirectlyJoined.flipConnected {D : Set (ι → Bool)} (hD : DirectlyJoined D) : FlipConnected D :=
  fun x hx y hy =>
  ReflTransGen.mono (r := fun u v => u ∈ D ∧ v ∈ D ∧ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → u j = v j)
    (fun _ _ ⟨hu, hv, i, _, h⟩ => ⟨hu, hv, i, h⟩) _ _ (hD x hx y hy)

namespace Limits
open Examples.CorrelatedFamily (ff)

/-- The family `{00, 01, 11}`. -/
def DD : Set (Fin 2 → Bool) := {x | x 0 = true → x 1 = true}

theorem not_graftClosed : ¬ GraftClosed DD := by
  intro h
  have := h ![false, false] (by simp [DD]) ![true, true] (by simp [DD]) 0
  simp [DD, Function.update] at this

theorem flip0 : Flip DD ff 0 :=
  ⟨![false, true], by simp [DD], ![true, true], by simp [DD],
    fun j hj => by fin_cases j <;> simp_all, by decide⟩

theorem not_flip1 : ¬ Flip DD ff 1 := by
  rintro ⟨x, -, y, -, hag, hne⟩
  exact hne (hag 0 (by decide))

theorem directlyJoined : DirectlyJoined DD := by
  have h : ∀ x y : Fin 2 → Bool, (x 0 = true → x 1 = true) → (y 0 = true → y 1 = true) →
      ∃ u : Fin 2 → Bool, (u 0 = true → u 1 = true) ∧ (x = u ∨ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = u j) ∧
        (u = y ∨ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → u j = y j) := by decide
  intro x hx y hy
  obtain ⟨u, hu, h1, h2⟩ := h x y hx hy
  refine ReflTransGen.trans (b := u) ?_ ?_
  · rcases h1 with rfl | h1
    exacts [.refl, .single ⟨hx, hu, h1⟩]
  · rcases h2 with rfl | h2
    exacts [.refl, .single ⟨hu, hy, h2⟩]

/-- The path `000, 100, 110, 111, 011`. -/
def path : Set (Fin 3 → Bool) :=
  {![false, false, false], ![true, false, false], ![true, true, false], ![true, true, true], ![false, true, true]}

theorem path_flipConnected : FlipConnected path := by
  have hs : Std.Symm (FlipAdj path) := ⟨fun _ _ ⟨hu, hv, i, h⟩ => ⟨hv, hu, i, fun j hj => (h j hj).symm⟩⟩
  have h1 : ReflTransGen (FlipAdj path) ![false, false, false] ![true, false, false] :=
    .single ⟨by simp [path], by simp [path], 0, by decide⟩
  have h2 := h1.tail (c := ![true, true, false]) ⟨by simp [path], by simp [path], 1, by decide⟩
  have h3 := h2.tail (c := ![true, true, true]) ⟨by simp [path], by simp [path], 2, by decide⟩
  have h4 := h3.tail (c := ![false, true, true]) ⟨by simp [path], by simp [path], 0, by decide⟩
  have h : ∀ v ∈ path, ReflTransGen (FlipAdj path) ![false, false, false] v := by
    rintro v (rfl | rfl | rfl | rfl | rfl)
    exacts [.refl, h1, h2, h3, h4]
  exact fun v hv w hw => (Std.Symm.symm _ _ (h v hv)).trans (h w hw)

theorem path_relevant_not_flip :
    (∀ i, PRelevant path (fun x => x 0 || x 1) i) ∧ (∀ i, Flip path (fun x => x 0 || x 1) i ↔ i = 0) ∧
      ¬ Determines path (fun x => x 0 || x 1) {0} := by
  have h0 : Flip path (fun x => x 0 || x 1) 0 :=
    ⟨![false, false, false], by simp [path], ![true, false, false], by simp [path], by decide, by decide⟩
  refine ⟨fun i => ?_, fun i => ⟨?_, fun h => h ▸ h0⟩, fun h => ?_⟩
  · obtain rfl | hi := eq_or_ne i 0
    · exact pRelevant_of_flip Finset.univ (by simpa using determines_univ) h0
    · refine (pRelevant_iff_pairFlip i).2 ⟨![false, false, false], by simp [path], ![false, true, true],
        by simp [path], by decide, fun x hx y hy h => ?_⟩
      have h1 := h i (.inl rfl)
      have h2 := h 0 (.inr rfl)
      clear h
      revert h1 h2 hi
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        revert i <;> decide
  · rintro ⟨x, hx, y, hy, h⟩
    revert h
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      revert i <;> decide
  · exact absurd (h ![false, false, false] (by simp [path]) ![false, true, true] (by simp [path]) (by simp))
      (by decide)

end Limits

end Cascade.Support.Relevance
