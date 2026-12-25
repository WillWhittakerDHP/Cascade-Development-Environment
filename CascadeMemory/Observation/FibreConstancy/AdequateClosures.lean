import Cascade.Answer.Field

/-!
# Replacing readings by larger ones without losing an answer

Let `cl` enlarge sets of cases and be monotone, as a closure operator is.  Suppose each reading `C` is replaced by
`cl C`.

* A single reading that determines the answer to `q` still does after the replacement exactly when `cl` keeps each set
  of all cases with one answer inside itself (`single_adequate_iff`).
* If `q` has two answers, every two readings that together determine the answer still do, each replaced on its own,
  exactly when `cl` replaces nothing (`pairs_adequate_iff`).
* So an enlargement can be adequate for single readings and not for pairs (`Examples.single_not_pairs`).
-/

set_option autoImplicit false

namespace Cascade.Observation.FibreConstancy.AdequateClosures

open Cascade.Answer

variable {M A : Type} {q : M → A} {cl : Set M → Set M}

theorem exists_determined_iff {C : Set M} :
    (∃ a, Field.Determined C q a) ↔ C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, q x = q y := by
  constructor
  · exact fun ⟨a, hne, h⟩ => ⟨hne, fun x hx y hy => (h x hx).trans (h y hy).symm⟩
  · exact fun ⟨⟨x, hx⟩, h⟩ => ⟨q x, ⟨x, hx⟩, fun y hy => h y hy x hx⟩

theorem single_adequate_iff (hext : ∀ S, S ⊆ cl S) (hmono : Monotone cl) :
    (∀ C, (∃ a, Field.Determined C q a) → ∃ a, Field.Determined (cl C) q a) ↔
      ∀ x, cl {y | q y = q x} ⊆ {y | q y = q x} := by
  simp only [exists_determined_iff]
  constructor
  · intro h x y hy
    exact (h {y | q y = q x} ⟨⟨x, rfl⟩, fun _ h _ h' => h.trans h'.symm⟩).2 y hy x (hext _ rfl)
  · rintro h C ⟨⟨x, hx⟩, hC⟩
    have sub : cl C ⊆ {y | q y = q x} := (hmono fun y hy => hC y hy x hx).trans (h x)
    exact ⟨⟨x, hext C hx⟩, fun y hy z hz => (sub hy).trans (sub hz).symm⟩

theorem pairs_adequate_iff (hext : ∀ S, S ⊆ cl S) (hmono : Monotone cl) (hq : ∃ x y, q x ≠ q y) :
    (∀ C C', (∃ a, Field.Determined (C ∩ C') q a) → ∃ a, Field.Determined (cl C ∩ cl C') q a) ↔ ∀ S, cl S = S := by
  refine ⟨fun h S => (hext S).antisymm' fun y hy => ?_, fun h C C' => by rw [h, h]; exact id⟩
  by_contra hyS
  obtain ⟨w, hw⟩ : ∃ w, q w ≠ q y := by
    obtain ⟨x, x', hx⟩ := hq
    by_contra! H
    exact hx ((H x).trans (H x').symm)
  -- `S` with `w` added and `{y, w}` have `w` alone in common, and their enlargements also `y`
  have e : (S ∪ {w}) ∩ {y, w} = {w} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h1 | h1, rfl | h2⟩
      exacts [absurd h1 hyS, h2, h1, h1]
    · exact fun h => ⟨.inr h, .inr h⟩
  simp only [exists_determined_iff] at h
  refine hw ((h (S ∪ {w}) {y, w} ?_).2 w ⟨hext _ (.inr rfl), hext _ (.inr rfl)⟩ y
    ⟨hmono Set.subset_union_left hy, hext _ (.inl rfl)⟩)
  rw [e]
  exact ⟨Set.singleton_nonempty w, by rintro x rfl y rfl; rfl⟩

theorem Examples.single_not_pairs : ∃ cl : Set (Bool × Bool) → Set (Bool × Bool), (∀ S, S ⊆ cl S) ∧ Monotone cl ∧
    (∀ C, (∃ a, Field.Determined C Prod.fst a) → ∃ a, Field.Determined (cl C) Prod.fst a) ∧
      ¬ ∀ C C', (∃ a, Field.Determined (C ∩ C') Prod.fst a) → ∃ a, Field.Determined (cl C ∩ cl C') Prod.fst a := by
  let cl (S : Set (Bool × Bool)) : Set (Bool × Bool) := {x | ∃ y ∈ S, y.1 = x.1}
  have hext S : S ⊆ cl S := fun x hx => ⟨x, hx, rfl⟩
  have hmono : Monotone cl := fun S S' h x ⟨y, hy, e⟩ => ⟨y, h hy, e⟩
  refine ⟨cl, hext, hmono, (single_adequate_iff hext hmono).2 fun x y ⟨z, hz, e⟩ => e.symm.trans hz, ?_⟩
  rw [pairs_adequate_iff hext hmono ⟨(true, true), (false, true), by decide⟩]
  intro h
  have : ((true, false) : Bool × Bool) ∈ ({(true, true)} : Set (Bool × Bool)) := h {(true, true)} ▸ ⟨_, rfl, rfl⟩
  simp at this

end Cascade.Observation.FibreConstancy.AdequateClosures
