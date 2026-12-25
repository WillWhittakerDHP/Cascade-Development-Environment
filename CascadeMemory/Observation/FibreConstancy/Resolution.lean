import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly
import Cascade.Relational
import Cascade.Approximation
import Cascade.Bracket
import CascadeMemory.Assembly.FieldLocality.Rectangles
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

open Cascade.Assembly.FieldLocality.Rectangles (rectangle rectangle_amalg)


/-!
# Fibre constancy, the update interval, and the bracket as closure equality

A. **Fibre constancy.**  `Cascade.Observation.Resolves D α f` says that `f` is constant on the fibres of `α`
   within `D`.  This holds iff every yes/no predicate of `f` is recognized (`resolves_iff_all_recognized`).
   Amalgamation, and so middle exchange of the interface value, is fibre constancy of the section map on occurring
   inside parts (`amalg_iff_section_const`, `exchange_iff_section_const`); a functional dependency on the interface
   value implies it (`amalg_of_fd`), not conversely (`amalg_without_fd`).
B. **The update as bounds.**  Given the retained image `S`, the possible survivors' images are
   exactly the interval `[lowerS, upperS]` (`survivor_images_eq`).  For a sufficient view the possible updated fields
   are the interval of fields between the bounds
   (`Cascade.Sufficiency.PointDetermination.Ladder.updated_fields_eq_Icc`).
C. **The bracket as closure equality.**  In a reflexive transitive relation `t` tops `Γ` iff `Γ` and `{t}` have the
   same down-closure (`tops_iff_down_eq`), and dually for bottoms; both together say that two points decide all
   monotone questions over `Γ` (`twoSearch_iff_closures`).  The specialization relation of all monotone questions is the
   closure itself (`spec_mono_eq`); for a mere class of questions, exactness need not give a top in its own
   specialization relation (`class_exact_not_tops`); along equality only singletons have tops (`tops_eq_iff`).
-/

namespace Cascade.Observation.FibreConstancy
open Cascade.Answer Cascade.Family Cascade.Observation Cascade.Sufficiency

/-! ## A. Fibre constancy -/
section Fibre
variable {M V W A : Type}

theorem resolves_iff_all_recognized {D : Set M} {α : M → V} {f : M → W} :
    Resolves D α f ↔ ∀ p : W → Prop, Recognizes D α (p ∘ f) := by
  constructor
  · intro h p m hm m' hm' hα
    show p (f m) ↔ p (f m')
    rw [h m hm m' hm' hα]
  · intro h m hm m' hm' hα
    exact ((h (fun w => w = f m) m hm m' hm' hα).1 rfl).symm

end Fibre

/-! ### Amalgamation as fibre constancy of sections -/
section Amalg
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

/-- The outside parts that co-occur in the family with inside part `x`. -/
def sect (S : PreSurgery Γ X Y I) (x : X) : Set Y := {y | ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y}

theorem amalg_iff_section_const (S : PreSurgery Γ X Y I) :
    Amalg S ↔ Resolves (S.ins '' Γ) S.ι (sect S) := by
  constructor
  · intro hA x ⟨m, hm, hx⟩ x' ⟨m', hm', hx'⟩ e
    subst hx; subst hx'
    have side : ∀ a ∈ Γ, ∀ b ∈ Γ, S.ι (S.ins a) = S.ι (S.ins b) →
        sect S (S.ins a) ⊆ sect S (S.ins b) := by
      rintro a ha b hb eab y ⟨n, hn, hna, rfl⟩
      have : S.ι (S.ins b) = S.κ (S.out n) := by rw [← eab, ← hna]; exact S.compat n hn
      obtain ⟨m'', hm'', e1, e2⟩ := hA b hb n hn this
      exact ⟨m'', hm'', e1, e2⟩
    exact le_antisymm (side m hm m' hm' e) (side m' hm' m hm e.symm)
  · intro hR m hm m' hm' e
    have e' : S.ι (S.ins m) = S.ι (S.ins m') := by rw [e, S.compat m' hm']
    have hs := hR (S.ins m) ⟨m, hm, rfl⟩ (S.ins m') ⟨m', hm', rfl⟩ e'
    have hy : S.out m' ∈ sect S (S.ins m') := ⟨m', hm', rfl, rfl⟩
    rw [← hs] at hy
    obtain ⟨m'', hm'', e1, e2⟩ := hy
    exact ⟨m'', hm'', e1, e2⟩

theorem exchange_iff_section_const (S : PreSurgery Γ X Y I) :
    Cascade.Relational.MiddleExchange (insRel S) (val S) (outRel S) ↔
      Resolves (S.ins '' Γ) S.ι (sect S) :=
  (amalg_iff_exchange S).symm.trans (amalg_iff_section_const S)

theorem amalg_of_fd (S : PreSurgery Γ X Y I) (h : Resolves Γ (val S) S.out) : Amalg S := by
  intro m hm m' hm' e
  have hv : val S m = val S m' := by
    unfold val; rw [e, S.compat m' hm']
  exact ⟨m, hm, rfl, h m hm m' hm' hv⟩


theorem amalg_without_fd : Amalg (rectangle Bool Bool) ∧
    ¬ Resolves Set.univ (val (rectangle Bool Bool)) (rectangle Bool Bool).out := by
  refine ⟨rectangle_amalg, fun h => ?_⟩
  have := h (true, true) trivial (true, false) trivial rfl
  exact Bool.noConfusion this

end Amalg

/-! ## B. The update is the bounds in the view space -/
section Update
variable {M V A : Type}

theorem survivors_attained {D : Set M} {α : M → V} {e : M → Prop} {S T : Set V}
    (hS : S ⊆ α '' D) (hl : lowerS D α e S ⊆ T) (hu : T ⊆ upperS D α e S) :
    ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = T := by
  classical
  refine ⟨{m | m ∈ D ∧ α m ∈ S ∧ (α m ∈ T ∨ ¬ e m)}, fun m hm => hm.1, ?_, ?_⟩
  · ext v; constructor
    · rintro ⟨m, ⟨-, hv, -⟩, rfl⟩; exact hv
    · intro hv
      by_cases hvT : v ∈ T
      · obtain ⟨m, hm, rfl⟩ := hS hv
        exact ⟨m, ⟨hm, hv, Or.inl hvT⟩, rfl⟩
      · have hnl : v ∉ lowerS D α e S := fun h => hvT (hl h)
        have hex : ∃ m ∈ D, α m = v ∧ ¬ e m := by
          by_contra hno
          exact hnl ⟨hv, fun m hm hα => Classical.byContradiction fun hne => hno ⟨m, hm, hα, hne⟩⟩
        obtain ⟨m, hm, rfl, hne⟩ := hex
        exact ⟨m, ⟨hm, hv, Or.inr hne⟩, rfl⟩
  · ext v; constructor
    · rintro ⟨m, ⟨⟨-, -, hT | hne⟩, he⟩, rfl⟩
      · exact hT
      · exact absurd he hne
    · intro hvT
      have hup : v ∈ upperS D α e S := hu hvT
      obtain ⟨hvS, m, hm, hmv, he⟩ := hup
      subst hmv
      exact ⟨m, ⟨⟨hm, hvS, Or.inl hvT⟩, he⟩, rfl⟩

theorem survivor_images_eq {D : Set M} {α : M → V} {e : M → Prop} {S : Set V} (hS : S ⊆ α '' D) :
    {T | ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = T} =
      Set.Icc (lowerS D α e S) (upperS D α e S) := by
  ext T
  constructor
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    exact survivors_between hΓ
  · rintro ⟨hl, hu⟩
    exact survivors_attained hS hl hu

end Update

/-! ## C. The bracket as closure equality -/
section Bracket
open Relation Cascade.Bracket
variable {M : Type*}

theorem tops_iff_down_eq {r : M → M → Prop} {Γ : Set M} {t : M} (hr : ∀ x, r x x)
    (ht : ∀ {x y z}, r x y → r y z → r x z) : Tops r Γ t ↔ ∀ x, (∃ m ∈ Γ, r x m) ↔ r x t :=
  ⟨fun ⟨hup, m, hm, h⟩ _ => ⟨fun ⟨m, hm, hx⟩ => ht hx (hup m hm), fun hx => ⟨m, hm, ht hx h⟩⟩,
    fun h => ⟨fun m hm => (h m).1 ⟨m, hm, hr m⟩, (h t).2 (hr t)⟩⟩

theorem twoSearch_iff_closures {le : M → M → Prop} {Γ : Set M} {b t : M} :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t) ∧ ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b)) ↔
      (∀ x, (∃ m ∈ Γ, ReflTransGen le m x) ↔ ReflTransGen le b x) ∧
        (∀ x, (∃ m ∈ Γ, ReflTransGen le x m) ↔ ReflTransGen le x t) :=
  twoSearch_iff.trans <| and_congr
    (tops_iff_down_eq (r := Function.swap (ReflTransGen le)) (fun _ => .refl) fun h h' => h'.trans h)
    (tops_iff_down_eq (fun _ => .refl) .trans)

theorem spec_mono_eq (le : M → M → Prop) (x y : M) :
    (∀ q, Mono le q → q x → q y) ↔ ReflTransGen le x y := by
  constructor
  · intro h
    exact h (fun z => ReflTransGen le x z) (fun _ _ hab hxa => hxa.tail hab) ReflTransGen.refl
  · intro h q hq hx
    exact mono_iff_closure.1 hq x y h hx

/-- The specialization relation of a class of questions. -/
def spec (Q : Set (M → Prop)) (x y : M) : Prop := ∀ q ∈ Q, q x → q y

theorem mono_spec (Q : Set (M → Prop)) : ∀ q ∈ Q, Mono (spec Q) q :=
  fun q hq _ _ h hx => h q hq hx

theorem class_exact_not_tops :
    ∃ (Q : Set (Fin 3 → Prop)) (Γ : Set (Fin 3)) (t : Fin 3),
      (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ∧ ¬ Tops (spec Q) Γ t := by
  refine ⟨{fun z => z ≠ 1, fun z => z ≠ 0}, {0, 1}, 2, ?_, ?_⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨fun _ => show (2 : Fin 3) ≠ 1 by decide,
        fun _ => ⟨0, Set.mem_insert _ _, show (0 : Fin 3) ≠ 1 by decide⟩⟩
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨fun _ => show (2 : Fin 3) ≠ 0 by decide,
        fun _ => ⟨1, Set.mem_insert_of_mem _ rfl, show (1 : Fin 3) ≠ 0 by decide⟩⟩
  · rintro ⟨-, m, hm, h⟩
    rcases hm with rfl | hm
    · exact (h (fun z => z ≠ 0) (Set.mem_insert_of_mem _ rfl) (show (2 : Fin 3) ≠ 0 by decide)) rfl
    · rw [Set.mem_singleton_iff] at hm
      subst hm
      exact (h (fun z => z ≠ 1) (Set.mem_insert _ _) (show (2 : Fin 3) ≠ 1 by decide)) rfl

theorem tops_eq_iff {Γ : Set M} {t : M} : Tops (· = ·) Γ t ↔ Γ = {t} := by
  constructor
  · rintro ⟨hup, m0, hm0, rfl⟩
    ext m
    exact ⟨fun hm => hup m hm, fun hm => by rw [Set.mem_singleton_iff] at hm; rw [hm]; exact hm0⟩
  · rintro rfl
    exact ⟨fun m hm => hm, t, rfl, rfl⟩

end Bracket
end Cascade.Observation.FibreConstancy
