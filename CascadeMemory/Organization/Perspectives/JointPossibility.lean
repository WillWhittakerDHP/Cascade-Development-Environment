import Organization.Perspectives
import Mathlib.Order.UpperLower.Closure

/-!
# What the joint questions of an organization of possibilities determine

The questions "may these classes be had together?" determine the lower closure of the set of allowed signatures
(`together_eq_iff_lowerClosure`).  Among sets of single-valued signatures that is the whole organization
(`eq_of_together_eq`); in general it is not (`together_not_whole`).

Some choice of one class per perspective extends to an allowed signature iff some allowed signature is nonempty in every
perspective.  Otherwise no choice extends (`no_choice_extends_iff`), though all pairs of a choice may be allowed
(`strong_form`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.JointPossibility
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

variable {P : Type} {Cl : P → Type}

/-- Some cell of the organization of possibilities lies below every class in `T`. -/
def Together (allow : Set ((p : P) → Set (Cl p))) (T : Set ((p : P) × Cl p)) : Prop :=
  ∃ s : ASig allow, ∀ t ∈ T, ABlob.cell s ∈ (AllowOrg allow).σ (.cls t.1 t.2)

theorem together_eq_iff_lowerClosure (A A' : Set ((p : P) → Set (Cl p))) :
    Together A = Together A' ↔ lowerClosure A = lowerClosure A' := by
  have key (B : Set ((p : P) → Set (Cl p))) (s : (p : P) → Set (Cl p)) :
      s ∈ lowerClosure B ↔ Together B {t | t.2 ∈ s t.1} := by
    rw [Together, allow_below_iff, mem_lowerClosure]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, fun t ht => h t.1 ht⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, fun p c hc => h ⟨p, c⟩ hc⟩⟩
  constructor
  · intro h; ext s; exact (key A s).trans (h ▸ (key A' s).symm)
  · intro h; funext T
    let s : (p : P) → Set (Cl p) := fun p => {c | ⟨p, c⟩ ∈ T}
    exact propext ((key A s).symm.trans (h ▸ key A' s))

theorem eq_of_together_eq {A A' : Set ((p : P) → Set (Cl p))} (hA : ∀ s ∈ A, SingleValued s)
    (hA' : ∀ s ∈ A', SingleValued s) (h : Together A = Together A') : A = A' := by
  have eq_of_le {s t : (p : P) → Set (Cl p)} (hs : SingleValued s) (ht : SingleValued t) (hle : s ≤ t) :
      s = t := funext fun p => by
    obtain ⟨c, hc⟩ := hs p
    obtain ⟨d, hd⟩ := ht p
    have := hle p
    rw [hc, hd] at this ⊢
    rw [Set.singleton_subset_singleton.1 this]
  have sub {B B' : Set ((p : P) → Set (Cl p))} (hB : ∀ s ∈ B, SingleValued s)
      (hB' : ∀ s ∈ B', SingleValued s) (h : lowerClosure B = lowerClosure B') : B ⊆ B' := fun s hs => by
    obtain ⟨t, ht, hle⟩ := mem_lowerClosure.1 (h ▸ subset_lowerClosure hs : s ∈ lowerClosure B')
    exact eq_of_le (hB s hs) (hB' t ht) hle ▸ ht
  have h := (together_eq_iff_lowerClosure A A').1 h
  exact (sub hA hA' h).antisymm (sub hA' hA h.symm)

theorem together_not_whole :
    let cls : Unit → Unit → Bool → Prop := fun _ _ c => c = false
    let A : Set (Unit → Set Bool) := {fun _ => Set.univ}
    let A' : Set (Unit → Set Bool) := {fun _ => {false}, fun _ => Set.univ}
    Together A = Together A' ∧
      ¬ SetMeans (AllowOrg A) (allowModel cls A) (.cls () false) (.atom ()) ∧
      SetMeans (AllowOrg A') (allowModel cls A') (.cls () false) (.atom ()) := by
  intro cls A A'
  have hs : sig cls () = fun _ => {false} := rfl
  refine ⟨?_, allow_disallowed_nowhere cls A (fun h => ?_) _ _,
    (allow_const_iff cls A' (fun _ => Or.inl hs) () false ()).2 rfl⟩
  · rw [together_eq_iff_lowerClosure]
    ext s
    change (∃ t ∈ A, s ≤ t) ↔ ∃ t ∈ A', s ≤ t
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, Or.inr ht, h⟩, fun ⟨t, ht, h⟩ => ⟨_, rfl, fun _ _ _ => trivial⟩⟩
  · have : true ∈ ({false} : Set Bool) := by
      rw [show ({false} : Set Bool) = Set.univ from congrFun h ()]; trivial
    simp at this

theorem no_choice_extends_iff (allow : Set ((p : P) → Set (Cl p))) :
    (∀ c : ∀ p, Cl p, (∀ p q, ∃ s ∈ allow, c p ∈ s p ∧ c q ∈ s q) → ¬ ∃ s ∈ allow, ∀ p, c p ∈ s p) ↔
      ∀ s ∈ allow, ∃ p, s p = ∅ := by
  constructor
  · intro h s hs
    by_contra hne
    push Not at hne
    choose c hc using hne
    exact h c (fun p q => ⟨s, hs, hc p, hc q⟩) ⟨s, hs, hc⟩
  · rintro h c - ⟨s, hs, hc⟩
    obtain ⟨p, hp⟩ := h s hs
    exact (hp ▸ hc p : c p ∈ (∅ : Set (Cl p)))

theorem strong_form :
    let allow : Set (Fin 3 → Set Unit) := {s | ∃ i, s = fun p => {_c | p ≠ i}}
    (∀ (c : Fin 3 → Unit) (p q : Fin 3), ∃ s ∈ allow, c p ∈ s p ∧ c q ∈ s q) ∧
      ∀ c : Fin 3 → Unit, ¬ ∃ s ∈ allow, ∀ p, c p ∈ s p := by
  refine ⟨fun c p q => ?_, ?_⟩
  · obtain ⟨i, hp, hq⟩ : ∃ i, p ≠ i ∧ q ≠ i := by revert p q; decide
    exact ⟨_, ⟨i, rfl⟩, hp, hq⟩
  · rintro c ⟨_, ⟨i, rfl⟩, h⟩
    exact h i rfl

end Cascade.Organization.Perspectives.JointPossibility
