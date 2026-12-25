import CascadeMemory.Answer.Field.Realization

/-!
# How many witnesses a field needs

A witness that reads out an answer satisfies some set of suppliers, and the largest supplier sets allowing the answer
each need a witness of their own (`encard_maximal_le`).  For finitely many suppliers this lower bound is attained: the
least number of witnesses reading out `a`, over all realizations, is the number of maximal supplier sets allowing `a`
(`isLeast_witnesses`).  An answer read by only finitely many witnesses is allowed at a maximal supplier set
(`exists_maximal_of_finite`), so a field with no maximal set, such as the one that answers at the finite sets of
suppliers, needs infinitely many witnesses (`finField_witnesses_infinite`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Realization

variable {A P : Type}

theorem encard_maximal_le {E : Type} {F : Set P → Set A} {base : Set E} {q : E → A} {p : P → E → Prop}
    (hR : ∀ S, F S = q '' {e ∈ base | ∀ s ∈ S, p s e}) (a : A) :
    {T | Maximal (fun U => a ∈ F U) T}.encard ≤ {e ∈ base | q e = a}.encard := by
  refine (Set.encard_le_encard fun T hT => ?_).trans (Set.encard_image_le (fun e => {s | p s e}) _)
  have hT : Maximal (fun U => a ∈ F U) T := hT
  obtain ⟨e, he, hq, hT⟩ := maximal_is_witnessed base q p F hR hT.prop fun U h ha =>
    (hT.2 (y := U) ha h).antisymm h
  exact ⟨e, ⟨he, hq⟩, hT⟩

theorem isLeast_witnesses [Finite P] {F : Set P → Set A} (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S) (a : A) :
    IsLeast {n | ∃ (E : Type) (base : Set E) (q : E → A) (p : P → E → Prop),
        (∀ S, F S = q '' {e ∈ base | ∀ s ∈ S, p s e}) ∧ {e ∈ base | q e = a}.encard = n}
      {T | Maximal (fun U => a ∈ F U) T}.encard := by
  refine ⟨⟨_, maxCarrier F, Prod.fst, fun s x => s ∈ x.2, fun S => (realize_max F hF S).symm, ?_⟩, ?_⟩
  · rw [← (Prod.mk_right_injective a).encard_image {T | Maximal (fun U => a ∈ F U) T}]
    refine congrArg Set.encard (Set.ext fun ⟨b, T⟩ => ?_)
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨T, h, rfl⟩
    · rintro ⟨T, h, ⟨⟩⟩; exact ⟨h, rfl⟩
  · rintro _ ⟨E, base, q, p, hR, rfl⟩
    exact encard_maximal_le hR a

theorem exists_maximal_of_finite {E : Type} {F : Set P → Set A} {base : Set E} {q : E → A} {p : P → E → Prop}
    (hR : ∀ S, F S = q '' {e ∈ base | ∀ s ∈ S, p s e}) {a : A} (hfin : {e ∈ base | q e = a}.Finite)
    {S : Set P} (ha : a ∈ F S) : ∃ T, S ⊆ T ∧ Maximal (fun U => a ∈ F U) T := by
  rw [hR] at ha
  obtain ⟨e, ⟨he, hS⟩, hq⟩ := ha
  obtain ⟨_, hle, ⟨⟨m, ⟨hm, hqm⟩, rfl⟩, hmax⟩⟩ :=
    (hfin.image fun e => {s | p s e}).exists_le_maximal ⟨e, ⟨he, hq⟩, rfl⟩
  have hSe : S ⊆ {s | p s e} := hS
  refine ⟨{s | p s m}, hSe.trans hle, ?_, fun U hU hmU => ?_⟩
  · change a ∈ F _
    rw [hR]; exact ⟨m, ⟨hm, fun s hs => hs⟩, hqm⟩
  change a ∈ F U at hU
  rw [hR] at hU
  obtain ⟨n, ⟨hn, hUn⟩, hqn⟩ := hU
  have hUn : U ⊆ {s | p s n} := hUn
  exact hUn.trans (hmax ⟨n, ⟨hn, hqn⟩, rfl⟩ (hmU.trans hUn))

theorem finField_witnesses_infinite {E : Type} {base : Set E} {q : E → Unit} {p : ℕ → E → Prop}
    (hR : ∀ S, finField S = q '' {e ∈ base | ∀ s ∈ S, p s e}) : base.Infinite := fun hfin =>
  have ⟨T, _, hT⟩ := exists_maximal_of_finite hR (hfin.subset fun _ h => h.1)
    (show () ∈ finField ∅ from Set.finite_empty)
  finField_no_maximal T hT

end Cascade.Answer.Field.Realization
