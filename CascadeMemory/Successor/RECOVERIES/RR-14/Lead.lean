import Cascade.Assembly

/-!
# RR-14 lead: relationships around Book I Chapter 10 (experimental, not adopted)

A. Saturation of the triple (inside readout, interface value, outside readout) is a
   *functional dependency*: right saturation holds iff the family is closed under sharing an
   interface value with a member and, on the family, the outside part is a function of the
   interface value (`rightSat_iff_fd`); dually for left saturation (`leftSat_iff_fd`).
   Amalgamation is the corresponding *multivalued* dependency, so `me_of_rightSat` is
   "FD implies MVD" and `Unsaturated.amalg_without_saturation` its strictness.
B. Field locality for the *point* evidences alone already forces amalgamation
   (`amalg_of_point_fieldEq`), so the universal statement of `fieldEq_iff_amalg` is equivalent
   to its point instances (`fieldEq_all_iff_points`).
C. One-sided assembly order (only the inside is redescribed) is exactly middle exchange of the
   redescription map (`order_image_iff_me`).
-/

namespace RR14
open Cascade.Assembly Cascade.Relational Cascade.Answer Cascade.Family

variable {M X Y I : Type} {Γ : Set M}

/-- **A. Right saturation is a functional dependency of the outside part on the interface value,
on a family closed under sharing an interface value with a member.** -/
theorem rightSat_iff_fd (S : PreSurgery Γ X Y I) :
    RightSat (val S) (outRel S) ↔
      (∀ m m', val S m = val S m' → m' ∈ Γ → m ∈ Γ) ∧
        ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m' := by
  constructor
  · intro h
    refine ⟨fun m m' he hm' => (h m m' (S.out m') he ⟨hm', rfl⟩).1, fun m _ m' hm' he => ?_⟩
    exact (h m m' (S.out m') he ⟨hm', rfl⟩).2
  · rintro ⟨hc, hf⟩ m m' c he ⟨hm', rfl⟩
    have hm := hc m m' he hm'
    exact ⟨hm, hf m hm m' hm' he⟩

/-- **A, dual.** Left saturation is a functional dependency of the inside part on the interface
value, on a family closed under sharing an interface value with a member. -/
theorem leftSat_iff_fd (S : PreSurgery Γ X Y I) :
    LeftSat (insRel S) (val S) ↔
      (∀ m m', val S m = val S m' → m ∈ Γ → m' ∈ Γ) ∧
        ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.ins m = S.ins m' := by
  constructor
  · intro h
    refine ⟨fun m m' he hm => (h (S.ins m) m m' ⟨hm, rfl⟩ he).1, fun m hm m' _ he => ?_⟩
    exact ((h (S.ins m) m m' ⟨hm, rfl⟩ he).2).symm
  · rintro ⟨hc, hf⟩ x m m' ⟨hm, rfl⟩ he
    have hm' := hc m m' he hm
    exact ⟨hm', (hf m hm m' hm' he).symm⟩

/-- On the whole carrier (`Γ = univ`) the closure clause is vacuous: right saturation is exactly
"the outside part is a function of the interface value". -/
theorem rightSat_univ_iff (S : PreSurgery (Set.univ : Set M) X Y I) :
    RightSat (val S) (outRel S) ↔ ∀ m m', val S m = val S m' → S.out m = S.out m' := by
  rw [rightSat_iff_fd]
  exact ⟨fun h m m' he => h.2 m trivial m' trivial he,
    fun h => ⟨fun _ _ _ _ => trivial, fun m _ m' _ he => h m m' he⟩⟩

/-- **B. Point evidences suffice**: if the field equation holds for every pair of point evidences
"the inside part is that of `m`", "the outside part is that of `m'`" (`m, m' ∈ Γ`), the family
amalgamates. -/
theorem amalg_of_point_fieldEq (S : PreSurgery Γ X Y I)
    (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEq S (fun x => x = S.ins m) (fun y => y = S.out m')) :
    Amalg S := by
  rw [amalg_iff]
  intro m hm m' hm' he
  have key := h m hm m' hm'
  have hin : S.ins m ∈ ⋃ v ∈ {v | ∃ m₀ ∈ Γ, (S.out m₀ = S.out m') ∧ S.κ (S.out m₀) = v},
      Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) S.ins := by
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    exact ⟨S.κ (S.out m'), ⟨m', hm', rfl, rfl⟩, m, ⟨hm, rfl, he⟩, rfl⟩
  rw [fieldEq_iff] at key
  rw [← key] at hin
  obtain ⟨m'', ⟨hm'', h1, h2⟩, -⟩ := hin
  exact ⟨m'', hm'', h1, h2⟩

/-- **B.** The universal field equation is equivalent to its point instances. -/
theorem fieldEq_all_iff_points (S : PreSurgery Γ X Y I) :
    (∀ i o, FieldEq S i o) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEq S (fun x => x = S.ins m) (fun y => y = S.out m') :=
  ⟨fun h _ _ _ _ => h _ _, fun h => (fieldEq_iff_amalg S).2 (amalg_of_point_fieldEq S h)⟩

/-- **C. One-sided assembly order is middle exchange.**  Redescribe only the inside by `f`
(the outside by `id`), with the coarse compatibility the image of the fine one.  Then
"redescribe, then assemble" is contained in "assemble, then redescribe" iff `f` has middle
exchange for the pair (realized fine inside parts over a coarse part, fine compatibility into a
realized outside part). -/
theorem order_image_iff_me {X' : Type} (f : X → X') (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) :
    thenAssemble f id Γ₁ Γ₂ (fun x' y => ∃ x₀ y₀, f x₀ = x' ∧ id y₀ = y ∧ K x₀ y₀) ⊆
        assembleThen f id Γ₁ Γ₂ K ↔
      MiddleExchange (fun (x' : X') (m : X) => m ∈ Γ₁ ∧ f m = x') f
        (fun (m : X) (y : Y) => K m y ∧ y ∈ Γ₂) := by
  constructor
  · rintro h x' y ⟨v, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', hfm, hk, hy⟩⟩
    have hp : (f m, y) ∈ thenAssemble f id Γ₁ Γ₂
        (fun x' y => ∃ x₀ y₀, f x₀ = x' ∧ id y₀ = y ∧ K x₀ y₀) :=
      ⟨⟨m, hm, rfl⟩, ⟨y, hy, rfl⟩, ⟨m', y, hfm, rfl, hk⟩⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, he⟩ := h hp
    simp only [Prod.map, Prod.mk.injEq, id] at he
    obtain ⟨e1, rfl⟩ := he
    exact ⟨a, ⟨ha, e1⟩, hab, hb⟩
  · rintro h ⟨x', y⟩ ⟨⟨m, hm, rfl⟩, ⟨y₁, hy₁, rfl⟩, ⟨x₀, y₀, h0, rfl, hk⟩⟩
    obtain ⟨a, ⟨ha, hfa⟩, hab, hb⟩ :=
      h (f m) (id y₀) ⟨f m, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨x₀, h0, hk, hy₁⟩⟩
    exact ⟨⟨a, y₀⟩, ⟨ha, hb, hab⟩, by simp [Prod.map, hfa]⟩

end RR14
