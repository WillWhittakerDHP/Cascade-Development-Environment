import Cascade.Assembly

/-! CE-22 experimenter checks for controls C1 and C2 (never published). -/

namespace CE22GT
open Cascade.Assembly

/-! ## C1: the edge compatibility of `Research.B002.Critic.edge_not_eq_interface`
    (`c p a = !p || a`, read as K child parent) is not difunctional, hence not an
    equality of single interface values. -/

def K (a p : Bool) : Prop := (!p || a) = true

theorem K_not_difunctional : ¬ Difunctional K := by
  intro h
  -- K false false, K true false, K true true, but not K false true
  have := h false true false true (by unfold K; decide) (by unfold K; decide) (by unfold K; decide)
  exact absurd this (by unfold K; decide)

theorem K_not_eqRep : ¬ EqRep K := fun h =>
  K_not_difunctional ((eqRep_iff_difunctional K).1 h)

/-! ## C2: realized halves versus independently supplied halves. -/

section General
variable {M X Y I : Type} {Γ : Set M}

/-- Amalgamation plus both identifications give the join over supplied sides. -/
theorem image_eq_join_of_idents (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (ha : Amalg S)
    (hi : S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y})
    (ho : S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, hm, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h1 : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
    have h2 : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
    rw [hi] at h1; rw [ho] at h2
    exact ⟨h1.1, h2.1, S.compat m hm⟩
  · rintro ⟨hx, hy, he⟩
    have h1 : x ∈ S.ins '' Γ := by rw [hi]; exact ⟨hx, y, hy, he⟩
    have h2 : y ∈ S.out '' Γ := by rw [ho]; exact ⟨hy, x, hx, he⟩
    obtain ⟨m, hm, rfl⟩ := h1
    obtain ⟨m', hm', rfl⟩ := h2
    obtain ⟨m'', hm'', e1, e2⟩ := ha m hm m' hm' he
    exact ⟨m'', hm'', by simp [e1, e2]⟩

end General

/-- One situation; inside half `false`; one-point interface. -/
def S1 : PreSurgery (Set.univ : Set Unit) Bool Unit Unit where
  ins := fun _ => false
  out := fun _ => ()
  ι := fun _ => ()
  κ := fun _ => ()
  compat := fun _ _ => rfl

theorem S1_amalg : Amalg S1 := by
  intro m _ m' _ _
  exact ⟨m, trivial, rfl, rfl⟩

/-- The projected-halves fibre product holds (as it does for every amalgamating cut). -/
theorem S1_proj_join :
    (fun m => (S1.ins m, S1.out m)) '' Set.univ =
      join (S1.ins '' Set.univ) (S1.out '' Set.univ) (fun x y => S1.ι x = S1.κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, -, he⟩
    rw [← he]
    exact ⟨⟨m, trivial, rfl⟩, ⟨m, trivial, rfl⟩, rfl⟩
  · rintro ⟨⟨m, -, rfl⟩, ⟨m', -, rfl⟩, -⟩
    exact ⟨m, trivial, rfl⟩

/-- The supplied inside side `univ` contains every realized inside half and has the same
    interface values, yet the family is not the join over it. -/
theorem S1_not_supplied_join :
    (fun m => (S1.ins m, S1.out m)) '' Set.univ ≠
      join (Set.univ : Set Bool) (Set.univ : Set Unit) (fun x y => S1.ι x = S1.κ y) := by
  intro h
  have : ((true, ()) : Bool × Unit) ∈ join (Set.univ : Set Bool) (Set.univ : Set Unit)
      (fun x y => S1.ι x = S1.κ y) := ⟨trivial, trivial, rfl⟩
  rw [← h] at this
  obtain ⟨m, -, he⟩ := this
  simp [S1] at he

/-- The missing condition is exactly the inside identification. -/
theorem S1_inside_ident_fails :
    S1.ins '' Set.univ ≠ {x | x ∈ (Set.univ : Set Bool) ∧
      ∃ y ∈ (Set.univ : Set Unit), S1.ι x = S1.κ y} := by
  intro h
  have : true ∈ {x | x ∈ (Set.univ : Set Bool) ∧
      ∃ y ∈ (Set.univ : Set Unit), S1.ι x = S1.κ y} := ⟨trivial, (), trivial, rfl⟩
  rw [← h] at this
  obtain ⟨m, -, he⟩ := this
  simp [S1] at he

theorem S1_outside_ident_holds :
    S1.out '' Set.univ = {y | y ∈ (Set.univ : Set Unit) ∧
      ∃ x ∈ (Set.univ : Set Bool), S1.ι x = S1.κ y} := by
  ext y
  constructor
  · rintro ⟨m, -, rfl⟩; exact ⟨trivial, false, trivial, rfl⟩
  · rintro -; exact ⟨(), trivial, rfl⟩

end CE22GT
