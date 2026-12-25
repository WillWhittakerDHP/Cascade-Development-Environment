import CascadeMemory.Organization.Occurrence.SecondIncidence

/-!
# An overlap or adjacency supplied with no participant

An overlap of wholes can be supplied as a relation `O` on them, with no claim that a participant is shared.  Shared
membership `ShareM I` is then one source of overlap: `O` contains it, and may hold where no participant of `I` is
shared. If `O` is also symmetric, and holds of `v` with itself whenever it holds of `v` with some whole, it is the
shared membership of `I` enlarged by a further incidence `J`, and every such enlargement gives an `O` of this kind.

An adjacency `A` can be supplied in the same way.  It is an adjacency by joints, `SecondIncidence.SecondShared`, exactly
when it is symmetric and relates only distinct wholes that share no participant.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence

open _root_.Organization.Incidence Occurrence.SecondIncidence

theorem supplied_overlap_iff {M W : Type} (I : M → W → Prop) (O : W → W → Prop) :
    ((∀ v w, O v w → O w v ∧ O v v) ∧ ∀ v w, ShareM I v w → O v w) ↔
      ∃ (N : Type) (J : N → W → Prop), O = ShareM (Sum.elim I J) := by
  constructor
  · rintro ⟨hO, hI⟩
    refine ⟨{p : W × W // O p.1 p.2}, fun p w => w = p.1.1 ∨ w = p.1.2, ?_⟩
    ext v w
    refine ⟨fun h => ⟨.inr ⟨(v, w), h⟩, .inl rfl, .inr rfl⟩, ?_⟩
    rintro ⟨m | ⟨⟨a, b⟩, h⟩, hv, hw⟩
    · exact hI v w ⟨m, hv, hw⟩
    · obtain ⟨h', ha⟩ := hO a b h
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [ha, h, h', (hO _ _ h').2]
  · rintro ⟨N, J, rfl⟩
    exact ⟨fun v w ⟨m, hv, hw⟩ => ⟨⟨m, hw, hv⟩, m, hv, hv⟩, fun v w ⟨m, hv, hw⟩ => ⟨.inl m, hv, hw⟩⟩

theorem supplied_adjacency_iff {M W : Type} (I : M → W → Prop) (A : W → W → Prop) :
    (∀ v w, A v w → A w v ∧ v ≠ w ∧ ¬ ShareM I v w) ↔ ∃ (N : Type) (J : N → W → Prop), A = SecondShared I J := by
  constructor
  · intro hA
    refine ⟨{p : W × W // A p.1 p.2}, fun p w => w = p.1.1 ∨ w = p.1.2, ?_⟩
    ext v w
    refine ⟨fun h => ⟨(hA v w h).2.1, ⟨⟨(v, w), h⟩, .inl rfl, .inr rfl⟩, (hA v w h).2.2⟩, ?_⟩
    rintro ⟨hne, ⟨⟨⟨a, b⟩, h⟩, hv, hw⟩, -⟩
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [absurd rfl hne, h, (hA _ _ h).1, absurd rfl hne]
  · rintro ⟨N, J, rfl⟩ v w ⟨hne, h, hI⟩
    exact ⟨⟨hne.symm, shareM_symm J h, fun h => hI (shareM_symm I h)⟩, hne, hI⟩

end Cascade.Organization.Incidence
