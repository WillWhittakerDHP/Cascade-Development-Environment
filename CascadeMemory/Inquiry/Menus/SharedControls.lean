import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Menus of a whole whose parts share controls

Several parts serve one inquiry that makes one detail reading in total, routed to any of them.  If each part
is replaced so that every procedure is dominated by one with the corresponding control value, and
corresponding values stay jointly admissible, the whole keeps its menus (`preserves_whole`, where `s i` relabels part
`i`'s control values).  In one given whole the comparison part by part is not necessary
(`Examples.FaultLog.preserves_beside_orig`); beside all surroundings under the same control it is
(`preserves_beside_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

variable {ι K L Q : Type*} {P R : ι → Type*}

/-- The questions the whole guarantees: part `i`'s procedure `p` sets its control to `κ i p`, and only the
combinations of control values in `A` can be set. Independent controls are `A = Set.univ`; for a control broadcast to
all parts, `A` holds the constant combinations. The union says that one reading is made in total. -/
def whole (κ : ∀ i, P i → K) (A : Set (ι → K)) (S : ∀ i, P i → Set Q) :
    {p : ∀ i, P i // (fun i => κ i (p i)) ∈ A} → Set Q :=
  fun p => ⋃ i, S i (p.1 i)

theorem preserves_whole {κ : ∀ i, P i → K} {l : ∀ i, R i → L} {A : Set (ι → K)} {B : Set (ι → L)}
    {SC : ∀ i, P i → Set Q} {SD : ∀ i, R i → Set Q} (s : ι → K → L)
    (hs : ∀ a ∈ A, (fun i => s i (a i)) ∈ B)
    (h : ∀ i p, ∃ r, l i r = s i (κ i p) ∧ SC i p ⊆ SD i r) :
    Preserves Set.univ (whole κ A SC) (whole l B SD) := by
  choose r hr hS using h
  exact (preserves_univ_iff _ _).2 fun p =>
    ⟨⟨fun i => r i (p.1 i), by simpa only [hr] using hs _ p.2⟩, Set.iUnion_mono fun i => hS i _⟩

end Cascade.Inquiry.Menus.Preservation
