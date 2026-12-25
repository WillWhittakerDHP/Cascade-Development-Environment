import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Lift.Passage

/-!
# Getting through a middle whole as successive changes

Something gets through a middle whole exactly when three steps in turn leave something: from the members of the first
whole along the arrivals into the middle, along the passage and still in the middle, along the departures into the third
whole (`through_iff_exImg`).  When members of the three kinds are conditions of one type, each step is a change whose
result is found in the next whole (`through_iff_update`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.Passage

open _root_.Organization.Incidence (exImg)

theorem through_iff_exImg {A M C : Type} (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop) (X : Set A)
    (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ (exImg S (exImg P (exImg R X ∩ Y) ∩ Y) ∩ Z).Nonempty :=
  ⟨fun ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩ => ⟨z, ⟨y', ⟨⟨y, ⟨⟨x, hx, hr⟩, hy⟩, hp⟩, hy'⟩, hs⟩, hz⟩,
    fun ⟨z, ⟨y', ⟨⟨y, ⟨⟨x, hx, hr⟩, hy⟩, hp⟩, hy'⟩, hs⟩, hz⟩ => ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩⟩

open Inquiry.ChangeVersusRevision (update) in
theorem through_iff_update {W : Type} (R P S : W → W → Prop) (X Y Z : Set W) :
    Through R P S X Y Z ↔ (update S (update P (update R X Y) Y) Z).Nonempty :=
  through_iff_exImg R P S X Y Z

end Cascade.Organization.Lift.Passage
