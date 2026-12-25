import CascadeMemory.Organization.Incidence.AttainableImages
import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Local confirmation is decodability from existential signatures

A set of background cases has as its order-`d` record the joint patterns on at most `d` bays that it meets.  Whether it
contains a case with `C` can be decoded from that record iff `C` is locally confirmable at order `d`.
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates
open _root_.Organization.Incidence Cascade.Organization.Incidence.ExistentialSignatures

theorem decodable_iff_locallyConfirmable {I V : Type} (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    (∃ D : Set (patterns (V := V) {s : Finset I | s.card ≤ d}) → Prop, ∀ T : Set {x // B x},
      D (exImg (fun y c => y.1 ∈ c.1) T) ↔ ∃ y ∈ T, y ∈ {y : {x // B x} | C y.1}) ↔ LocallyConfirmable d B C := by
  rw [new_test_decodable_iff]
  constructor
  · intro h x hx hC
    obtain ⟨⟨_, s, hs, z, rfl⟩, hxT, sub⟩ := h ⟨x, hx⟩ hC
    exact ⟨s, hs, fun y hy hCy e => hCy (sub ⟨y, hy⟩ fun i hi => (hxT i hi).trans (e i hi))⟩
  · intro h x hC
    obtain ⟨s, hs, r⟩ := h x.1 x.2 hC
    exact ⟨⟨_, s, hs, x.1, rfl⟩, fun _ _ => rfl, fun y hy => by_contra fun hCy => r y.1 y.2 hCy hy⟩

end Cascade.Records.PoolingCertificates
