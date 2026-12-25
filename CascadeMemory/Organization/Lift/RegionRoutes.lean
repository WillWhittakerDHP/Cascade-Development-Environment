import Organization.Lift
import Cascade.Abstraction
import CascadeMemory.Family.Fibres.FibreFamily

/-!
# Routes of regions and zoom

`Organization.Lift.tc_of_tc_lift` concludes only that some members of the end regions are joined by a route.  Under the
same premise, that any two points of a region are joined by a route (`Connected`; the route may leave the region), every
pair of members is (`all_transGen_of_tc_lift`).  For reflexive routes of regions the premise is also necessary
(`all_of_rtc_lift_iff`), and `Cascade.Abstraction.zoom_exact` is the case where the regions are the fibres of a map.

Connection by routes inside each region is sufficient and not necessary: no route inside the block of
`Cascade.Abstraction.Bridges.C3_block0_disconnected` joins its two members, and
`Cascade.Abstraction.Bridges.C2_C3_connected_through_carrier` gives `Connected` there.
-/

namespace Cascade.Organization.Lift.RegionRoutes
open _root_.Organization.Lift

variable {X : Type} {𝒱 : Set (Set X)} {R : X → X → Prop}

theorem all_of_rtc_lift (hconn : Connected 𝒱 R) {U W : Set X} (hU : U ∈ 𝒱)
    (h : Relation.ReflTransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.ReflTransGen R a c) U W := by
  induction h with
  | refl => exact fun a ha c hc => hconn U hU a ha c hc
  | @tail V W' _ hVW ih =>
    obtain ⟨hV, hW', b, hb, c', hc', hr⟩ := hVW
    intro a ha c hc
    exact ((ih a ha b hb).tail hr).trans (hconn W' hW' c' hc' c hc)

theorem all_of_rtc_lift_iff :
    (∀ U W, U ∈ 𝒱 → Relation.ReflTransGen (onRegions 𝒱 R) U W →
        All (fun a c => Relation.ReflTransGen R a c) U W) ↔ Connected 𝒱 R := by
  constructor
  · intro h V hV x hx y hy; exact h V V hV .refl x hx y hy
  · intro hc U W hU h; exact all_of_rtc_lift hc hU h

theorem all_transGen_of_tc_lift (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.TransGen R a c) U W := by
  induction h with
  | single h =>
    obtain ⟨hU, hW, b, hb, c', hc', hr⟩ := h
    intro a ha c hc
    exact (Relation.TransGen.tail' (hconn _ hU a ha b hb) hr).trans_left (hconn _ hW c' hc' c hc)
  | @tail V W' _ hVW ih =>
    obtain ⟨-, hW', b, hb, c', hc', hr⟩ := hVW
    intro a ha c hc
    exact ((ih a ha b hb).tail hr).trans_left (hconn W' hW' c' hc' c hc)

theorem ends_nonempty {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    U.Nonempty ∧ W.Nonempty := by
  induction h with
  | single h => obtain ⟨-, -, a, ha, c, hc, -⟩ := h; exact ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
  | tail _ h ih => obtain ⟨-, -, -, -, c, hc, -⟩ := h; exact ⟨ih.1, ⟨c, hc⟩⟩

/-- `Organization.Lift.tc_of_tc_lift`, from the every-pair theorem. -/
example (hconn : Connected 𝒱 R) {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    ∃ a ∈ U, ∃ c ∈ W, Relation.TransGen R a c := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := ends_nonempty h
  exact ⟨a, ha, c, hc, all_transGen_of_tc_lift hconn h a ha c hc⟩

/-! ## Zoom is the partition case -/

section Zoom
variable {N M : Type} (E : N → N → Prop) (f : N → M)

theorem zoomRel_iff_onRegions {u v : M} :
    Cascade.Abstraction.zoomRel E f u v ↔ onRegions (Family.Fibres.fibres f) E (f ⁻¹' {u}) (f ⁻¹' {v}) :=
  ⟨fun ⟨a, b, ha, hb, e⟩ => ⟨⟨u, rfl⟩, ⟨v, rfl⟩, a, ha, b, hb, e⟩,
    fun ⟨_, _, a, ha, b, hb, e⟩ => ⟨a, b, ha, hb, e⟩⟩

theorem connected_fibres_iff :
    Connected (Family.Fibres.fibres f) E ↔ ∀ u v, f u = f v → Relation.ReflTransGen E u v := by
  constructor
  · intro h u v huv
    exact h _ ⟨f u, rfl⟩ u rfl v (by simp [Set.mem_preimage, huv])
  · rintro h _ ⟨m, rfl⟩ x hx y hy
    exact h x y (by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy; rw [hx, hy])

/-- `Cascade.Abstraction.zoom_exact`, from the region theorem at the fibres. -/
example (hconn : ∀ u v, f u = f v → Relation.ReflTransGen E u v) {a b : N}
    (h : Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b)) :
    Relation.ReflTransGen E a b := by
  have h' : Relation.ReflTransGen (onRegions (Family.Fibres.fibres f) E) (f ⁻¹' {f a}) (f ⁻¹' {f b}) :=
    Relation.ReflTransGen.lift (fun m => f ⁻¹' {m}) (fun _ _ e => (zoomRel_iff_onRegions E f).1 e) _ _ h
  exact all_of_rtc_lift ((connected_fibres_iff E f).2 hconn) ⟨f a, rfl⟩ h' a rfl b rfl

end Zoom

end Cascade.Organization.Lift.RegionRoutes
