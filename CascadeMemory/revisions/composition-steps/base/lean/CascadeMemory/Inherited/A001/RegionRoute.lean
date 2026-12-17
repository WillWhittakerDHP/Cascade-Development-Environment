import Organization.Lift
import Cascade.Abstraction

/-!
# A001 — Region routes and zoom: one theorem, partition as a special case

`Organization.Lift.tc_of_tc_lift` (Book II §4.2) concludes only a route between *some* members of
the end regions.  Under the same internal-connectivity premise the conclusion strengthens to *every*
pair (an `All` lift of reachability), the premise becomes exactly necessary (with reflexive routes
of regions), and Book I's `Cascade.Abstraction.zoom_exact` is the case where the regions are the
fibres of a map.
-/

namespace A001.RegionRoute
open Organization.Lift

variable {X : Type} {𝒱 : Set (Set X)} {R : X → X → Prop}

/-- **Region routes are every-pair routes under internal connectivity.** -/
theorem all_of_rtc_lift (hconn : Connected 𝒱 R) {U W : Set X} (hU : U ∈ 𝒱)
    (h : Relation.ReflTransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.ReflTransGen R a c) U W := by
  induction h with
  | refl => exact fun a ha c hc => hconn U hU a ha c hc
  | @tail V W' _ hVW ih =>
    obtain ⟨hV, hW', b, hb, c', hc', hr⟩ := hVW
    intro a ha c hc
    exact ((ih a ha b hb).tail hr).trans (hconn W' hW' c' hc' c hc)

/-- **Exact converse**: region routes lift to every-pair routes for all regions iff every region is
internally connected. -/
theorem all_of_rtc_lift_iff :
    (∀ U W, U ∈ 𝒱 → Relation.ReflTransGen (onRegions 𝒱 R) U W →
        All (fun a c => Relation.ReflTransGen R a c) U W) ↔ Connected 𝒱 R := by
  constructor
  · intro h V hV x hx y hy; exact h V V hV .refl x hx y hy
  · intro hc U W hU h; exact all_of_rtc_lift hc hU h

/-- The `TransGen` form of Book II's `tc_of_tc_lift`, strengthened to every pair. -/
theorem all_of_tc_lift (hconn : Connected 𝒱 R) {U W : Set X} (hU : U ∈ 𝒱)
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.ReflTransGen R a c) U W :=
  all_of_rtc_lift hconn hU h.to_reflTransGen

/-- **Nonempty region routes are nonempty every-pair routes** (amendment after review critic-1):
no membership premise on `U`; Book II's `tc_of_tc_lift` follows (`tc_of_tc_lift'`). -/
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

/-- The end regions of a nonempty route of regions are inhabited. -/
theorem ends_nonempty {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    U.Nonempty ∧ W.Nonempty := by
  induction h with
  | single h => obtain ⟨-, -, a, ha, c, hc, -⟩ := h; exact ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
  | tail _ h ih => obtain ⟨-, -, -, -, c, hc, -⟩ := h; exact ⟨ih.1, ⟨c, hc⟩⟩

/-- **Book II's `tc_of_tc_lift`, derived.** -/
theorem tc_of_tc_lift' (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    ∃ a ∈ U, ∃ c ∈ W, Relation.TransGen R a c := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := ends_nonempty h
  exact ⟨a, ha, c, hc, all_transGen_of_tc_lift hconn h a ha c hc⟩

example (hconn : Connected 𝒱 R) {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    ∃ a ∈ U, ∃ c ∈ W, Relation.TransGen R a c := Organization.Lift.tc_of_tc_lift hconn h

/-- With inhabited end regions, the every-pair form gives the some-pair form (at
reflexive-transitive strength; `tc_of_tc_lift` gives a `TransGen` route, which this does not). -/
theorem ex_of_all {U W : Set X} (hU : U.Nonempty) (hW : W.Nonempty)
    (h : All (fun a c => Relation.ReflTransGen R a c) U W) :
    Ex (fun a c => Relation.ReflTransGen R a c) U W := by
  obtain ⟨a, ha⟩ := hU; obtain ⟨c, hc⟩ := hW; exact ⟨a, ha, c, hc, h a ha c hc⟩

/-! ## Zoom is the partition case -/

section Zoom
variable {N M : Type} (E : N → N → Prop) (f : N → M)

/-- The fibres of `f`, as a region family. -/
def fibres : Set (Set N) := {S | ∃ m, S = f ⁻¹' {m}}

/-- A zoomed edge is a region edge between fibres. -/
theorem zoomRel_onRegions {u v : M} (h : Cascade.Abstraction.zoomRel E f u v) :
    onRegions (fibres f) E (f ⁻¹' {u}) (f ⁻¹' {v}) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨⟨u, rfl⟩, ⟨v, rfl⟩, a, ha, b, hb, e⟩

/-- Region edges between fibres are zoomed edges. -/
theorem onRegions_zoomRel {u v : M} (h : onRegions (fibres f) E (f ⁻¹' {u}) (f ⁻¹' {v})) :
    Cascade.Abstraction.zoomRel E f u v := by
  obtain ⟨-, -, a, ha, b, hb, e⟩ := h
  exact ⟨a, b, ha, hb, e⟩

/-- Fibre connectivity is internal connectivity of the fibre family. -/
theorem connected_fibres_iff :
    Connected (fibres f) E ↔ ∀ u v, f u = f v → Relation.ReflTransGen E u v := by
  constructor
  · intro h u v huv
    exact h _ ⟨f u, rfl⟩ u rfl v (by simp [Set.mem_preimage, huv])
  · rintro h _ ⟨m, rfl⟩ x hx y hy
    exact h x y (by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy; rw [hx, hy])

/-- **Book I's `zoom_exact`, derived from the region theorem.** -/
theorem zoom_exact_of_regions (hconn : ∀ u v, f u = f v → Relation.ReflTransGen E u v) {a b : N}
    (h : Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b)) :
    Relation.ReflTransGen E a b := by
  have h' : Relation.ReflTransGen (onRegions (fibres f) E) (f ⁻¹' {f a}) (f ⁻¹' {f b}) :=
    Relation.ReflTransGen.lift (fun m => f ⁻¹' {m}) (fun _ _ e => zoomRel_onRegions E f e) _ _ h
  exact all_of_rtc_lift ((connected_fibres_iff E f).2 hconn) ⟨f a, rfl⟩ h' a rfl b rfl

end Zoom

end A001.RegionRoute
