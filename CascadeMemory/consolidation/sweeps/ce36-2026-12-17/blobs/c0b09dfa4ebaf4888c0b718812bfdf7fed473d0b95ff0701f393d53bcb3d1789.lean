import Organization.Lift
import Cascade.Abstraction

/-! Verbatim copy of the two A001 statements under review (from workspace a001-incidence,
`A001/RegionRoute.lean`), with their proofs, for a type-equality check against A003. -/

namespace A001.RegionRoute
open Organization.Lift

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

end A001.RegionRoute
