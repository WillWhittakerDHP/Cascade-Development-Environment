import CascadeMemory.Form.Pres.BoundedProfiles
import CascadeMemory.Inquiry.Wanted
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Organization.Redescription.Joint

/-!
# Refuting joint conservativity by finite search

When the coarse presentation has sound containment, a coarsening that is not jointly conservative is refuted by a
finite check at some stage (`Refuted`, `not_jointConservative_iff`).  Without sound containment those checks can miss a
failure (`JointLimits.OpenWhole.profile_without_struct`).  `refutation_bounded` is the statement that a failure is
witnessed by a coarse completion with a computably bounded number of leaves.  Given sound containment of the coarse
presentation, it implies a computable bound on the stage (`exists_stage_bound`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open Cascade.Form.Pres (finComp profileBound exists_small_profile exists_finComp realizes_iff)

/-- Some coarse completion on the leaves for stage `n`, with finite distances at most `n` between old referents, has a
profile that no fine completion on the leaves for stage `n` has. -/
def Refuted (P Pc : Pres) (n : ℕ) : Prop :=
  ∃ o e, let G := finComp (profileBound Pc Pc.refs.length n) o e
    Pc.completesB G = true ∧ (∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, ∀ d ∈ Pc.distB G x y, d ≤ n) ∧
      ¬ ∃ o' e', let H := finComp (profileBound P Pc.refs.length n) o' e'
        P.completesB H = true ∧ ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, P.distB H x y = Pc.distB G x y

instance (P Pc : Pres) : DecidablePred (Refuted P Pc) := fun _ => by unfold Refuted; dsimp only; infer_instance

theorem refuted_of_completes {P Pc : Pres} {G : Comp} (hG : Pc.Completes G) {n : ℕ}
    (hn : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, ∀ d, Pc.dist G x y = some d → d ≤ n)
    (h : ∀ H, P.Completes H → ∃ x ∈ Pc.refs, ∃ y ∈ Pc.refs, P.dist H x y ≠ Pc.dist G x y) : Refuted P Pc n := by
  obtain ⟨G₁, hG₁, hl, h₁⟩ := exists_small_profile hG Pc.refs n hn
  obtain ⟨o, e, hc, h₂⟩ := exists_finComp hG₁ (N := profileBound Pc Pc.refs.length n) (Nat.add_le_add_left hl _)
  have hd : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, Pc.distB (finComp _ o e) x y = Pc.dist G x y := fun x hx y hy => by
    rw [distB_eq hc, h₂, h₁ x hx y hy]
  refine ⟨o, e, (Pc.completesB_iff _).2 hc, fun x hx y hy d h => hn x hx y hy d (hd x hx y hy ▸ h), fun hH => ?_⟩
  obtain ⟨H, hH, h'⟩ := (realizes_iff Pc.refs _ n fun x hx y hy d h => hn x hx y hy d (hd x hx y hy ▸ h)).2 hH
  obtain ⟨x, hx, y, hy, hne⟩ := h H hH
  exact hne ((h' x hx y hy).trans (hd x hx y hy))

theorem not_jointConservative_iff {P Pc : Pres} (K : Coarsening P Pc) (hs : Pc.struct = true) :
    ¬ JointConservative K ↔ ∃ n, Refuted P Pc n := by
  rw [jointConservative_iff_profile K hs]
  push Not
  constructor
  · rintro ⟨G, hG, h⟩
    let n := ((Pc.refs ×ˢ Pc.refs).map fun p => (Pc.dist G p.1 p.2).getD 0).sum
    have hn : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, ∀ d, Pc.dist G x y = some d → d ≤ n := fun x hx y hy d hd =>
      _root_.Organization.Redescription.le_sum_of_mem'
        (List.mem_map.2 ⟨(x, y), List.pair_mem_product.2 ⟨hx, hy⟩, by simp [hd]⟩)
    exact ⟨n, refuted_of_completes hG hn h⟩
  · rintro ⟨n, o, e, hc, hn, h⟩
    have hG := (Pc.completesB_iff _).1 hc
    refine ⟨_, hG, fun H hH => ?_⟩
    by_contra! hne
    exact h ((realizes_iff Pc.refs _ n hn).1 ⟨H, hH, fun x hx y hy => by rw [distB_eq hG, hne x hx y hy]⟩)

def refutation_bounded : Wanted :=
  ⟨∃ b : ℕ → ℕ, Computable b ∧ ∀ (P Pc : Pres) (K : Coarsening P Pc), ¬ JointConservative K →
    ∃ G, Pc.Completes G ∧ G.leaves.length ≤ b (sizeOf P + sizeOf Pc) ∧
      ∀ H, P.Completes H → ¬ Cascade.Agreement.Agree (routeObs Pc) (K.coarsen H) G⟩

theorem dist_le_leaves_sq {P : Pres} {G : Comp} (hG : P.Completes G) {x y d : ℕ} (h : P.dist G x y = some d) :
    d ≤ G.leaves.length * G.leaves.length := by
  classical
  have hr := pairRoute_iff_dist.2 ⟨d, h, le_rfl⟩
  have h₁ : RouteP G.E.dedup (P.den G x) (P.den G y) d :=
    RouteP.map id (fun _ he => List.mem_dedup.2 he) (fun _ h => h) (fun _ h => h) hr
  have h₂ : P.PairRoute G x y (min d G.E.dedup.length) :=
    RouteP.map id (fun _ he => List.mem_dedup.1 he) (fun _ h => h) (fun _ h => h) (RouteP.shorten.1 h₁)
  obtain ⟨d', hd', hle⟩ := pairRoute_iff_dist.1 h₂
  cases h.symm.trans hd'
  have hl : G.E.dedup.length ≤ (G.leaves ×ˢ G.leaves).length :=
    ((List.nodup_dedup _).subperm fun e he =>
      List.pair_mem_product.2 (hG.edges e (List.mem_dedup.1 he))).length_le
  rw [List.length_product] at hl
  omega

theorem exists_stage_bound (h : refutation_bounded.statement) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ (P Pc : Pres) (K : Coarsening P Pc), Pc.struct = true → ¬ JointConservative K →
      ∃ n ≤ b (sizeOf P + sizeOf Pc), Refuted P Pc n := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨fun s => b s * b s, (Primrec.nat_mul.to_comp).comp hb hb, fun P Pc K hs hK => ?_⟩
  obtain ⟨G, hG, hl, hn⟩ := h P Pc K hK
  refine ⟨_, le_rfl, refuted_of_completes hG
    (fun x _ y _ d hd => (dist_le_leaves_sq hG hd).trans (Nat.mul_le_mul hl hl)) fun H hH => ?_⟩
  by_contra! hne
  exact hn H hH ((agree_route_iff_dist_refs hs (K.coarsen_completes hH) hG).2 fun x hx y hy => by
    rw [dist_coarsen K hH hx hy, hne x hx y hy])

end Cascade.Organization.Redescription
