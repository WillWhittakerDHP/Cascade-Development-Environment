import CascadeMemory.Organization.Redescription.Counterexamples.BipartiteSplit
import Organization.Correspondence

/-!
# A jointly conservative coarsening need not lift along a closure-exact correspondence

The closed whole `2` has two open parts `5`, `6`, and the only connections licensed among its leaves run from `5`
to `6`.  Forgetting the parts is jointly conservative.  Yet no fine completion carries the connections of the coarse
triangle along an owner-respecting relation between leaves for which closure is exact: a fine route in `2` is one
connection long, and the triangle is not transitive.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.LiftClosure
open _root_.Form _root_.Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint
open Relation _root_.Organization.Correspondence
open _root_.Organization.Redescription (cmap)
open BipartiteSplit (Gtri)
open Counterexamples.BipartiteSplit (H1)

/-- One open whole, its boundary closed. -/
def Pc : Pres := ⟨[2], [], [2], [2], [], [], [], []⟩

/-- The whole with its two parts; a connection inside it can only run from `5` to `6`. -/
def Pf : Pres := ⟨[2, 5, 6], [(5, 2), (6, 2)], [5, 6], [2], [5, 6], [], [], [(5, 5), (6, 6), (6, 5)]⟩

def K : Coarsening Pf Pc := Coarsening.ofCheck cmap (by decide)

theorem jointConservative : JointConservative K := by
  refine (jointConservative_iff_profile K (by decide)).2 fun G hG => ?_
  have hone : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, x = 2 ∧ y = 2 := by decide
  by_cases h : ∃ e ∈ G.E, Pc.den G 2 e.1
  · have hH : Pf.Completes H1 := (Pf.completesB_iff H1).1 (by decide)
    refine ⟨H1, hH, fun x hx y hy => ?_⟩
    obtain ⟨rfl, rfl⟩ := hone x hx y hy
    obtain ⟨e, he, o, ho, h2⟩ := h
    have h2' : Pc.den G 2 e.2 := by
      rcases ((lic_iff _).1 (hG.lic e he)).2 2 (by decide) with h | ⟨d, hd, -⟩
      · rw [ho] at h
        cases hc : G.owner e.2 with
        | none => rw [hc] at h; exact absurd (h.1 h2) (by simp [Pres.upsO])
        | some o' => rw [hc] at h; exact ⟨o', hc, h.1 h2⟩
      · exact absurd hd (by simp [Pc])
    obtain ⟨d, hd, hle⟩ := pairRoute_iff_dist.1
      (⟨e.1, e.2, 1, ⟨o, ho, h2⟩, h2', le_rfl, le_rfl, .cons he (.nil _)⟩ : Pc.PairRoute G 2 2 1)
    rw [hd, show d = 1 from le_antisymm hle (dist_spec hd).1, ← distB_eq hH]
    decide
  · let H : Comp := ⟨[0], fun _ => some 5, []⟩
    have hH : Pf.Completes H := (Pf.completesB_iff H).1 (by decide)
    refine ⟨H, hH, fun x hx y hy => ?_⟩
    obtain ⟨rfl, rfl⟩ := hone x hx y hy
    rw [← distB_eq hH, show Pf.distB H 2 2 = none by decide, eq_comm, dist_eq_none]
    rintro k hk ⟨a, c, ha, -, w⟩
    cases w with
    | nil => omega
    | cons he _ => exact h ⟨_, he, ha⟩

theorem triangle_no_closure_exact_lift :
    Pc.Completes Gtri ∧ ¬ ∃ (H : Comp) (C : Nat → Nat → Prop), Pf.Completes H ∧
      (∀ b a, C b a → (K.coarsen H).owner b = Gtri.owner a) ∧
      (∀ a c, transR C (fun b d => (b, d) ∈ H.E) a c ↔ (a, c) ∈ Gtri.E) ∧
      ∀ a c, TransGen (transR C fun b d => (b, d) ∈ H.E) a c →
        transR C (TransGen fun b d => (b, d) ∈ H.E) a c := by
  refine ⟨(Pc.completesB_iff Gtri).1 (by decide), ?_⟩
  rintro ⟨H, C, hH, ho, hE, hx⟩
  have hs : ∀ a c, (a, c) ∈ Gtri.E → transR C (fun b d => (b, d) ∈ H.E) a c := fun a c => (hE a c).2
  obtain ⟨b, d, hb, hd, h⟩ := hx 1 1 (((TransGen.single (hs 1 2 (by decide))).tail (hs 2 3 (by decide))).tail
    (hs 3 1 (by decide)))
  rcases TransGen.head'_iff.1 h with ⟨m, hbm, hm⟩
  rcases hm.cases_head with rfl | ⟨m', hmm, -⟩
  · exact absurd ((hE 1 1).1 ⟨b, m, hb, hd, hbm⟩) (by decide)
  · have own : ∀ x ∈ H.leaves, H.owner x = none ∨ H.owner x = some 5 ∨ H.owner x = some 6 := by
      intro x hx
      cases h : H.owner x with
      | none => exact .inl rfl
      | some o =>
        have := Pf.mem_holders.2 (hH.own x hx o h).1
        rw [show Pf.holders = [5, 6] by decide] at this
        simpa using this
    have hb2 : (H.owner b).map cmap = some 2 := ho b 1 hb
    have l1 := hH.lic _ hbm
    have l2 := hH.lic _ hmm
    rcases own b (hH.edges _ hbm).1 with h1 | h1 | h1 <;> rcases own m (hH.edges _ hbm).2 with h2 | h2 | h2 <;>
      rcases own m' (hH.edges _ hmm).2 with h3 | h3 | h3 <;> simp only [h1, h2, h3] at hb2 l1 l2 <;>
      first | exact absurd l1 (by decide) | exact absurd l2 (by decide) | exact absurd hb2 (by decide)

end Cascade.Organization.Redescription.LiftClosure
