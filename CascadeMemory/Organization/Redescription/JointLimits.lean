import CascadeMemory.Form.Pres.DistanceProfile
import CascadeMemory.Organization.Redescription.MultiSection
import Organization.Correspondence

/-!
# Limits of joint conservativity

The profile criterion for joint conservativity, which compares distances between old referents, needs sound coarse
containment (`profile_without_struct`).  A jointly conservative coarsening can have a coarse completion whose
connections no owner-respecting correspondence transports from a fine one (`no_correspondence`), or one in which a
connection is mediated although it is direct in every fine completion (`directness_not_controlled`).  Fine partners for
each licensed connection between some of the chosen holders do not suffice for it (`some_partner_not_sufficient`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.JointLimits

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open _root_.Organization.Correspondence (transR)
open _root_.Organization.Redescription (cmap)
open Cascade.Form.Pres (Direct)

/-! ## An open whole whose only fine holder is its part -/

namespace OpenWhole

/-- `1` is part of `2`, only `1` owns leaves, and some connection runs inside `1`. -/
def P : Pres := ⟨[1, 2], [(1, 2)], [1], [], [], [(1, 1)], [], []⟩

/-- `2` may own leaves too. -/
def Pc (parent : List (ℕ × ℕ)) : Pres := ⟨[1, 2], parent, [1, 2], [], [], [(1, 1)], [], []⟩

def K : Coarsening P (Pc [(1, 2)]) := Coarsening.ofCheck id (by decide)

/-- The wholes `5` and `6` are not declared. -/
def K' : Coarsening P (Pc [(1, 2), (2, 5), (5, 6)]) := Coarsening.ofCheck id (by decide)

theorem dist_one {Q : Pres} (hk : (1, 1) ∈ Q.known) (h : ∀ o ∈ Q.holders, 1 ∈ Q.ups o → 2 ∈ Q.ups o) {G : Comp}
    (hG : Q.Completes G) : ∀ x ∈ [1, 2], ∀ y ∈ [1, 2], Q.dist G x y = some 1 := by
  obtain ⟨f, hf, h1, h2⟩ := hG.kn _ hk
  have up {a : ℕ} (ha : a ∈ G.leaves) (h1 : Q.den G 1 a) : ∀ x ∈ [1, 2], Q.den G x a := by
    obtain ⟨o, ho, ho1⟩ := h1
    simpa using ⟨⟨o, ho, ho1⟩, o, ho, h o (Q.mem_holders.2 (hG.own a ha o ho).1) ho1⟩
  intro x hx y hy
  obtain ⟨d, hd, hle⟩ := pairRoute_iff_dist.1 (⟨f.1, f.2, 1, up (hG.edges f hf).1 h1 x hx,
    up (hG.edges f hf).2 h2 y hy, le_rfl, le_rfl, .cons hf (.nil _)⟩ : Q.PairRoute G x y 1)
  rw [hd, le_antisymm hle (dist_spec hd).1]

/-- A completion of the coarse presentations, with a leaf owned by `2`. -/
def G : Comp := ⟨[10, 7], fun a => if a = 10 then some 1 else if a = 7 then some 2 else none, [(10, 10), (7, 7)]⟩

theorem profiles (ps : List (ℕ × ℕ)) (h : ∀ o ∈ (Pc ps).holders, 1 ∈ (Pc ps).ups o → 2 ∈ (Pc ps).ups o) :
    ∀ G, (Pc ps).Completes G → ∃ H, P.Completes H ∧ ∀ x ∈ (Pc ps).refs, ∀ y ∈ (Pc ps).refs,
      P.dist H x y = (Pc ps).dist G x y := fun G hG => by
  have hH : P.Completes ⟨[10], fun _ => some 1, [(10, 10)]⟩ := (P.completesB_iff _).1 (by decide)
  exact ⟨_, hH, fun x hx y hy => (dist_one (by decide) (by decide) hH x hx y hy).trans
    (dist_one (by simp [Pc]) h hG x hx y hy).symm⟩

theorem owner_one {H : Comp} (hH : P.Completes H) {a o : ℕ} (ha : a ∈ H.leaves) (ho : H.owner a = some o) : o = 1 := by
  simpa [show P.holders = [1] by decide] using P.mem_holders.2 (hH.own a ha o ho).1

theorem profile_without_struct :
    (∀ G, (Pc [(1, 2), (2, 5), (5, 6)]).Completes G → ∃ H, P.Completes H ∧ ∀ x ∈ [1, 2], ∀ y ∈ [1, 2],
      P.dist H x y = (Pc [(1, 2), (2, 5), (5, 6)]).dist G x y) ∧ ¬ JointConservative K' := by
  refine ⟨profiles _ (by decide), fun h => ?_⟩
  obtain ⟨H, hH, ha⟩ := (jointConservative_iff_lift K').1 h G ((completesB_iff _ _).1 (by decide))
  obtain ⟨a, _, _, ⟨x, hx, o, ho, hxo⟩, -, h1, -, w⟩ := (agree_route_iff.1 ha [6] [6] 1).2
    ⟨7, 7, 1, ⟨6, by simp, 2, rfl, by decide⟩, ⟨6, by simp, 2, rfl, by decide⟩, le_rfl, le_rfl,
      .cons (by decide) (.nil _)⟩
  obtain ⟨⟨_, he⟩, -⟩ := walk_ends w h1
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain rfl := owner_one hH (hH.edges _ he).1 ho'
  obtain rfl := List.mem_singleton.1 hx
  exact absurd hxo (by decide)

theorem no_correspondence : JointConservative K ∧ ∃ G, (Pc [(1, 2)]).Completes G ∧
    ¬ ∃ (H : Comp) (C : ℕ → ℕ → Prop), P.Completes H ∧ (∀ b a, C b a → (K.coarsen H).owner b = G.owner a) ∧
      ∀ a c, (a, c) ∈ G.E → transR C (fun b d => (b, d) ∈ H.E) a c := by
  refine ⟨(jointConservative_iff_profile K (by decide)).2 (profiles _ (by decide)), G,
    (completesB_iff _ _).1 (by decide), ?_⟩
  rintro ⟨H, C, hH, hC, hE⟩
  obtain ⟨b, d, hb, -, he⟩ := hE 7 7 (by decide)
  obtain ⟨o, ho, h2⟩ := Option.map_eq_some_iff.1 (hC b 7 hb)
  obtain rfl := owner_one hH (hH.edges _ he).1 ho
  exact absurd h2 (by decide)

end OpenWhole

/-! ## A whole entered in one part and left from another -/

namespace SplitPassage

/-- Points `1` and `3` and an open whole `2`; connections between them run from `1` to `2`, from `2` to `3` or from `1`
to `3`, and none runs inside one of them. -/
def Pc (known : List Edge) : Pres :=
  ⟨[1, 2, 3], [], [2], [1, 2, 3], [], known, [(1, 2), (2, 3), (1, 3)], [(1, 1), (2, 2), (3, 3)]⟩

/-- `2` has the parts `5`, which can only be entered, and `6`, which can only be left. -/
def Pf (known : List Edge) : Pres :=
  ⟨[1, 2, 3, 5, 6], [(5, 2), (6, 2)], [5, 6], [1, 2, 3], [5, 6], known, [(1, 5), (6, 3), (1, 3)],
    [(1, 1), (2, 2), (3, 3)]⟩

def fib (o : ℕ) : List ℕ := if o = 2 then [5, 6] else [o]

def K : Coarsening (Pf []) (Pc []) := Coarsening.ofCheck cmap (by decide)

/-- The same with a known connection from `1` to `3`. -/
def K₁ : Coarsening (Pf [(1, 3)]) (Pc [(1, 3)]) := Coarsening.ofCheck cmap (by decide)

theorem owners {P : Pres} {G : Comp} (hG : P.Completes G) {e : Edge} (he : e ∈ G.E) :
    G.owner e.1 ∈ none :: P.holders.map some ∧ G.owner e.2 ∈ none :: P.holders.map some ∧
      P.lic (G.owner e.1) (G.owner e.2) = true :=
  ⟨MultiSection.owner_mem hG (hG.edges e he).1, MultiSection.owner_mem hG (hG.edges e he).2, hG.lic e he⟩

theorem some_partner_not_sufficient :
    (∀ o ∈ (Pc []).holders, fib o ≠ [] ∧ ∀ h ∈ fib o, (Pf []).isHolder h = true ∧ K.cmap h = o) ∧
    (∀ oa ∈ none :: (Pc []).holders.map some, ∀ oc ∈ none :: (Pc []).holders.map some, (Pc []).lic oa oc = true →
      ∃ h ∈ over fib oa, ∃ h' ∈ over fib oc, (Pf []).lic h h' = true) ∧ ¬ JointConservative K := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have hG : (Pc []).Completes ⟨[1, 3, 7], fun a => if a = 7 then some 2 else some a, [(1, 7), (7, 3)]⟩ :=
    (completesB_iff _ _).1 (by decide)
  obtain ⟨H, hH, hd⟩ := (jointConservative_iff_profile K (by decide)).1 h _ hG
  have h2 := hd 1 (by decide) 3 (by decide)
  rw [← distB_eq hG, show (Pc []).distB _ 1 3 = some 2 by decide] at h2
  obtain ⟨-, ⟨a, c, h1, h3, w⟩, -⟩ := dist_spec h2
  obtain _ | ⟨e, _ | ⟨e', _ | _⟩⟩ := w
  have key : ∀ oa ∈ none :: (Pf []).holders.map some, ∀ ob ∈ none :: (Pf []).holders.map some,
      ∀ oc ∈ none :: (Pf []).holders.map some, (Pf []).lic oa ob = true → (Pf []).lic ob oc = true →
        1 ∈ (Pf []).upsO oa → 3 ∉ (Pf []).upsO oc := by decide
  have e := owners hH e
  have e' := owners hH e'
  exact key _ e.1 _ e.2.1 _ e'.2.1 e.2.2 e'.2.2 ((den_iff_upsO ..).1 h1) ((den_iff_upsO ..).1 h3)

theorem pairRoute_iff {G : Comp} (hG : (Pc [(1, 3)]).Completes G) {x y ℓ : ℕ} (hx : x ∈ [1, 2, 3])
    (hy : y ∈ [1, 2, 3]) :
    (Pc [(1, 3)]).PairRoute G x y ℓ ↔
      1 ≤ ℓ ∧ ∃ e ∈ G.E, (Pc [(1, 3)]).den G x e.1 ∧ (Pc [(1, 3)]).den G y e.2 := by
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    refine ⟨h1.trans h2, ?_⟩
    obtain _ | ⟨e, w⟩ := w
    · omega
    obtain _ | ⟨e', w⟩ := w
    · exact ⟨_, e, ha, hc⟩
    have key : ∀ x ∈ [1, 2, 3], ∀ oa ∈ none :: (Pc [(1, 3)]).holders.map some,
        ∀ ob ∈ none :: (Pc [(1, 3)]).holders.map some, ∀ oc ∈ none :: (Pc [(1, 3)]).holders.map some,
        (Pc [(1, 3)]).lic oa ob = true → (Pc [(1, 3)]).lic ob oc = true → x ∈ (Pc [(1, 3)]).upsO oa →
          x = 1 ∧ oc = some 3 := by decide
    have last : ∀ oc ∈ none :: (Pc [(1, 3)]).holders.map some, (Pc [(1, 3)]).lic (some 3) oc = false := by decide
    have p := owners hG e
    have p' := owners hG e'
    obtain ⟨rfl, h3⟩ := key x hx _ p.1 _ p.2.1 _ p'.2.1 p.2.2 p'.2.2 ((den_iff_upsO ..).1 ha)
    obtain _ | ⟨e'', w⟩ := w
    · replace hc := (den_iff_upsO ..).1 hc
      obtain rfl : y = 3 := by rw [show G.owner c = some 3 from h3] at hc; revert hc; revert y; decide
      exact hG.kn (1, 3) (by simp [Pc])
    · have := owners hG e''
      simp only [h3, last _ this.2.1] at this
      simp at this
  · rintro ⟨h1, e, he, hx, hy⟩
    exact ⟨_, _, 1, hx, hy, le_rfl, h1, .cons he (.nil _)⟩

/-- A fine completion entering `2` if `p` and leaving it if `q`. -/
def lift (p q : Bool) : Comp :=
  ⟨[1, 3, 7, 8], fun a => if a = 7 then some 5 else if a = 8 then some 6 else some a,
    (1, 3) :: ((if p then [(1, 7)] else []) ++ if q then [(8, 3)] else [])⟩

theorem jointConservative : JointConservative K₁ := by
  classical
  refine (jointConservative_iff_profile K₁ (by decide)).2 fun G hG => ?_
  let R (x y : ℕ) : Prop := ∃ e ∈ G.E, (Pc [(1, 3)]).den G x e.1 ∧ (Pc [(1, 3)]).den G y e.2
  have hH (p q : Bool) : (Pf [(1, 3)]).Completes (lift p q) := (completesB_iff _ _).1 (by revert p q; decide)
  refine ⟨_, hH (decide (R 1 2)) (decide (R 2 3)), fun x hx y hy => ?_⟩
  rw [← dist_coarsen K₁ (hH _ _) hx hy]
  refine option_eq_of_bounds fun ℓ => ?_
  rw [← pairRoute_iff_dist, ← pairRoute_iff_dist, pairRoute_iff (K₁.coarsen_completes (hH _ _)) hx hy,
    pairRoute_iff hG hx hy]
  refine and_congr_right fun _ => ?_
  have fine : ∀ p q : Bool, ∀ x ∈ [1, 2, 3], ∀ y ∈ [1, 2, 3], (∃ e ∈ (lift p q).E,
      (Pc [(1, 3)]).denB (K₁.coarsen (lift p q)) x e.1 = true ∧
        (Pc [(1, 3)]).denB (K₁.coarsen (lift p q)) y e.2 = true) ↔
      x = 1 ∧ y = 2 ∧ p = true ∨ x = 2 ∧ y = 3 ∧ q = true ∨ x = 1 ∧ y = 3 := by decide
  have table : ∀ x ∈ [1, 2, 3], ∀ y ∈ [1, 2, 3], ∀ oa ∈ none :: (Pc [(1, 3)]).holders.map some,
      ∀ oc ∈ none :: (Pc [(1, 3)]).holders.map some, (Pc [(1, 3)]).lic oa oc = true → x ∈ (Pc [(1, 3)]).upsO oa →
        y ∈ (Pc [(1, 3)]).upsO oc → x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 3 ∨ x = 1 ∧ y = 3 := by decide
  have coarse : R x y → x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 3 ∨ x = 1 ∧ y = 3 := by
    rintro ⟨e, he, h1, h2⟩
    have := owners hG he
    exact table x hx y hy _ this.1 _ this.2.1 this.2.2 ((den_iff_upsO ..).1 h1) ((den_iff_upsO ..).1 h2)
  have known : R 1 3 := hG.kn (1, 3) (by simp [Pc])
  have := fine (decide (R 1 2)) (decide (R 2 3)) x hx y hy
  simp only [denB_iff, decide_eq_true_eq] at this
  refine this.trans (show _ ↔ R x y from ⟨?_, fun h => ?_⟩)
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩) <;> assumption
  · rcases coarse h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]

theorem directness_not_controlled : JointConservative K₁ ∧
    (∃ G, (Pc [(1, 3)]).Completes G ∧ ¬ Direct (Pc [(1, 3)]) G 1 3) ∧
    ∀ H, (Pf [(1, 3)]).Completes H → Direct (Pc [(1, 3)]) (K₁.coarsen H) 1 3 := by
  refine ⟨jointConservative, ⟨⟨[1, 3, 7], fun a => if a = 7 then some 2 else some a, [(1, 3), (1, 7), (7, 3)]⟩,
    (completesB_iff _ _).1 (by decide), fun h => h.2 ?_⟩, fun H hH => ?_⟩
  · simp only [← denB_iff]
    exact ⟨1, 7, 3, by decide, by decide, by decide, by decide, by decide,
      .inr ⟨1, .refl, by decide⟩, .inr ⟨7, .refl, by decide⟩⟩
  · refine ⟨(K₁.coarsen_completes hH).kn (1, 3) (by simp [Pc]), ?_⟩
    rintro ⟨a, b, c, ha, hc, ⟨z, -, o, ho, -⟩, hx, hy, h₁, h₂⟩
    obtain rfl | ⟨l, -, h₁⟩ := h₁
    · exact hx ha
    have out : ∃ d, (b, d) ∈ H.E := by
      obtain rfl | ⟨l, h, h₂⟩ := h₂
      · exact absurd hc hy
      · obtain rfl | ⟨d, h, -⟩ := h.cases_head
        · exact ⟨_, h₂⟩
        · exact ⟨d, h.1⟩
    obtain ⟨d, h₂⟩ := out
    have key : ∀ oa ∈ none :: (Pf [(1, 3)]).holders.map some, ∀ ob ∈ none :: (Pf [(1, 3)]).holders.map some,
        ∀ oc ∈ none :: (Pf [(1, 3)]).holders.map some, (Pf [(1, 3)]).lic oa ob = true → (Pf [(1, 3)]).lic ob oc = true →
          ob = none := by decide
    have e := owners hH h₁
    have e' := owners hH h₂
    simp [Coarsening.coarsen, key _ e.1 _ e.2.1 _ e'.2.1 e.2.2 e'.2.2] at ho

end SplitPassage

end Cascade.Organization.Redescription.JointLimits
