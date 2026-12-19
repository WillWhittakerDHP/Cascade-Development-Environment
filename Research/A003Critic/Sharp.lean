import Organization.Redescription.Joint

/-!
# critic-3 (A003): probes of E2 and E3

Independent re-declarations of the bipartite split (same data as `Research.A003.Bipartite`).
-/

namespace Research.A003Critic
open Form Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint Cascade.Agreement

def Pc : Pres := ⟨[2], [], [2], [], [], [], [], []⟩
def Pf : Pres := ⟨[2, 5, 6], [(5, 2), (6, 2)], [5, 6], [], [5, 6], [], [], [(5, 5), (6, 6)]⟩
def cm (o : Nat) : Nat := if o = 5 ∨ o = 6 then 2 else o
def K : Coarsening Pf Pc := Coarsening.ofCheck cm (by decide)

/-- Wording check: `2` is not declared closed (`closedB = []`); it is a non-open whole. -/
theorem two_not_closed : Pf.closedB = [] ∧ Pf.isHolder 2 = false ∧ Pf.isPoint 2 = false := by decide

theorem structs : Pc.struct = true ∧ Pf.struct = true := by decide

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 5 ∨ o = 6 := by
  have hm := Pf.mem_refs_of_isHolder h
  simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In every fine completion, a leaf whose coarsened owner is `2` is owned by `5` or `6`. -/
theorem col {H : Comp} (hH : Pf.Completes H) {a : Nat} (ha : a ∈ H.leaves)
    (h : (K.coarsen H).owner a = some 2) : H.owner a = some 5 ∨ H.owner a = some 6 := by
  cases ho : H.owner a with
  | none =>
    have : (K.coarsen H).owner a = none := by
      show (H.owner a).map K.cmap = none; rw [ho]; rfl
    rw [this] at h; cases h
  | some o =>
    rcases Pf_holder (hH.own _ ha o ho).1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Rename-invariant form of `no_reowning`**: no coarsened fine completion contains a triangle of
leaves owned by `2`, under *any* names.  (So lifts that rename and re-own, as `RelSection.lift` does,
are excluded too, not only lifts on the original leaf names.) -/
theorem no_triangle {H : Comp} (hH : Pf.Completes H) {a b c : Nat}
    (hab : (a, b) ∈ H.E) (hbc : (b, c) ∈ H.E) (hca : (c, a) ∈ H.E)
    (oa : (K.coarsen H).owner a = some 2) (ob : (K.coarsen H).owner b = some 2)
    (oc : (K.coarsen H).owner c = some 2) : False := by
  have c1 := col hH (hH.edges _ hab).1 oa
  have c2 := col hH (hH.edges _ hbc).1 ob
  have c3 := col hH (hH.edges _ hca).1 oc
  have l12 := hH.lic _ hab
  have l23 := hH.lic _ hbc
  have l31 := hH.lic _ hca
  simp only at l12 l23 l31
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;>
    simp only [h1, h2, h3] at l12 l23 l31 <;>
    first
    | exact absurd l12 (by decide)
    | exact absurd l23 (by decide)
    | exact absurd l31 (by decide)

/-- The coarse triangle. -/
def Gtri : Comp :=
  ⟨[1, 2, 3], fun a => if a = 1 ∨ a = 2 ∨ a = 3 then some 2 else none, [(1, 2), (2, 3), (3, 1)]⟩

theorem Gtri_completes : Pc.Completes Gtri := (Pc.completesB_iff Gtri).1 (by decide)

/-- A two-leaf, one-connection fine completion: not a cover of the triangle. -/
def H1 : Comp := ⟨[0, 1], fun a => if a = 0 then some 5 else if a = 1 then some 6 else none, [(0, 1)]⟩

theorem H1_completes : Pf.Completes H1 := (Pf.completesB_iff H1).1 (by decide)

/-- **The needed lift need not be a cover**: `H1` (one connection, two leaves) already has the
triangle's old-grain distance profile, hence agrees with it on every route question. -/
theorem H1_profile : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, Pf.dist H1 x y = Pc.dist Gtri x y := by
  intro x hx y hy
  simp only [Pc, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  subst hx; subst hy
  rw [← distB_eq H1_completes, ← distB_eq Gtri_completes]; decide

theorem H1_agrees : Agree (routeObs Pc) (K.coarsen H1) Gtri := by
  refine (agree_route_iff_dist_refs structs.1 (K.coarsen_completes H1_completes) Gtri_completes).2 ?_
  intro x hx y hy
  rw [dist_coarsen K H1_completes hx hy]; exact H1_profile x hx y hy

/-! ## E3: no test reading only the four extreme profiles decides joint conservativity

`Atomic` (release) is not jointly conservative; the identity coarsening of `Atomic.Pc` is; their four
extreme profiles coincide. -/

abbrev APc : Pres := Organization.Redescription.Joint.Atomic.Pc
abbrev APf : Pres := Organization.Redescription.Joint.Atomic.Pf

def Kid : Coarsening APc APc := Coarsening.ofCheck id (by decide)

theorem Kid_joint : JointConservative Kid := by
  refine (jointConservative_iff_lift Kid).2 fun G hG => ⟨G, hG, ?_⟩
  have : Kid.coarsen G = G := by
    cases G with
    | mk l o E =>
      show Comp.mk l (fun a => (o a).map Kid.cmap) E = Comp.mk l o E
      congr 1; funext a; cases o a <;> rfl
  rw [this]; exact agree_iff_view.2 rfl

/-- Same four extreme profiles (top/bottom, fine/coarse) for `Kid` and for `Atomic.K`. -/
theorem same_extremes :
    (APc.refs.all fun x => APc.refs.all fun y =>
      APf.distB APf.top x y == APc.distB APc.top x y &&
        APf.distB APf.bot x y == APc.distB APc.bot x y) = true
    ∧ APf.refs = APc.refs := by decide

theorem extremes_blind :
    JointConservative Kid ∧ ¬ JointConservative Organization.Redescription.Joint.Atomic.K :=
  ⟨Kid_joint, Organization.Redescription.Joint.Atomic.single_not_joint.2⟩

end Research.A003Critic
