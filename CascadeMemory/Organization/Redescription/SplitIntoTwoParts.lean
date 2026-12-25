import CascadeMemory.Organization.Redescription.LiftClosure
import CascadeMemory.Organization.Redescription.MultiSection

/-!
# A whole split into two parts

The bipartite split `2 ↦ 5, 6` keeps its properties beside any further settled referents, unrelated to it and alike at
both grains: it is jointly conservative, has no `MultiSection` with one holder for each coarse one
(`Several.no_single`), and no coarsened fine completion has a closed walk of three leaves of `2`, distinct or not
(`Several.no_triangle`).  So no map of leaves keeping owners carries the connections of a coarse triangle inside `2` to
connections of a coarsened fine completion.  With no further referents (`R = O = []`) this is the split of
`BipartiteSplit.Pf`: the triangle `Gtri` is not the coarsening of a fine completion with the same connections and owners
at their ends (`no_reowning`), nor of any fine completion up to isolated leaves (`not_isoLeaf_image`).

Declaring the whole closed at the fine grain only destroys joint conservativity (`closed_not_jointConservative`).  Two
leaves of `2` joined only through an unowned leaf are at distance `2` in a coarse completion; in a fine one, a
connection from a leaf of `2` ends at a leaf of `2`, so the distance from `2` to `2` is `1` or there is none
(`closed_dist`).

When both grains declare it closed and only connections from `5` to `6` are licensed, the split is jointly conservative
(`LiftClosure.jointConservative`) although no `MultiSection` of it exists (`LiftClosure.no_multiSection`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.BipartiteSplit
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open _root_.Organization.Redescription (cmap)

namespace Several

/-- One open whole `2` beside the settled referents `R`, of which those in `O` are open. -/
def Pc (R O : List Nat) : Pres := ⟨2 :: R, [], 2 :: O, [], [], [], [], []⟩

/-- The same, with `2` split as in `BipartiteSplit.Pf`. -/
def Pf (R O : List Nat) : Pres :=
  ⟨2 :: 5 :: 6 :: R, [(5, 2), (6, 2)], 5 :: 6 :: O, [], [5, 6], [], [], [(5, 5), (6, 6)]⟩

variable {R O : List Nat}

theorem ups_coarse (o : Nat) : (Pc R O).ups o = [o] := by simp [Pres.ups, Pres.upsF, Pres.parentOf, Pc]

theorem ups_fine (o : Nat) : (Pf R O).ups o = if o = 5 ∨ o = 6 then [o, 2] else [o] := by
  by_cases h5 : o = 5
  · subst h5; simp [Pres.ups, Pres.upsF, Pres.parentOf, Pf]
  by_cases h6 : o = 6
  · subst h6; simp [Pres.ups, Pres.upsF, Pres.parentOf, Pf]
  · have : ¬ 5 = o ∧ ¬ 6 = o := by omega
    simp [Pres.ups, Pres.upsF, Pres.parentOf, Pf, h5, h6, this]

theorem holder_coarse (o : Nat) : (Pc R O).isHolder o = true ↔ o = 2 ∨ o ∈ R := by
  simp [Pres.isHolder, Pres.hasChild, Pc]

theorem lic_coarse (oa oc : Option Nat) : (Pc R O).lic oa oc = true := by simp [Pres.lic, Pres.excl, Pc]

theorem lic_fine (oa oc : Option Nat) : (Pf R O).lic oa oc = true ↔
    ¬ (oa = some 5 ∧ oc = some 5) ∧ ¬ (oa = some 6 ∧ oc = some 6) := by
  have h : ∀ (o : Option Nat) (x : Nat), x = 5 ∨ x = 6 → (x ∈ (Pf R O).upsO o ↔ o = some x) := by
    rintro (_ | o) x hx
    · simp [Pres.upsO]
    · simp only [Pres.upsO, ups_fine, Option.some.injEq]
      split_ifs <;> simp <;> omega
  rw [Pres.lic_iff]
  simp [show (Pf R O).excluded = [(5, 5), (6, 6)] from rfl, show (Pf R O).closedB = [] from rfl, h]

section
variable (h2 : 2 ∉ R) (h5 : 5 ∉ R) (h6 : 6 ∉ R) (hO : 2 ∉ O)
include h2 hO

theorem holder_fine (o : Nat) : (Pf R O).isHolder o = true ↔ o = 5 ∨ o = 6 ∨ o ∈ R := by
  simp only [Pres.isHolder, Pres.hasChild, Pf, List.any_cons, List.any_nil, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_cons, Bool.not_eq_true', Bool.or_false, beq_eq_false_iff_ne, Bool.or_self]
  grind

omit hO in
theorem point_fine (o : Nat) : (Pf R O).isPoint o = true ↔ o ∈ R ∧ o ∉ O ∧ o ≠ 5 ∧ o ≠ 6 := by
  simp only [Pres.isPoint, Pres.hasChild, Pf, List.any_cons, List.any_nil, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_cons, Bool.not_eq_true', Bool.or_false, beq_eq_false_iff_ne, Bool.or_self,
    decide_eq_false_iff_not]
  grind

omit h2 hO in
theorem point_coarse (o : Nat) : (Pc R O).isPoint o = true ↔ o ∈ R ∧ o ∉ O ∧ o ≠ 2 := by
  simp only [Pres.isPoint, Pres.hasChild, Pc, List.any_nil, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
    Bool.not_eq_true', decide_eq_false_iff_not]
  grind

include h5 h6

/-- The parts go to the whole, and every other referent to itself. -/
def K : Coarsening (Pf R O) (Pc R O) where
  cmap := cmap
  holder o ho := by
    rw [holder_fine h2 hO] at ho
    rw [holder_coarse, point_coarse, point_fine h2]
    simp only [cmap]
    grind
  ups o ho x hx := by
    rw [holder_fine h2 hO] at ho
    rw [ups_coarse, ups_fine]
    simp only [Pc, List.mem_cons] at hx
    simp only [cmap]
    grind
  pres x hx _ := by
    simp only [Pc, Pf, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    grind
  lic _ _ _ _ _ := lic_coarse _ _
  kn e he := by simp [Pc] at he

theorem jointConservative : JointConservative (K h2 h5 h6 hO) := by
  refine MultiSection.jointConservative (fib := fun o => if o = 2 then [5, 6] else [o]) (extras := [])
    ⟨fun o ho => ?_, by simp, fun x hx hu => ?_, fun oa _ oc hc _ h _ => ?_, fun e he => by simp [Pf] at he⟩
  · rw [Pres.mem_holders, holder_coarse] at ho
    simp only [holder_fine h2 hO, point_fine h2, point_coarse, K, cmap]
    by_cases h : o = 2 <;> simp [h]; grind
  · refine .inr ⟨x, ?_, by simp [Pc], fun o _ ho => ?_⟩
    · simp only [Pc, Pf, List.mem_cons, List.not_mem_nil, or_false] at hx hu ⊢
      grind
    · obtain rfl : x = o := by simpa [ups_coarse] using ho
      by_cases h : x = 2
      · subst h; exact ⟨5, by simp, by simp [ups_fine]⟩
      · exact ⟨x, by simp [h], Pres.self_mem_ups _ _⟩
  · simp only [lic_fine]
    rcases oc with _ | o
    · exact ⟨none, by simp [over], by simp⟩
    · by_cases ho : o = 2
      · by_cases h5' : h = some 5
        · exact ⟨some 6, by simp [over, ho], by simp [h5']⟩
        · exact ⟨some 5, by simp [over, ho], by simp [h5']⟩
      · have := (holder_coarse (R := R) (O := O) o).1 (Pres.mem_holders _ |>.1 (by simpa using hc))
        exact ⟨some o, by simp [over, ho], by grind⟩

theorem no_single (sec : Nat → Nat) (extras : List Nat) :
    ¬ MultiSection (K h2 h5 h6 hO) (fun o => [sec o]) extras := fun M => by
  have hh : 2 ∈ (Pc R O).holders := (Pc R O).mem_holders.2 ((holder_coarse 2).2 (.inl rfl))
  obtain ⟨h, hc, -⟩ := (M.chosen 2 hh).2 (sec 2) (by simp)
  have hl := M.lic (some 2) (by simp [hh]) (some 2) (by simp [hh]) (lic_coarse _ _) (some (sec 2)) (by simp [over])
  have h := (holder_fine h2 hO _).1 h
  simp only [over, List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left, lic_fine, Option.some.injEq] at hl
  have hc : (if sec 2 = 5 ∨ sec 2 = 6 then 2 else sec 2) = 2 := hc
  grind

theorem no_triangle {H : Comp} (hH : (Pf R O).Completes H) {a b c : Nat}
    (hab : (a, b) ∈ H.E) (hbc : (b, c) ∈ H.E) (hca : (c, a) ∈ H.E)
    (own : ∀ x ∈ [a, b, c], ((K h2 h5 h6 hO).coarsen H).owner x = some 2) : False := by
  have col : ∀ x ∈ H.leaves, x ∈ [a, b, c] → H.owner x = some 5 ∨ H.owner x = some 6 := by
    intro x hx hm
    obtain ⟨o, ho, hc⟩ := Option.map_eq_some_iff.1 (own x hm)
    have := (holder_fine h2 hO o).1 (hH.own x hx o ho).1
    simp only [K, cmap] at hc
    grind
  have ha := col a (hH.edges _ hab).1 (by simp)
  have hb := col b (hH.edges _ hbc).1 (by simp)
  have hc := col c (hH.edges _ hca).1 (by simp)
  have l1 := (lic_fine _ _).1 (hH.lic _ hab)
  have l2 := (lic_fine _ _).1 (hH.lic _ hbc)
  have l3 := (lic_fine _ _).1 (hH.lic _ hca)
  simp only at l1 l2 l3
  grind

end
end Several

theorem no_reowning {H : Comp} (hH : Pf.Completes H) (hE : ∀ e ∈ Gtri.E, e ∈ H.E)
    (hown : ∀ e ∈ Gtri.E, (K.coarsen H).owner e.1 = Gtri.owner e.1 ∧
      (K.coarsen H).owner e.2 = Gtri.owner e.2) : False := by
  refine Several.no_triangle (R := []) (O := []) (by simp) (by simp) (by simp) (by simp) hH
    (hE (1, 2) (by decide)) (hE (2, 3) (by decide)) (hE (3, 1) (by decide)) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(hown (1, 2) (by decide)).1, (hown (2, 3) (by decide)).1, (hown (3, 1) (by decide)).1⟩

theorem not_isoLeaf_image :
    ¬ ∃ H, Pf.Completes H ∧ IsoLeafEquiv OneHolder.P (K.coarsen H) Gtri := by
  rintro ⟨H, hH, hE, hown, -⟩
  exact no_reowning hH (fun e he => (hE e).2 he) (fun e he => by
    have := hown e ((hE e).2 he); exact ⟨this.1, this.2⟩)

/-- `Pf` with the boundary of the whole closed. -/
def Closed : Pres := { Pf with closedB := [2] }

def KClosed : Coarsening Closed OneHolder.P := Coarsening.ofCheck cmap (by decide)

theorem closed_dist {H : Comp} (hH : Closed.Completes H) {d : Nat} (hd : Closed.dist H 2 2 = some d) : d = 1 := by
  obtain ⟨h1, ⟨a, c, ha, -, w⟩, -⟩ := dist_spec hd
  cases w with
  | nil => omega
  | @cons _ _ m _ he _ =>
    have hm : Closed.den H 2 m := by
      rcases ((lic_iff _).1 (hH.lic _ he)).2 2 (by decide) with h | ⟨d, hd, -⟩
      · obtain ⟨o, ho, hx⟩ := ha
        rw [ho] at h
        cases hc : H.owner m with
        | none => rw [hc] at h; exact absurd (h.1 hx) (by simp [Pres.upsO])
        | some o' => rw [hc] at h; exact ⟨o', hc, h.1 hx⟩
      · exact absurd hd (by simp [Closed, Pf])
    obtain ⟨d', hd', hle⟩ := pairRoute_iff_dist.1
      (⟨a, m, 1, ha, hm, le_rfl, le_rfl, .cons he (.nil _)⟩ : Closed.PairRoute H 2 2 1)
    rw [hd] at hd'
    cases hd'
    omega

theorem closed_not_jointConservative : ¬ JointConservative KClosed := by
  intro h
  let G : Comp := ⟨[0, 1, 2], fun a => if a = 1 then none else some 2, [(0, 1), (1, 2)]⟩
  have hG : OneHolder.P.Completes G := (OneHolder.P.completesB_iff G).1 (by decide)
  obtain ⟨H, hH, hd⟩ := (jointConservative_iff_profile KClosed (by decide)).1 h G hG
  have hd := hd 2 (by decide) 2 (by decide)
  rw [← distB_eq hG, show OneHolder.P.distB G 2 2 = some 2 by decide] at hd
  exact absurd (closed_dist hH hd) (by decide)

end Cascade.Organization.Redescription.BipartiteSplit

namespace Cascade.Organization.Redescription

theorem LiftClosure.no_multiSection (fib : Nat → List Nat) (extras : List Nat) :
    ¬ MultiSection LiftClosure.K fib extras := by
  intro M
  obtain ⟨hne, hh⟩ := M.chosen 2 (by decide)
  have key : ∀ h ∈ fib 2, h = 5 ∧ 6 ∈ fib 2 := by
    intro h hm
    have cases : ∀ g ∈ fib 2, g = 5 ∨ g = 6 := fun g hg => by
      have := LiftClosure.Pf.mem_holders.2 (hh g hg).1
      rwa [show LiftClosure.Pf.holders = [5, 6] by decide, List.mem_pair] at this
    obtain ⟨g', hg', hl⟩ :=
      M.lic (some 2) (by decide) (some 2) (by decide) (by decide) (some h) (List.mem_map_of_mem hm)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    rcases cases h hm with rfl | rfl <;> rcases cases g hg with rfl | rfl <;>
      first | exact absurd hl (by decide) | exact ⟨rfl, hg⟩
  obtain ⟨h, hm⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (key 6 (key h hm).2).1 (by decide)

end Cascade.Organization.Redescription
