import Research.Choice.Transversal
import Research.A009.Characterize

/-!
# Choice.TransversalCritiqueDepth — bounded allowance and adaptive witnesses for a83cgxg4 §4

Research Lean (not adopted), commission B011, participant critic-1.

* `gap_depth1_breaker`: A009's Gap at allowance 1 IS the transversal family of a breaker set
  (`br({0}) = ∅`), so Gap does not witness "blocker edges are not breaker sets" under §1's reading
  (edges = breaker sets of parts of Γ).
* `four_depth2_not_breaker_transversal`: a four-point identity demand whose depth-2 settleable
  menus are the transversal family of no family of breaker sets of parts of Γ.
* `fin3bool_*`: the adaptive example of §4 (static needs all g_i; adaptive settles in 2).
-/

namespace Choice.TransversalCritique

open Inquiry.Resolution B004.OverlapResolution Choice.Transversal A009.Settle

theorem not_mem_mentionSome_eq {X : Type} {Δ : Set X} {x y : X} (hxy : x ≠ y) (hx : x ∈ Δ)
    (hy : y ∈ Δ) : Δ ∉ mentionSome (fun a b : X => a = b) :=
  fun ⟨_, hb⟩ => hxy ((hb x hx).trans (hb y hy).symm)

section Gap1

theorem gap_two_pts : ∀ i : Fin 3, ∃ x y : Fin 3, x ≠ y ∧ Gap.t i x = false ∧ Gap.t i y = false := by
  decide

theorem gap_not_depth1 (M : Set (Fin 3)) : ¬ Settleable Gap.R Gap.t M 1 Set.univ := by
  intro h
  rcases (settleable_succ_iff Gap.R Gap.t M 0 Set.univ).1 h with h0 | ⟨i, -, hc⟩
  · exact not_mem_mentionSome_eq (show (0 : Fin 3) ≠ 1 by decide) trivial trivial h0
  · obtain ⟨x, y, hxy, hx, hy⟩ := gap_two_pts i
    exact not_mem_mentionSome_eq hxy (⟨trivial, hx⟩ : x ∈ cell Gap.t Set.univ i false)
      (⟨trivial, hy⟩ : y ∈ cell Gap.t Set.univ i false)
      ((settleable_zero_iff Gap.R Gap.t M _).1 (hc false))

/-- A009's Gap at allowance 1 *is* a transversal family of breaker sets: of the single edge
`br({0}) = ∅` (no menu suffices). The edge comes from a part of Γ that is not an obstruction. -/
theorem gap_depth1_breaker (M : Set (Fin 3)) :
    Settleable Gap.R Gap.t M 1 Set.univ ↔
      ∀ S ∈ ({{0}} : Set (Set (Fin 3))), ∃ i ∈ M, Breaks Gap.t i S := by
  constructor
  · intro h
    exact absurd h (gap_not_depth1 M)
  · intro h
    obtain ⟨i, -, x, hx, y, hy, hne⟩ := h {0} rfl
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact absurd rfl hne

end Gap1

section Four

/-- Four situations; tests: 0 = high bit, 1 = low bit, 2..5 = "is it j?" (j = i - 2). -/
def t4 (i : Fin 6) (x : Fin 4) : Bool :=
  if i = 0 then decide (2 ≤ x.val) else if i = 1 then decide (x.val % 2 = 1)
  else decide (x.val + 2 = i.val)

/-- The indicator tests. -/
def Ind : Set (Fin 6) := {i | 2 ≤ i.val}

theorem t4_indicators_separate :
    ∀ x y : Fin 4, x ≠ y → ∃ i : Fin 6, 2 ≤ i.val ∧ t4 i x ≠ t4 i y := by decide

theorem t4_two_pts : ∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val →
    ∃ x y : Fin 4, x ≠ y ∧ t4 i x = false ∧ t4 j x = false ∧ t4 i y = false ∧ t4 j y = false := by
  decide

/-- The indicators cannot settle four points within two readings. -/
theorem t4_indicators_depth2 :
    ¬ Settleable (fun x y : Fin 4 => x = y) t4 Ind 2 Set.univ := by
  intro h
  rcases (settleable_succ_iff _ t4 Ind 1 Set.univ).1 h with h0 | ⟨i, hi, hc⟩
  · exact not_mem_mentionSome_eq (show (0 : Fin 4) ≠ 1 by decide) trivial trivial h0
  · rcases (settleable_succ_iff _ t4 Ind 0 _).1 (hc false) with h1 | ⟨j, hj, hc'⟩
    · obtain ⟨x, y, hxy, hix, -, hiy, -⟩ := t4_two_pts i i hi hi
      exact not_mem_mentionSome_eq hxy (⟨trivial, hix⟩ : x ∈ cell t4 Set.univ i false)
        (⟨trivial, hiy⟩ : y ∈ cell t4 Set.univ i false) h1
    · obtain ⟨x, y, hxy, hix, hjx, hiy, hjy⟩ := t4_two_pts i j hi hj
      exact not_mem_mentionSome_eq hxy
        (⟨⟨trivial, hix⟩, hjx⟩ : x ∈ cell t4 (cell t4 Set.univ i false) j false)
        (⟨⟨trivial, hiy⟩, hjy⟩ : y ∈ cell t4 (cell t4 Set.univ i false) j false)
        ((settleable_zero_iff _ t4 Ind _).1 (hc' false))

/-- High bit, then the indicator of the lower member of the half: two readings settle. -/
theorem t4_bit_depth2 :
    Settleable (fun x y : Fin 4 => x = y) t4 {0, 2, 4} 2 Set.univ := by
  refine ⟨.ask 0 (fun b => if b then .ask 4 (fun c => .stop (if c then 2 else 3))
      else .ask 2 (fun c => .stop (if c then 0 else 1))), ⟨by simp, fun b => ?_⟩, fun b => ?_⟩
  · cases b <;> exact ⟨by simp, fun _ => trivial⟩
  · cases b <;> intro c <;> cases c <;> rintro x ⟨⟨-, h1⟩, h2⟩ <;> revert h1 h2 <;> revert x <;>
      decide

/-- The indicators alone are statically sufficient. -/
theorem t4_indicators_sufficient :
    Sufficient (mentionSome (fun x y : Fin 4 => x = y)) t4 Ind Set.univ := by
  intro x _
  refine ⟨x, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨i, hi, h⟩ := t4_indicators_separate y x hne
  exact h (hy.2 i hi)

/-- Depth-2 settleability on four points is an upper set of menus that is the transversal family
of NO family of breaker sets of parts of Γ. -/
theorem four_depth2_not_breaker_transversal :
    ¬ ∃ E : Set (Set (Fin 4)), ∀ M : Set (Fin 6),
      (Settleable (fun x y : Fin 4 => x = y) t4 M 2 Set.univ ↔
        ∀ S ∈ E, ∃ i ∈ M, Breaks t4 i S) := by
  rintro ⟨E, hE⟩
  have h1 := t4_indicators_depth2
  have h2 := t4_bit_depth2
  rw [hE] at h1 h2
  push_neg at h1
  obtain ⟨S, hS, hno⟩ := h1
  obtain ⟨i, -, x, hx, y, hy, hne⟩ := h2 S hS
  have hxy : x ≠ y := fun e => hne (e ▸ rfl)
  obtain ⟨j, hj, hj'⟩ := t4_indicators_separate x y hxy
  exact hno j hj ⟨x, hx, y, hy, hj'⟩

end Four

/-! ## The adaptive example of §4: Fin 3 × Bool, "name the Bool" -/

section Adaptive

/-- `none` = f (reports the first coordinate), `some i` = g_i (reports `x.1 = i ∧ x.2`). Common
outcome type `Fin 3 × Bool`. -/
def tA : Option (Fin 3) → Fin 3 × Bool → Fin 3 × Bool
  | none, x => (x.1, false)
  | some i, x => (0, decide (x.1 = i ∧ x.2 = true))

def RA (x : Fin 3 × Bool) (b : Bool) : Prop := b = x.2

theorem tA_breaks_pair : ∀ (j : Option (Fin 3)) (i : Fin 3),
    tA j (i, false) ≠ tA j (i, true) → j = some i := by decide

/-- Every statically sufficient choice contains every g_i. -/
theorem fin3bool_static_needs_all {J : Set (Option (Fin 3))}
    (h : Sufficient (mentionSome RA) tA J Set.univ) (i : Fin 3) : some i ∈ J := by
  rw [sufficient_iff_hits (mentionSome_down RA)] at h
  obtain ⟨j, hj, a, ha, b, hb, hab⟩ := h {(i, false), (i, true)} (Set.subset_univ _)
    ⟨(i, false), by simp⟩ (by
      rintro ⟨c, hc⟩
      have e1 : c = false := hc (i, false) (by simp)
      have e2 : c = true := hc (i, true) (by simp)
      rw [e1] at e2
      exact Bool.false_ne_true e2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  have key : tA j (i, false) ≠ tA j (i, true) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hab
    · exact fun e => hab e.symm
    · exact absurd rfl hab
  rw [← tA_breaks_pair j i key]
  exact hj

/-- The three g_i are statically sufficient. -/
theorem fin3bool_static_sufficient :
    Sufficient (mentionSome RA) tA {some 0, some 1, some 2} Set.univ := by
  intro x _
  refine ⟨x.2, fun y hy => ?_⟩
  have h0 := hy.2 (some 0) (by simp)
  have h1 := hy.2 (some 1) (by simp)
  have h2 := hy.2 (some 2) (by simp)
  clear hy
  obtain ⟨y1, y2⟩ := y
  obtain ⟨x1, x2⟩ := x
  simp only [RA]
  revert h0 h1 h2
  revert x1 x2 y1 y2
  decide

/-- Adaptive: read f, then g_{f(x)}: two readings. -/
theorem fin3bool_adaptive_two :
    Settleable RA tA Set.univ 2 Set.univ := by
  refine ⟨.ask none (fun o => .ask (some o.1) (fun o' => .stop o'.2)),
    ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩
  rintro o o' ⟨x1, x2⟩ ⟨⟨-, h1⟩, h2⟩
  subst h1 h2
  simp only [RA, tA]
  revert x2
  revert x1
  decide

end Adaptive

end Choice.TransversalCritique
