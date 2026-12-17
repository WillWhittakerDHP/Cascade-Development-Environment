import Research.Choice.Describable
import Research.Choice.TransversalCritiqueDepth

/-!
# Choice.Describability at bounded allowance: the four-point witness, and critic-1's conjecture

Research Lean (not adopted), commission B014, participant formalizer-1, against Cascade 1.0.1.
Uses `Research/Choice/TransversalCritiqueDepth.lean` (B011 critic-1, @ 377b8d48) and its copy of
A009's settling strategies (`Research/A009Copy/Settle.lean`), unchanged.

* `four_depth2_not_describable`: B011's four-point witness, rederived from the describability
  theorem: the indicator menu is a maximal depth-2 non-member whose joint cells are singletons.
* `Doubled`: critic-1's conjecture ("describability fails exactly when some maximal insufficient
  menu has only singleton joint cells") fails in the "only if" direction. Doubling each of the four
  points by a bit that only the low-bit test reports gives an identification demand whose depth-2
  settleable menus are not describable, although every menu outside the family has a joint cell
  with two points, and the full menu separates all points.
-/

namespace Choice.Describability

open Choice.Transversal A009.Settle Inquiry.Resolution

/-! ## Settleability helpers (A009Copy lacks `settleable_mono`) -/

section Helpers

variable {X Y ι O : Type}

theorem within_mono' {A B : Set ι} (h : A ⊆ B) :
    ∀ (σ : Strat ι O Y) (n : ℕ), σ.Within A n → σ.Within B n
  | .stop _, _, _ => trivial
  | .ask _ _, 0, hw => hw.elim
  | .ask _ k, n + 1, hw => ⟨h hw.1, fun o => within_mono' h (k o) n (hw.2 o)⟩

theorem settleable_mono' {R : X → Y → Prop} {t : ι → X → O} {A B : Set ι} (h : A ⊆ B) {n : ℕ}
    {Γ : Set X} (hA : Settleable R t A n Γ) : Settleable R t B n Γ := by
  obtain ⟨σ, hw, hs⟩ := hA
  exact ⟨σ, within_mono' h σ n hw, hs⟩

theorem isUpperSet_settleable' (R : X → Y → Prop) (t : ι → X → O) (n : ℕ) (Γ : Set X) :
    IsUpperSet {A : Set ι | Settleable R t A n Γ} :=
  fun _ _ h hA => settleable_mono' h hA

/-- Two adaptive readings: read `a`, then the test `m o` chosen by its outcome. -/
theorem settleable_two {R : X → Y → Prop} {t : ι → X → O} {M : Set ι} {Γ : Set X} {a : ι}
    (ha : a ∈ M) (m : O → ι) (hm : ∀ o, m o ∈ M)
    (hres : ∀ o o', cell t (cell t Γ a o) (m o) o' ∈ mentionSome R) :
    Settleable R t M 2 Γ := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, settleable_succ_iff]
  refine Or.inr ⟨a, ha, fun o => ?_⟩
  rw [settleable_succ_iff]
  refine Or.inr ⟨m o, hm o, fun o' => ?_⟩
  rw [settleable_zero_iff]
  exact hres o o'

end Helpers

/-! ## 4. The four-point witness as a corollary -/

section Four

open Choice.TransversalCritique

theorem t4_ind_mem {i : Fin 6} (h : 2 ≤ i.val) : i ∈ Ind := h

theorem mentionSome_eq_of {S : Set (Fin 4)} (h : ∀ x ∈ S, ∀ y ∈ S, x = y) :
    S ∈ mentionSome (fun x y : Fin 4 => x = y) := by
  rw [mem_mentionSome_iff]
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  · exact ⟨z, fun x hx => h x hx z hz⟩

/-- Low bit, then "is it 1?" or "is it 0?": two readings from `Ind ∪ {1}` settle. -/
theorem t4_low_depth2 {M : Set (Fin 6)} (h1 : 1 ∈ M) (h2 : 2 ∈ M) (h3 : 3 ∈ M) :
    Settleable (fun x y : Fin 4 => x = y) t4 M 2 Set.univ := by
  have key : ∀ x y : Fin 4, t4 1 x = t4 1 y →
      t4 (if t4 1 x then 3 else 2) x = t4 (if t4 1 x then 3 else 2) y → x = y := by decide
  refine settleable_two h1 (fun o => if o then 3 else 2) (fun o => by cases o <;> simpa) ?_
  intro o o'
  apply mentionSome_eq_of
  rintro x ⟨⟨-, hx⟩, hx'⟩ y ⟨⟨-, hy⟩, hy'⟩
  refine key x y (hx.trans hy.symm) ?_
  rw [hx]
  exact hx'.trans hy'.symm

/-- The indicator menu is a maximal menu outside depth-2 settleability. -/
theorem t4_Ind_maximal :
    Maximal (· ∉ {M : Set (Fin 6) | Settleable (fun x y : Fin 4 => x = y) t4 M 2 Set.univ}) Ind := by
  refine ⟨t4_indicators_depth2, fun M' hM' hsub i hi => ?_⟩
  by_contra hni
  have hlt : i.val < 2 := Nat.lt_of_not_le hni
  have h2 : (2 : Fin 6) ∈ M' := hsub (t4_ind_mem (by decide))
  have h3 : (3 : Fin 6) ∈ M' := hsub (t4_ind_mem (by decide))
  have h4 : (4 : Fin 6) ∈ M' := hsub (t4_ind_mem (by decide))
  have hi01 : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hlt
  apply hM'
  rcases hi01 with rfl | rfl
  · refine settleable_mono' ?_ t4_bit_depth2
    intro j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl
    · exact hi
    · exact h2
    · exact h4
  · exact t4_low_depth2 hi h2 h3

theorem t4_Ind_cells (x : Fin 4) : (jointCell t4 Ind Set.univ x).Subsingleton := by
  intro y hy z hz
  by_contra hne
  obtain ⟨i, hi, h⟩ := t4_indicators_separate y z hne
  exact h ((hy.2 i hi).trans (hz.2 i hi).symm)

/-- **4 (first witness), via the describability theorem.** B011's four-point depth-2 family is not
describable by breaker sets of parts of `Γ = univ`: its maximal non-member `Ind` has singleton
joint cells. (Same content as `four_depth2_not_breaker_transversal`.) -/
theorem four_depth2_not_describable :
    ¬ Describable t4 Set.univ
      {M : Set (Fin 6) | Settleable (fun x y : Fin 4 => x = y) t4 M 2 Set.univ} :=
  not_describable_of_cells_subsingleton t4_Ind_maximal
    (fun h => by
      have : (0 : Fin 6) ∈ Ind := h ▸ Set.mem_univ 0
      exact (by decide : ¬ 2 ≤ (0 : Fin 6).val) this)
    (fun x _ => t4_Ind_cells x)

/-- The same, recovering B011's statement verbatim from the new one. -/
theorem four_depth2_not_breaker_transversal' :
    ¬ ∃ E : Set (Set (Fin 4)), ∀ M : Set (Fin 6),
      (Settleable (fun x y : Fin 4 => x = y) t4 M 2 Set.univ ↔
        ∀ S ∈ E, ∃ i ∈ M, Breaks t4 i S) :=
  fun ⟨E, hE⟩ => four_depth2_not_describable ⟨E, fun _ _ => Set.subset_univ _, hE⟩

end Four

/-! ## 3. Critic-1's conjecture: the "only if" direction fails -/

namespace Doubled

/-- Four situations, each doubled by a hidden bit. -/
abbrev Pt := Fin 4 × Bool

/-- Demand: name the `Fin 4` coordinate (the bit is irrelevant). -/
def R (x : Pt) (y : Fin 4) : Prop := x.1 = y

/-- Tests as in B011's `t4` on the `Fin 4` coordinate (0 = high bit, 1 = low bit, 2..5 =
indicators); the low-bit test `1` also reports the hidden bit. -/
def t (i : Fin 6) (x : Pt) : Bool × Bool :=
  (Choice.TransversalCritique.t4 i x.1, if i = 1 then x.2 else false)

/-- The family: menus settling within two readings. -/
def F : Set (Set (Fin 6)) := {M | Settleable R t M 2 Set.univ}

/-- The indicator menu. -/
def Ind : Set (Fin 6) := {i | 2 ≤ i.val}

theorem mem_R_of {S : Set Pt} (h : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1) : S ∈ mentionSome R := by
  rw [mem_mentionSome_iff]
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  · exact ⟨z.1, fun x hx => h x hx z hz⟩

theorem not_mem_R {S : Set Pt} {x y : Pt} (hx : x ∈ S) (hy : y ∈ S) (hxy : x.1 ≠ y.1) :
    S ∉ mentionSome R := fun ⟨_, h⟩ => hxy ((h x hx).trans (h y hy).symm)

open Choice.TransversalCritique in
/-- The full menu separates every pair of points. -/
theorem separates : ∀ x y : Pt, x ≠ y → ∃ i : Fin 6, t i x ≠ t i y := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hne
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun e => hne (by rw [e])
    exact ⟨1, fun e => hbd (by simpa [t] using congrArg Prod.snd e)⟩
  · obtain ⟨i, -, h⟩ := t4_indicators_separate a c hac
    exact ⟨i, fun e => h (congrArg Prod.fst e)⟩

/-- Read `a`, then `k` or `j` by the first component of the outcome: settles whenever the key
check passes. -/
theorem settle2 {M : Set (Fin 6)} {a j k : Fin 6} (ha : a ∈ M) (hj : j ∈ M) (hk : k ∈ M)
    (key : ∀ x y : Fin 4, Choice.TransversalCritique.t4 a x = Choice.TransversalCritique.t4 a y →
      Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 a x then k else j) x =
        Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 a x then k else j) y →
          x = y) :
    M ∈ F := by
  refine settleable_two ha (fun o => if o.1 then k else j)
    (fun o => by by_cases h : o.1 <;> simp [h, hj, hk]) ?_
  intro o o'
  apply mem_R_of
  rintro x ⟨⟨-, hx⟩, hx'⟩ y ⟨⟨-, hy⟩, hy'⟩
  have h1 : (t a x).1 = (t a y).1 := congrArg Prod.fst (hx.trans hy.symm)
  refine key x.1 y.1 h1 ?_
  have h2 := congrArg Prod.fst (hx'.trans hy'.symm)
  have hxo : (t a x).1 = o.1 := congrArg Prod.fst hx
  change Choice.TransversalCritique.t4 _ x.1 = Choice.TransversalCritique.t4 _ y.1 at h2
  change Choice.TransversalCritique.t4 a x.1 = o.1 at hxo
  rw [hxo]
  exact h2

theorem key_low (j k : Fin 6) (hj : j = 0 ∨ j = 2 ∨ j = 4) (hk : k = 0 ∨ k = 3 ∨ k = 5) :
    ∀ x y : Fin 4, Choice.TransversalCritique.t4 1 x = Choice.TransversalCritique.t4 1 y →
      Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 1 x then k else j) x =
        Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 1 x then k else j) y →
          x = y := by
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> decide

theorem key_high :
    ∀ x y : Fin 4, Choice.TransversalCritique.t4 0 x = Choice.TransversalCritique.t4 0 y →
      Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 0 x then 4 else 2) x =
        Choice.TransversalCritique.t4 (if Choice.TransversalCritique.t4 0 x then 4 else 2) y →
          x = y := by
  decide

theorem two_pts : ∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val →
    ∃ x y : Fin 4, x ≠ y ∧ Choice.TransversalCritique.t4 i x = false ∧
      Choice.TransversalCritique.t4 j x = false ∧ Choice.TransversalCritique.t4 i y = false ∧
      Choice.TransversalCritique.t4 j y = false :=
  Choice.TransversalCritique.t4_two_pts

theorem t_false {i : Fin 6} {x : Fin 4} (h : Choice.TransversalCritique.t4 i x = false) :
    t i (x, false) = (false, false) := by
  simp [t, h]

/-- The indicators cannot settle within two readings. -/
theorem Ind_not_mem : Ind ∉ F := by
  intro h
  rcases (settleable_succ_iff R t Ind 1 Set.univ).1 h with h0 | ⟨i, hi, hc⟩
  · exact not_mem_R (x := (0, false)) (y := (1, false)) trivial trivial (by decide) h0
  · rcases (settleable_succ_iff R t Ind 0 _).1 (hc (false, false)) with h1 | ⟨j, hj, hc'⟩
    · obtain ⟨x, y, hxy, hix, -, hiy, -⟩ := two_pts i i hi hi
      exact not_mem_R (S := cell t Set.univ i (false, false)) (x := (x, false)) (y := (y, false))
        ⟨trivial, t_false hix⟩ ⟨trivial, t_false hiy⟩ hxy h1
    · obtain ⟨x, y, hxy, hix, hjx, hiy, hjy⟩ := two_pts i j hi hj
      exact not_mem_R (S := cell t (cell t Set.univ i (false, false)) j (false, false))
        (x := (x, false)) (y := (y, false))
        ⟨⟨trivial, t_false hix⟩, t_false hjx⟩ ⟨⟨trivial, t_false hiy⟩, t_false hjy⟩ hxy
        ((settleable_zero_iff R t Ind _).1 (hc' (false, false)))

theorem Ind_mem {i : Fin 6} (h : 2 ≤ i.val) : i ∈ Ind := h

/-- `Ind` is a maximal menu outside `F`. -/
theorem Ind_maximal : Maximal (· ∉ F) Ind := by
  refine ⟨Ind_not_mem, fun M' hM' hsub i hi => ?_⟩
  by_contra hni
  have hlt : i.val < 2 := Nat.lt_of_not_le hni
  have h2 : (2 : Fin 6) ∈ M' := hsub (Ind_mem (by decide))
  have h3 : (3 : Fin 6) ∈ M' := hsub (Ind_mem (by decide))
  have h4 : (4 : Fin 6) ∈ M' := hsub (Ind_mem (by decide))
  have hi01 : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hlt
  apply hM'
  rcases hi01 with rfl | rfl
  · exact settle2 hi h2 h4 key_high
  · exact settle2 hi h2 h3 (key_low 2 3 (by decide) (by decide))

/-- No part of `Γ` has breaker set exactly `{0, 1} = Indᶜ`: whatever the indicators leave unbroken
has one `Fin 4` value, which the high-bit test `0` cannot split. -/
theorem Ind_not_witnessed : ¬ Witnessed t Set.univ Ind := by
  rintro ⟨S, -, hS⟩
  have h0 : Breaks t 0 S := (hS 0).2 (fun h => (by decide : ¬ 2 ≤ (0 : Fin 6).val) h)
  obtain ⟨x, hx, y, hy, hne⟩ := h0
  have hxy : x.1 ≠ y.1 := fun e => hne (by simp [t, e])
  obtain ⟨i, hi, h⟩ := Choice.TransversalCritique.t4_indicators_separate x.1 y.1 hxy
  exact (hS i).1 ⟨x, hx, y, hy, fun e => h (congrArg Prod.fst e)⟩ hi

/-- The family is not describable by breaker sets of parts of `Γ = univ` (via the describability
theorem). -/
theorem not_describable : ¬ Describable t Set.univ F :=
  fun hD => Ind_not_witnessed (witnessed_of_describable hD Ind_maximal)

theorem sep02 : ∀ j : Fin 6, t j (0, false) ≠ t j (2, false) → j = 0 ∨ j = 2 ∨ j = 4 := by
  decide

theorem sep13 : ∀ k : Fin 6, t k (1, false) ≠ t k (3, false) → k = 0 ∨ k = 3 ∨ k = 5 := by
  decide

/-- Every menu outside `F` (in particular every maximal one) has a joint cell with two points. -/
theorem nonmember_has_big_cell (M : Set (Fin 6)) (hM : M ∉ F) :
    ∃ x : Pt, ¬ (jointCell t M Set.univ x).Subsingleton := by
  by_contra hall
  push_neg at hall
  by_cases h1 : (1 : Fin 6) ∈ M
  · -- the cells separate `(0,f),(2,f)` and `(1,f),(3,f)`, so read `1`, then a separator
    have sep : ∀ a b : Pt, a ≠ b → ∃ j ∈ M, t j a ≠ t j b := by
      intro a b hab
      by_contra hc
      push_neg at hc
      exact hab (hall a ⟨trivial, fun _ _ => rfl⟩ ⟨trivial, fun j hj => (hc j hj).symm⟩)
    obtain ⟨j, hj, hj'⟩ := sep (0, false) (2, false) (by decide)
    obtain ⟨k, hk, hk'⟩ := sep (1, false) (3, false) (by decide)
    have hj3 : j = 0 ∨ j = 2 ∨ j = 4 := sep02 j hj'
    have hk3 : k = 0 ∨ k = 3 ∨ k = 5 := sep13 k hk'
    exact hM (settle2 h1 hj hk (key_low j k hj3 hk3))
  · -- without `1`, nothing sees the hidden bit
    have hsame : ∀ i : Fin 6, i ≠ 1 → t i (0, false) = t i (0, true) := by
      intro i hi
      simp [t, hi]
    have := hall (0, false) ⟨trivial, fun _ _ => rfl⟩
      ⟨trivial, fun i hi => (hsame i (fun e => h1 (e ▸ hi))).symm⟩
    exact absurd this (by decide)

/-- **3. Critic-1's conjecture fails ("only if").** Here: `F` (depth-2 settleable menus) is not
describable, yet no maximal menu outside `F` has only singleton joint cells; indeed every menu
outside `F` has a two-point joint cell, while the full menu separates all points (so "singleton"
cannot be read as "a class of the full menu" either). -/
theorem conjecture_only_if_fails :
    ¬ Describable t Set.univ F ∧
      (¬ ∃ M, Maximal (· ∉ F) M ∧ ∀ x ∈ (Set.univ : Set Pt), (jointCell t M Set.univ x).Subsingleton) ∧
      (∀ x y : Pt, x ≠ y → ∃ i, t i x ≠ t i y) := by
  refine ⟨not_describable, ?_, separates⟩
  rintro ⟨M, hM, hC⟩
  obtain ⟨x, hx⟩ := nonmember_has_big_cell M hM.1
  exact hx (hC x trivial)

/-- And it fails for the cells of the obstructing menu itself: `Ind`'s cells are the doubled
points `{(a,false),(a,true)}`, each broken by test `1` but none by test `0`. -/
theorem Ind_cell_breakers (a : Fin 4) (b : Bool) (i : Fin 6) :
    Breaks t i (jointCell t Ind Set.univ (a, b)) ↔ i = 1 := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    by_contra hi1
    apply hne
    have hx1 : x.1 = a := by
      by_contra h
      obtain ⟨j, hj, h'⟩ := Choice.TransversalCritique.t4_indicators_separate x.1 a h
      exact h' (congrArg Prod.fst (hx.2 j hj))
    have hy1 : y.1 = a := by
      by_contra h
      obtain ⟨j, hj, h'⟩ := Choice.TransversalCritique.t4_indicators_separate y.1 a h
      exact h' (congrArg Prod.fst (hy.2 j hj))
    simp [t, hx1, hy1, hi1]
  · rintro rfl
    refine ⟨(a, false), ⟨trivial, fun j hj => ?_⟩, (a, true), ⟨trivial, fun j hj => ?_⟩, by simp [t]⟩
    · have : j ≠ 1 := fun e => by
        rw [e] at hj; exact (by decide : ¬ 2 ≤ (1 : Fin 6).val) hj
      cases b <;> simp [t, this]
    · have : j ≠ 1 := fun e => by
        rw [e] at hj; exact (by decide : ¬ 2 ≤ (1 : Fin 6).val) hj
      cases b <;> simp [t, this]

end Doubled

end Choice.Describability
