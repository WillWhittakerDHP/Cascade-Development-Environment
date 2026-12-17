import Research.Organized.ResponseWarrants
import Mathlib
import COMMISSIONS.«B3-A08».organized.Feedback
import COMMISSIONS.«B3-A08».organized.Step

open B3A08.Feedback (DownSlope SlopeAgg loopG residual_slope unified_exists_unique)
open B3A08.Step (Consistent)
open B3A08.Step.Compose (E2 Q par)


/-!
# Feedback warrants: loop transfer, scalar bracketing, broadcast multiplicity, residual relaxation

Commission B031 (formalizer-2).  Builds on `B031.ResponseWarrants` (exp:98278f20…) and on verbatim
excerpts of `B3A08.Feedback` / `B3A08.Step` (`A08Excerpts.lean`, from exp:65074903…).

1. `LoopTransfer`: existence, `π`-determinacy, settling and necessity transfer across `loopEquiv`:
   a question `π` on interconnected pairs is determined iff `x2 ↦ π (g1 u x2, x2)` is determined
   on the loop set.  General form: any equivalence of admitted families that intertwines the questions.
2. `Bracket`: a strictly increasing residual with `r a ≤ 0 ≤ r b` has exactly one zero, and it lies in
   `[a, b]`; exported for the scalar loop under the net-slope hypotheses (`c h < m`), as `Settles` and
   a band `Necessarily`, with the converse (`band_iff_residual_signs`).
3. `Multiplicity`: two components `a / b` and `b / a`, each total, whose broadcast composite has
   exactly two consistent emission sets (`∅` and `{a, b}`) at the empty stimulus; and the loopEquiv
   form on `Bool` (identity loop: two balances; negation loop: none).
4. `Relaxation`: `s ↦ s - κ r s` with lower slope `μ = m - c h > 0`, upper slope `L`, `0 < κ`,
   `κ L ≤ 1` is a `(1 - κ μ)`-contraction; iterates converge geometrically to the balance.
-/

set_option autoImplicit false

namespace B031.FeedbackWarrants

open Function Filter Topology B031.ResponseWarrants

/-! ## 1. Transfer across loop reduction -/

section LoopTransfer

variable {U A A' Ans : Type*}

/-- Existence transfers along an equivalence of admitted families. -/
theorem existence_congr_equiv {R : U → A → Prop} {R' : U → A' → Prop} {u v : U}
    (e : B R u ≃ B R' v) : Existence R u ↔ Existence R' v := by
  unfold Existence
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact e.nonempty_congr

/-- **Determinacy transfers along an equivalence of admitted families that intertwines the
questions**: if `π x = π' (e x)` on the family, `π` is determined at `u` iff `π'` is at `v`. -/
theorem determines_congr_equiv {R : U → A → Prop} {R' : U → A' → Prop} {u v : U}
    {π : A → Ans} {π' : A' → Ans} (e : B R u ≃ B R' v) (hπ : ∀ x : B R u, π x = π' (e x)) :
    Determines R π u ↔ Determines R' π' v := by
  constructor
  · intro h x hx y hy
    have h1 := hπ (e.symm ⟨x, hx⟩)
    have h2 := hπ (e.symm ⟨y, hy⟩)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2]
    exact h _ (e.symm ⟨x, hx⟩).2 _ (e.symm ⟨y, hy⟩).2
  · intro h x hx y hy
    rw [hπ ⟨x, hx⟩, hπ ⟨y, hy⟩]
    exact h _ (e ⟨x, hx⟩).2 _ (e ⟨y, hy⟩).2

theorem settles_congr_equiv {R : U → A → Prop} {R' : U → A' → Prop} {u v : U}
    {π : A → Ans} {π' : A' → Ans} (e : B R u ≃ B R' v) (hπ : ∀ x : B R u, π x = π' (e x)) :
    Settles R π u ↔ Settles R' π' v :=
  and_congr (existence_congr_equiv e) (determines_congr_equiv e hπ)

theorem necessarily_congr_equiv {R : U → A → Prop} {R' : U → A' → Prop} {u v : U}
    {π : A → Ans} {π' : A' → Ans} (e : B R u ≃ B R' v) (hπ : ∀ x : B R u, π x = π' (e x))
    (P : Ans → Prop) : Necessarily R π P u ↔ Necessarily R' π' P v := by
  constructor
  · intro h x hx
    have h1 := hπ (e.symm ⟨x, hx⟩)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1]; exact h _ (e.symm ⟨x, hx⟩).2
  · intro h x hx
    rw [hπ ⟨x, hx⟩]; exact h _ (e ⟨x, hx⟩).2

variable {X1 X2 : Type*}

/-- The interconnected behaviour, as a behaviour `U → X1 × X2 → Prop`. -/
def interB (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) : U → X1 × X2 → Prop :=
  fun u p => p ∈ interconnect g1 R2 u

/-- The loop behaviour, as a behaviour `U → X2 → Prop`. -/
def loopB (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) : U → X2 → Prop :=
  fun u x2 => x2 ∈ loopSet g1 R2 u

/-- `loopEquiv`, read as an equivalence of admitted families. -/
def loopFamilyEquiv (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) :
    B (interB g1 R2) u ≃ B (loopB g1 R2) u :=
  loopEquiv g1 R2 u

theorem loopFamilyEquiv_intertwines (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (π : X1 × X2 → Ans) (p : B (interB g1 R2) u) :
    π p = π (g1 u (loopFamilyEquiv g1 R2 u p).1, (loopFamilyEquiv g1 R2 u p).1) := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := p
  simp only at h1
  subst h1
  rfl

/-- **Loop transfer of determinacy**: a question `π` on interconnected pairs is determined at `u`
iff the pulled-back question `x2 ↦ π (g1 u x2, x2)` is determined on the loop set. -/
theorem determines_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (π : X1 × X2 → Ans) :
    Determines (interB g1 R2) π u ↔ Determines (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) u :=
  determines_congr_equiv (loopFamilyEquiv g1 R2 u) (loopFamilyEquiv_intertwines g1 R2 u π)

theorem existence_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U) :
    Existence (interB g1 R2) u ↔ Existence (loopB g1 R2) u :=
  existence_congr_equiv (loopFamilyEquiv g1 R2 u)

theorem settles_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (π : X1 × X2 → Ans) :
    Settles (interB g1 R2) π u ↔ Settles (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) u :=
  settles_congr_equiv (loopFamilyEquiv g1 R2 u) (loopFamilyEquiv_intertwines g1 R2 u π)

theorem necessarily_interB_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (π : X1 × X2 → Ans) (P : Ans → Prop) :
    Necessarily (interB g1 R2) π P u ↔
      Necessarily (loopB g1 R2) (fun x2 => π (g1 u x2, x2)) P u :=
  necessarily_congr_equiv (loopFamilyEquiv g1 R2 u) (loopFamilyEquiv_intertwines g1 R2 u π) P

/-- Special case: a question that reads only the loop variable `x2`. -/
theorem determines_interB_snd_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (f : X2 → Ans) :
    Determines (interB g1 R2) (fun p => f p.2) u ↔ Determines (loopB g1 R2) f u :=
  determines_interB_iff g1 R2 u (fun p => f p.2)

/-- Special case: a question that reads only `x1`; it becomes `f ∘ g1 u` on the loop set. -/
theorem determines_interB_fst_iff (g1 : U → X2 → X1) (R2 : U → X1 → X2 → Prop) (u : U)
    (f : X1 → Ans) :
    Determines (interB g1 R2) (fun p => f p.1) u ↔
      Determines (loopB g1 R2) (fun x2 => f (g1 u x2)) u :=
  determines_interB_iff g1 R2 u (fun p => f p.1)

/-- Adverse case: determinacy of the `x1`-question does not transfer to the `x2`-question.
`g1` constant, `R2` everything: the interconnection is `{(0, false), (0, true)}`; `fst` is
determined, `snd` is not. -/
theorem fst_determined_snd_not :
    Determines (interB (fun (_ : Unit) (_ : Bool) => (0 : ℕ)) (fun _ _ _ => True)) Prod.fst () ∧
      ¬ Determines (interB (fun (_ : Unit) (_ : Bool) => (0 : ℕ)) (fun _ _ _ => True))
        Prod.snd () := by
  constructor
  · intro x hx y hy
    have h1 : x.1 = 0 := hx.1
    have h2 : y.1 = 0 := hy.1
    rw [h1, h2]
  · intro h
    have := h (0, false) ⟨rfl, trivial⟩ (0, true) ⟨rfl, trivial⟩
    exact Bool.false_ne_true this

end LoopTransfer

/-! ## 2. Scalar bracketing -/

section Bracket

/-- **Bracketing on an interval**: a continuous residual, strictly increasing on `[a, b]`, with
`r a ≤ 0 ≤ r b` has exactly one zero in `[a, b]`. -/
theorem existsUnique_zero_Icc {r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn r (Set.Icc a b)) (hm : StrictMonoOn r (Set.Icc a b))
    (ha : r a ≤ 0) (hb : 0 ≤ r b) : ∃! s, s ∈ Set.Icc a b ∧ r s = 0 := by
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
  exact ⟨s, ⟨hs, hrs⟩, fun s' ⟨hs', hrs'⟩ => hm.injOn hs' hs (hrs'.trans hrs.symm)⟩

/-- **Global bracketing**: a strictly increasing continuous residual with `r a ≤ 0 ≤ r b` has
exactly one zero on the whole line, and every zero lies in `[a, b]` (no `a ≤ b` needed). -/
theorem existsUnique_zero_of_signs {r : ℝ → ℝ} {a b : ℝ} (hc : Continuous r)
    (hm : StrictMono r) (ha : r a ≤ 0) (hb : 0 ≤ r b) :
    (∃! s, r s = 0) ∧ ∀ s, r s = 0 → a ≤ s ∧ s ≤ b := by
  have loc : ∀ s, r s = 0 → a ≤ s ∧ s ≤ b := fun s hs =>
    ⟨hm.le_iff_le.1 (hs ▸ ha), hm.le_iff_le.1 (hs ▸ hb)⟩
  have hab : a ≤ b := hm.le_iff_le.1 (ha.trans hb)
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha, hb⟩
  exact ⟨⟨s, hrs, fun s' hs' => hm.injective (hs'.trans hrs.symm)⟩, loc⟩

/-- Converse: if the (strictly increasing) residual vanishes at some `s ∈ [a, b]`, the end
signs are `r a ≤ 0 ≤ r b`. -/
theorem signs_of_zero_mem {r : ℝ → ℝ} {a b s : ℝ} (hm : Monotone r) (hs : r s = 0)
    (has : a ≤ s) (hsb : s ≤ b) : r a ≤ 0 ∧ 0 ≤ r b :=
  ⟨hs ▸ hm has, hs ▸ hm hsb⟩

open B3A08.Feedback

variable {pool tgt : ℝ → ℝ} {m c h u : ℝ}

/-- The scalar loop as a behaviour: drive `u`, response `s`, balance `pool s = tgt (u - h s)`. -/
def loopR (pool tgt : ℝ → ℝ) (h : ℝ) : ℝ → ℝ → Prop := fun u s => pool s = tgt (u - h * s)

theorem loopR_iff (u s : ℝ) : loopR pool tgt h u s ↔ loopG pool tgt h u s = 0 := by
  simp only [loopR, loopG, sub_eq_zero]

/-- Under the net-slope hypotheses the residual is continuous and strictly increasing. -/
theorem loopG_strictMono (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hgain : c * h < m) (u : ℝ) : StrictMono (loopG pool tgt h u) := fun a b hab => by
  have := residual_slope hS hd hh u hab.le
  have : 0 < (m - c * h) * (b - a) := mul_pos (by linarith) (by linarith)
  linarith

theorem loopG_continuous (hS : SlopeAgg pool m) (hc : Continuous tgt) (u : ℝ) :
    Continuous (loopG pool tgt h u) :=
  hS.cont.sub (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))

/-- **Scalar bracketing export.** Under `SlopeAgg pool m`, continuous `tgt` with downward slope at
most `c`, `h ≥ 0` and `c h < m`: if the residual `pool s - tgt (u - h s)` is `≤ 0` at `a` and
`≥ 0` at `b`, the loop has exactly one balance at `u` and it lies in `[a, b]`. -/
theorem loop_bracket (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m) {a b : ℝ}
    (ha : loopG pool tgt h u a ≤ 0) (hb : 0 ≤ loopG pool tgt h u b) :
    (∃! s, pool s = tgt (u - h * s)) ∧ ∀ s, pool s = tgt (u - h * s) → a ≤ s ∧ s ≤ b := by
  obtain ⟨⟨s, hs, hu⟩, loc⟩ := existsUnique_zero_of_signs (loopG_continuous (h := h) hS hc u)
    (loopG_strictMono hS hd hh hgain u) ha hb
  refine ⟨⟨s, (loopR_iff u s).2 hs, fun s' hs' => hu s' ((loopR_iff u s').1 hs')⟩,
    fun s' hs' => loc s' ((loopR_iff u s').1 hs')⟩

/-- The same, in the response-warrant vocabulary: every question is settled, and the band
`[a, b]` holds necessarily. -/
theorem loop_bracket_warrants (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m) {a b : ℝ}
    (ha : loopG pool tgt h u a ≤ 0) (hb : 0 ≤ loopG pool tgt h u b) {Ans : Type*}
    (π : ℝ → Ans) :
    Settles (loopR pool tgt h) π u ∧
      Necessarily (loopR pool tgt h) id (fun v => a ≤ v ∧ v ≤ b) u := by
  obtain ⟨⟨s, hs, huniq⟩, loc⟩ := loop_bracket (u := u) hS hc hd hh hgain ha hb
  refine ⟨⟨⟨s, hs⟩, fun x hx y hy => ?_⟩, fun x hx => loc x hx⟩
  rw [huniq x hx, huniq y hy]

/-- **Scalar band criterion** (the interval analogue of `ResponseWarrants.band_iff`): under the
net-slope hypotheses, the band `[a, b]` holds for every balance iff the residual is `≤ 0` at `a`
and `≥ 0` at `b`.  Two residual evaluations decide the band without solving the loop. -/
theorem band_iff_residual_signs (hS : SlopeAgg pool m) (hc : Continuous tgt)
    (hd : DownSlope tgt c) (hh : 0 ≤ h) (hgain : c * h < m) (a b : ℝ) :
    Necessarily (loopR pool tgt h) id (fun v => a ≤ v ∧ v ≤ b) u ↔
      loopG pool tgt h u a ≤ 0 ∧ 0 ≤ loopG pool tgt h u b := by
  constructor
  · intro hN
    obtain ⟨s, hs, -⟩ := unified_exists_unique hS hc hd hh hgain u
    have hband := hN s hs
    exact signs_of_zero_mem (loopG_strictMono hS hd hh hgain u).monotone
      ((loopR_iff u s).1 hs) hband.1 hband.2
  · rintro ⟨ha, hb⟩
    exact (loop_bracket_warrants hS hc hd hh hgain ha hb id).2

end Bracket

/-! ## 3. Multiplicity of a broadcast composite of total components -/

namespace Multiplicity

open B3A08.Step B3A08.Step.Compose

open Classical in
/-- Component `P`: `a / b` (emits `b` when `a` is present). -/
noncomputable def P : Set E2 → Set E2 := fun S => if false ∈ S then {true} else ∅


theorem P_total (E : Set E2) : ∃! G, Consistent P E G := by
  classical
  by_cases ha : false ∈ E
  · refine ⟨{true}, by simp [Consistent, P, ha], fun G hG => ?_⟩
    rw [hG]; simp [P, ha]
  · refine ⟨∅, by simp [Consistent, P, ha], fun G hG => ?_⟩
    have hg : false ∉ G := by
      intro hg
      have : false ∈ P (E ∪ G) := hG ▸ hg
      by_cases h : false ∈ E ∪ G <;> simp [P, h] at this
    rw [hG]; simp [P, ha, hg]

theorem Q_total (E : Set E2) : ∃! G, Consistent Q E G := by
  classical
  by_cases hb : true ∈ E
  · refine ⟨{false}, by simp [Consistent, Q, hb], fun G hG => ?_⟩
    rw [hG]; simp [Q, hb]
  · refine ⟨∅, by simp [Consistent, Q, hb], fun G hG => ?_⟩
    have hg : true ∉ G := by
      intro hg
      have : true ∈ Q (E ∪ G) := hG ▸ hg
      by_cases h : true ∈ E ∪ G <;> simp [Q, h] at this
    rw [hG]; simp [Q, hb, hg]

/-- **The composite's consistent steps at the empty stimulus are exactly `∅` and `{a, b}`.** -/
theorem whole_consistent_iff (G : Set E2) :
    Consistent (par P Q) ∅ G ↔ G = ∅ ∨ G = Set.univ := by
  classical
  simp only [Consistent, par, Set.empty_union]
  by_cases ha : false ∈ G <;> by_cases hb : true ∈ G
  · have hG : G = Set.univ := by
      ext x; cases x <;> simp [ha, hb]
    subst hG; simp [P, Q]
  · constructor
    · intro h
      exfalso; apply hb; rw [h]; simp [P, ha]
    · rintro (h | h)
      · rw [h] at ha; simp at ha
      · rw [h] at hb; simp at hb
  · constructor
    · intro h
      exfalso; apply ha; rw [h]; simp [Q, hb]
    · rintro (h | h)
      · rw [h] at hb; simp at hb
      · rw [h] at ha; simp at ha
  · have hG : G = ∅ := by
      ext x; cases x <;> simp [ha, hb]
    subst hG; simp [P, Q]

theorem whole_two :
    (∀ E, ∃! G, Consistent P E G) ∧ (∀ E, ∃! G, Consistent Q E G) ∧
      {G | Consistent (par P Q) ∅ G} = {∅, Set.univ} ∧ (∅ : Set E2) ≠ Set.univ := by
  refine ⟨P_total, Q_total, ?_, ?_⟩
  · ext G; simp [whole_consistent_iff]
  · intro h
    have : true ∈ (Set.univ : Set E2) := trivial
    rw [← h] at this; exact this

/-- The two consistent steps, as a cardinality. -/
theorem whole_card : Nat.card {G // Consistent (par P Q) ∅ G} = 2 := by
  classical
  have e : {G // Consistent (par P Q) ∅ G} ≃ Bool :=
    { toFun := fun G => decide (true ∈ G.1)
      invFun := fun b => if b then ⟨Set.univ, (whole_consistent_iff _).2 (Or.inr rfl)⟩
        else ⟨∅, (whole_consistent_iff _).2 (Or.inl rfl)⟩
      left_inv := by
        rintro ⟨G, hG⟩
        rcases (whole_consistent_iff G).1 hG with rfl | rfl
        · simp
        · simp
      right_inv := by
        intro b
        cases b
        · simp
        · simp }
  rw [Nat.card_congr e]; simp

/-! ### The loopEquiv form on `Bool` -/

/-- Identity loop: `g1 b := b`, `g2 a := a`. Every point balances: two balances. -/
theorem id_loop_card :
    Nat.card (interconnect (fun (_ : Unit) (b : Bool) => b)
      (fun _ x1 x2 => x2 = (fun (_ : Unit) (a : Bool) => a) () x1) ()) = 2 := by
  rw [Nat.card_congr (loopEquivFun (fun (_ : Unit) (b : Bool) => b)
      (fun (_ : Unit) (a : Bool) => a) ())]
  have : Function.fixedPoints (fun x2 : Bool => x2) = Set.univ := by
    ext x; simp [Function.fixedPoints, Function.IsFixedPt]
  rw [this, Nat.card_univ]; simp

/-- Negation loop: `g1 b := b`, `g2 a := !a`. No balance. -/
theorem neg_loop_empty :
    interconnect (fun (_ : Unit) (b : Bool) => b)
      (fun _ x1 x2 => x2 = (fun (_ : Unit) (a : Bool) => !a) () x1) () = ∅ := by
  ext ⟨x1, x2⟩
  simp only [interconnect, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  subst h1
  cases x1 <;> simp at h2

end Multiplicity

/-! ## 4. Discrete residual relaxation -/

section Relaxation

open B3A08.Feedback

variable {pool tgt : ℝ → ℝ} {m c h u L κ : ℝ}

/-- One relaxation step `s ↦ s - κ (pool s - tgt (u - h s))`. -/
def relax (pool tgt : ℝ → ℝ) (h u κ : ℝ) (s : ℝ) : ℝ := s - κ * loopG pool tgt h u s

/-- **Contraction**: with residual slopes in `[m - c h, L]`, `0 < κ`, `κ L ≤ 1`, the step is a
`(1 - κ (m - c h))`-contraction. -/
theorem relax_contraction (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) (a b : ℝ) :
    |relax pool tgt h u κ a - relax pool tgt h u κ b| ≤ (1 - κ * (m - c * h)) * |a - b| := by
  have key : ∀ x y, x ≤ y → |relax pool tgt h u κ x - relax pool tgt h u κ y| ≤
      (1 - κ * (m - c * h)) * |x - y| := by
    intro x y hxy
    have lo := residual_slope hS hd hh u hxy
    have up := hUp x y hxy
    set d := loopG pool tgt h u y - loopG pool tgt h u x
    have e : relax pool tgt h u κ y - relax pool tgt h u κ x = (y - x) - κ * d := by
      simp only [relax, d]; ring
    have h1 : κ * ((m - c * h) * (y - x)) ≤ κ * d := mul_le_mul_of_nonneg_left lo hκ.le
    have h2 : κ * d ≤ κ * (L * (y - x)) := mul_le_mul_of_nonneg_left up hκ.le
    have h3 : 0 ≤ (1 - κ * L) * (y - x) := mul_nonneg (by linarith) (by linarith)
    rw [abs_sub_comm, e, abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x),
      abs_of_nonneg (by nlinarith)]
    nlinarith
  rcases le_total a b with hab | hab
  · exact key a b hab
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a hab

/-- Fixed points of the relaxation are exactly the balances (`κ ≠ 0`). -/
theorem relax_fixed_iff (hκ : κ ≠ 0) (s : ℝ) :
    relax pool tgt h u κ s = s ↔ pool s = tgt (u - h * s) := by
  simp only [relax, loopG]
  constructor
  · intro e
    have : κ * (pool s - tgt (u - h * s)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hκ
    · linarith
  · intro e; rw [e]; ring

/-- **Geometric rate**: `|s_n - s*| ≤ (1 - κ (m - c h))^n |s_0 - s*|`. -/
theorem relax_rate (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) {sstar : ℝ} (hstar : pool sstar = tgt (u - h * sstar))
    (s₀ : ℝ) (n : ℕ) :
    |(relax pool tgt h u κ)^[n] s₀ - sstar| ≤ (1 - κ * (m - c * h)) ^ n * |s₀ - sstar| := by
  have hfix := (relax_fixed_iff (pool := pool) (tgt := tgt) (h := h) (u := u) hκ.ne' sstar).2 hstar
  have hq : 0 ≤ 1 - κ * (m - c * h) := by
    have lo := residual_slope hS hd hh u (show (0 : ℝ) ≤ 1 by norm_num)
    have up := hUp 0 1 (by norm_num)
    nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc |relax pool tgt h u κ ((relax pool tgt h u κ)^[n] s₀) - sstar|
        = |relax pool tgt h u κ ((relax pool tgt h u κ)^[n] s₀) - relax pool tgt h u κ sstar| := by
          rw [hfix]
      _ ≤ (1 - κ * (m - c * h)) * |(relax pool tgt h u κ)^[n] s₀ - sstar| :=
          relax_contraction hS hd hh hUp hκ hκL _ _
      _ ≤ (1 - κ * (m - c * h)) * ((1 - κ * (m - c * h)) ^ n * |s₀ - sstar|) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = (1 - κ * (m - c * h)) ^ (n + 1) * |s₀ - sstar| := by ring

/-- **Convergence**: under the net-slope hypotheses (with continuous `tgt`, so a balance exists),
the relaxation converges from every start to the unique balance. -/
theorem relax_tendsto (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) :
    ∃ sstar, pool sstar = tgt (u - h * sstar) ∧
      ∀ s₀, Tendsto (fun n => (relax pool tgt h u κ)^[n] s₀) atTop (𝓝 sstar) := by
  obtain ⟨sstar, hstar, -⟩ := unified_exists_unique hS hc hd hh hgain u
  refine ⟨sstar, hstar, fun s₀ => ?_⟩
  have hq0 : 0 ≤ 1 - κ * (m - c * h) := by
    have lo := residual_slope hS hd hh u (show (0 : ℝ) ≤ 1 by norm_num)
    have up := hUp 0 1 (by norm_num)
    nlinarith
  have hq1 : 1 - κ * (m - c * h) < 1 := by nlinarith
  have hpow : Tendsto (fun n : ℕ => (1 - κ * (m - c * h)) ^ n * |s₀ - sstar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |s₀ - sstar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hpow
  rw [Real.norm_eq_abs]
  exact relax_rate hS hd hh hUp hκ hκL hstar s₀ n

/-- In the warrant vocabulary: the relaxation's fixed points are the loop family, and convergence
settles every question (via `ResponseWarrants.determines_of_tendsto`). -/
theorem relax_settles (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m)
    (hUp : ∀ a b, a ≤ b → loopG pool tgt h u b - loopG pool tgt h u a ≤ L * (b - a))
    (hκ : 0 < κ) (hκL : κ * L ≤ 1) :
    Settles (loopR pool tgt h) id u := by
  obtain ⟨sstar, hstar, hconv⟩ := relax_tendsto hS hc hd hh hgain hUp hκ hκL
  have hfix : Function.fixedPoints (relax pool tgt h u κ) = B (loopR pool tgt h) u := by
    ext s; exact relax_fixed_iff hκ.ne' s
  exact ⟨⟨sstar, hstar⟩, determines_of_tendsto (π := id) hfix hconv⟩

/-- Hand example: `pool s = 2 s`, `tgt y = y` (monotone, `c = 0`), `h = 1`, `u = 3`: residual
`3 s - 3`, slopes `μ = 2`, `L = 3`, `κ = 1/3`: one step reaches the balance `s = 1`
(rate `1 - 2/3 = 1/3` is an upper bound, attained exactly `0` here since `κ L = 1`). -/
example : relax (fun s => 2 * s) (fun y => y) 1 3 (1 / 3) 7 = 1 := by
  simp only [relax, loopG]; norm_num

end Relaxation

end B031.FeedbackWarrants
