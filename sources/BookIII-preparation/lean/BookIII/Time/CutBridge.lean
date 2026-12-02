import BookIII.Time.Rate
import Cascade.Sufficiency

/-!
# BookIII.Time.CutBridge — from readings at cuts to a question about the whole span (MathTest01/02)

MathTest02 found that a record of readings at cuts settles "did the level reach `θ` at some time" provided the
question factors through the record, and named the missing lemma: the factorization itself, on a family
governed by a law.  Its Lean was prepared and uncompiled, with the factorization as a hypothesis.

* **The bridge** `le_cut_of_monoBetween`, `reach_iff_cut`: if the level is monotone (either way) between
  consecutive cuts, its value at any time of the span is at most its value at some cut, so "reached `θ`
  somewhere" holds exactly when it holds at a cut.  Order-only.  `suffOn_cuts`: hence on any family of such
  profiles the question factors through the cut record (`Cascade.Sufficiency.SuffOn`).
* **The control** `tent_control`: a level obeying the rate bound `1` with both cut readings below the
  threshold and an interior crossing; with the constant level it has the same cut record and a different
  answer.  Monotonicity between cuts is doing the work.
* **The margin** `le_half_of_rate`, `no_reach_of_margin`: a rate bound alone still decides "not reached" when
  the cut readings leave a margin: the level on `[a, b]` is at most `(ℓ a + ℓ b + ρ (b − a)) / 2`.
  (The independent review's sufficient condition, now proved.)
-/

set_option autoImplicit false

namespace Cascade.Time

open ASIMath Cascade.Sufficiency

/-! ## The bridge -/

section Bridge
variable {T L : Type} [LinearOrder T] [LinearOrder L]

/-- The level is monotone, one way or the other, between each two consecutive cuts. -/
def MonoBetween (ℓ : T → L) : List T → Prop
  | [] => True
  | [_] => True
  | c :: c' :: l => c ≤ c' ∧ (MonotoneOn ℓ (Set.Icc c c') ∨ AntitoneOn ℓ (Set.Icc c c')) ∧ MonoBetween ℓ (c' :: l)

/-- **At any time of the span the level is at most its value at some cut.** -/
theorem le_cut_of_monoBetween (ℓ : T → L) : ∀ (c : T) (l : List T), MonoBetween ℓ (c :: l) →
    ∀ t, c ≤ t → t ≤ (c :: l).getLast (List.cons_ne_nil _ _) → ∃ c' ∈ c :: l, ℓ t ≤ ℓ c'
  | c, [], _, t, h1, h2 => by
    have e : t = c := le_antisymm h2 h1
    exact ⟨c, List.mem_cons_self, by rw [e]⟩
  | c, c' :: l, hm, t, h1, h2 => by
    obtain ⟨hcc, hmono, hrest⟩ := hm
    rcases le_total t c' with ht | ht
    · rcases hmono with hmo | han
      · exact ⟨c', List.mem_cons_of_mem _ List.mem_cons_self,
          hmo ⟨h1, ht⟩ (Set.right_mem_Icc.2 hcc) ht⟩
      · exact ⟨c, List.mem_cons_self, han (Set.left_mem_Icc.2 hcc) ⟨h1, ht⟩ h1⟩
    · have h2' : t ≤ (c' :: l).getLast (List.cons_ne_nil _ _) := by
        rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2
      obtain ⟨c'', hc'', hle⟩ := le_cut_of_monoBetween ℓ c' l hrest t ht h2'
      exact ⟨c'', List.mem_cons_of_mem _ hc'', hle⟩

/-- The cuts lie in the span. -/
theorem cut_mem_span (ℓ : T → L) : ∀ (c : T) (l : List T), MonoBetween ℓ (c :: l) →
    ∀ c' ∈ c :: l, c ≤ c' ∧ c' ≤ (c :: l).getLast (List.cons_ne_nil _ _)
  | c, [], _, c', hc' => by
    rw [List.mem_singleton] at hc'
    subst hc'
    exact ⟨le_rfl, le_rfl⟩
  | c, d :: l, hm, c', hc' => by
    obtain ⟨hcd, -, hrest⟩ := hm
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    rcases List.mem_cons.1 hc' with rfl | hc''
    · exact ⟨le_rfl, le_trans hcd (cut_mem_span ℓ d l hrest d List.mem_cons_self).2⟩
    · obtain ⟨h1, h2⟩ := cut_mem_span ℓ d l hrest c' hc''
      exact ⟨le_trans hcd h1, h2⟩

/-- **The cut-to-cut bridge.**  For a level monotone between consecutive cuts, "the level reached `θ` at some
time of the span" holds exactly when it holds at a cut. -/
theorem reach_iff_cut (ℓ : T → L) (c : T) (l : List T) (hm : MonoBetween ℓ (c :: l)) (θ : L) :
    (∃ t, c ≤ t ∧ t ≤ (c :: l).getLast (List.cons_ne_nil _ _) ∧ θ ≤ ℓ t) ↔ ∃ c' ∈ c :: l, θ ≤ ℓ c' := by
  constructor
  · rintro ⟨t, h1, h2, hθ⟩
    obtain ⟨c', hc', hle⟩ := le_cut_of_monoBetween ℓ c l hm t h1 h2
    exact ⟨c', hc', le_trans hθ hle⟩
  · rintro ⟨c', hc', hθ⟩
    obtain ⟨h1, h2⟩ := cut_mem_span ℓ c l hm c' hc'
    exact ⟨c', h1, h2, hθ⟩

/-- The question "reached `θ` somewhere in the span". -/
def reached (c : T) (l : List T) (θ : L) (ℓ : T → L) : Prop :=
  ∃ t, c ≤ t ∧ t ≤ (c :: l).getLast (List.cons_ne_nil _ _) ∧ θ ≤ ℓ t

/-- The record of readings at the cuts. -/
def cutRecord (c : T) (l : List T) (ℓ : T → L) : List L := (c :: l).map ℓ

/-- **On a family of levels monotone between the cuts, the question factors through the cut record.** -/
theorem suffOn_cuts (c : T) (l : List T) (θ : L) (Γ : Set (T → L)) (hΓ : ∀ ℓ ∈ Γ, MonoBetween ℓ (c :: l)) :
    SuffOn Γ (reached c l θ) (cutRecord c l) (fun r => ∃ v ∈ r, θ ≤ v) := by
  intro ℓ hℓ
  refine propext ((reach_iff_cut ℓ c l (hΓ ℓ hℓ) θ).trans ?_)
  constructor
  · rintro ⟨c', hc', hθ⟩; exact ⟨ℓ c', List.mem_map.2 ⟨c', hc', rfl⟩, hθ⟩
  · rintro ⟨v, hv, hθ⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hv
    exact ⟨c', hc', hθ⟩

end Bridge

/-! ## The control: an interior crossing under a rate bound -/

/-- A tent: up at rate `1` to time `1`, down at rate `1` to time `2`. -/
noncomputable def tent (t : ℝ) : ℝ := min t (2 - t)

/-- **Interior crossing.**  The tent obeys the rate bound `1` on `[0, 2]`; its readings at the cuts `0` and `2`
are `0`, the same as the constant level `0`; it reaches `1` inside and the constant level does not.  So on
rate-bounded levels the cut record does not answer "reached `1`". -/
theorem tent_control :
    (RBoundLaw (fun x : ℝ => x) 1).Adm 0 2 tent ∧ (RBoundLaw (fun x : ℝ => x) 1).Adm 0 2 (fun _ => 0) ∧
      cutRecord 0 [2] tent = cutRecord 0 [2] (fun _ : ℝ => (0 : ℝ)) ∧
      reached 0 [2] 1 tent ∧ ¬ reached 0 [2] 1 (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ⟨1, by norm_num, by norm_num, by norm_num [tent]⟩, ?_⟩
  · intro s t _ hst _
    show min t (2 - t) - min s (2 - s) ≤ 1 * (t - s) ∧ min s (2 - s) - min t (2 - t) ≤ 1 * (t - s)
    rcases le_total t (2 - t) with h1 | h1 <;> rcases le_total s (2 - s) with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> constructor <;> linarith
  · intro s t _ hst _
    constructor <;> simp <;> linarith
  · simp [cutRecord, tent]
  · rintro ⟨t, -, -, h⟩
    norm_num at h

/-! ## The margin -/

/-- **A rate bound caps the level between two cuts.** -/
theorem le_half_of_rate {V : Type} {ch : V → ℝ} {ρ a b : ℝ} {p : ℝ → V} (h : (RBoundLaw ch ρ).Adm a b p) {t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) : ch (p t) ≤ (ch (p a) + ch (p b) + ρ * (b - a)) / 2 := by
  have h₁ := (h a t le_rfl hat htb).1
  have h₂ := (h t b hat htb le_rfl).2
  have e : ρ * (b - a) = ρ * (b - t) + ρ * (t - a) := by ring
  linarith

/-- **With a margin, the cut readings do decide "not reached".** -/
theorem no_reach_of_margin {V : Type} {ch : V → ℝ} {ρ a b θ : ℝ} {p : ℝ → V} (h : (RBoundLaw ch ρ).Adm a b p)
    (hm : (ch (p a) + ch (p b) + ρ * (b - a)) / 2 < θ) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : ch (p t) < θ :=
  lt_of_le_of_lt (le_half_of_rate h hat htb) hm

end Cascade.Time
