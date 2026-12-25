import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Inquiry.Exclusion.Diagnosis

/-!
# What a comparison uses of the joint error, and what a control shows of it

* Two error sets leave the same values of `f` at every reading iff they have the same hull for the tests
  `errorTests Γ f` (`values_eq_iff_hull`).  For a ratio a finite error set is its own hull (`ratio_hull_of_finite`), and
  an infinite one need not be: the hull of the punctured unit ball contains `0` (`ratio_hull_punctured_ball`).
* A control whose two temperatures are known equal can be read as `w` iff `w₂ - w₁` is a difference `b₂ - b₁` of
  admitted errors (`control_compat_iff`).  It refutes equal offsets iff the readings differ, and offsets that differ by
  at most `1` iff the readings differ by more than `1` (`control_refutes_iff`).
* A control reading that some admitted situation gives leaves the values of a sample as they are, when the sample's
  situation and readings are admitted independently of the control's (`values_prod`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts

open Set FutureTests.Calculus

section Hull

variable {G V : Type*} [AddCommGroup G]

/-- The tests on errors that a reading `w` and a value `v` make: the errors `b` that turn a member of `Γ` with value `v`
into `w`. -/
def errorTests (Γ : Set G) (f : G → V) : Set (Set G) := {U | ∃ w v, U = {b | w - b ∈ Γ ∧ f (w - b) = v}}

theorem values_eq_iff_hull {Γ : Set G} {f : G → V} {B B' : Set G} :
    (∀ w, values Γ (fun x w => w - x ∈ B) f w = values Γ (fun x w => w - x ∈ B') f w) ↔
      hull (errorTests Γ f) B = hull (errorTests Γ f) B' := by
  have key (B : Set G) (w : G) (v : V) : v ∈ values Γ (fun x w => w - x ∈ B) f w ↔
      Hit B {b | w - b ∈ Γ ∧ f (w - b) = v} :=
    ⟨fun ⟨x, ⟨hx, hb⟩, e⟩ => ⟨w - x, hb, by simpa using ⟨hx, e⟩⟩,
      fun ⟨b, hb, hx, e⟩ => ⟨w - b, ⟨hx, by simpa using hb⟩, e⟩⟩
  have h : (∀ w, values Γ (fun x w => w - x ∈ B) f w = values Γ (fun x w => w - x ∈ B') f w) ↔
      Same (errorTests Γ f) B B' := by
    simp only [Set.ext_iff, key]
    exact ⟨by rintro h _ ⟨w, v, rfl⟩; exact h w v, fun h w v => h _ ⟨w, v, rfl⟩⟩
  rw [h]
  exact same_iff_hull_eq

end Hull

theorem ratio_hull_of_finite {B : Set (ℝ × ℝ)} (hB : B.Finite) :
    hull (errorTests {T | T.1 ≠ 0} fun T => T.2 / T.1) B = B := by
  refine Subset.antisymm (fun b hb => ?_) fun b hb T _ h => ⟨b, hb, h⟩
  obtain ⟨r, hr⟩ := (hB.image fun b' => (b'.2 - b.2) / (b'.1 - b.1)).exists_notMem
  obtain ⟨b', hb', h0, h⟩ := hb _ ⟨b + (1, r), r, rfl⟩ (by simp)
  simp only [mem_setOf_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h0 h
  rw [div_eq_iff h0] at h
  by_cases h1 : b'.1 = b.1
  · rwa [← show b' = b from Prod.ext h1 (by rw [h1] at h; linarith)]
  · exact absurd ⟨b', hb', (div_eq_iff (sub_ne_zero.2 h1)).2 (by linarith)⟩ hr

theorem ratio_hull_punctured_ball :
    (0 : ℝ × ℝ) ∈ hull (errorTests {T | T.1 ≠ 0} fun T => T.2 / T.1) (Metric.ball 0 1 \ {0}) := by
  rintro _ ⟨w, v, rfl⟩ ⟨h0, h⟩
  simp only [mem_setOf_eq, sub_zero] at h0 h
  have hn := norm_nonneg w
  have ht : 0 < (2 + ‖w‖)⁻¹ := by positivity
  have ht1 : 1 - (2 + ‖w‖)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))).ne'
  have e : w - (2 + ‖w‖)⁻¹ • w = (1 - (2 + ‖w‖)⁻¹) • w := by module
  refine ⟨(2 + ‖w‖)⁻¹ • w, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, inv_mul_lt_one₀ (by linarith)]
    linarith
  · exact smul_ne_zero ht.ne' fun hw => h0 (by simp [hw])
  · simp only [mem_setOf_eq, e, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_ne_zero ht1 h0, by rw [mul_div_mul_left _ _ ht1, h]⟩

/-! ## Controls -/

theorem control_compat_iff {B : Set (ℝ × ℝ)} {w : ℝ × ℝ} :
    (compat {T | rise T = 0} (P2 B) w).Nonempty ↔ ∃ b ∈ B, b.2 - b.1 = w.2 - w.1 := by
  constructor
  · rintro ⟨T, hT, hb⟩
    exact ⟨_, hb, by simp only [mem_setOf_eq, rise] at hT; simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨w - b, by simp only [mem_setOf_eq, rise, Prod.fst_sub, Prod.snd_sub]; linarith, by simpa [P2] using hb⟩

theorem control_refutes_iff (w : ℝ × ℝ) :
    (compat {T | rise T = 0} (P2 B₀) w = ∅ ↔ w.2 - w.1 ≠ 0) ∧
      (compat {T | rise T = 0} (P2 B₁) w = ∅ ↔ 1 < |w.2 - w.1|) := by
  constructor <;> rw [← not_nonempty_iff_eq_empty, control_compat_iff]
  · refine not_congr ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨0, by norm_num [B₀], by simp [h]⟩⟩
    rw [← h, hb.2.2, sub_self]
  · rw [← not_le]
    refine not_congr ⟨fun ⟨b, hb, h⟩ => h ▸ hb.2.2, fun h => ⟨(0, w.2 - w.1), ⟨?_, ?_, ?_⟩, by simp⟩⟩
    · norm_num
    · exact h.trans one_le_two
    · simpa using h

theorem values_prod {X Y U W V : Type*} {Γ : Set X} {Δ : Set Y} {P : X → U → Prop} {Q : Y → W → Prop} {g : Y → V}
    {u : U} {w : W} (h : (compat Γ P u).Nonempty) :
    values (Γ ×ˢ Δ) (fun p w => P p.1 w.1 ∧ Q p.2 w.2) (fun p => g p.2) (u, w) = values Δ Q g w := by
  obtain ⟨x, hx, hP⟩ := h
  ext v
  exact ⟨fun ⟨p, ⟨hp, hw⟩, e⟩ => ⟨p.2, ⟨hp.2, hw.2⟩, e⟩, fun ⟨y, ⟨hy, hQ⟩, e⟩ => ⟨(x, y), ⟨⟨hx, hy⟩, hP, hQ⟩, e⟩⟩

end Cascade.Observation.ReadingVerdicts
