import CascadeMemory.Histories.Records.Retention
import CascadeMemory.Histories.Time.Clocks

/-!
# What readings settle when the clocks and the histories are known in part

A case is a history `s ∈ D` and a relation `g ∈ H`, a bijection, between histories and readings; the reading is `g s`.
Clocks for the sources, with labels of the sources' own, are of this form when the sources together report each
occurrence once (`sourceReading`); one clock with re-gradings in a set `G` is the case of
`clock_decoder_iff_relative`.  A question with some possible answer can be decoded from the readings exactly when each
reading leaves at most one (`decoder_iff_answersAt`), and exactly when no two histories of `D` that some reading
confuses answer it differently (`decoder_iff_relative`).  Dates are decodable across an unknown origin exactly when no
history of `D` has another of its translates in `D` (`date_decoder_iff`); otherwise the date may be settled at some
readings only (`date_settled_at_some_readings`).  Two readings of a clock whose rate is unknown fit every pair of true
dates in the same order (`two_readings_fit_iff`).

If two reports may be of one occurrence, or some occurrences go unreported, the reading is no bijection of the
histories, and a case is a map from reports to occurrences together with the clocks and the true times.
`identification_decoder_iff` is the criterion for these.  With exact clocks and two reports that may be
swapped, the date of a given occurrence is lost and the earlier of the two dates is kept (`swapped_reports_date`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Time.Clocks (affine orderOnly)

variable {S R A E O T : Type*}

/-- Occurrences `O` have true times, and report `e` gives the time of occurrence `m e` on a clock that reads `g e x` at
time `x`.  If each source has one clock, `g e` depends on the source of `e` only.  Every occurrence is reported once;
which one a report is of can be left open by varying `m`. -/
def sourceReading (m : E ≃ O) (g : E → T ≃ T) : (O → T) ≃ (E → T) :=
  (m.symm.arrowCongr (Equiv.refl T)).trans (Equiv.piCongrRight g)

theorem sourceReading_apply (m : E ≃ O) (g : E → T ≃ T) (t : O → T) (e : E) :
    sourceReading m g t e = g e (t (m e)) := rfl

/-- The answers to `Q` left open by the reading `r`: none if no history of `D` can give it. -/
def answersAt (D : Set S) (H : Set (S ≃ R)) (Q : S → A) (r : R) : Set A :=
  {a | ∃ g ∈ H, g.symm r ∈ D ∧ Q (g.symm r) = a}

theorem mem_answersAt_iff {D : Set S} {H : Set (S ≃ R)} {Q : S → A} {r : R} {a : A} :
    a ∈ answersAt D H Q r ↔ ∃ s ∈ D, ∃ g ∈ H, g s = r ∧ Q s = a := by
  constructor
  · rintro ⟨g, hg, hD, ha⟩; exact ⟨_, hD, g, hg, g.apply_symm_apply r, ha⟩
  · rintro ⟨s, hs, g, hg, rfl, ha⟩; exact ⟨g, hg, by simpa using hs, by simpa using ha⟩

theorem decoder_iff_answersAt [Nonempty A] (D : Set S) (H : Set (S ≃ R)) (Q : S → A) :
    (∃ d : R → A, ∀ s ∈ D, ∀ g ∈ H, d (g s) = Q s) ↔ ∀ r, (answersAt D H Q r).Subsingleton := by
  classical
  constructor
  · rintro ⟨d, hd⟩ r a ha b hb
    obtain ⟨s, hs, g, hg, rfl, rfl⟩ := mem_answersAt_iff.1 ha
    obtain ⟨s', hs', g', hg', e, rfl⟩ := mem_answersAt_iff.1 hb
    rw [← hd s hs g hg, ← hd s' hs' g' hg', e]
  · intro h
    refine ⟨fun r => if hr : (answersAt D H Q r).Nonempty then hr.some else Classical.arbitrary A, fun s hs g hg => ?_⟩
    have ha : Q s ∈ answersAt D H Q (g s) := mem_answersAt_iff.2 ⟨s, hs, g, hg, rfl, rfl⟩
    dsimp only
    rw [dif_pos ⟨_, ha⟩]
    exact h _ (Set.Nonempty.some_mem _) ha

theorem decoder_iff_relative [Nonempty A] (D : Set S) (H : Set (S ≃ R)) (Q : S → A) :
    (∃ d : R → A, ∀ s ∈ D, ∀ g ∈ H, d (g s) = Q s) ↔
      ∀ s ∈ D, ∀ g ∈ H, ∀ k ∈ H, k.symm (g s) ∈ D → Q (k.symm (g s)) = Q s := by
  rw [decoder_iff_answersAt]
  constructor
  · intro h s hs g hg k hk hD
    exact h (g s) ⟨k, hk, hD, rfl⟩ (mem_answersAt_iff.2 ⟨s, hs, g, hg, rfl, rfl⟩)
  · rintro h r a ⟨g, hg, hD, rfl⟩ b ⟨k, hk, hD', rfl⟩
    simpa using (h _ hD g hg k hk (by simpa using hD')).symm

theorem clock_decoder_iff_relative {E T A : Type} [Nonempty A] (G : Set (T ≃ T))
    (Q : (E → T) → A) :
    (∃ d : (E → T) → A, Sufficiency.SuffOn (Time.Clocks.cases G) (fun p => Q p.1) Time.Clocks.reading d) ↔
      ∀ t : E → T, ∀ g ∈ G, ∀ k ∈ G, Q (k.symm ∘ (g ∘ t)) = Q t := by
  have := decoder_iff_relative Set.univ ((fun g : T ≃ T => sourceReading (Equiv.refl E) fun _ => g) '' G) Q
  simp only [Set.mem_univ, true_implies, Set.forall_mem_image] at this
  exact Iff.trans ⟨fun ⟨d, h⟩ => ⟨d, fun t g hg => (h (t, g) hg).symm⟩,
    fun ⟨d, h⟩ => ⟨d, fun p hp => (h p.1 hp).symm⟩⟩ this

theorem identification_decoder_iff [Nonempty A] (C : Set ((E → O) × (E → T ≃ T) × (O → T)))
    (Q : (E → O) × (E → T ≃ T) × (O → T) → A) :
    (∃ d : (E → T) → A, ∀ m g t, (m, g, t) ∈ C → d (fun e => g e (t (m e))) = Q (m, g, t)) ↔
      ∀ m g t m' g' t', (m, g, t) ∈ C → (m', g', t') ∈ C →
        (∀ e, t' (m' e) = (g' e).symm (g e (t (m e)))) → Q (m, g, t) = Q (m', g', t') := by
  have := exists_factor_iff (· ∈ C) Q fun p e => p.2.1 e (p.2.2 (p.1 e))
  simpa only [Prod.forall, funext_iff, Equiv.eq_symm_apply, eq_comm] using this

theorem swapped_reports_date :
    (¬ ∃ d : (Bool → ℝ) → ℝ, ∀ m ∈ ({id, not} : Set (Bool → Bool)), ∀ t : Bool → ℝ, d (fun e => t (m e)) = t false) ∧
      ∃ d : (Bool → ℝ) → ℝ, ∀ m ∈ ({id, not} : Set (Bool → Bool)), ∀ t : Bool → ℝ,
        d (fun e => t (m e)) = min (t false) (t true) := by
  refine ⟨fun ⟨d, h⟩ => ?_, fun r => min (r false) (r true), ?_⟩
  · have h₁ := h id (by simp) fun b => if b then 1 else 0
    have h₂ := h not (by simp) fun b => if b then 0 else 1
    have e : (fun b : Bool => if id b then (1 : ℝ) else 0) = fun b => if !b then 0 else 1 := by ext b; cases b <;> simp
    rw [e, h₂] at h₁
    simp at h₁
  · rintro m (rfl | rfl) t
    · rfl
    · simp [min_comm]

/-- One clock with an unknown origin. -/
def commonShifts (E T : Type*) [AddCommGroup T] : Set ((E → T) ≃ (E → T)) :=
  Set.range fun c => Equiv.addRight (Function.const E c)

theorem date_decoder_iff [AddCommGroup T] (D : Set (E → T)) (e : E) :
    ((∃ d : (E → T) → T, ∀ s ∈ D, ∀ g ∈ commonShifts E T, d (g s) = s e) ↔
        ∀ s ∈ D, ∀ c, s + Function.const E c ∈ D → c = 0) ∧
      ((∃ d : (E → T) → T, ∀ s ∈ D, ∀ c, d (s + Function.const E c) = c) ↔
        ∀ s ∈ D, ∀ c, s + Function.const E c ∈ D → c = 0) ∧
      ((∃ d : (E → T) → E → T, ∀ s ∈ D, ∀ g ∈ commonShifts E T, d (g s) = s) ↔
        ∀ s ∈ D, ∀ c, s + Function.const E c ∈ D → c = 0) := by
  have key : (∀ s ∈ D, ∀ c, s + Function.const E c ∈ D → c = 0) →
      ∃ d : (E → T) → E → T, ∀ s ∈ D, ∀ g ∈ commonShifts E T, d (g s) = s := fun h => by
    have : Nonempty (E → T) := ⟨0⟩
    rw [decoder_iff_relative]
    rintro s hs _ ⟨c, rfl⟩ _ ⟨k, rfl⟩ hD
    have e' : (Equiv.addRight (Function.const E k)).symm (Equiv.addRight (Function.const E c) s) =
        s + Function.const E (c - k) := by ext; simp [sub_eq_add_neg, add_assoc]
    rw [e'] at hD ⊢
    rw [h s hs _ hD]; simp
  have date : (∃ d : (E → T) → T, ∀ s ∈ D, ∀ g ∈ commonShifts E T, d (g s) = s e) →
      ∀ s ∈ D, ∀ c, s + Function.const E c ∈ D → c = 0 := by
    rintro ⟨d, hd⟩ s hs c hc
    have h₁ : d (s + Function.const E c) = s e := hd s hs _ ⟨c, rfl⟩
    have h₂ := hd _ hc _ ⟨0, rfl⟩
    simpa only [Equiv.coe_addRight, Function.const_zero, add_zero, h₁, Pi.add_apply, Function.const_apply,
      left_eq_add] using h₂
  refine ⟨⟨date, fun h => ?_⟩, ⟨?_, fun h => ?_⟩, ⟨fun ⟨d, hd⟩ => date ⟨(d · e), fun s hs g hg => ?_⟩, key⟩⟩
  · obtain ⟨d, hd⟩ := key h
    exact ⟨(d · e), fun s hs g hg => congrFun (hd s hs g hg) e⟩
  · rintro ⟨d, hd⟩ s hs c hc
    have h₁ := hd s hs c
    have h₂ := hd _ hc 0
    simpa [h₁] using h₂
  · obtain ⟨d, hd⟩ := key h
    exact ⟨fun r => r e - d r e, fun s hs c => by
      have := hd s hs _ ⟨c, rfl⟩
      simp only [Equiv.coe_addRight] at this
      simp [this]⟩
  · exact congrFun (hd s hs g hg) e

theorem date_settled_at_some_readings (a : ℤ) :
    let field := answersAt {![0, 0], ![1, 1], ![0, 1]} (commonShifts (Fin 2) ℤ) fun s => s 0
    field ![a, a + 1] = {0} ∧ field ![a, a] = {0, 1} ∧ field ![a + 1, a] = ∅ := by
  have key : ∀ (r : Fin 2 → ℤ) x, x ∈ answersAt {![0, 0], ![1, 1], ![0, 1]} (commonShifts (Fin 2) ℤ) (fun s => s 0) r ↔
      (x = 0 ∨ x = 1) ∧ r 1 = r 0 ∨ x = 0 ∧ r 1 = r 0 + 1 := fun r x => by
    simp only [answersAt, commonShifts, Set.exists_range_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply,
      Pi.neg_apply, Function.const_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rintro ⟨c, h⟩; omega, fun h => ⟨r 0 - x, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext x
    simp [key]
  omega

theorem two_readings_fit_iff {G : Set (ℝ ≃ ℝ)} (h₁ : affine ⊆ G) (h₂ : G ⊆ orderOnly) {a a' b b' : ℝ} (h : a < a') :
    (∃ g ∈ G, g a = b ∧ g a' = b') ↔ b < b' := by
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩; exact h₂ hg h
  · intro hb
    have ha : a' - a ≠ 0 := (sub_pos.2 h).ne'
    have hk : 0 < (b' - b) / (a' - a) := div_pos (sub_pos.2 hb) (sub_pos.2 h)
    refine ⟨(Equiv.mulLeft₀ _ hk.ne').trans (Equiv.addRight (b - (b' - b) / (a' - a) * a)),
      h₁ ⟨_, _, hk, fun x => rfl⟩, ?_, ?_⟩
    · simp
    · simp; field_simp; ring

end Cascade.Histories.Records
