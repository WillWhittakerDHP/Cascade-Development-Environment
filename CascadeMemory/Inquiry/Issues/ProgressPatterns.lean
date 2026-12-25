import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# Which kinds of progress a restriction can make together

Restricting `Γ` to `Γ'`, with the tests and the access unchanged, may (a) reach a resolving state, (b) enlarge the
responses acceptable throughout, (c) shrink those acceptable somewhere, (d) lower the settling depth, (e) make the depth
finite.  The implications are (a) ⇒ (b), (a) ⇒ (d), (e) ⇒ (d), and (b) without (a) excludes (d); each of the twelve
patterns they leave occurs (`occurs_iff`).  Of the five, (a), (d) and (e) depend only on the issue (`acq_congr`,
`Settling.depth_congr`), and (b) and (c) do not.

Restriction alone keeps every settleable question settleable (`Settling.settleable_mono`).  A step that also uses up a
test can achieve (a) and (c) for one question and leave another, settleable before by one reading, settleable by no
number of readings (`acq_and_capacity_lost`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.ProgressPatterns

open _root_.Inquiry.Resolution _root_.Organization.Incidence MentionSome ObstructionBreaking Settling

section

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ Γ' : Set X}

theorem depth_lt_of_acq (h : Acq R Γ Γ') : depth R t A Γ' < depth R t A Γ :=
  depth_lt_depth_iff.2 ⟨0, (settleable_zero_iff ..).2 h.2, fun h' => h.1 ((settleable_zero_iff ..).1 h')⟩

theorem not_depth_lt_of_upGrows (hb : UpGrows R Γ Γ') (ha : ¬ Acq R Γ Γ') : ¬ depth R t A Γ' < depth R t A Γ := by
  have : depth R t A Γ ≤ (0 : ℕ) := depth_le_iff.2 ((settleable_zero_iff ..).2 (hb.mem_of_not_acq ha))
  exact not_lt.2 (this.trans bot_le)

end

/-- Some proper restriction to a nonempty state, for a genuine issue, makes exactly the kinds of progress listed. -/
def Occurs (a b c d e : Prop) : Prop :=
  ∃ (X Y ι O : Type) (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ Γ' : Set X),
    IsIssue (mentionSome R) ∧ Γ'.Nonempty ∧ Γ' ⊂ Γ ∧ (Acq R Γ Γ' ↔ a) ∧ (UpGrows R Γ Γ' ↔ b) ∧ (ExShrinks R Γ Γ' ↔ c) ∧
      (depth R t A Γ' < depth R t A Γ ↔ d) ∧ (depth R t A Γ = ⊤ ∧ depth R t A Γ' < ⊤ ↔ e)

private theorem occurs_of {a b c : Prop} {X Y : Type} {R : X → Y → Prop} {Γ Γ' : Set X} (hR : IsIssue (mentionSome R))
    (hne : Γ'.Nonempty) (hs : Γ' ⊂ Γ) (ha : Acq R Γ Γ' ↔ a) (hb : UpGrows R Γ Γ' ↔ b) (hc : ExShrinks R Γ Γ' ↔ c) :
    Occurs a b c a a ∧ Occurs a b c a False := by
  have h₀ (n : ℕ) (Δ : Set X) : Settleable R (fun _ : Unit => id) ∅ n Δ ↔ Δ ∈ mentionSome R := by
    cases n <;> simp [settleable_zero_iff, settleable_succ_iff]
  have h₁ (n : ℕ) (Δ : Set X) : Settleable R (fun _ : Unit => id) Set.univ (n + 1) Δ := by
    refine (settleable_succ_iff ..).2 (.inr ⟨(), trivial, fun x => ?_⟩)
    refine settleable_mono R _ subset_rfl n.zero_le (fun _ h => h.2) ((settleable_zero_iff ..).2 (hR.cover x))
  refine ⟨⟨X, Y, Unit, X, R, fun _ => id, ∅, Γ, Γ', hR, hne, hs, ha, hb, hc, ?_, ?_⟩,
    ⟨X, Y, Unit, X, R, fun _ => id, Set.univ, Γ, Γ', hR, hne, hs, ha, hb, hc, ?_, ?_⟩⟩
  · simp [depth_lt_depth_iff, h₀, ← ha, Acq, and_comm]
  · simp [lt_top_iff_ne_top, depth_eq_top_iff, h₀, ← ha, Acq]
  · rw [depth_lt_depth_iff, ← ha]
    refine ⟨fun ⟨n, h, h'⟩ => ?_, fun h =>
      ⟨0, (settleable_zero_iff ..).2 h.2, fun h' => h.1 ((settleable_zero_iff ..).1 h')⟩⟩
    cases n with
    | zero => exact ⟨fun k => h' ((settleable_zero_iff ..).2 k), (settleable_zero_iff ..).1 h⟩
    | succ n => exact (h' (h₁ n Γ)).elim
  · exact iff_false_intro fun h => depth_eq_top_iff.1 h.1 1 (h₁ 0 Γ)

private theorem occurs_unresolved {Y : Type} (q : Fin 3 → Y) [DecidableEq Y] [Fintype Y] (h₀ : q 0 ≠ q 1)
    (h₂ : q 1 ≠ q 2) {c : Prop} (hc : (∃ y, (∃ m, q m = y) ∧ ¬ ∃ m, m ≠ 2 ∧ q m = y) ↔ c) :
    Occurs False False c True True ∧ Occurs False False c True False := by
  have hs : ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ := Set.subset_univ _
  have key (A : Set (Fin 3)) (h0 : 0 ∈ A) (h1 : 1 ∉ A) {e : Prop}
      (he : (depth (fun m y => q m = y) (fun i x : Fin 3 => decide (x = i)) A Set.univ = ⊤) ↔ e) :
      Occurs False False c True e := by
    have hd : Settleable (fun m y => q m = y) (fun i x : Fin 3 => decide (x = i)) A 1 {m | m ≠ 2} := by
      refine (settleable_succ_iff ..).2 (.inr ⟨0, h0, fun o => (settleable_zero_iff ..).2 ?_⟩)
      cases o
      · refine ⟨q 1, fun x hx => ?_⟩
        have := hx.1; have := hx.2; fin_cases x <;> simp_all
      · refine ⟨q 0, fun x hx => ?_⟩
        have := hx.2; fin_cases x <;> simp_all
    have hu : ¬ Settleable (fun m y => q m = y) (fun i x : Fin 3 => decide (x = i)) A 1 Set.univ := by
      intro h
      have hne {x y : Fin 3} {Γ : Set (Fin 3)} (hx : x ∈ Γ) (hy : y ∈ Γ) (h : q x ≠ q y) :
          Γ ∉ mentionSome fun m y => q m = y := fun ⟨_, k⟩ => h ((k x hx).trans (k y hy).symm)
      obtain h | ⟨i, hi, h⟩ := (settleable_succ_iff ..).1 h
      · exact hne trivial trivial h₀ h
      · have := (settleable_zero_iff ..).1 (h false)
        fin_cases i
        exacts [hne (x := 1) (y := 2) (by simp [cell]) (by simp [cell]) h₂ this, h1 hi,
          hne (x := 0) (y := 1) (by simp [cell]) (by simp [cell]) h₀ this]
    refine ⟨Fin 3, Y, Fin 3, Bool, fun m y => q m = y, fun i x => decide (x = i), A, Set.univ, {m | m ≠ 2},
      (isIssue_mentionSome_iff _).2 ⟨⟨q 0⟩, fun w => ⟨_, rfl⟩⟩, ⟨0, by simp⟩,
      ⟨hs, fun h => h (Set.mem_univ 2) rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact iff_false_intro fun h => h₀ ((h.2.choose_spec 0 (by simp)).trans (h.2.choose_spec 1 (by simp)).symm)
    · exact iff_false_intro fun h => h₀ ((h.mem.choose_spec 0 (by simp)).trans (h.mem.choose_spec 1 (by simp)).symm)
    · rw [exShrinks_iff _ hs, ← hc]; simp
    · exact iff_true_intro (depth_lt_depth_iff.2 ⟨1, hd, hu⟩)
    · rw [he]; exact and_iff_left ((depth_le_iff.2 hd).trans_lt (by simp))
  constructor
  · refine key {0} rfl (by simp) (iff_true_intro (depth_eq_top_iff.2 ?_))
    refine not_settleable_of_obstruction _ _ _ (Set.subset_univ {1, 2}) ⟨1, .inl rfl⟩ ?_ ?_
    · rintro _ rfl; decide
    · exact fun ⟨_, h⟩ => h₂ ((h 1 (by simp)).trans (h 2 (by simp)).symm)
  · refine key {0, 2} (by simp) (by simp) (iff_false_intro fun h => depth_eq_top_iff.1 h 2 ?_)
    refine ⟨.ask 0 fun b => if b then .done (q 0) else .ask 2 fun b => if b then .done (q 2) else .done (q 1), ?_, ?_⟩
    · refine ⟨.inl rfl, fun b => ?_⟩
      cases b
      exacts [⟨.inr rfl, fun b => by cases b <;> trivial⟩, trivial]
    · rintro (_ | _)
      · rintro (_ | _) x ⟨⟨-, h⟩, h'⟩ <;> fin_cases x <;> simp_all
      · rintro x ⟨-, h⟩; fin_cases x <;> simp_all

theorem occurs_iff (a b c d e : Prop) :
    Occurs a b c d e ↔ (a → b) ∧ (a → d) ∧ (e → d) ∧ (b → ¬ a → ¬ d) := by
  constructor
  · rintro ⟨X, Y, ι, O, R, t, A, Γ, Γ', -, -, -, ha, hb, -, hd, he⟩
    rw [← ha, ← hb, ← hd, ← he]
    exact ⟨Acq.upGrows, depth_lt_of_acq, fun h => h.1 ▸ h.2, not_depth_lt_of_upGrows⟩
  · intro h
    have hi {n k : ℕ} [NeZero n] [NeZero k] {R : Fin n → Fin k → Prop} (h : ∀ w, ∃ a, R w a) :
        IsIssue (mentionSome R) :=
      (isIssue_mentionSome_iff R).2 ⟨⟨0⟩, h⟩
    have hp {n : ℕ} {Γ Γ' : Set (Fin n)} (h : Γ' ⊆ Γ) (m) (hm : m ∈ Γ) (hm' : m ∉ Γ') : Γ' ⊂ Γ :=
      ⟨h, fun k => hm' (k hm)⟩
    have h₁ := occurs_of (hi (R := Idg) (by decide)) ⟨0, rfl⟩ (hp pattern_TTT.1 1 (by simp) (by simp))
      (iff_true_intro pattern_TTT.2.1) (iff_true_intro pattern_TTT.2.2.1) (iff_true_intro pattern_TTT.2.2.2)
    have h₂ := occurs_of isIssue_Tri ⟨0, by simp⟩ (hp pattern_TTF.1 2 trivial (by simp))
      (iff_true_intro pattern_TTF.2.1) (iff_true_intro pattern_TTF.2.2.1) (iff_false_intro pattern_TTF.2.2.2)
    have h₃ := occurs_of (hi (R := Rftt) (by decide)) ⟨1, rfl⟩ (hp pattern_FTT.1 0 trivial (by simp))
      (iff_false_intro pattern_FTT.2.1) (iff_true_intro pattern_FTT.2.2.1) (iff_true_intro pattern_FTT.2.2.2)
    have h₄ := occurs_of (hi (R := Rftf) (by decide)) ⟨1, rfl⟩ (hp pattern_FTF.1 0 trivial (by simp))
      (iff_false_intro pattern_FTF.2.1) (iff_true_intro pattern_FTF.2.2.1) (iff_false_intro pattern_FTF.2.2.2)
    have h₅ := occurs_of (hi (R := Idg) (by decide)) ⟨0, by simp⟩ (hp pattern_FFT.1 2 trivial (by simp))
      (iff_false_intro pattern_FFT.2.1) (iff_false_intro pattern_FFT.2.2.1) (iff_true_intro pattern_FFT.2.2.2)
    have h₆ := occurs_of (hi (R := Rtriv) (by decide)) ⟨0, rfl⟩ pattern_FFF.1
      (iff_false_intro pattern_FFF.2.1) (iff_false_intro pattern_FFF.2.2.1) (iff_false_intro pattern_FFF.2.2.2)
    have h₇ := occurs_unresolved (c := True) (id : Fin 3 → Fin 3) (by decide) (by decide) (by decide)
    have h₈ := occurs_unresolved (c := False) (fun x : Fin 3 => decide (x = 1)) (by decide) (by decide) (by decide)
    obtain rfl | rfl := Classical.propComplete a <;> obtain rfl | rfl := Classical.propComplete b <;>
      obtain rfl | rfl := Classical.propComplete c <;> obtain rfl | rfl := Classical.propComplete d <;>
      obtain rfl | rfl := Classical.propComplete e <;>
      first | (simp at h; done) | tauto

theorem acq_and_capacity_lost :
    let t : Bool → Bool × Bool → Bool := fun i x => if i then x.2 else x.1
    let Γ' := cell t Set.univ false true
    Acq (fun x y => x.1 = y) Set.univ Γ' ∧ ExShrinks (fun x y => x.1 = y) Set.univ Γ' ∧
      Settleable (fun x y => x.2 = y) t Set.univ 1 Set.univ ∧
      ∀ n, ¬ Settleable (fun x y => x.2 = y) t {false} n Γ' := by
  refine ⟨⟨fun ⟨y, h⟩ => ?_, true, fun _ h => h.2⟩,
    (exShrinks_iff _ (Set.subset_univ _)).2 ⟨false, ⟨(false, true), trivial, rfl⟩,
      fun ⟨_, h, h'⟩ => Bool.noConfusion (h.2.symm.trans h')⟩,
    ⟨.ask true .done, ⟨trivial, fun _ => trivial⟩, fun _ _ h => h.2⟩,
    not_settleable_of_obstruction _ _ _ subset_rfl ⟨(true, true), trivial, rfl⟩ ?_ fun ⟨y, h⟩ => ?_⟩
  · exact Bool.noConfusion ((h (true, true) trivial).trans (h (false, true) trivial).symm)
  · rintro _ rfl x hx x' hx'; exact hx.2.trans hx'.2.symm
  · exact Bool.noConfusion ((h (true, true) ⟨trivial, rfl⟩).trans (h (true, false) ⟨trivial, rfl⟩).symm)

end Cascade.Inquiry.Issues.ProgressPatterns
