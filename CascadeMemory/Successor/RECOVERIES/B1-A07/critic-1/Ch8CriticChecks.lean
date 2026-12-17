import Cascade.Answer.Readings

/-!
# B1-A07 critic-1: checks on the Chapter 8 records

Research Lean over Cascade 1.0.1 (not adopted). `Hits` and `InertExtension` are restated verbatim
from `b1a07-ch8` @ 86495bf6 (`RECOVERIES/B1-A07/ReadingFields.lean`, namespace `B1A07`) so this file
stands alone.

* `iInter_hits_eq_forced`: the intersection of all hitting sets of possible answers is exactly the
  forced set (the argued Neighbour of the fields-of-readings record), with no extra hypothesis.
* `iInter_relative_eq_forced`: the same for completion-relative fields, given `Nonempty Sig`;
  `iInter_relative_ne_forced_of_empty` shows that hypothesis is needed.
* `inert_changes_relative_and_field`: an `InertExtension` can change which readings are relative and
  the field of a reading relative in the smaller space. Inertness explains why invariance is
  stratum-insensitive, not the per-reading statement of `Form.Joint.JInput.stratum_insensitive`.
* `relative_factors_id`, `relative_factors_const_iff_fixed`: as sets of readings, "uniform through
  π ⊆ relative" is not strict for π = id, and "family-fixed ⊆ uniform" is not strict for a constant
  π: the kinds-of-reading reading of "each inclusion is strict" is also observation-dependent.
-/

namespace B1A07Critic
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

def Hits (S : Space X Sig A) (F : Set A) : Prop :=
  ∀ x, S.base x → ∃ σ, S.within x σ ∧ (S.cons x σ → S.ans x σ ∈ F)

theorem exists_bad_of_not_forced {S : Space X Sig A} {a : A} (hf : ¬ S.Forced a) :
    ∀ x, S.base x → ∃ σ, S.within x σ ∧ ¬ (S.cons x σ ∧ S.ans x σ = a) := by
  intro x hb
  by_contra hn
  push Not at hn
  exact hf ⟨x, hb, hn⟩

/-- **The intersection of all hitting sets of possible answers is the forced set.** -/
theorem iInter_hits_eq_forced (S : Space X Sig A) :
    (⋂ (F : Set A) (_ : F ⊆ {a | S.Possible a} ∧ Hits S F), F) = {a | S.Forced a} := by
  ext a
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hf
    have hH : Hits S ({b | S.Possible b} \ {a}) := by
      intro x hb
      obtain ⟨σ, hw, hn⟩ := exists_bad_of_not_forced hf x hb
      exact ⟨σ, hw, fun hc => ⟨⟨x, hb, σ, hw, hc, rfl⟩, fun he => hn ⟨hc, he⟩⟩⟩
    exact (h _ ⟨Set.diff_subset, hH⟩).2 rfl
  · rintro ⟨x, hb, hf⟩ F ⟨-, hH⟩
    obtain ⟨σ, hw, hi⟩ := hH x hb
    obtain ⟨hc, he⟩ := hf σ hw
    exact he ▸ hi hc

/-- **The intersection of the completion-relative fields is the forced set** (meanings exist). -/
theorem iInter_relative_eq_forced [Nonempty Sig] (S : Space X Sig A) :
    (⋂ (M : X → Sig) (_ : S.Relative M), S.field M) = {a | S.Forced a} := by
  classical
  ext a
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hf
    have hbad := exists_bad_of_not_forced hf
    let M : X → Sig := fun x =>
      if hb : S.base x then Classical.choose (hbad x hb) else Classical.arbitrary Sig
    have hM : S.Relative M := by
      intro x hb
      simp only [M, dif_pos hb]
      exact (Classical.choose_spec (hbad x hb)).1
    obtain ⟨x, hb, hc, he⟩ := S.field_mem_iff.mp (h M hM)
    have hs := (Classical.choose_spec (hbad x hb)).2
    simp only [M, dif_pos hb] at hc he
    exact hs ⟨hc, he⟩
  · intro hf M hM
    exact mem_of_forced hM hf

/-- No meanings, one member off the stratum: no readings at all, so the intersection is everything,
while nothing is forced. -/
def exNoSig : Space Unit Empty Unit where
  base := fun _ => False
  within := fun _ _ => True
  cons := fun _ _ => True
  ans := fun _ _ => ()

theorem iInter_relative_ne_forced_of_empty :
    (⋂ (M : Unit → Empty) (_ : exNoSig.Relative M), exNoSig.field M) ≠ {a | exNoSig.Forced a} := by
  intro h
  have h1 : () ∈ (⋂ (M : Unit → Empty) (_ : exNoSig.Relative M), exNoSig.field M) := by
    simp only [Set.mem_iInter]
    intro M; exact (M ()).elim
  rw [h] at h1
  obtain ⟨x, hb, -⟩ := h1
  exact hb

/-- `T` extends `S` by inert members (verbatim from `B1A07.InertExtension`). -/
structure InertExtension (S T : Space X Sig A) : Prop where
  within : T.within = S.within
  cons : T.cons = S.cons
  ans : T.ans = S.ans
  base_le : ∀ x, S.base x → T.base x
  inert : ∀ x, T.base x → ¬ S.base x → (∃ σ, S.within x σ) ∧ ∀ σ, S.within x σ → ¬ S.cons x σ

/-- Old stratum `{false}`; the new member `true` admits only the meaning `false` and fails the
constraints under it, but satisfies them under the out-of-contract meaning `true`. -/
def exInS : Space Bool Bool Bool where
  base := fun x => x = false
  within := fun x σ => x = false ∨ σ = false
  cons := fun x σ => x = false ∨ σ = true
  ans := fun x _ => x

def exInT : Space Bool Bool Bool := { exInS with base := fun _ => True }

/-- **Inertness preserves invariance but not the relative readings or their fields.** -/
theorem inert_changes_relative_and_field :
    InertExtension exInS exInT ∧ exInS.Relative (fun _ => true) ∧
      ¬ exInT.Relative (fun _ => true) ∧
      exInS.field (fun _ => true) ≠ exInT.field (fun _ => true) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ _ => trivial, fun x _ hx => ?_⟩, ?_, ?_, ?_⟩
  · have hx' : x = true := by simpa [exInS] using hx
    subst hx'
    refine ⟨⟨false, by simp [exInS]⟩, fun σ hσ hc => ?_⟩
    simp [exInS] at hσ hc
    rw [hσ] at hc; cases hc
  · intro x hx; exact Or.inl hx
  · intro h
    have := h true trivial
    simp [exInT, exInS] at this
  · intro h
    have ht : true ∈ exInT.field (fun _ => true) :=
      exInT.field_mem_iff.mpr ⟨true, trivial, Or.inr rfl, rfl⟩
    rw [← h] at ht
    obtain ⟨x, hb, -, he⟩ := exInS.field_mem_iff.mp ht
    simp only [exInS] at hb he
    rw [hb] at he; cases he

/-- Every reading is uniform through the identity: for π = id the relative uniform readings are
all the relative readings. -/
theorem relative_factors_id (M : X → Sig) : Factors id M := ⟨M, fun _ => rfl⟩

/-- Through a constant observation the relative uniform readings are exactly the family-fixed ones. -/
theorem relative_factors_const_iff_fixed (S : Space X Sig A) (M : X → Sig) :
    (S.Relative M ∧ Factors (fun _ : X => ()) M) ↔ ∃ σ, S.Fixed σ ∧ M = fun _ => σ := by
  constructor
  · rintro ⟨hM, g, hg⟩
    have e : M = fun _ => g () := funext hg
    exact ⟨g (), by rw [e] at hM; exact hM, e⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fixed_relative hσ, fixed_factors _ σ⟩

end B1A07Critic
