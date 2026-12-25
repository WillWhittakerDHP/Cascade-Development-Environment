import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.State.Observation.ResetWords

/-!
# When some word forgets the beginning

For letters that keep the state or reset it, a word forgets the beginning exactly when it contains a reset
(`ResetWords.determined_iff_reset`).  For letters that act by arbitrary maps on finitely many states, some word forgets
the beginning exactly when for every two beginnings some word leads them to one state (`exists_forgetting_word_iff`),
and then one does so within the cube of the number of states: merging one pair takes no more letters than there are
pairs, and every merging leaves fewer possible states.

The same holds when only the class of the state under a function `f` is wanted, at the end of the word and ever after,
with the fourth power for the cube (`exists_forgetting_class_iff`).  This is the case, without readings, of settling the
present lastingly by a fixed list of tests (`Model.exists_lasting_partIssue_length_le`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

open Inquiry.DisturbingTests.AdaptivePlans

variable {S A O : Type}

theorem exists_forgetting_class_iff [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  let M : Model S A Unit := ⟨fun _ _ => (), act⟩
  have hr (w : List A) (s s' : S) : M.run (preset w) s = M.run (preset w) s' := by
    induction w generalizing s s' with
    | nil => rfl
    | cons a w ih => exact congrArg (List.cons ()) (ih _ _)
  obtain ⟨w, hl, hw⟩ := Model.exists_lasting_partIssue_length_le (M := M) (f := f) Set.finite_univ
    (fun _ _ _ => trivial) fun s _ s' _ => (h s s').imp fun v hv _ => fut_iff_after.2 fun u => by
      simpa only [Model.final, after, List.foldl_append] using hv u
  refine ⟨w, ?_, fun s s' u => ?_⟩
  · rw [Set.encard_univ, ENat.card_eq_coe_natCard] at hl
    have : w.length ≤ Nat.card S * Nat.card S * (Nat.card S * Nat.card S) := by exact_mod_cast hl
    exact this.trans (by ring_nf; exact le_rfl)
  · rw [lasting_partIssue, Model.settlesPresent_partIssue_iff] at hw
    have := congrFun (hw s trivial s' trivial (hr w s s')) u
    simpa only [Model.asks_preset, Model.final, after, List.foldl_append] using this

private theorem exists_short_merging [Finite S] (act : A → S → S) {s s' : S}
    (h : ∃ w, after act w s = after act w s') :
    ∃ w : List A, w.length ≤ Nat.card S * Nat.card S ∧ after act w s = after act w s' := by
  classical
  have h' : ∃ n, ∃ w : List A, w.length = n ∧ after act w s = after act w s' := h.elim fun w hw => ⟨_, w, rfl, hw⟩
  obtain ⟨w, hl, hw⟩ := Nat.find_spec h'
  have hmin (u : List A) (hu : after act u s = after act u s') : w.length ≤ u.length :=
    hl ▸ Nat.find_min' h' ⟨u, rfl, hu⟩
  let g (i : Fin w.length) : S × S := (after act (w.take i) s, after act (w.take i) s')
  have key (i j : Fin w.length) (hij : i < j) : g i ≠ g j := by
    intro hg
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    simp only [g] at h1 h2
    have := hmin (w.take i ++ w.drop j) (by
      rw [after, after, List.foldl_append, List.foldl_append]
      change after act (w.drop j) (after act (w.take i) s) = after act (w.drop j) (after act (w.take i) s')
      rw [h1, h2, after, after, after, after, ← List.foldl_append, ← List.foldl_append, List.take_append_drop]
      exact hw)
    have hj := j.2
    have hij : (i : ℕ) < j := hij
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega
  have inj : Function.Injective g := fun i j hg => by
    rcases lt_trichotomy i j with h | h | h
    exacts [(key i j h hg).elim, h, (key j i h hg.symm).elim]
  refine ⟨w, ?_, hw⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective g inj

theorem exists_forgetting_word_iff [Finite S] (act : A → S → S) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  have key : ∀ (m : ℕ) (T : Set S), T.ncard ≤ m + 1 → ∃ w : List A,
      w.length ≤ m * (Nat.card S * Nat.card S) ∧ ∀ s ∈ T, ∀ s' ∈ T, after act w s = after act w s' := by
    intro m
    induction m with
    | zero => exact fun T hT => ⟨[], by simp, (Set.ncard_le_one (Set.toFinite T)).1 hT⟩
    | succ m ih =>
      intro T hT
      by_cases hs : ∀ s ∈ T, ∀ s' ∈ T, s = s'
      · exact ⟨[], by simp, hs⟩
      push Not at hs
      obtain ⟨s, hs, s', hs', hne⟩ := hs
      obtain ⟨v, hv, hm⟩ := exists_short_merging act (h s s')
      have hlt : (after act v '' T).ncard < T.ncard := lt_of_le_of_ne (Set.ncard_image_le (Set.toFinite T)) fun e =>
        hne ((Set.ncard_image_iff (Set.toFinite T)).1 e hs hs' hm)
      obtain ⟨w, hw, hT'⟩ := ih (after act v '' T) (by omega)
      refine ⟨v ++ w, ?_, fun a ha b hb => ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · rw [after, after, List.foldl_append, List.foldl_append]
        exact hT' _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨w, hw, hT⟩ := key (Nat.card S) Set.univ (by rw [Set.ncard_univ]; omega)
  exact ⟨w, hw.trans (le_of_eq (by rw [pow_succ, pow_two, mul_assoc])), fun s s' => hT s trivial s' trivial⟩

end Cascade.State.Observation.ResetWords
