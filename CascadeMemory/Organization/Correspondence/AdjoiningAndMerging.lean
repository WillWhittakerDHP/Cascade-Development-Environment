import CascadeMemory.Organization.Correspondence.AdjoinedWholeQuestions
import CascadeMemory.Organization.Correspondence.JoinTranslation

/-!
# Adjoining the union of two wholes and merging them

For wholes `U` and `V`, one may adjoin a whole with contents `U ∪ V`, or merge the two by a map that identifies
nothing else.  Positive existential questions about old participants, and about old wholes other than those merged,
have the same answers after either (`posEx_adjoin_iff_merge`).  Questions that name `U`, or that quantify over all
wholes, can separate the two (`separating_questions`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.AdjoinedWholeQuestions
open Cascade.Language Wholes JoinTranslation
open _root_.Organization.Language _root_.Organization.Incidence

theorem posEx_adjoin_iff_merge {M W W' : Type} (I : M → W → Prop) {f : W → W'} {U V : W} (hUV : f U = f V)
    (hf : ∀ u v, f u = f v → u = v ∨ (u = U ∨ u = V) ∧ (v = U ∨ v = V)) {φ : Formula incSig} (hφ : φ.PosEx)
    (ρ : ℕ → Option (M ⊕ {w // f w ≠ f U})) :
    sat (incInterp (adjoin I (fib I U ∪ fib I V))) (fun x => (ρ x).map (Sum.map id fun w => some w.1)) φ ↔
      sat (incInterp (push f I)) (fun x => (ρ x).map (Sum.map id fun w => f w.1)) φ := by
  classical
  let a : IncHom (adjoin I (fib I U ∪ fib I V)) (push f I) := ⟨id, fun w => w.elim (f U) f, by
    rintro m (_ | w) h
    · exact h.elim (fun h => ⟨U, rfl, h⟩) fun h => ⟨V, hUV.symm, h⟩
    · exact ⟨w, rfl, h⟩⟩
  let bw : W' → Option W := fun w' => if h : w' ≠ f U ∧ ∃ w, f w = w' then some h.2.choose else none
  have hbw : ∀ w, f w ≠ f U → bw (f w) = some w := by
    intro w hw
    have hc : f w ≠ f U ∧ ∃ v, f v = f w := ⟨hw, w, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos hc]
    rcases hf _ _ hc.2.choose_spec with e | ⟨-, rfl | rfl⟩
    exacts [congrArg some e, (hw rfl).elim, (hw hUV.symm).elim]
  let b : IncHom (push f I) (adjoin I (fib I U ∪ fib I V)) := ⟨id, bw, by
      rintro m _ ⟨w, rfl, h⟩
      by_cases hw : f w = f U
      · show adjoin I _ m (if h : _ then _ else _)
        rw [dif_neg fun h => h.1 hw]
        rcases hf _ _ hw with rfl | ⟨rfl | rfl, -⟩
        exacts [.inl h, .inl h, .inr h]
      · rw [hbw w hw]; exact h⟩
  constructor <;> intro h
  · convert a.toHom.sat_of_posEx φ _ hφ h using 1
    funext x; simp only [mapAssign]; rcases ρ x with _ | (m | w) <;> rfl
  · convert b.toHom.sat_of_posEx φ _ hφ h using 1
    funext x; simp only [mapAssign]; rcases ρ x with _ | (m | w)
    · rfl
    · rfl
    · exact congrArg (fun z => some (Sum.inr z)) (hbw w.1 w.2).symm

theorem separating_questions : let I : Bool → Bool → Prop := Eq
    let J := adjoin I (fib I false ∪ fib I true)
    let K := push (fun _ : Bool => ()) I
    (K true () ∧ ¬ J true (some false)) ∧ (∀ w, K false w → K true w) ∧ ¬ ∀ w, J false w → J true w :=
  ⟨⟨⟨true, rfl, rfl⟩, Bool.noConfusion⟩, fun _ _ => ⟨true, rfl, rfl⟩, fun h => Bool.noConfusion (h (some false) rfl)⟩

end Cascade.Organization.Correspondence.AdjoinedWholeQuestions
