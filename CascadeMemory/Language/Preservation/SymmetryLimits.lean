import Cascade.Language.Locality
import Cascade.Language.Polarity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Bool

/-!
# Two limits of definability by symmetry

`Endomorphisms.exchanged_not_automorphic`: endomorphisms can carry two pairs to each other, so that no positive
existential formula separates them, while no automorphism does and a formula with inequality separates them.

`no_sentence_holds_false`: "`R` holds of this unnamed element" is an up-set of the polarity order on an interval of
interpretations, and no sentence is true at exactly the members in it.
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

namespace Endomorphisms

/-- The arrows `0 → 1`, `0 → 2`, `1 → 1`, `2 → 2`, `2 → 3`. -/
def arrows : Interp OddCycle.sig (Fin 4) :=
  ⟨fun _ => Set.univ, fun _ => none, fun _ es => es ∈ [[0, 1], [0, 2], [1, 1], [2, 2], [2, 3]]⟩

def hom (f : Fin 4 → Fin 4)
    (h : ∀ es ∈ ([[0, 1], [0, 2], [1, 1], [2, 2], [2, 3]] : List (List (Fin 4))),
      es.map f ∈ [[0, 1], [0, 2], [1, 1], [2, 2], [2, 3]]) : Hom arrows arrows :=
  ⟨f, fun _ _ _ => trivial, fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ => h⟩

/-- `x` has an arrow to something other than `x`. -/
def leaves : Formula OddCycle.sig := .ex 1 () (.and (.rel () [.var 0, .var 1]) (.not (.eq (.var 1) (.var 0))))

theorem exchanged_not_automorphic :
    (∃ f : Hom arrows arrows, f.toFun 0 = 0 ∧ f.toFun 2 = 1) ∧
      (∃ g : Hom arrows arrows, g.toFun 0 = 0 ∧ g.toFun 1 = 2) ∧
      sat arrows (update Assign.empty 0 (some 2)) leaves ∧ ¬ sat arrows (update Assign.empty 0 (some 1)) leaves ∧
      ¬ ∃ h : Iso arrows arrows, h.equiv 1 = 2 := by
  have h2 : sat arrows (update Assign.empty 0 (some 2)) leaves :=
    ⟨3, trivial, ⟨[2, 3], rfl, by simp [arrows]⟩, by simp [sat, Term.eval]⟩
  have h1 : ¬ sat arrows (update Assign.empty 0 (some 1)) leaves := by
    rintro ⟨y, -, ⟨es, hes, h⟩, hn⟩
    cases hes
    have : y = 1 := by
      change [1, y] ∈ [[0, 1], [0, 2], [1, 1], [2, 2], [2, 3]] at h; clear hn; revert y; decide
    exact hn ⟨1, by simp [Term.eval, this], by simp [Term.eval]⟩
  refine ⟨⟨hom ![0, 1, 1, 1] (by decide), rfl, rfl⟩, ⟨hom ![0, 2, 2, 3] (by decide), rfl, rfl⟩, h2, h1, ?_⟩
  rintro ⟨h, h12⟩
  refine h1 ((h.sat_iff leaves _).1 ?_)
  rwa [mapAssign_update, h12, mapAssign_empty]

end Endomorphisms

/-- Two unnamed elements, on each of which `R` is open. -/
def openPair : Set (Interp Ghost.sig Bool) :=
  interval ⟨fun _ => Set.univ, fun _ => none, fun _ _ => False⟩ (fun _ _ => False) fun _ es => es ∈ [[false], [true]]

theorem no_sentence_holds_false :
    (∀ I J : Interp Ghost.sig Bool, PolLE (fun _ => true) I J → I.holds () [false] → J.holds () [false]) ∧
      ¬ ∃ φ : Formula Ghost.sig, ∀ J ∈ openPair, (sat J Assign.empty φ ↔ J.holds () [false]) := by
  refine ⟨fun _ _ h => h.up () rfl _, fun ⟨φ, hφ⟩ => ?_⟩
  let K (b : Bool) : Interp Ghost.sig Bool := ⟨fun _ => Set.univ, fun _ => none, fun _ es => es = [b]⟩
  have hK b : K b ∈ openPair := ⟨rfl, rfl, fun _ _ => False.elim, by rintro _ _ rfl; cases b <;> simp⟩
  let flip : Iso (K false) (K true) := ⟨.boolNot, fun _ _ => Iff.rfl, fun _ => rfl, fun _ es => by
    show es.map _ = [true] ↔ es = [false]
    simp [List.map_eq_singleton_iff]⟩
  have := flip.sat_iff φ Assign.empty
  rw [mapAssign_empty, hφ _ (hK _), hφ _ (hK _)] at this
  simp [K] at this

end Cascade.Language
