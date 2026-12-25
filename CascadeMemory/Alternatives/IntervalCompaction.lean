import Cascade.Examples.Supplied
import CascadeMemory.FinHigraph.Descendants.Cyclic

/-!
# Listed organizations are not compacted by an interval

With one blob inside another, every organization places the bearers of the inner blob in the outer one.  An interval of
(key, bearer) entries forgets this.  For two organizations with the same nesting, a question determined over the pair
is open over every interval that contains their two tables for the question (`interval_forgets_nesting`).
-/

set_option autoImplicit false

namespace Cascade.Alternatives
open Cascade.Reference Cascade.Examples.Supplied

/-- Blob 1 is inside blob 0 and has the bearers `l`. -/
def nested (l : List ℕ) : Org := ⟨2, .mk' 2 [[1], []] [] [], fun x => if x = 1 then l else []⟩

/-- One description, of bearer 0. -/
def oneBearer : Input := ⟨1, [[some 0]], nested [], [], [], [], []⟩

/-- The question: if the bearer is in the inner blob, is it in the outer one? -/
def inwardOutward : Question := ⟨.tt, .or (.not (.constituent 1 (.d 0))) (.constituent 0 (.d 0))⟩

open Classical in
theorem inwardOutward_possible (A : Atoms) (a : Ans) : PossibleAnsA A oneBearer.toA inwardOutward a ↔
    a = if A.constituent 1 0 → A.constituent 0 0 then .yes else .no := by
  have key {W : World} (hW : AdmissibleA A Ione W) :
      answerOfA A Ione inwardOutward W = if A.constituent 1 0 → A.constituent 0 0 then .yes else .no := by
    rw [answer_tt rfl]
    congr 1
    simp only [inwardOutward, fsemA, Tm.eval, ref_Ione hW, Option.some.injEq, exists_eq_left', imp_iff_not_or]
  exact ⟨fun ⟨W, hW, h⟩ => h.symm.trans (key hW), fun h =>
    have hW := world_admissible rfl rfl [some 0] rfl (by decide); ⟨_, hW, (key hW).trans h.symm⟩⟩

/-- The table of `O` at the keys and bearers that `inwardOutward` reads. -/
def table (O : Org) : AtomTable :=
  Organization.Supplier.tabulate O (relevantKeys oneBearer.toA inwardOutward) oneBearer.toA.candBearers

theorem interval_forgets_nesting :
    (∀ O ∈ [nested [0], nested []], O.wellFormed = true) ∧
    semanticAnswerF oneBearer [nested [0], nested []] inwardOutward = .determined .yes ∧
    (∃ V : AtomInterval, ∀ O ∈ [nested [0], nested []], (table O).toAtoms ∈ V.family) ∧
    ∀ V : AtomInterval, (∀ O ∈ [nested [0], nested []], (table O).toAtoms ∈ V.family) →
      semanticAnswerOver V.family oneBearer.toA inwardOutward = .underdetermined ⟨true, true, false⟩ := by
  have entry (O : Org) (k : Key) (b : ℕ) : (table O).toAtoms.holds k b ↔ (k, b) ∈ (table O).entries :=
    Atoms.holds_ofHolds _ _ _
  have holds (l : List ℕ) (k : Key) (b : ℕ) := FinHigraph.Descendants.decider_decides (nested l) k b
  refine ⟨by decide, ?_, ⟨⟨2, [], [(.constituent 1, 0), (.constituent 0, 0)]⟩, ?_⟩, fun V hV => ?_⟩
  · rw [Organization.Supplier.alternatives_eq_over, verdictOver_of ⟨true, false, false⟩]; · rfl
    have h : ∀ O ∈ [nested [0], nested []], O.atoms.constituent 1 0 → O.atoms.constituent 0 0 := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨fun _ => (holds [0] (.constituent 0) 0).1 (by decide),
        fun h => absurd ((holds [] (.constituent 1) 0).2 h) (by decide)⟩
    intro a
    trans a = .yes
    · cases a <;> simp [Poss.has]
    · constructor
      · rintro rfl
        exact ⟨_, ⟨_, List.mem_cons_self, rfl⟩, (inwardOutward_possible _ _).2 (if_pos (h _ List.mem_cons_self)).symm⟩
      · rintro ⟨_, ⟨O, hO, rfl⟩, h'⟩
        exact ((inwardOutward_possible _ _).1 h').trans (if_pos (h O hO))
  · have sub : ∀ O ∈ [nested [0], nested []], ∀ e ∈ (table O).entries,
        e ∈ [(Key.constituent 1, 0), (.constituent 0, 0)] := by decide
    exact fun O hO => ⟨by simp, fun k b h => sub O hO _ ((entry _ _ _).1 h)⟩
  · have empty := hV (nested []) (by simp)
    have full := hV (nested [0]) (by simp)
    have inner : Atoms.ofHolds (fun k b => (k, b) ∈ V.known ∨ k = .constituent 1 ∧ b = 0) ∈ V.family := by
      refine ⟨fun e he => (Atoms.holds_ofHolds _ _ _).2 (.inl he), fun k b h => ?_⟩
      obtain h | ⟨rfl, rfl⟩ := (Atoms.holds_ofHolds _ _ _).1 h
      exacts [empty.2 _ _ (empty.1 _ h), full.2 _ _ ((entry _ _ _).2 (by decide))]
    have outer : (Key.constituent 0, 0) ∉ V.known := fun h =>
      absurd ((entry _ _ _).1 (empty.1 _ h)) (by decide)
    rw [verdictOver_of ⟨true, true, false⟩]; · rfl
    intro a
    cases a
    · simp only [Poss.has, true_iff]
      exact ⟨_, full, (inwardOutward_possible _ _).2
        (if_pos fun _ => (entry _ (.constituent 0) 0).2 (by decide)).symm⟩
    · simp only [Poss.has, true_iff]
      exact ⟨_, inner, (inwardOutward_possible _ _).2 (if_neg (by simp [Atoms.ofHolds, outer])).symm⟩
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨A, -, h⟩
      have := (inwardOutward_possible _ _).1 h
      split at this <;> cases this

end Cascade.Alternatives
