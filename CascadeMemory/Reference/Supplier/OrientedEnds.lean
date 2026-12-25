import CascadeMemory.Reference.Supplier.ConstrainedIntervals

/-!
# Deciding an answer at one end of an interval of suppliers

Suppose that whether an answer is possible at a supplier rises with each open entry in a set `P` and falls with each
other one, inside a given interval.  Then the answer is possible over the interval iff it is possible at one table of
the family, the end with the known entries and the possible entries in `P`
(`AtomInterval.possibleAnsOver_iff_endTable`). The condition holds with `P` the entries whose key `pol` sends to `true`,
if `pol` orients the structural keys in the constraints of the input and in the condition of the answer
(`AtomInterval.OrientedBy.of_keyOriented`).  So a question each of whose three conditions is oriented needs three
evaluations, each at its own end.  For other questions the search over `AtomInterval.members` remains
(`AtomInterval.possibleAnsOver_iff_members`).
-/

set_option autoImplicit false

namespace Cascade.Reference.AtomInterval
open Language Language.Referential

variable {V : AtomInterval} {P : Key × ℕ → Bool} {I : InputA} {q : Cascade.Question} {a : Ans}

/-- Inside the interval, the answer stays possible when an entry in `P` is added and when an entry outside `P` is
removed. -/
def OrientedBy (V : AtomInterval) (P : Key × ℕ → Bool) (I : InputA) (q : Cascade.Question) (a : Ans) : Prop :=
  ∀ A ∈ V.family, ∀ A' ∈ V.family, ∀ e, (∀ e' ≠ e, A.holds e'.1 e'.2 ↔ A'.holds e'.1 e'.2) →
    (A'.holds e.1 e.2 ↔ P e = true) → PossibleAnsA A I q a → PossibleAnsA A' I q a

/-- The table with the known entries and the possible entries in `P`. -/
def endTable (V : AtomInterval) (P : Key × ℕ → Bool) : AtomTable := ⟨V.wholes, V.known ++ V.possible.filter P⟩

theorem endTable_mem (hV : V.Consistent) : (V.endTable P).toAtoms ∈ V.family := by
  refine ⟨fun e he => by simp [endTable, AtomTable.toAtoms, he], fun k b h => ?_⟩
  obtain h | h : (k, b) ∈ V.known ∨ (k, b) ∈ V.possible ∧ P (k, b) = true := by
    simpa [endTable, AtomTable.toAtoms] using h
  exacts [hV _ h, h.1]

theorem possibleAnsOver_iff_endTable (hV : V.Consistent) (h : V.OrientedBy P I q a) :
    PossibleAnsOver V.family I q a ↔ PossibleAnsA (V.endTable P).toAtoms I q a := by
  classical
  refine ⟨fun ⟨A, hA, ha⟩ => ?_, fun ha => ⟨_, endTable_mem hV, ha⟩⟩
  have hU := endTable_mem (P := P) hV
  set U := (V.endTable P).toAtoms
  -- move the open entries to the end one after another
  let mix (l : List (Key × ℕ)) : Atoms := .ofHolds fun k b => if (k, b) ∈ l then U.holds k b else A.holds k b
  have hmix (l) : mix l ∈ V.family := by
    refine ⟨fun e he => ?_, fun k b hb => ?_⟩
    · simp [mix, hU.1 e he, hA.1 e he]
    · simp only [mix, Atoms.holds_ofHolds] at hb
      split at hb
      exacts [hU.2 k b hb, hA.2 k b hb]
  have hopen {e} (he : e ∈ V.openEntries) : U.holds e.1 e.2 ↔ P e = true := by
    simp [openEntries] at he
    simp [U, endTable, AtomTable.toAtoms, he]
  have key (l) (hl : l ⊆ V.openEntries) : PossibleAnsA (mix l) I q a := by
    induction l with
    | nil => rwa [show mix [] = A from Atoms.ext_holds fun _ _ => by simp [mix]]
    | cons e l ih =>
      refine h _ (hmix l) _ (hmix _) e (fun e' he' => ?_) ?_ (ih fun _ h => hl (.tail _ h))
      · simp [mix, he']
      · simpa [mix] using hopen (hl (.head _))
  convert key _ (List.Subset.refl _) using 1
  refine Atoms.ext_holds fun k b => ?_
  have h1 := hA.1 (k, b); have h2 := hA.2 k b; have h3 := hU.1 (k, b); have h4 := hU.2 k b
  by_cases hk : (k, b) ∈ V.known <;> by_cases hp : (k, b) ∈ V.possible <;> simp_all [mix, openEntries]

theorem OrientedBy.of_keyOriented {pol : Key → Bool} (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) : V.OrientedBy (fun e => pol e.1) I q a := by
  intro A _ A' _ e hne he
  refine PossibleAnsA.of_occ fun φ hφ k => ?_
  have hφ : KeyOriented pol φ := by
    obtain rfl | ⟨c, hc, rfl⟩ := by simpa using hφ
    exacts [hq, hcons c hc]
  refine ⟨fun hk b hb => ?_, fun hk b hb => ?_⟩ <;> by_cases h : (k, b) = e
  · subst h; exact he.2 ((hφ k).1 hk)
  · exact (hne _ h).1 hb
  · subst h; simp [(hφ k).2 hk] at he; exact absurd hb he
  · exact (hne _ h).2 hb

end Cascade.Reference.AtomInterval
