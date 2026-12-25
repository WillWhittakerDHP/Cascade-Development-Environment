import Form.OpenGlue

/-!
# Recombination needs a naming of leaves and a sealed inside

`Cut.recomb_completes` glues the inside of one completion to the outside of another with the same interface value, for
a sealed cut and completions whose leaf names determine their sides.  Without either premise the glued completion can
fail to exist: one leaf name can stand on different sides in the two completions (`Unnamed.no_recombination`), and an
unsealed inside can keep a connection to an outside leaf when the other completion has no outside leaf at all
(`Unsealed.no_recombination`).  The second failure does not depend on how leaves are named.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open

namespace Unnamed

/-- Two open holders, `1` with a closed boundary, and nothing known. -/
def R : Pres := ⟨[1, 2], [], [1, 2], [1], [], [], [], []⟩

/-- `1` is inside, everything else outside. -/
def C : Cut R where
  side x := if x = 1 then .ins else .out
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

/-- Leaves `1` and `2`, owned by `1` and `2`. -/
def G : Comp := ⟨[1, 2], fun a => if a = 1 then some 1 else some 2, []⟩
/-- The same leaves with their owners exchanged. -/
def H : Comp := ⟨[1, 2], fun a => if a = 1 then some 2 else some 1, []⟩

theorem no_recombination : R.Completes G ∧ R.Completes H ∧ C.faceOf G = C.faceOf H ∧
    ¬ ∃ K, C.ins K = C.ins G ∧ C.out K = C.out H := by
  have noface : ∀ o, C.side o ≠ .face := fun o => by simp only [C]; split <;> decide
  refine ⟨(R.completesB_iff G).1 (by decide), (R.completesB_iff H).1 (by decide),
    Set.ext fun p => ⟨fun h => (noface _ h.2.2).elim, fun h => (noface _ h.2.2).elim⟩, ?_⟩
  rintro ⟨K, hi, ho⟩
  have i : 1 ∈ (C.ins K).leaves := hi ▸ (show C.InLeaf G 1 by decide)
  have o : 1 ∈ (C.out K).leaves := ho ▸ (show C.OutLeaf H 1 by decide)
  cases h : C.cls K 1 with
  | ins => exact o.2 h
  | out => exact i.2 h
  | face => obtain ⟨x, -, hx⟩ := C.owner_of_cls_face h; exact noface x hx

end Unnamed

namespace Unsealed

/-- A point `1` and an open holder `2` that may have no leaf, with no containment, no closed boundary and nothing
known. -/
def R : Pres := ⟨[1, 2], [], [2], [], [2], [], [], []⟩

/-- The point `1` is the inside; there is no interface. -/
def In (G : Comp) (a : ℕ) : Prop := G.owner a = some 1

instance (G : Comp) (a : ℕ) : Decidable (In G a) := inferInstanceAs (Decidable (_ = _))

/-- The inside is connected to the leaf `8` of `2`. -/
def G : Comp := ⟨[1, 8], fun a => if a = 1 then some 1 else some 2, [(1, 8)]⟩
/-- `2` has no leaf, and nothing is connected. -/
def H : Comp := ⟨[1], fun a => if a = 1 then some 1 else some 2, []⟩

theorem no_recombination : R.Completes G ∧ R.Completes H ∧ (∀ o ∈ R.refs, R.ups o = [o]) ∧
    (∀ a, (In G a ↔ a = 1) ∧ (In H a ↔ a = 1)) ∧
    (∃ e ∈ G.E, In G e.1 ∧ e.2 ≠ e.1) ∧ (∀ a ∈ H.leaves, In H a) ∧
    ¬ ∃ K, R.Completes K ∧ (∃ e ∈ K.E, In K e.1 ∧ e.2 ≠ e.1) ∧ ∀ a ∈ K.leaves, In K a := by
  refine ⟨(R.completesB_iff G).1 (by decide), (R.completesB_iff H).1 (by decide), by decide,
    fun a => by by_cases h : a = 1 <;> simp [In, G, H, h], by decide, by decide, ?_⟩
  rintro ⟨K, hK, ⟨e, he, h1, h2⟩, h⟩
  have m := hK.edges e he
  have p : R.isPoint 1 = true := by decide
  exact h2 (((hK.own _ m.2 1 (h _ m.2)).2 p).trans ((hK.own _ m.1 1 h1).2 p).symm)

end Unsealed
end Cascade.Form.OpenGlue
