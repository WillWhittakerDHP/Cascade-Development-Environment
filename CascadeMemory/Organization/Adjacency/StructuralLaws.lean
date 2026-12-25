import Cascade.Alternatives
import CascadeMemory.Organization.Adjacency.Separation
import CascadeMemory.Reference.Locality.AtomMaps

/-!
# Adjacency laws written in the structural vocabulary

Let the laws of an input read only references and the organization: membership, components, edges and reach, but no
attribute and no existence (`Structural`).  Over every organization such a law and its negation get opposite determined
answers to the adjacency question (`structural_negation_opposite`).

Two inputs that agree on number of descriptions, organization and laws, and whose admissible interpretations realize the
same reference functions, have the same answer to every question in this vocabulary, whatever their reports and
constraints (`semanticAnswer_eq_of_structural`).  The references may be open, and there may be no admissible
interpretation.  Where there is one and the references are the same in all of them, the answer is also determined
(`semanticAnswer_structural`).

The inputs `mkI O φ` have no constraints, and neither the organization nor the law body affects their admissible
interpretations (`admissible_mkI_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Adjacency
open Cascade

/-- Formulas whose atoms read only the references and the organization: no attribute and no existence.  A call of a law
passes, whatever the body of the law. -/
def Structural : Fml → Bool
  | .not p => Structural p
  | .and p q | .or p q | .allQ p q | .someQ p q => Structural p && Structural q
  | .attrIs .. | .exists_ _ => false
  | _ => true

/-- `I` has an admissible interpretation, and in each of them the references are `ρ`. -/
def Refers (I : Input) (ρ : Nat → Option Nat) : Prop :=
  (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → W.ref = ρ

theorem fsem_structural (I : Input) {W W' : World} (h : W.ref = W'.ref) (L : List Law) (env : List Nat) (φ : Fml)
    (hL : ∀ l ∈ L, Structural l.body) (hφ : Structural φ) : fsem I W L env φ ↔ fsem I W' L env φ := by
  have s (φ : Fml) (h : Structural φ) : Reference.Atomwise (fun | .attrIs .. | .exists_ _ => False | _ => True) φ := by
    induction φ <;> simp_all [Reference.Atomwise, Structural]
  rw [_root_.Organization.Atoms.fsem_iff_fsemA, _root_.Organization.Atoms.fsem_iff_fsemA]
  refine Reference.fsemA_congr_atoms (D := Eq) (fun _ => rfl) (fun a ha hP env env' he _ _ => ?_) L env env φ
    (fun _ _ _ l hl => s _ (hL l hl)) (fun _ => rfl) (s _ hφ)
  cases a <;> simp_all [Reference.Atomic, Reference.fsemA]

variable {I J : Input} {q : Question} {ρ : Nat → Option Nat}

theorem semanticAnswer_structural (hL : ∀ l ∈ I.laws, Structural l.body) (hp : Structural q.presup)
    (hb : Structural q.body) (hI : Refers I ρ) {W : World} (hW : W.ref = ρ) :
    semanticAnswer I q = .determined (answerOf I q W) := by
  refine (semanticAnswer_determined_iff ..).2 ⟨hI.1, fun W' hW' => ?_⟩
  have h := (hI.2 W' hW').trans hW.symm
  rw [answerOf, answerOf, propext (fsem_structural I h _ _ _ hL hp), propext (fsem_structural I h _ _ _ hL hb)]

theorem semanticAnswer_eq_of_structural (hn : J.nDesc = I.nDesc) (ho : J.org = I.org) (hl : J.laws = I.laws)
    (hL : ∀ l ∈ I.laws, Structural l.body) (hp : Structural q.presup) (hb : Structural q.body)
    (h : ∀ ρ, (∃ W, Admissible J W ∧ W.ref = ρ) ↔ ∃ W, Admissible I W ∧ W.ref = ρ) :
    semanticAnswer J q = semanticAnswer I q := by
  have key : ∀ W W' : World, W.ref = W'.ref → answerOf J q W = answerOf I q W' := fun W W' e => by
    rw [answerOf, answerOf, hl, propext (fsem_congr I J hn ho ..), propext (fsem_congr I J hn ho W I.laws [] q.body),
      propext (fsem_structural I e _ _ _ hL hp), propext (fsem_structural I e _ _ _ hL hb)]
  have : ∀ a, PossibleAns J q a ↔ PossibleAns I q a := fun a =>
    ⟨fun ⟨W, hW, e⟩ => let ⟨W', h', r⟩ := (h _).1 ⟨W, hW, rfl⟩; ⟨W', h', by rw [← e, key W W' r.symm]⟩,
      fun ⟨W, hW, e⟩ => let ⟨W', h', r⟩ := (h _).2 ⟨W, hW, rfl⟩; ⟨W', h', by rw [← e, key W' W r]⟩⟩
  unfold semanticAnswer possSem
  congr 2 <;> exact decide_eq_decide.2 (this _)

theorem admissible_mkI_iff (O O' : Org) (φ ψ : Fml) (W : World) :
    Admissible (mkI O φ) W ↔ Admissible (mkI O' ψ) W :=
  ⟨fun h => ⟨h.dom, h.exist, by simp [mkI], h.rep⟩, fun h => ⟨h.dom, h.exist, by simp [mkI], h.rep⟩⟩

theorem refers_mkI (O : Org) (φ : Fml) : Refers (mkI O φ) W01.ref := by
  refine ⟨⟨W01, adm_W01 O φ⟩, fun W hW => funext fun d => ?_⟩
  have := hW.dom d
  rw [candOf_mkI] at this
  simp only [W01]
  split_ifs at this ⊢ <;> simpa using this

theorem structural_negation_opposite (O : Org) {φ : Fml} (h : Structural φ) :
    (semanticAnswer (mkI O φ) qAdj = .determined .yes ∧ semanticAnswer (mkI O (.not φ)) qAdj = .determined .no) ∨
      (semanticAnswer (mkI O φ) qAdj = .determined .no ∧ semanticAnswer (mkI O (.not φ)) qAdj = .determined .yes) := by
  rw [semanticAnswer_structural (by simpa [mkI]) rfl rfl (refers_mkI O φ) rfl,
    semanticAnswer_structural (by simpa [mkI]) rfl rfl (refers_mkI O (.not φ)) rfl,
    answer_eq, answer_eq, fsem, fsem_congr (mkI O φ) (mkI O (.not φ)) rfl rfl]
  split_ifs <;> simp

end Cascade.Organization.Adjacency
