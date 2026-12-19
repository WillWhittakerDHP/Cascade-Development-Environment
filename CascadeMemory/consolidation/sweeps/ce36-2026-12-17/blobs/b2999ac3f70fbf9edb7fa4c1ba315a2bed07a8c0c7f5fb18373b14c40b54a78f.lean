import Inquiry.Evidence
import Cascade.DescriptionCount
import Organization.Lift
import Cascade.Assembly
import Combined.Semantics
import Cascade.Reference.Locality
open Cascade
namespace ReuseTrial2
open Inquiry Inquiry.Examples in
theorem semantic_trial {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : semanticAnswer I' q = semanticAnswer I q := by
  have hP : ∀ a, PossibleAns I' q a ↔ PossibleAns I q a := fun a => by
    unfold PossibleAns
    exact exists_congr fun W => and_congr (hA W) (by rw [hq W])
  have k := fun a => (hP a).trans (possSem_has I q a).symm
  unfold semanticAnswer
  congr 1
  cases h : possSem I q with
  | mk y n i =>
    apply Inquiry.Examples.possSem_eq
    · simpa [h, Poss.has] using k .yes
    · simpa [h, Poss.has] using k .no
    · simpa [h, Poss.has] using k .inapplicable
#print axioms semantic_trial

open Cascade.DescriptionCount in
theorem exact_functional_trial (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  cases x with
  | noAdmissible =>
    cases y with
    | noAdmissible => rfl
    | possible ks => exact absurd hy.1 hx
  | possible ks =>
    cases y with
    | noAdmissible => exact absurd hx.1 hy
    | possible ks' =>
      congr 1
      have nd : ks.Nodup := hx.2.2.1.imp (fun h => Nat.ne_of_lt h)
      have nd' : ks'.Nodup := hy.2.2.1.imp (fun h => Nat.ne_of_lt h)
      have perm : ks.Perm ks' := (List.perm_ext_iff_of_nodup nd nd').2
        (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))
      exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => (Nat.lt_asymm hab hba).elim)
        hx.2.2.1 hy.2.2.1 perm
#print axioms exact_functional_trial

open Organization.Lift Organization.Lift.UnmetWitnesses in
theorem same_witness_trial :
    let S' : Fin 4 → Fin 4 → Prop := fun x y => x = 1 ∧ y = 3
    Ex R U V ∧ Ex S' V W ∧ Ex (compVia R S' V) U W := by
  intro S'
  refine ⟨⟨0, rfl, 1, by simp [V], rfl, rfl⟩, ⟨1, by simp [V], 3, rfl, rfl, rfl⟩, ?_⟩
  apply ex_compVia_iff.mpr
  exact ⟨1, ⟨⟨0, rfl, rfl, rfl⟩, by simp [V]⟩, 3, rfl, rfl, rfl⟩
#print axioms same_witness_trial

open Cascade.Assembly in
theorem survivors_point_trial {X Y I : Type} [DecidableEq I] [DecidableEq Y]
    (xs : List X) (ys : List Y) (α : X → I) (β : Y → I)
    {r : Y} (hr : r ∈ ys) (x : X) :
    x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = r)) ↔ x ∈ xs ∧ α x = β r := by
  rw [survivors_mem_iff]
  simp only [jointList, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Cascade.Decomposition.mem_lprod, Bool.and_true]
  constructor
  · rintro ⟨⟨x',y⟩, ⟨⟨hx, hy⟩, h₁, h₂⟩, rfl⟩
    change y = r at h₂
    subst y
    exact ⟨hx, h₁⟩
  · rintro ⟨hx,he⟩
    exact ⟨(x,r), ⟨⟨hx,hr⟩, he,rfl⟩,rfl⟩
#print axioms survivors_point_trial

open Reduce Prep in
theorem ctx_trial {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {e e' : GEdge}
    (h : ctxEdge K e = some e') : e'.src = e.src ∧ e'.dst = e.dst ∧ (e'.gate.Holds W ↔ e.gate.Holds W) := by
  have he := Combined.ctxEdge_endpointPreserving K e e' h
  refine ⟨he.1, he.2, ?_⟩
  unfold ctxEdge at h
  split at h
  · cases h
  · rename_i hg
    injection h with h; subst h
    have := gEval3_sound hK e.gate true hg
    simp [Gate.Holds, this]
  · injection h with h; subst h
    exact Iff.rfl
#print axioms ctx_trial

open Inquiry Inquiry.Examples in
theorem accept_forgets_trial :
    (∀ W, Admissible (Inquiry.cond Ifree fanStill) W ↔ Admissible (Inquiry.cond Ifan fanStill) W) ∧
      Admissible Ifree (w1 true true false) ∧ ¬ Admissible Ifan (w1 true true false) := by
  refine ⟨fun W => ?_, adm_free _ _ _, fun h => fan_cons h (by simp [w1])⟩
  rw [admissible_cond_iff, admissible_cond_iff]
  have e : ∀ J : Input, J.nDesc = Ifree.nDesc → J.org = Ifree.org → J.laws = [] →
      (fsem J W J.laws [] fanStill ↔ fsem Ifree W [] [] fanStill) := by
    intro J hn ho hl; rw [hl]; exact fsem_congr Ifree J hn ho W [] [] fanStill
  rw [e Ifan rfl rfl rfl, e Ifree rfl rfl rfl]
  change (Admissible Ifree W ∧ fsem Ifree W [] [] fanStill) ↔
    Admissible (Inquiry.cond Ifree fanStill) W ∧ fsem Ifree W [] [] fanStill
  rw [admissible_cond_iff, e Ifree rfl rfl rfl, and_assoc, and_self]
#print axioms accept_forgets_trial

end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.semantic_trial Inquiry.semanticAnswer_congr
#same_type ReuseTrial2.exact_functional_trial Cascade.DescriptionCount.exact_functional
#same_type ReuseTrial2.same_witness_trial Organization.Lift.UnmetWitnesses.same_witness_control
#same_type ReuseTrial2.survivors_point_trial Cascade.Assembly.mem_survivors_point
#same_type ReuseTrial2.ctx_trial Reduce.ctxEdge_some
#same_type ReuseTrial2.accept_forgets_trial Inquiry.accept_forgets
