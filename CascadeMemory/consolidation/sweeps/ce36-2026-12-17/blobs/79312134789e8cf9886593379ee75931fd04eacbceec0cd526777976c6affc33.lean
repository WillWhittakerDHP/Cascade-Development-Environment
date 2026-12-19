import Cascade.Sufficiency
import Organization.Lift
import Cascade.Standin.Candidates
import Cascade.Language.Identifications
import Inquiry.Revision
import Cascade.Assembly
import Mathlib.Logic.Function.Basic
open Cascade
namespace ReuseTrial
theorem recognizes_trial {M V : Type} {D : Set M} {α : M → V} {e : M → Prop} :
    Sufficiency.Recognizes D α e ↔ ∃ ē : V → Prop, ∀ m ∈ D, (e m ↔ ē (α m)) := by
  constructor
  · intro h
    let f : D → V := fun m => α m
    let g : D → Prop := fun m => e m
    have hf : Function.FactorsThrough g f := fun {a b} hab => propext (h a a.property b b.property hab)
    refine ⟨Function.extend f g (fun _ => False), ?_⟩
    intro m hm
    change g ⟨m, hm⟩ ↔ Function.extend f g (fun _ => False) (f ⟨m,hm⟩)
    rw [hf.extend_apply]
  · rintro ⟨ē, hē⟩ m hm m' hm' hα
    rw [hē m hm, hē m' hm', hα]
#print axioms recognizes_trial

theorem mixed_trial {M V : Type} {α : M → V} {e : M → Prop} {m m' : M}
    (hα : α m = α m') (he : e m) (hne : ¬ e m') :
    α '' {m} = α '' {m'} ∧ (Family.restrict {m} e).Nonempty ∧ Family.restrict {m'} e = ∅ := by
  refine ⟨by simp [hα], ⟨m, rfl, he⟩, ?_⟩
  change ({m'} : Set M) ∩ {x | e x} = ∅
  rw [Set.inter_comm]
  exact Set.inter_singleton_of_notMem hne
#print axioms mixed_trial

theorem matching_trial :
    Organization.Lift.Matching (fun _ _ : Bool => True) Set.univ Set.univ ∧
      ¬ Organization.Lift.RelBij (fun _ _ : Bool => True) Set.univ Set.univ := by
  refine ⟨⟨id, Function.bijective_id, fun _ => trivial⟩, fun ⟨h, _⟩ => ?_⟩
  obtain ⟨b, -, -, hu⟩ := h true trivial
  have e1 := hu true trivial trivial
  have e2 := hu false trivial trivial
  exact absurd (e1.trans e2.symm) (by decide)
#print axioms matching_trial

theorem witness_join_trial {n : ℕ} {F G : Set ((List (Fin n) × List Prep.GEdge) × World)}
    {S T : List (Fin n)} {ℓ : Nat} {t u : Standin.Witnesses n}
    (ht : Standin.WitnessSpec F S T ℓ t) (hu : Standin.WitnessSpec G S T ℓ u) :
    Standin.WitnessSpec (F ∪ G) S T ℓ (t.join u) := by
  exact Standin.witnessSpecBy_join (ans := Standin.answerAt S T ℓ) ht hu
#print axioms witness_join_trial

open Form Cascade.Language Cascade.Language.Completions in
theorem exists_image_trial {P : Pres} (hs : P.struct = true) {G H : Comp} (hH : P.Completes H)
    (h : P.IsoLeafEquiv G H) (hne : H.leaves ≠ []) {a : ℕ} (ha : a ∈ G.leaves) :
    ∃ b ∈ H.leaves, ∀ x, P.den G x a → P.den H x b := by
  cases ho : G.owner a with
  | none =>
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨b, hb, fun _ => den_of_owner (Or.inl ho)⟩
  | some o =>
    obtain ⟨b, hb, hdb⟩ := (h.2.2 o).1 ⟨a, ha, o, ho, P.self_mem_ups o⟩
    refine ⟨b, hb, fun x ⟨o', ho', hx⟩ => ?_⟩
    rw [ho] at ho'; cases ho'
    exact P.den_up hs hH hb hdb hx
#print axioms exists_image_trial

open Inquiry in
theorem append_answer_trial (I : Input) (M : List Law) (q : Question) (W : World)
    (hp : lawsBelow I.laws.length q.presup = true) (hb : lawsBelow I.laws.length q.body = true) :
    answerOf (appendLaws I M) q W = answerOf I q W := by
  classical
  unfold answerOf
  have e1 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.presup ↔ fsem I W I.laws [] q.presup := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hp
  have e2 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.body ↔ fsem I W I.laws [] q.body := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hb
  exact if_congr e1 (if_congr e2 rfl rfl) rfl
#print axioms append_answer_trial

theorem empty_join_trial :
    let Γ₁ : Set Bool := {true}
    let Γ₂ : Set Bool := {false}
    Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ Assembly.join Γ₁ Γ₂ (fun x y => x = y) = ∅ := by
  intro Γ₁ Γ₂
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  have hd : Disjoint Γ₁ Γ₂ := Set.disjoint_singleton.mpr (by decide)
  ext ⟨x,y⟩
  simp only [Assembly.join, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hy, rfl⟩
  exact Set.disjoint_left.mp hd hx hy
#print axioms empty_join_trial
end ReuseTrial

open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.recognizes_trial Cascade.Sufficiency.recognizes_iff_factor
#same_type ReuseTrial.mixed_trial Cascade.Sufficiency.same_image_different_survivors
#same_type ReuseTrial.matching_trial Organization.Lift.Bicover.matching_not_relBij
#same_type ReuseTrial.witness_join_trial Cascade.Standin.witnessSpec_join
#same_type ReuseTrial.exists_image_trial Cascade.Language.Completions.exists_image
#same_type ReuseTrial.append_answer_trial Inquiry.answerOf_appendLaws
#same_type ReuseTrial.empty_join_trial Cascade.Assembly.EmptyJoin.no_admissible
