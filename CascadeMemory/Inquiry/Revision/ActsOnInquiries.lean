import CascadeMemory.Inquiry.Revision.Acts

/-!
# The acts of an inquiry and their effect on its family

`Inquiry.perform` gives five acts on an inquiry.  Putting entries in force restricts the family by their contents
(`Inquiry.fam_enforce`).  Withdrawing entries takes out whatever rests on them, suspending entries does not, and both
can only enlarge the family (`Inquiry.fam_subset_withdraw`, `Inquiry.fam_subset_suspend`).  The family under any
statuses of objections and either policy is that of one suspension (`Inquiry.famObj_eq_suspend`), and enforcing
suspended entries that were active gives back the inquiry (`Inquiry.enforce_suspend`).  Enforcing withdrawn entries
that were active does so exactly when no other active entry rested on them (`Inquiry.enforce_withdraw_iff`).  Adding
candidates joins to the family those that fit the entries in force (`Inquiry.fam_addCandidates`).  Giving entries new
contents puts one condition in place of another on the family of the other entries (`Inquiry.fam_reread`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Inquiry

open Cascade.Family

variable {M Tok : Type}

/-- The entries `W` are given the contents `c`. -/
def reread (I : Inquiry M Tok) (W : Set Tok) (c : Tok → M → Prop) : Inquiry M Tok :=
  { I with content := fun t m => (t ∈ W → c t m) ∧ (t ∉ W → I.content t m) }

/-- The entries `T` are put in force as well. -/
def enforce (I : Inquiry M Tok) (T : Set Tok) : Inquiry M Tok := { I with active := I.active ∪ T }

/-- The entries `T` are out of force, and what rests on them is not. -/
def suspend (I : Inquiry M Tok) (T : Set Tok) : Inquiry M Tok := { I with active := I.active \ T }

/-- The acts on the candidates and the entries. -/
inductive Act (M Tok : Type)
  | enforce (T : Set Tok)
  | withdraw (W : Set Tok)
  | suspend (T : Set Tok)
  | reread (W : Set Tok) (c : Tok → M → Prop)
  | addCandidates (N : Set M)

def perform (I : Inquiry M Tok) : Act M Tok → Inquiry M Tok
  | .enforce T => I.enforce T
  | .withdraw W => I.withdraw W
  | .suspend T => I.suspend T
  | .reread W c => I.reread W c
  | .addCandidates N => { I with base := I.base ∪ N }

theorem fam_enforce (I : Inquiry M Tok) (T : Set Tok) :
    (I.enforce T).fam = restrict I.fam fun m => ∀ t ∈ T, I.content t m :=
  Set.ext fun _ => (and_congr_right fun _ => Set.forall_mem_union).trans and_assoc.symm

theorem fam_subset_withdraw (I : Inquiry M Tok) (W : Set Tok) : I.fam ⊆ (I.withdraw W).fam :=
  Support.fam_anti fun _ h => h.1

theorem fam_subset_suspend (I : Inquiry M Tok) (T : Set Tok) : I.fam ⊆ (I.suspend T).fam :=
  Support.fam_anti Set.diff_subset

theorem famObj_eq_suspend (I : Inquiry M Tok) (obj : Tok → Status) (skeptical : Bool) :
    famObj I obj skeptical = (I.suspend {t | ¬ keeps skeptical (obj t)}).fam := by
  simp only [famObj, fam, suspend, Set.diff_eq, Set.compl_ofPred, not_not]; rfl

theorem enforce_suspend (I : Inquiry M Tok) {T : Set Tok} (h : T ⊆ I.active) : (I.suspend T).enforce T = I := by
  simp only [enforce, suspend, Set.diff_union_of_subset h]

theorem fam_addCandidates (I : Inquiry M Tok) (N : Set M) :
    { I with base := I.base ∪ N }.fam = I.fam ∪ { I with base := N }.fam :=
  Set.ext fun _ => or_and_right

theorem enforce_withdraw_iff (I : Inquiry M Tok) (W : Set Tok) :
    (I.withdraw W).enforce (I.active ∩ W) = I ↔ ∀ t ∈ I.active, t ∉ W → ∀ s ∈ W, ¬ I.Depends t s := by
  have : (I.withdraw W).enforce (I.active ∩ W) = I ↔
      {t | t ∈ I.active ∧ ∀ s ∈ W, ¬ I.Depends t s} ∪ I.active ∩ W = I.active :=
    ⟨fun h => congrArg active h, fun h => by simp only [enforce, withdraw, h]⟩
  rw [this, Set.ext_iff]
  refine ⟨fun h t ht hW => ?_, fun h t => ⟨fun h => h.elim (·.1) (·.1), fun ht => ?_⟩⟩
  · exact ((h t).2 ht).elim (·.2) fun h => absurd h.2 hW
  · by_cases hW : t ∈ W
    exacts [.inr ⟨ht, hW⟩, .inl ⟨ht, h t ht hW⟩]

theorem fam_reread (I : Inquiry M Tok) (W : Set Tok) (c : Tok → M → Prop) :
    let others := (I.suspend W).fam
    I.fam = restrict others (fun m => ∀ t ∈ I.active ∩ W, I.content t m) ∧
      (I.reread W c).fam = restrict others (fun m => ∀ t ∈ I.active ∩ W, c t m) := by
  constructor <;> ext m <;>
    simp only [fam, Support.fam, reread, suspend, restrict, Set.mem_ofPred_eq, Set.mem_diff, Set.mem_inter_iff,
      and_assoc] <;>
    refine and_congr_right fun _ => ?_ <;> rw [← forall_and] <;> refine forall_congr' fun t => ?_ <;> tauto

end Cascade.Inquiry.Revision.Inquiry
