import CascadeMemory.Organization.CellScope.ClassesRead

/-!
# Records whose entries are yes, no, open or conflicting

A record says, under each observation condition and for each class and bearer, *yes*, *no*, nothing, or both.  A
question asked under a condition is `Listed` when its candidates are listed, its call-closed keys name class blobs,
and every entry it reads is a yes or a no.  Then every atom read is settled (`EntryRecord.Listed.settled`) and the
verdict is the same over every completion of the record (`EntryRecord.Listed.invariant`).  Otherwise
`EntryRecord.entriesRead` names the open entries and the conflicting ones separately (`EntryRecord.listed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- What a record says of one membership: `open` when it says nothing, `conflict` when it says both yes and no. -/
inductive Entry
  | yes | no | «open» | conflict
  deriving DecidableEq

/-- Perspectives, classes and listed bearers as in `Spec`, with an entry for each condition, class and bearer.
Different entries under different conditions are not a conflict. -/
structure EntryRecord (Ω : Type) where
  np : ℕ
  ks : List ℕ
  bs : List ℕ
  entry : Ω → ℕ → ℕ → Entry

namespace EntryRecord

variable {Ω : Type} (R : EntryRecord Ω) (ω : Ω) (I : Input) (q : Question)

/-- The classification under `ω` whose memberships are the entries *yes*. -/
def spec : Spec := ⟨R.np, R.ks, R.bs, fun k b => R.entry ω k b == .yes⟩

/-- The decided memberships under `ω`. -/
def Decided (k b : ℕ) : Prop := R.entry ω k b = .yes ∨ R.entry ω k b = .no

/-- The candidates are listed, the call-closed keys name class blobs, and every class read is decided at every
candidate. -/
def Listed : Prop :=
  (∀ b ∈ I.toA.candBearers, b ∈ R.bs) ∧ (∀ k ∈ relevantKeysC I.toA q, k.whole < (R.spec ω).classBlobBound) ∧
    ∀ j ∈ readClasses (R.spec ω) I q, ∀ b ∈ I.toA.candBearers, R.Decided ω j b

/-- The pairs of a class read and a candidate at which the entry is `e`. -/
def entriesRead (e : Entry) : Finset (ℕ × ℕ) :=
  (readClasses (R.spec ω) I q ×ˢ I.toA.candBearers.toFinset).filter fun x => R.entry ω x.1 x.2 = e

variable {R ω I q}

theorem listed_iff : R.Listed ω I q ↔
    (∀ b ∈ I.toA.candBearers, b ∈ R.bs) ∧ (∀ k ∈ relevantKeysC I.toA q, k.whole < (R.spec ω).classBlobBound) ∧
      R.entriesRead ω I q .open = ∅ ∧ R.entriesRead ω I q .conflict = ∅ := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [entriesRead, Finset.filter_eq_empty_iff, Finset.mem_product, List.mem_toFinset, Prod.forall, and_imp,
    ← forall_and, Decided]
  refine forall_congr' fun j => ⟨fun h b hj hb => ?_, fun h hj b hb => ?_⟩
  · rcases h hj b hb with h | h <;> simp [h]
  · have := h b hj hb
    cases e : R.entry ω j b <;> simp_all

theorem Listed.settled (h : R.Listed ω I q) {k : Key} (hk : k ∈ relevantKeysC I.toA q) {b : ℕ}
    (hb : b ∈ I.toA.candBearers) : Settled (R.Decided ω) (R.spec ω) k.whole b :=
  .inr ⟨h.1 b hb, .inr fun j hj =>
    h.2.2 j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj.1, k, hk, hj⟩) b hb⟩

theorem Listed.invariant (h : R.Listed ω I q) {S' : Spec} (hS : Completion (R.Decided ω) (R.spec ω) S') :
    semanticAnswer { I with org := (R.spec ω).org } q = semanticAnswer { I with org := S'.org } q :=
  completion_invariant hS I q fun k hk => ⟨h.2.1 k hk, fun _ hb => h.settled hk hb⟩

end EntryRecord

end Cascade.Organization.CellScope.Listing
