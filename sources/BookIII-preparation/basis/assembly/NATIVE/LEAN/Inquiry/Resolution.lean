import Cascade.Relations
import Cascade.Listed
import Mathlib.Order.Setoid.Partition
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Inquiry.Resolution — questions as answer maps and as issues of resolving states

* A **total single-answer question** with an applicability condition is `q : W → Option A`
  (`none` = presupposition failure).  On the applicable situations its kernel partitions them
  (`applicable_partition`).  Presupposition failure is a different answer from `no`; coding it as
  `false` merges them (`presup_vs_false`), and partial applicability is its own outcome
  (`partial_presup`).
* An **issue** is the set of information states (`Set (Set W)`) that resolve it.  Partition
  questions are a special case (`partIssue`), and polar questions a special case of those
  (`polar_eq_partIssue`).  Over a finite set of situations, an issue is a partition issue exactly
  when its resolving states are closed under overlapping unions (`partition_iff_overlapClosed`).
  Representing a question by its resolving information states follows inquisitive semantics
  [I. Ciardelli, J. Groenendijk, F. Roelofsen, *Inquisitive Semantics*, Oxford University Press,
  2018]; the statements and proofs here are self-contained.
* **Mention-some** questions can have overlapping resolving states that no total answer map
  reproduces: on three situations with two witnesses (`mentionSome_not_partition`); the core's
  `which` questions can be of this kind, as on the input `IB` (`Inquiry.which_not_partition`).
* **Qualifications** `κ : W → Δ → Bool` parameterize *which candidates a question looks at*;
  applying `κ` as a filter on situations is a different policy and can change unrelated answers
  (`qualification_not_filter`).  Two qualifications can select
  overlapping candidate sets, which then form a cover and not a partition (the set-level fact:
  `qualifications_overlap`).
* **Core answers.**  The core's polar answers are exactly presupposition-carrying Boolean answers
  (`ansEquiv`, `ansOpt_answerOf`); the core's answer partition is the kernel of that map
  (`answerSetoid_eq_ker`), and polar questions are overlap-closed issues
  (`polar_overlapClosed`).
-/

namespace Inquiry.Resolution
open Cascade Cascade.Listed

variable {W A : Type}

/-! ## Total answers and partitions -/

/-- The answer kernel of a total question partitions the worlds. -/
theorem answer_partition (q : W → A) : Setoid.IsPartition (Setoid.ker q).classes :=
  Setoid.isPartition_classes _

/-- The applicable worlds of a question with presupposition. -/
def Applicable (q : W → Option A) : Type := {w : W // (q w).isSome}

def answerOn (q : W → Option A) (w : Applicable q) : A := (q w.1).get w.2

/-- On the applicable worlds, equal answers partition the worlds; inapplicable worlds are not
placed in any answer class. -/
theorem applicable_partition (q : W → Option A) :
    Setoid.IsPartition (Setoid.ker (answerOn q)).classes :=
  Setoid.isPartition_classes _

/-- Presupposition failure everywhere is a *determined* verdict distinct from a determined false
answer; a Bool coding that sends `none ↦ false` merges them. -/
theorem presup_vs_false :
    eval [()] (fun _ => (none : Option Bool)) = .determined none ∧
    eval [()] (fun _ => (some false : Option Bool)) = .determined (some false) ∧
    eval [()] (fun _ => (none : Option Bool).getD false) =
      eval [()] (fun _ => (some false : Option Bool).getD false) := by decide

/-- Partial applicability is its own outcome: some worlds answer, some fail the presupposition. -/
theorem partial_presup :
    eval [0, 1] (fun w : Fin 2 => if w = 0 then (none : Option Bool) else some true) =
      .underdetermined [none, some true] := by decide

/-! ## Issues -/

/-- An issue: the information states that resolve it. -/
abbrev Issue (W : Type) := Set (Set W)

def partIssue (f : W → A) : Issue W := {s | ∃ a, ∀ w ∈ s, f w = a}

def polar (p : Set W) : Issue W := {s | s ⊆ p ∨ s ⊆ pᶜ}

theorem polar_eq_partIssue (p : W → Bool) : polar {w | p w = true} = partIssue p := by
  ext s
  simp only [polar, partIssue, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact ⟨true, fun w hw => h hw⟩
    · exact ⟨false, fun w hw => by simpa using h hw⟩
  · rintro ⟨a, ha⟩
    cases a
    · exact Or.inr (fun w hw => by simp [ha w hw])
    · exact Or.inl (fun w hw => ha w hw)

/-- Closure property of every partition issue: overlapping resolving states merge. -/
def OverlapUnionClosed (I : Issue W) : Prop :=
  ∀ s t, s ∈ I → t ∈ I → (s ∩ t).Nonempty → s ∪ t ∈ I

theorem partIssue_overlapUnionClosed (f : W → A) : OverlapUnionClosed (partIssue f) := by
  rintro s t ⟨a, ha⟩ ⟨b, hb⟩ ⟨w, hws, hwt⟩
  have hab : a = b := (ha w hws).symm.trans (hb w hwt)
  subst hab
  exact ⟨a, fun v hv => hv.elim (ha v) (hb v)⟩

/-- Mention-some: a state resolves the issue if it establishes *some* witness. -/
def mentionSome {B : Type} (P : W → B → Prop) : Issue W := {s | ∃ b, ∀ w ∈ s, P w b}

/-- Three worlds, two candidate witnesses: world 0 has witness 0, world 1 both, world 2 witness 1. -/
def Pms (w : Fin 3) (b : Fin 2) : Prop := (w = 0 ∧ b = 0) ∨ w = 1 ∨ (w = 2 ∧ b = 1)

theorem mentionSome_not_overlapClosed : ¬ OverlapUnionClosed (mentionSome Pms) := by
  intro h
  have hs : ({0, 1} : Set (Fin 3)) ∈ mentionSome Pms :=
    ⟨0, by intro w hw; rcases hw with rfl | rfl <;> simp [Pms]⟩
  have ht : ({1, 2} : Set (Fin 3)) ∈ mentionSome Pms :=
    ⟨1, by intro w hw; rcases hw with rfl | rfl <;> simp [Pms]⟩
  obtain ⟨b, hb⟩ := h _ _ hs ht ⟨1, by simp, by simp⟩
  have h0 := hb 0 (by simp)
  have h2 := hb 2 (by simp)
  fin_cases b <;> simp [Pms] at h0 h2

/-- **A mention-some issue that is not a partition.**  On three situations with two witnesses
(`Pms`), no total single-answer question — for any answer type — has the mention-some issue as its
partition issue. -/
theorem mentionSome_not_partition :
    ¬ ∃ (A : Type) (f : Fin 3 → A), mentionSome Pms = partIssue f := by
  rintro ⟨A, f, h⟩
  exact mentionSome_not_overlapClosed (h ▸ partIssue_overlapUnionClosed f)

/-! ## Qualifications are question parameters, not world filters -/

variable {Δ : Type}

/-- A qualification picks, in each world, which candidates a question attends to. -/
abbrev Qual (W Δ : Type) := W → Δ → Bool

/-- Conditional reading for one candidate: "if `d` qualifies, then `P d`". -/
def ifQual (κ : Qual W Δ) (P : W → Δ → Bool) (d : Δ) (w : W) : Bool := !κ w d || P w d

/-- The *policy* of keeping only worlds where `d` qualifies. -/
def filterBy (κ : Qual W Δ) (d : Δ) (F : List W) : List W := F.filter (fun w => κ w d)

/-- Worlds: (does candidate 0 qualify, P of candidate 0, an unrelated fact). -/
abbrev QW := Bool × Bool × Bool
def κ0 : Qual QW (Fin 1) := fun w _ => w.1
def P0 : QW → Fin 1 → Bool := fun w _ => w.2.1
def Fq : List QW := [(true, true, true), (false, false, false)]

/-- **A qualification is not a filter.**  Asking with the qualification as a parameter leaves the
family intact; filtering by it changes the answer to an *unrelated* question. -/
theorem qualification_not_filter :
    eval Fq (ifQual κ0 P0 0) = .determined true ∧
    (∃ l, eval Fq (fun w => w.2.2) = .underdetermined l) ∧
    eval (filterBy κ0 0 Fq) (fun w => w.2.2) = .determined true := by
  refine ⟨by decide, ⟨[true, false], by decide⟩, by decide⟩

/-- **Qualifications overlap.**  Two qualifications (e.g. "in the organization", "in the labelled
system") give overlapping candidate sets: a cover, not a partition. -/
theorem qualifications_overlap :
    ¬ Setoid.IsPartition ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := by
  rintro ⟨-, h⟩
  obtain ⟨b, ⟨hb, h1⟩, huniq⟩ := h 1
  have e1 := huniq {0, 1} ⟨by simp, by simp⟩
  have e2 := huniq {1, 2} ⟨by simp, by simp⟩
  have : ({0, 1} : Set (Fin 3)) = {1, 2} := e1.trans e2.symm
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := this ▸ (by simp)
  simp at h0


variable {W : Type}

/-- A (covering, downward-closed) issue. -/
structure IsIssue (I : Issue W) : Prop where
  empty_mem : (∅ : Set W) ∈ I
  down : ∀ s t, t ⊆ s → s ∈ I → t ∈ I
  cover : ∀ w, ({w} : Set W) ∈ I

/-- In an overlap-closed issue over a finite type, the union of all resolving states through `w`
(together with `{w}`) still resolves. -/
theorem sUnion_through_mem [Finite W] {I : Issue W} (hI : IsIssue I)
    (hc : OverlapUnionClosed I) (w : W) :
    (⋃₀ {s | s ∈ I ∧ w ∈ s}) ∪ {w} ∈ I := by
  have key : ∀ S : Set (Set W), S.Finite → S ⊆ {s | s ∈ I ∧ w ∈ s} → (⋃₀ S) ∪ {w} ∈ I := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => intro _; simpa using hI.cover w
    | @insert t S' _ _ ih =>
      intro hsub
      have ht := hsub (Set.mem_insert t S')
      have h' := ih (fun x hx => hsub (Set.mem_insert_of_mem t hx))
      have hu := hc t ((⋃₀ S') ∪ {w}) ht.1 h' ⟨w, ht.2, Or.inr rfl⟩
      have : (⋃₀ insert t S') ∪ {w} = t ∪ ((⋃₀ S') ∪ {w}) := by
        rw [Set.sUnion_insert, Set.union_assoc]
      rw [this]; exact hu
  exact key _ (Set.toFinite _) (fun _ h => h)

/-- **Partition issues are exactly the overlap-closed issues.**  Over a finite set of situations,
an issue is the partition issue of some total answer map iff its resolving states are closed under
overlapping unions.  "A question is a partition" is a checkable property of its resolution
conditions. -/
theorem partition_iff_overlapClosed [Finite W] (I : Issue W) (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ OverlapUnionClosed I := by
  constructor
  · rintro ⟨f, rfl⟩; exact partIssue_overlapUnionClosed f
  · intro hc
    let A : W → Set W := fun w => (⋃₀ {s | s ∈ I ∧ w ∈ s}) ∪ {w}
    have hA : ∀ w, A w ∈ I := sUnion_through_mem hI hc
    have hwA : ∀ w, w ∈ A w := fun w => Or.inr rfl
    have hsub : ∀ w s, s ∈ I → w ∈ s → s ⊆ A w :=
      fun w s hs hw x hx => Or.inl ⟨s, ⟨hs, hw⟩, hx⟩
    have hle : ∀ v w s, s ∈ I → v ∈ s → w ∈ s → A v ⊆ A w := by
      intro v w s hs hv hw
      have hu := hc (A v) s (hA v) hs ⟨v, hwA v, hv⟩
      exact fun x hx => hsub w _ hu (Or.inr hw) (Or.inl hx)
    refine ⟨A, ?_⟩
    ext s
    constructor
    · intro hs
      by_cases hne : s.Nonempty
      · obtain ⟨w, hw⟩ := hne
        exact ⟨A w, fun v hv => Set.Subset.antisymm (hle v w s hs hv hw) (hle w v s hs hw hv)⟩
      · exact ⟨∅, fun v hv => absurd ⟨v, hv⟩ hne⟩
    · rintro ⟨a, ha⟩
      by_cases hne : s.Nonempty
      · obtain ⟨w, hw⟩ := hne
        refine hI.down _ s (fun v hv => ?_) (hA w)
        have : v ∈ A v := hwA v
        rw [ha v hv, ← ha w hw] at this; exact this
      · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact hI.empty_mem

/-! ## Core polar answers as presupposition-carrying Boolean answers -/

/-- Core polar answers as `Option Bool` (`none` = presupposition failure). -/
def ansOpt : Ans → Option Bool
  | .yes => some true
  | .no => some false
  | .inapplicable => none

def optAns : Option Bool → Ans
  | some true => .yes
  | some false => .no
  | none => .inapplicable

def ansEquiv : Ans ≃ Option Bool :=
  ⟨ansOpt, optAns, fun a => by cases a <;> rfl, fun o => by rcases o with _ | _ | _ <;> rfl⟩

open Classical in
theorem ansOpt_answerOf (I : Input) (q : Question) (W : World) :
    ansOpt (answerOf I q W) =
      if fsem I W I.laws [] q.presup then some (decide (fsem I W I.laws [] q.body)) else none := by
  unfold answerOf
  by_cases hp : fsem I W I.laws [] q.presup <;> by_cases hb : fsem I W I.laws [] q.body <;>
    simp [hp, hb, ansOpt]

/-- Presupposition failure and `no` are different answers; the `getD false` coding merges them. -/
theorem inapplicable_vs_no :
    Ans.inapplicable ≠ Ans.no ∧ ansOpt .inapplicable = none ∧ ansOpt .no = some false ∧
      (ansOpt .inapplicable).getD false = (ansOpt .no).getD false := by decide

/-- The core's answer partition is the kernel of the presupposition-carrying answer map. -/
theorem answerSetoid_eq_ker (I : Input) (q : Question) :
    answerSetoid I q = Setoid.ker (fun W : {W // Admissible I W} => ansOpt (answerOf I q W.1)) :=
  (ker_comp_injective (fun W : {W // Admissible I W} => answerOf I q W.1)
    ansEquiv.injective).symm

/-- Polar questions are partition issues, hence overlap-closed. -/
theorem polar_overlapClosed (I : Input) (q : Question) :
    OverlapUnionClosed (partIssue (fun W : {W // Admissible I W} => answerOf I q W.1)) :=
  partIssue_overlapUnionClosed _

end Inquiry.Resolution
