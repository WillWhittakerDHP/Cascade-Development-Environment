import COMMISSIONS.«B3-A10».histories.Revision

/-!
# B3-A10 · Withdrawal rebuilt on justifications (the repair the critique asked for)

Nothing here is adopted.  This module imports locked N-r2 (through `Revision`) and Mathlib.

The critique showed that `Revision.Inquiry.withdraw` filters an active set by a dependence relation.
It is union-distributive, so no dependence relation can represent a conclusion supported by one source
*or* another; it is destructive, so re-admission does not restore what rested on the readmitted entry;
and the objection semantics of `Revision` §4 ignored dependence.  The repair follows truth maintenance
(Doyle's JTMS; de Kleer's ATMS): keep a **persistent justification structure** and let the acts edit
only an **environment** of asserted entries.  A node is *in* when it is asserted or when every
antecedent of one of its justifications is in (`In`, the least fixed point).

* **Alternative support is expressible** (`Alt.alternative_support`): a conclusion justified by `0` or
  by `1` survives withdrawing either and falls when both go.
* **Acts are environment edits.**  Withdrawal is subtraction, admission is insertion; withdrawals
  compose by union (`withdraw_union`), re-admission restores everything (`readmit_restores`), and
  admitting one entry commutes with withdrawing others (`admit_withdraw_comm`).
* **Survival is still a Book I support question** (`exclusion_survives_iff_labels`): an exclusion survives a
  withdrawal exactly when one of its supports consists of nodes still derivable.  A node survives exactly
  when some sub-environment avoiding the withdrawn entries derives it (`in_diff_iff`): its ATMS label has
  an environment disjoint from the withdrawal.
* **Objection now shares withdrawal's dependence semantics** (`objection_is_withdrawal`): an objection
  status under a policy removes entries from the environment, and with them everything justified only
  through them (`Copy.upheld_objection_removes_copy`).
* **Copy against independent corroboration** keeps its verdict (`Copy.copy_vs_independent`), now with a
  copy as a *derived* node rather than a filtered one.

What the repair does not do.  Contents are still hard constraints, so independent agreement adds nothing
until something is withdrawn; the critic's `RecordsProbe.corroboration_changes_present_answer` shows that a
fault policy on sources makes corroboration matter at once.  Justifications are supplied, not derived from
shared witnesses.  Correction of a derived node's content by re-derivation is not modelled here.
-/

set_option autoImplicit false

namespace CascadeResearch.Revision.Labels

open Cascade.Answer Cascade.Family

variable {M Tok : Type}

/-- Entries with contents and a persistent justification structure: each node has a set of
justifications, each a set of antecedents. -/
structure JInquiry (M Tok : Type) where
  base : Set M
  content : Tok → M → Prop
  just : Tok → Set (Set Tok)

/-- A node is in under the environment `E` of asserted entries. -/
inductive In (J : JInquiry M Tok) (E : Set Tok) : Tok → Prop
  | asserted {t : Tok} : t ∈ E → In J E t
  | derived {t : Tok} {A : Set Tok} : A ∈ J.just t → (∀ s ∈ A, In J E s) → In J E t

/-- The admitted family under an environment. -/
def fam (J : JInquiry M Tok) (E : Set Tok) : Set M := Cascade.Support.fam J.base J.content {t | In J E t}

theorem in_mono {J : JInquiry M Tok} {E E' : Set Tok} (h : E ⊆ E') {t : Tok} (ht : In J E t) :
    In J E' t := by
  induction ht with
  | asserted hm => exact In.asserted (h hm)
  | derived hA _ ih => exact In.derived hA ih

theorem fam_anti_env (J : JInquiry M Tok) {E E' : Set Tok} (h : E ⊆ E') : fam J E' ⊆ fam J E :=
  Cascade.Support.fam_anti fun _ ht => in_mono h ht

/-- Withdrawals compose by union. -/
theorem withdraw_union (E W W' : Set Tok) : E \ (W ∪ W') = (E \ W) \ W' := by
  ext u; simp only [Set.mem_diff, Set.mem_union]; tauto

/-- **Re-admission restores.** -/
theorem readmit_restores {E : Set Tok} {t : Tok} (ht : t ∈ E) : insert t (E \ {t}) = E := by
  ext u; simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hu, -⟩)
    · exact ht
    · exact hu
  · intro hu; by_cases h : u = t
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩

/-- **Admitting one entry commutes with withdrawing others.** -/
theorem admit_withdraw_comm (E W : Set Tok) {t : Tok} (ht : t ∉ W) :
    insert t E \ W = insert t (E \ W) := by
  ext u; simp only [Set.mem_diff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | hu, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hu, hw⟩
  · rintro (rfl | ⟨hu, hw⟩)
    · exact ⟨Or.inl rfl, ht⟩
    · exact ⟨Or.inr hu, hw⟩

/-- **A node survives a withdrawal exactly when some environment avoiding it derives the node** (an
environment of its ATMS label is disjoint from the withdrawal). -/
theorem in_diff_iff (J : JInquiry M Tok) (E W : Set Tok) (t : Tok) :
    In J (E \ W) t ↔ ∃ E' ⊆ E, Disjoint E' W ∧ In J E' t := by
  constructor
  · intro h; exact ⟨E \ W, fun u hu => hu.1, Set.disjoint_left.2 fun u hu hw => hu.2 hw, h⟩
  · rintro ⟨E', hE', hd, h⟩
    exact in_mono (fun u hu => (⟨hE' hu, Set.disjoint_left.1 hd hu⟩ : u ∈ E \ W)) h

/-- **Survival of an exclusion is a Book I support question.**  With the nodes in under `E` forming a
finite catalogue, an exclusion survives withdrawing `W` exactly when one of its supports consists of
nodes still in. -/
theorem exclusion_survives_iff_labels {A : Type} [DecidableEq Tok] (J : JInquiry M Tok) (E : Set Tok)
    (C : Finset Tok) (hC : {t | In J E t} = ↑C) (q : M → A) (X : Set A) (W : Set Tok) :
    Cascade.Support.Excludes J.base J.content q X {t | In J (E \ W) t} ↔
      ∃ S, Cascade.Support.IsSupport J.base J.content q X ↑C S ∧ ∀ s ∈ S, In J (E \ W) s := by
  classical
  have e : {t | In J (E \ W) t} = ↑(C.filter fun t => In J (E \ W) t) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have : t ∈ {t | In J E t} := in_mono (E := E \ W) (fun u hu => hu.1) h
      rw [hC] at this; exact_mod_cast this
    · exact fun h => h.2
  rw [e, Cascade.Support.recorded_iff_support C _ (Finset.filter_subset _ _)]
  constructor
  · rintro ⟨S, hS, hSR⟩
    exact ⟨S, hS, fun s hs => (Finset.mem_filter.1 (hSR hs)).2⟩
  · rintro ⟨S, hS, hav⟩
    exact ⟨S, hS, fun s hs => Finset.mem_filter.2 ⟨by exact_mod_cast hS.1 hs, hav s hs⟩⟩

/-! ## Objection shares withdrawal's semantics -/

/-- The environment left by objections under a policy. -/
def envObj (E : Set Tok) (obj : Tok → Status) (skeptical : Bool) : Set Tok :=
  {t | t ∈ E ∧ keeps skeptical (obj t)}

/-- **An objection under a policy is the withdrawal of the entries the policy does not keep.** -/
theorem objection_is_withdrawal (E : Set Tok) (obj : Tok → Status) (skeptical : Bool) :
    envObj E obj skeptical = E \ {t | ¬ keeps skeptical (obj t)} := by
  ext t; simp [envObj]

/-! ## Worked examples -/

namespace Alt

/-- Two sources `0`, `1`; a conclusion `2` justified by either. -/
def J : JInquiry Bool (Fin 3) :=
  ⟨Set.univ, fun t m => t = 2 → m = true, fun t => if t = 2 then {{0}, {1}} else ∅⟩

theorem in_two_iff (E : Set (Fin 3)) (h2 : (2 : Fin 3) ∉ E) : In J E 2 ↔ (0 ∈ E ∨ 1 ∈ E) := by
  have base : ∀ s : Fin 3, s ≠ 2 → (In J E s ↔ s ∈ E) := by
    intro s hs
    constructor
    · intro h
      cases h with
      | asserted hm => exact hm
      | derived hA _ => simp [J, hs] at hA
    · exact In.asserted
  constructor
  · intro h
    cases h with
    | asserted hm => exact absurd hm h2
    | derived hA hall =>
      simp only [J, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl
      · exact Or.inl ((base 0 (by decide)).1 (hall 0 rfl))
      · exact Or.inr ((base 1 (by decide)).1 (hall 1 rfl))
  · rintro (h | h)
    · exact In.derived (A := {0}) (by simp [J]) fun s hs => by rw [Set.mem_singleton_iff] at hs; subst hs; exact In.asserted h
    · exact In.derived (A := {1}) (by simp [J]) fun s hs => by rw [Set.mem_singleton_iff] at hs; subst hs; exact In.asserted h

/-- **Alternative support.**  With both sources asserted, the conclusion survives withdrawing either one
and falls when both are withdrawn — which no dependence filter can express (critic's
`RevisionProbe.no_rests_for_alternative_support`). -/
theorem alternative_support :
    In J ({0, 1} \ {0}) 2 ∧ In J ({0, 1} \ {1}) 2 ∧ ¬ In J ({0, 1} \ {0, 1}) 2 := by
  refine ⟨(in_two_iff _ (by simp)).2 (Or.inr (by simp)), (in_two_iff _ (by simp)).2 (Or.inl (by simp)), ?_⟩
  rw [in_two_iff _ (by simp)]; simp

end Alt

namespace Copy

/-- Entry `0` says "it leaks"; `1` says the same.  As a copy, `1` is a derived node justified by `0`; as an
independent report it is asserted. -/
def copyJ : JInquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun t => if t = 1 then {{0}} else ∅⟩
def indepJ : JInquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun _ => ∅⟩

theorem in_copy_iff (E : Set (Fin 2)) (t : Fin 2) : In copyJ E t ↔ t ∈ E ∨ (t = 1 ∧ (0 : Fin 2) ∈ E) := by
  constructor
  · intro h
    induction h with
    | asserted hm => exact Or.inl hm
    | @derived t A hA _ ih =>
      by_cases ht : t = 1
      · subst ht
        simp only [copyJ, if_true, Set.mem_singleton_iff] at hA
        subst hA
        rcases ih 0 rfl with h | ⟨h, -⟩
        · exact Or.inr ⟨rfl, h⟩
        · exact absurd h (by decide)
      · simp [copyJ, ht] at hA
  · rintro (h | ⟨rfl, h⟩)
    · exact In.asserted h
    · exact In.derived (A := {0}) (by simp [copyJ]) fun s hs => by
        rw [Set.mem_singleton_iff] at hs; subst hs; exact In.asserted h

theorem in_indep_iff (E : Set (Fin 2)) (t : Fin 2) : In indepJ E t ↔ t ∈ E := by
  constructor
  · intro h; cases h with
    | asserted hm => exact hm
    | derived hA _ => simp [indepJ] at hA
  · exact In.asserted

/-- **Copy against independent corroboration**, with the copy as a derived node: before withdrawal both
determine "it leaks"; withdrawing `0` reopens the copy inquiry and not the independent one. -/
theorem copy_vs_independent :
    fam copyJ {0} = {true} ∧ fam indepJ {0, 1} = {true} ∧
      fam copyJ ({0} \ {0}) = Set.univ ∧ fam indepJ ({0, 1} \ {0}) = {true} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m <;>
    simp only [fam, Cascade.Support.fam, copyJ, indepJ, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
  · constructor
    · intro h; exact h 0 (In.asserted rfl)
    · rintro rfl _ _; rfl
  · constructor
    · intro h; exact h 0 (In.asserted (by simp))
    · rintro rfl _ _; rfl
  · simp only [iff_true]
    intro p hp
    exfalso
    have := (in_copy_iff ({0} \ {0}) p).1 hp
    simp at this
  · constructor
    · intro h; exact h 1 ((in_indep_iff _ _).2 (by simp))
    · rintro rfl _ _; rfl

/-- **An upheld objection against the original removes its copy**, exactly as withdrawal does. -/
theorem upheld_objection_removes_copy :
    fam copyJ (envObj {0} (fun t => if t = 0 then .upheld else .none) true) = Set.univ := by
  rw [objection_is_withdrawal]
  have : ({0} : Set (Fin 2)) \ {t | ¬ keeps true (if t = 0 then Status.upheld else Status.none)} =
      {0} \ {0} := by
    ext t; by_cases h : t = 0 <;> simp [h, keeps]
  rw [this]
  exact copy_vs_independent.2.2.1

/-- **Re-admission restores the copy.** -/
theorem readmit_restores_copy : fam copyJ (insert 0 ({0} \ {0})) = fam copyJ {0} := by
  rw [readmit_restores (Set.mem_singleton 0)]

end Copy

end CascadeResearch.Revision.Labels
