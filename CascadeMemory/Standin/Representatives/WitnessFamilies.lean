import Mathlib
import CascadeMemory.Representatives.Verdicts.Basic

open Cascade.Representatives (Poss)


/-!
# Witness families: greatest members, reuse, withdrawal and negation

`Same sat Qs A B` says that `A` and `B` have the same possible questions in the class `Qs`.  A witness family of `G` is
a subfamily with the same possible questions as `G` (`Witness`).

* A greatest element of the carrier witnesses every up-set question (`greatest_witness`), and still does after up-set
  evidence that leaves some member (`upset_evidence_carries_witness`).  After the down-set evidence of
  `Examples.CapExample` every witness family has at least two members (`Examples.CapExample.cap_witness_nontrivial`).
* The least size of a family serving every history lies between the largest and the sum of the least sizes for the
  single histories (`sup_fresh_le_reuse`, `reuse_le_sum_fresh`).
* If `W` serves a set of histories, its members in any one of them form a witness family there (`serves_witness`).  A
  witness family for a history need not be one once a premise is dropped
  (`Examples.WithdrawalExample.fresh_fails_after_withdrawal`).  Removing one of two sources of a premise leaves the
  evidence unchanged (`evidence_erase_of_two_sources`); removing both can change it
  (`Examples.TwoSourceCap.both_sources`, `Examples.TwoSourceCap.both_removed`).
* Strong and weak negation of a three-valued report keep the same members of a carrier iff the report is undetermined of
  none of them (`strong_eq_weak_iff`).  A witness family for one need not be one for the other
  (`Examples.NegationExample.not_weak_witness`).
-/

namespace Cascade.Standin.Representatives.WitnessFamilies

open Set

section Vocabulary
variable {M Q : Type*} (sat : M → Q → Prop) (Qs : Set Q)


/-- The two families give the same existence answers on the question class. -/
def Same (A B : Set M) : Prop := ∀ q ∈ Qs, Representatives.Poss sat A q ↔ Representatives.Poss sat B q

/-- `W` is a witness family for `G`: a subfamily with the same positive profile. -/
def Witness (G W : Set M) : Prop := W ⊆ G ∧ Same sat Qs W G

variable {sat Qs}

theorem Poss.mono {A B : Set M} (h : A ⊆ B) {q : Q} : Representatives.Poss sat A q → Representatives.Poss sat B q :=
  fun ⟨x, hx, hq⟩ => ⟨x, h hx, hq⟩

theorem witness_iff {G W : Set M} (hW : W ⊆ G) :
    Witness sat Qs G W ↔ ∀ q ∈ Qs, Representatives.Poss sat G q → Representatives.Poss sat W q := by
  constructor
  · rintro ⟨-, h⟩ q hq hp
    exact (h q hq).2 hp
  · intro h
    exact ⟨hW, fun q hq => ⟨Poss.mono hW, h q hq⟩⟩

theorem witness_of_between {G V W : Set M} (hV : Witness sat Qs G V) (hVW : V ⊆ W)
    (hWG : W ⊆ G) : Witness sat Qs G W :=
  (witness_iff hWG).2 fun q hq hp => Poss.mono hVW ((hV.2 q hq).2 hp)

end Vocabulary

/-! ## Greatest elements and up-set evidence -/

section Extremes
variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q}

theorem top_witness (r : M → M → Prop) (hup : ∀ q ∈ Qs, ∀ x y, r x y → sat x q → sat y q)
    {G : Set M} {t : M} (ht : t ∈ G) (hbound : ∀ x ∈ G, r x t) : Witness sat Qs G {t} := by
  refine (witness_iff (by simpa using ht)).2 ?_
  rintro q hq ⟨x, hx, hxq⟩
  exact ⟨t, rfl, hup q hq x t (hbound x hx) hxq⟩

theorem outside_bound_no (r : M → M → Prop) {q : Q}
    (hup : ∀ x y, r x y → sat x q → sat y q)
    {G : Set M} {t : M} (hbound : ∀ x ∈ G, r x t) (hno : ¬ sat t q) : ¬ Representatives.Poss sat G q := by
  rintro ⟨x, hx, hxq⟩
  exact hno (hup x t (hbound x hx) hxq)

variable [Preorder M]

theorem greatest_witness (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) {G : Set M} {t : M}
    (ht : IsGreatest G t) : Witness sat Qs G {t} :=
  top_witness (· ≤ ·) (fun q hq _ _ hxy hx => hup q hq hxy hx) ht.1 (fun _ hx => ht.2 hx)

theorem upset_evidence_keeps_top {G e : Set M} {t : M} (ht : IsGreatest G t)
    (he : IsUpperSet e) (hne : (G ∩ e).Nonempty) : t ∈ e := by
  obtain ⟨x, hxG, hxe⟩ := hne
  exact he (ht.2 hxG) hxe

theorem upset_evidence_carries_witness (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q})
    {G e : Set M} {t : M} (ht : IsGreatest G t) (he : IsUpperSet e) (hne : (G ∩ e).Nonempty) :
    Witness sat Qs (G ∩ e) {t} :=
  greatest_witness hup ⟨⟨ht.1, upset_evidence_keeps_top ht he hne⟩, fun _ hx => ht.2 hx.1⟩

end Extremes

/-! The nonempty subsets of `{0, 1}`, with the questions "contains `i`". -/
namespace Examples.CapExample

/-- Question `i`: "the set contains `i`". -/
def sat (x : Finset (Fin 2)) (i : Fin 2) : Prop := i ∈ x

def G : Set (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

/-- The cap: at most one element. -/
def cap : Set (Finset (Fin 2)) := {x | x.card ≤ 1}

theorem questions_upper : ∀ q ∈ (univ : Set (Fin 2)), IsUpperSet {x | sat x q} :=
  fun _ _ _ _ hab ha => hab ha

theorem top_greatest : IsGreatest CapExample.G {0, 1} := by
  refine ⟨by simp [CapExample.G], ?_⟩
  intro x hx
  simp only [CapExample.G, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem G_top_witness : Witness sat univ CapExample.G {{0, 1}} :=
  greatest_witness questions_upper top_greatest

theorem G_inter_cap : CapExample.G ∩ cap = {{0}, {1}} := by
  ext x
  simp only [CapExample.G, cap, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_setOf_eq]
  revert x
  decide

theorem cap_same_profile : Same sat univ (CapExample.G ∩ cap) CapExample.G := by
  rw [G_inter_cap]
  intro q _
  constructor
  · exact Poss.mono (by intro x hx; simp only [CapExample.G, mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
  · rintro -
    exact ⟨{q}, by fin_cases q <;> simp, by simp [sat]⟩

theorem top_not_in_cap : ({0, 1} : Finset (Fin 2)) ∉ cap := by
  simp only [cap, mem_setOf_eq]; decide

theorem cap_witness_nontrivial (W : Set (Finset (Fin 2))) (hW : Witness sat univ (CapExample.G ∩ cap) W) :
    W.Nontrivial := by
  have key : ∀ i : Fin 2, ({i} : Finset (Fin 2)) ∈ W := by
    intro i
    have hp : Representatives.Poss sat (CapExample.G ∩ cap) i := by
      rw [G_inter_cap]; exact ⟨{i}, by fin_cases i <;> simp, by simp [sat]⟩
    obtain ⟨x, hxW, hxi⟩ := (hW.2 i (mem_univ _)).2 hp
    have hx := hW.1 hxW
    rw [G_inter_cap] at hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    have : x = {i} := by
      rcases hx with rfl | rfl <;> simp only [sat, Finset.mem_singleton] at hxi <;> subst hxi <;> rfl
    exact this ▸ hxW
  exact ⟨{0}, key 0, {1}, key 1, by decide⟩

end Examples.CapExample

/-! ## Reusable and fresh witness families -/

section Reuse
open scoped Classical
variable {M Q ι : Type*} (sat : M → Q → Prop) (Qs : Set Q) (E : ι → Set M)

/-- `W ⊆ G` serves every history `E j`, `j ∈ J`: `W ∩ E j` has the profile of `G ∩ E j`. -/
def Serves (G : Finset M) (J : Finset ι) (W : Finset M) : Prop :=
  W ⊆ G ∧ ∀ j ∈ J, Same sat Qs ((↑W : Set M) ∩ E j) ((↑G : Set M) ∩ E j)

/-- Least size of a witness family of `G ∩ E j`. -/
noncomputable def fresh (G : Finset M) (j : ι) : ℕ :=
  sInf {n | ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧ V.card = n}

/-- Least size of a single subfamily serving every history in `J`. -/
noncomputable def reuse (G : Finset M) (J : Finset ι) : ℕ :=
  sInf {n | ∃ W : Finset M, Serves sat Qs E G J W ∧ W.card = n}

variable {sat Qs E}

theorem coe_filter_mem (W : Finset M) (S : Set M) :
    (↑(W.filter (· ∈ S)) : Set M) = ↑W ∩ S := by
  ext x; simp

theorem serves_witness {G W : Finset M} {J : Finset ι} (hW : Serves sat Qs E G J W)
    {j : ι} (hj : j ∈ J) : Witness sat Qs ((↑G : Set M) ∩ E j) ((↑W : Set M) ∩ E j) :=
  ⟨inter_subset_inter_left _ (by exact_mod_cast hW.1), hW.2 j hj⟩

theorem serves_iff {G W : Finset M} {J : Finset ι} (hW : W ⊆ G) :
    Serves sat Qs E G J W ↔
      ∀ j ∈ J, ∀ q ∈ Qs, (∃ x ∈ G, x ∈ E j ∧ sat x q) → ∃ x ∈ W, x ∈ E j ∧ sat x q := by
  have hsub : ∀ j, (↑W : Set M) ∩ E j ⊆ (↑G : Set M) ∩ E j :=
    fun j => inter_subset_inter_left _ (by exact_mod_cast hW)
  constructor
  · intro h j hj q hq ⟨x, hxG, hxE, hxq⟩
    obtain ⟨y, ⟨hyW, hyE⟩, hyq⟩ := (h.2 j hj q hq).2 ⟨x, ⟨hxG, hxE⟩, hxq⟩
    exact ⟨y, hyW, hyE, hyq⟩
  · intro h
    refine ⟨hW, fun j hj => ((witness_iff (hsub j)).2 ?_).2⟩
    rintro q hq ⟨x, ⟨hxG, hxE⟩, hxq⟩
    obtain ⟨y, hyW, hyE, hyq⟩ := h j hj q hq ⟨x, hxG, hxE, hxq⟩
    exact ⟨y, ⟨hyW, hyE⟩, hyq⟩

theorem fresh_nonempty (G : Finset M) (j : ι) :
    {n | ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧ V.card = n}.Nonempty :=
  ⟨_, G.filter (· ∈ E j), by rw [coe_filter_mem]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩, rfl⟩

theorem reuse_nonempty (G : Finset M) (J : Finset ι) :
    {n | ∃ W : Finset M, Serves sat Qs E G J W ∧ W.card = n}.Nonempty :=
  ⟨_, G, ⟨subset_rfl, fun _ _ _ _ => Iff.rfl⟩, rfl⟩

theorem fresh_le_reuse (G : Finset M) {J : Finset ι} {j : ι} (hj : j ∈ J) :
    fresh sat Qs E G j ≤ reuse sat Qs E G J := by
  obtain ⟨W, hW, hc⟩ := Nat.sInf_mem (reuse_nonempty (sat := sat) (Qs := Qs) (E := E) G J)
  calc fresh sat Qs E G j ≤ (W.filter (· ∈ E j)).card :=
        Nat.sInf_le ⟨_, by rw [coe_filter_mem]; exact serves_witness hW hj, rfl⟩
    _ ≤ W.card := Finset.card_filter_le _ _
    _ = reuse sat Qs E G J := hc

theorem sup_fresh_le_reuse (G : Finset M) (J : Finset ι) :
    J.sup (fresh sat Qs E G) ≤ reuse sat Qs E G J :=
  Finset.sup_le fun _ hj => fresh_le_reuse G hj

theorem reuse_le_sum_fresh (G : Finset M) (J : Finset ι) :
    reuse sat Qs E G J ≤ ∑ j ∈ J, fresh sat Qs E G j := by
  have hV : ∀ j, ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧
      V.card = fresh sat Qs E G j := fun j => Nat.sInf_mem (fresh_nonempty G j)
  choose V hV hc using hV
  have hVG : ∀ j, V j ⊆ G := fun j x hx => ((hV j).1 hx).1
  have hserve : Serves sat Qs E G J (J.biUnion V) := by
    refine ⟨Finset.biUnion_subset.2 fun j _ => hVG j, fun j hj => ?_⟩
    refine (witness_of_between (hV j) ?_ ?_).2
    · intro x hx
      exact ⟨Finset.mem_biUnion.2 ⟨j, hj, hx⟩, ((hV j).1 hx).2⟩
    · exact inter_subset_inter_left _ (by exact_mod_cast Finset.biUnion_subset.2 fun j _ => hVG j)
  calc reuse sat Qs E G J ≤ (J.biUnion V).card := Nat.sInf_le ⟨_, hserve, rfl⟩
    _ ≤ ∑ j ∈ J, (V j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ J, fresh sat Qs E G j := Finset.sum_congr rfl fun j _ => hc j

theorem fresh_le_one_of_trivial (htriv : ∀ x q, sat x q) (G : Finset M) (j : ι) :
    fresh sat Qs E G j ≤ 1 := by
  by_cases hne : ((↑G : Set M) ∩ E j).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hw : Witness sat Qs ((↑G : Set M) ∩ E j) ↑({x} : Finset M) := by
      refine (witness_iff (by simpa using hx)).2 fun q _ _ => ⟨x, by simp, htriv x q⟩
    calc fresh sat Qs E G j ≤ ({x} : Finset M).card := Nat.sInf_le ⟨_, hw, rfl⟩
      _ ≤ 1 := by simp
  · have hw : Witness sat Qs ((↑G : Set M) ∩ E j) ↑(∅ : Finset M) := by
      refine (witness_iff (by simp)).2 fun q _ ⟨x, hx, _⟩ => (hne ⟨x, hx⟩).elim
    calc fresh sat Qs E G j ≤ (∅ : Finset M).card := Nat.sInf_le ⟨_, hw, rfl⟩
      _ ≤ 1 := by simp

end Reuse

/-! ## Withdrawal -/

/-- The history asserting every premise in `S`. -/
def hist {M P : Type*} (prem : M → P → Prop) (S : Finset P) : Set M := {x | ∀ p ∈ S, prem x p}

/-! A witness family after the cap that is not one after the cap is withdrawn. -/
namespace Examples.WithdrawalExample

/-- Question `q`: the set contains all of `q`. -/
def sat (x q : Finset (Fin 2)) : Prop := q ⊆ x

open CapExample (G cap)

theorem fresh_after_cap : Witness sat univ (CapExample.G ∩ cap) {{0}, {1}} := by
  have h : CapExample.G ∩ cap = {{0}, {1}} := by
    ext x
    simp only [CapExample.G, cap, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_setOf_eq]
    revert x; decide
  rw [h]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem fresh_fails_after_withdrawal :
    ¬ Representatives.Poss sat ({{0}, {1}} : Set (Finset (Fin 2))) {0, 1} ∧
      Representatives.Poss sat CapExample.G {0, 1} := by
  refine ⟨?_, ⟨{0, 1}, by simp [CapExample.G], subset_rfl⟩⟩
  rintro ⟨x, hx, hq⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  revert hq; rcases hx with rfl | rfl <;> unfold sat <;> decide

end Examples.WithdrawalExample

/-! ### Premises with sources -/

section Sources
variable {M P Src : Type*} [DecidableEq P] [DecidableEq Src]

/-- Propositions with at least one remaining source. -/
def effective (L : List (P × Src)) : Set P := {p | ∃ s, (p, s) ∈ L}

/-- The effective evidence: the conjunction of the effective propositions. -/
def evidence (prem : M → P → Prop) (L : List (P × Src)) : Set M :=
  {x | ∀ p ∈ effective L, prem x p}

theorem effective_erase_of_two_sources {L : List (P × Src)} {p : P} {s₁ s₂ : Src}
    (h₂ : (p, s₂) ∈ L) (hne : s₁ ≠ s₂) : effective (L.erase (p, s₁)) = effective L := by
  ext q
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, List.mem_of_mem_erase hs⟩
  · rintro ⟨s, hs⟩
    by_cases h : (q, s) = (p, s₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨s₂, (List.mem_erase_of_ne (by simpa using hne.symm)).2 h₂⟩
    · exact ⟨s, (List.mem_erase_of_ne h).2 hs⟩

theorem evidence_erase_of_two_sources (prem : M → P → Prop) {L : List (P × Src)} {p : P}
    {s₁ s₂ : Src} (h₂ : (p, s₂) ∈ L) (hne : s₁ ≠ s₂) :
    evidence prem (L.erase (p, s₁)) = evidence prem L := by
  unfold evidence; rw [effective_erase_of_two_sources h₂ hne]

end Sources

/-! The cap asserted by two sources. -/
namespace Examples.TwoSourceCap

def prem (x : Finset (Fin 2)) (_ : Unit) : Prop := x.card ≤ 1

def L : List (Unit × Fin 2) := [((), 0), ((), 1)]

theorem both_sources : evidence prem L = {x | x.card ≤ 1} := by
  ext x; simp [evidence, effective, L, prem]

theorem both_removed : evidence prem ((L.erase ((), 0)).erase ((), 1)) = univ := by
  ext x; simp [evidence, effective, L]

end Examples.TwoSourceCap

/-! ## Negation readings -/

section Negation
variable {M : Type*}

/-- A three-valued report on members. -/
structure Report (M : Type*) where
  tr : Set M
  fa : Set M
  un : Set M
  disj_tf : Disjoint tr fa
  disj_tu : Disjoint tr un
  disj_fu : Disjoint fa un
  cover : tr ∪ fa ∪ un = univ

/-- Strong negation: keep members where the report is false. -/
def strongNeg (R : WitnessFamilies.Report M) (G : Set M) : Set M := G ∩ R.fa

/-- Weak negation: keep members where the report is not true. -/
def weakNeg (R : WitnessFamilies.Report M) (G : Set M) : Set M := G ∩ (R.fa ∪ R.un)

theorem weakNeg_eq_compl_tr (R : WitnessFamilies.Report M) (G : Set M) : weakNeg R G = G ∩ R.trᶜ := by
  ext x
  have hc : x ∈ R.tr ∪ R.fa ∪ R.un := R.cover ▸ mem_univ x
  have h1 : x ∈ R.tr → x ∉ R.fa := fun h => disjoint_left.1 R.disj_tf h
  have h2 : x ∈ R.tr → x ∉ R.un := fun h => disjoint_left.1 R.disj_tu h
  simp only [weakNeg, mem_inter_iff, mem_union, mem_compl_iff] at hc ⊢
  tauto

theorem strong_eq_weak_iff (R : WitnessFamilies.Report M) (G : Set M) :
    strongNeg R G = weakNeg R G ↔ G ∩ R.un = ∅ := by
  constructor
  · intro h
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hG hu
    have : x ∈ strongNeg R G := h ▸ ⟨hG, Or.inr hu⟩
    exact disjoint_left.1 R.disj_fu this.2 hu
  · intro h
    ext x
    simp only [strongNeg, weakNeg, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hG, hf⟩; exact ⟨hG, Or.inl hf⟩
    · rintro ⟨hG, hf | hu⟩
      · exact ⟨hG, hf⟩
      · have hx : x ∈ G ∩ R.un := ⟨hG, hu⟩
        rw [h] at hx
        exact hx.elim

end Negation

/-! The report of "at most one element", undetermined of the empty set. -/
namespace Examples.NegationExample

def R : WitnessFamilies.Report (Finset (Fin 2)) where
  tr := {x | x ≠ ∅ ∧ x.card ≤ 1}
  fa := {x | 2 ≤ x.card}
  un := {∅}
  disj_tf := disjoint_left.2 fun x h1 h2 => by simp only [mem_setOf_eq] at h1 h2; omega
  disj_tu := disjoint_left.2 fun x h1 h2 => by
    simp only [mem_setOf_eq, mem_singleton_iff] at h1 h2; exact h1.1 h2
  disj_fu := disjoint_left.2 fun x h1 h2 => by
    simp only [mem_setOf_eq, mem_singleton_iff] at h1 h2; subst h2; simp at h1
  cover := by
    ext x
    simp only [mem_union, mem_setOf_eq, mem_singleton_iff, mem_univ, iff_true]
    by_cases h : x = ∅
    · exact Or.inr h
    · by_cases hc : x.card ≤ 1
      · exact Or.inl (Or.inl ⟨h, hc⟩)
      · exact Or.inl (Or.inr (by omega))

/-- `none`: "the set is empty"; `some i`: "the set contains `i`". -/
def sat (x : Finset (Fin 2)) : Option (Fin 2) → Prop
  | none => x = ∅
  | some i => i ∈ x

def G : Set (Finset (Fin 2)) := univ

theorem strong_carrier : strongNeg R NegationExample.G = {{0, 1}} := by
  ext x
  simp only [strongNeg, R, NegationExample.G, mem_inter_iff, mem_univ, true_and, mem_setOf_eq, mem_singleton_iff]
  revert x; decide

theorem strong_witness : Witness sat univ (strongNeg R NegationExample.G) {{0, 1}} := by
  rw [strong_carrier]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem weak_wrong_verdict :
    ¬ Representatives.Poss sat ({{0, 1}} : Set (Finset (Fin 2))) none ∧
      Representatives.Poss sat (weakNeg R NegationExample.G) none := by
  refine ⟨?_, ⟨∅, ⟨mem_univ _, Or.inr rfl⟩, rfl⟩⟩
  rintro ⟨x, hx, hq⟩
  rw [mem_singleton_iff] at hx; subst hx
  exact absurd hq (by simp [sat])

theorem not_weak_witness : ¬ Witness sat univ (weakNeg R NegationExample.G) {{0, 1}} := fun h =>
  weak_wrong_verdict.1 ((h.2 none (mem_univ _)).2 weak_wrong_verdict.2)

theorem readings_differ : strongNeg R NegationExample.G ≠ weakNeg R NegationExample.G := by
  rw [Ne, strong_eq_weak_iff]
  intro h
  have : (∅ : Finset (Fin 2)) ∈ NegationExample.G ∩ R.un := ⟨mem_univ _, rfl⟩
  rw [h] at this; exact this

end Examples.NegationExample

end Cascade.Standin.Representatives.WitnessFamilies
