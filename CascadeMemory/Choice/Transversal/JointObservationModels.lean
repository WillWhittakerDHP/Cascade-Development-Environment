import CascadeMemory.Choice.Transversal.Redescription
import CascadeMemory.Choice.Describability.AgreeSets

/-!
# Modelling a joint observation by undisturbed tests or by an order of reading

A joint observation reports on each set of tests as a whole.  It can be replaced by ordinary tests on the situations
paired with a state of the instrument, one for each original test, so that every set of tests stays sufficient for the
same downward-closed issues on the family, exactly when on the family it is constant for the empty set and gets finer as
the set grows (`exists_tests_of_refines`, `refines_of_tests`).  One state of the instrument for each set of tests is
then enough.  For `onlyTogether`, on two tests, two states are enough and one is not (`onlyTogether_two_states`).
For `jam`, which reads the state by either of two tests alone and nothing by both together, one test suffices and both
do not (`jam_not_monotone`), and no instrument has such tests (`jam_no_tests`).

Given an order of reading for each set of tests, a joint observation is what reading in that order reports, over some
larger space of states, exactly when it is constant wherever the order is empty and gets finer along prefixes
(`exists_readSeq_iff`).

One order suffices whenever another does, for every downward-closed issue, exactly when its record determines the
other's (`forall_seqSufficient_imp_iff`).  The sets of tests that suffice in some order need not be the transversals of
any family of sets of breaking tests (`some_order_not_describable`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Redescription

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal ExactConverses Describability
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (after)

variable {X ι O P : Type}

theorem refines_of_tests {E : Type} {tJ : Set ι → X → P} {Γ : Set X} {t : ι → X × E → O}
    (h : ∀ (J : Set ι) (I : Issue X), IsLowerSet I →
      (Sufficient I tJ {J} Γ ↔ Sufficient {S | Prod.fst '' S ∈ I} t J (Γ ×ˢ Set.univ))) :
    (∀ x ∈ Γ, ∀ y ∈ Γ, tJ ∅ x = tJ ∅ y) ∧
      ∀ J K, J ⊆ K → ∀ x ∈ Γ, ∀ y ∈ Γ, tJ K x = tJ K y → tJ J x = tJ J y := by
  have hc (J : Set ι) := (h J {S | ∀ a ∈ S, ∀ b ∈ S, tJ J a = tJ J b} fun _ _ hu hs a ha b hb =>
    hs a (hu ha) b (hu hb)).1 fun x _ a ha b hb => (ha.2 J rfl).trans (hb.2 J rfl).symm
  constructor
  · intro x hx y hy
    obtain ⟨e⟩ : Nonempty E := by
      by_contra hE
      exact (h ∅ ∅ fun _ _ _ h => h).2 (fun s _ => (hE ⟨s.2⟩).elim) x hx
    exact hc ∅ (x, e) ⟨hx, trivial⟩ x ⟨(x, e), ⟨⟨hx, trivial⟩, by simp⟩, rfl⟩ y ⟨(y, e), ⟨⟨hy, trivial⟩, by simp⟩, rfl⟩
  · intro J K hJK x hx y hy hxy
    by_contra hne
    refine (h K {S | ¬ (x ∈ S ∧ y ∈ S)} fun _ _ hu hs h => hs ⟨hu h.1, hu h.2⟩).2 ?_ x hx
      ⟨⟨hx, fun _ _ => rfl⟩, hy, by rintro _ rfl; exact hxy.symm⟩
    rintro s hs ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact hne (hc J s hs _ ⟨a, ⟨ha.1, fun i hi => ha.2 i (hJK hi)⟩, rfl⟩ _
      ⟨b, ⟨hb.1, fun i hi => hb.2 i (hJK hi)⟩, rfl⟩)

open Classical in
/-- Each test alone reads the state; both together report a constant. -/
noncomputable def jam (J : Set Bool) (s : Bool) : Bool :=
  if true ∈ J ∧ false ∈ J then false else s

theorem jam_single (i s : Bool) : jam {i} s = s := by
  cases i <;> simp [jam]

theorem jam_both (s : Bool) : jam {false, true} s = «false» := by
  simp [jam]

theorem jam_not_monotone :
    Sufficient (partIssue (id : Bool → Bool)) jam {{false}} Set.univ ∧
    ¬ Sufficient (partIssue (id : Bool → Bool)) jam {{false, true}} Set.univ := by
  refine ⟨fun x _ => ⟨x, fun w hw => ?_⟩, fun h => ?_⟩
  · have := hw.2 _ rfl
    simp only [jam_single] at this
    exact this
  · obtain ⟨a, ha⟩ := h false trivial
    have h1 : id true = a := ha true
      ⟨trivial, fun K hK => by rw [Set.mem_singleton_iff.1 hK]; simp [jam_both]⟩
    have h2 : id false = a := ha false ⟨trivial, fun _ _ => rfl⟩
    exact absurd (h1.trans h2.symm) (by decide)

theorem jam_no_tests :
    ¬ ∃ (E O : Type) (t : Bool → Bool × E → O), ∀ (J : Set Bool) (I : Issue Bool), IsLowerSet I →
      (Sufficient I jam {J} Set.univ ↔ Sufficient {S | Prod.fst '' S ∈ I} t J (Set.univ ×ˢ Set.univ)) := by
  rintro ⟨E, O, t, h⟩
  have := (refines_of_tests h).2 {false} {false, true} (by simp) false trivial true trivial (by simp [jam_both])
  simp [jam_single] at this

theorem exists_tests_of_refines {tJ : Set ι → X → P} {Γ : Set X} (h0 : ∀ x ∈ Γ, ∀ y ∈ Γ, tJ ∅ x = tJ ∅ y)
    (h : ∀ J K, J ⊆ K → ∀ x ∈ Γ, ∀ y ∈ Γ, tJ K x = tJ K y → tJ J x = tJ J y) :
    ∃ t : ι → X × Set ι → Set ι × (P ⊕ X), ∀ (J : Set ι) (I : Issue X), IsLowerSet I →
      (Sufficient I tJ {J} Γ ↔ Sufficient {S | Prod.fst '' S ∈ I} t J (Γ ×ˢ Set.univ)) := by
  classical
  -- the state of the instrument is the set of tests on which it is set to act jointly: a test in that set reports
  -- the set and its joint observation, and any other test reports the situation
  refine ⟨fun i s => (s.2, if i ∈ s.2 then .inl (tJ s.2 s.1) else .inr s.1), fun J I hI => ⟨?_, ?_⟩⟩
  · rintro hs ⟨x, K⟩ ⟨hx, -⟩
    refine hI ?_ (hs x hx)
    rintro _ ⟨⟨y, L⟩, ⟨⟨hy, -⟩, hyL⟩, rfl⟩
    refine ⟨hy, ?_⟩
    rintro _ hJ
    rw [Set.mem_singleton_iff.1 hJ]
    obtain rfl | ⟨j, hj⟩ := J.eq_empty_or_nonempty
    · exact h0 y hy x hx
    obtain rfl : L = K := congrArg Prod.fst (hyL j hj)
    by_cases hJ : J ⊆ L
    · exact h J L hJ y hy x hx (by simpa [hJ hj] using hyL j hj)
    · obtain ⟨i, hi, hiL⟩ := Set.not_subset.1 hJ
      rw [show y = x by simpa [hiL] using hyL i hi]
  · intro hs x hx
    refine hI ?_ (hs (x, J) ⟨hx, trivial⟩)
    rintro y ⟨hy, hyx⟩
    exact ⟨(y, J), ⟨⟨hy, trivial⟩, fun i hi => by simp [hi, hyx J rfl]⟩, rfl⟩

theorem onlyTogether_two_states :
    (∀ (J : Set Bool) (I : Issue Bool), Sufficient I onlyTogether {J} Set.univ ↔
      Sufficient {S | Prod.fst '' S ∈ I} (fun i (s : Bool × Bool) => if i then xor s.1 s.2 else s.2) J
        (Set.univ ×ˢ Set.univ)) ∧
    ∀ {E O : Type} [Subsingleton E] (t : Bool → Bool × E → O), ¬ ∀ (J : Set Bool) (I : Issue Bool), IsLowerSet I →
      (Sufficient I onlyTogether {J} Set.univ ↔
        Sufficient {S | Prod.fst '' S ∈ I} t J (Set.univ ×ˢ Set.univ)) := by
  refine ⟨fun J I => ?_, fun {E O} _ t h => ?_⟩
  · have key (s : Bool × Bool) :
        Prod.fst '' jointCell (fun i (s : Bool × Bool) => if i then xor s.1 s.2 else s.2) J (Set.univ ×ˢ Set.univ) s =
          jointCell onlyTogether {J} Set.univ s.1 := by
      ext y
      by_cases h0 : false ∈ J <;> by_cases h1 : true ∈ J <;> obtain ⟨x, e⟩ := s <;>
        cases x <;> cases e <;> cases y <;> simp [jointCell, onlyTogether, h0, h1]
    simp only [Sufficient, Set.mem_setOf_eq, key]
    simp
  · obtain ⟨e⟩ : Nonempty E := by
      by_contra hE
      exact (h ∅ ∅ fun _ _ _ h => h).2 (fun s _ => (hE ⟨s.2⟩).elim) true trivial
    have ht (i : Bool) : t i (true, e) = t i (false, e) := by
      by_contra hne
      have hs := (h {i} {S | ¬ (true ∈ S ∧ false ∈ S)} fun _ _ hu hs h => hs ⟨hu h.1, hu h.2⟩).2 ?_ true trivial
      · have : ¬ ∀ j, j = i := fun h => by simpa using h (!i)
        exact hs ⟨⟨trivial, fun _ _ => rfl⟩, trivial, by rintro _ rfl; simp [onlyTogether, this, -Bool.forall_bool]⟩
      · rintro s - ⟨⟨⟨_, a⟩, ha, rfl⟩, ⟨_, b⟩, hb, rfl⟩
        obtain rfl := Subsingleton.elim a e
        obtain rfl := Subsingleton.elim b a
        exact hne ((ha.2 i rfl).trans (hb.2 i rfl).symm)
    refine (h Set.univ {S | ¬ (true ∈ S ∧ false ∈ S)} fun _ _ hu hs h => hs ⟨hu h.1, hu h.2⟩).1 ?_ (true, e) (by simp)
      ⟨⟨(true, e), ⟨by simp, fun _ _ => rfl⟩, rfl⟩, (false, e), ⟨by simp, fun i _ => (ht i).symm⟩, rfl⟩
    rintro x - ⟨ha, hb⟩
    have := (ha.2 _ rfl).trans (hb.2 _ rfl).symm
    simp [onlyTogether] at this

theorem exists_readSeq_iff {κ : Type} (o : κ → X → P) (σ : κ → List ι) :
    (∃ (S O : Type) (f : X → S) (r : ι → S → O) (e : ι → S → S),
      ∀ k x y, readSeq r e (σ k) (f x) = readSeq r e (σ k) (f y) ↔ o k x = o k y) ↔
    (∀ k, σ k = [] → ∀ x y, o k x = o k y) ∧
      ∀ j k, σ j <+: σ k → ∀ x y, o k x = o k y → o j x = o j y := by
  classical
  constructor
  · rintro ⟨S, O, f, r, e, h⟩
    refine ⟨fun k hk x y => (h k x y).1 (by simp [hk, readSeq_nil]), fun j k hjk x y hxy => (h j x y).1 ?_⟩
    exact (readSeq_eq_iff r e _ _ _).2 fun p hp =>
      (readSeq_eq_iff r e _ _ _).1 ((h k x y).2 hxy) p (prefSet_mono hjk hp)
  · rintro ⟨h0, h⟩
    let r (i : ι) (s : X × List ι) : Option P := if hk : ∃ k, σ k = s.2 ++ [i] then some (o hk.choose s.1) else none
    let e (i : ι) (s : X × List ι) : X × List ι := (s.1, s.2 ++ [i])
    have hrun (τ : List ι) (s : X × List ι) : after e τ s = (s.1, s.2 ++ τ) := by
      induction τ generalizing s with
      | nil => simp
      | cons i τ ih => simp_all [e]
    refine ⟨X × List ι, Option P, fun x => (x, []), r, e, fun k x y => ?_⟩
    simp only [readSeq_eq_iff, mem_prefSet_iff, hist, hrun, List.nil_append, r]
    constructor
    · intro hp
      obtain hk | ⟨τ, i, hk⟩ := (σ k).eq_nil_or_concat
      · exact h0 k hk x y
      have hex : ∃ j, σ j = τ ++ [i] := ⟨k, by simpa using hk⟩
      have := hp (τ, i) (by simp [hk])
      simp only [dif_pos hex, Option.some.injEq] at this
      exact h k _ (by simp [hex.choose_spec, hk]) x y this
    · rintro hxy ⟨τ, i⟩ hτ
      split_ifs with hex
      · exact congrArg some (h _ k (by rw [hex.choose_spec]; exact hτ) x y hxy)
      · rfl

theorem forall_seqSufficient_imp_iff (r : ι → X → O) (e : ι → X → X) (σ σ' : List ι) (Γ : Set X) :
    (∀ I : Issue X, IsLowerSet I → SeqSufficient r e I σ Γ → SeqSufficient r e I σ' Γ) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, readSeq r e σ' x = readSeq r e σ' y → readSeq r e σ x = readSeq r e σ y := by
  simp only [seqSufficient_iff_sufficient, forall_sufficient_imp_iff, readSeq_eq_iff]

theorem some_order_not_describable :
    let r (i : Bool) (s : Bool × Bool) := i && s.1 && s.2
    let e (i : Bool) (s : Bool × Bool) := (s.1, s.2 || !i)
    let Γ : Set (Bool × Bool) := {s | s.2 = false}
    let F := {J : Set Bool | ∃ σ, (∀ i, i ∈ σ ↔ i ∈ J) ∧ SeqSufficient r e (partIssue Prod.fst) σ Γ}
    F = {Set.univ} ∧ ¬ Describable r Γ F := by
  intro r e Γ F
  have hr (σ : List Bool) (s : Bool × Bool) (h : true ∉ σ ∨ false ∉ σ ∧ s.2 = false) :
      readSeq r e σ s = σ.map fun _ => false := by
    induction σ generalizing s with
    | nil => rfl
    | cons i σ ih =>
      rw [readSeq_cons, ih _ (by cases i <;> simp_all [e]), List.map_cons]
      cases i <;> simp_all [r]
  have hF : F = {Set.univ} := by
    ext J
    constructor
    · rintro ⟨σ, hσ, hs⟩
      by_contra hJ
      have hm : true ∉ σ ∨ false ∉ σ := by
        by_contra! h
        exact hJ (Set.eq_univ_of_forall fun i => (hσ i).1 (by cases i; exacts [h.2, h.1]))
      obtain ⟨a, ha⟩ := hs (false, false) rfl
      have := (ha (true, false) ⟨rfl, by rw [hr, hr] <;> simpa using hm⟩).trans (ha (false, false) ⟨rfl, rfl⟩).symm
      simp at this
    · rintro rfl
      refine ⟨[false, true], by simp, ?_⟩
      rintro ⟨a, _⟩ rfl
      exact ⟨a, by rintro ⟨b, _⟩ ⟨rfl, h⟩; simpa [readSeq_nil, readSeq_cons, r, e] using h⟩
  refine ⟨hF, fun hD => ?_⟩
  have := hD.mem_of_breaks (J := Set.univ) (M := ∅) (hF ▸ rfl) ?_
  · rw [hF] at this
    exact Set.empty_ne_univ this
  · rintro S hS i - ⟨x, hx, y, hy, hne⟩
    simp [r, show x.2 = false from hS hx, show y.2 = false from hS hy] at hne

end Cascade.Choice.Transversal.Redescription
