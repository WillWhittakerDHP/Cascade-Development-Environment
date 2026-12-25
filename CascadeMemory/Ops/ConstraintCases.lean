import Ops.Class

/-!
# Constraints that are not conjunctions of literals

An implication between attribute literals about two different descriptions is equivalent to no list of literals over all
interpretations (`implication_ne_lits`).

Suppose that, over the interpretations that respect the candidate referents and the reports, the constraints are
equivalent to a finite disjunction of constraint lists.  Then an interpretation is admissible exactly when it is
admissible under one of the lists (`admissible_iff_cases`).  If the slots do not read the constraints, the possible
answers of a request are the union of those under each list (`rPossible_iff_cases`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ConstraintCases

open Prep Reduce

theorem admissible_iff_cases (I : Input) (Ks : List (List Fml))
    (h : ∀ W, (∀ d, W.ref d ∈ I.candOf d) → (∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)) →
      ((∀ c ∈ I.constraints, fsem I W I.laws [] c) ↔ ∃ K ∈ Ks, ∀ c ∈ K, fsem I W I.laws [] c)) (W : World) :
    Admissible I W ↔ ∃ K ∈ Ks, Admissible { I with constraints := K } W := by
  have e (K : List Fml) (c : Fml) : fsem { I with constraints := K } W I.laws [] c ↔ fsem I W I.laws [] c :=
    fsem_congr I { I with constraints := K } rfl rfl W I.laws [] c
  constructor
  · intro hW
    obtain ⟨K, hK, hc⟩ := (h W hW.dom hW.rep).1 hW.cons
    exact ⟨K, hK, hW.dom, hW.exist, fun c hm => (e K c).2 (hc c hm), hW.rep⟩
  · rintro ⟨K, hK, hW⟩
    exact ⟨hW.dom, hW.exist, (h W hW.dom hW.rep).2 ⟨K, hK, fun c hm => (e K c).1 (hW.cons c hm)⟩, hW.rep⟩

theorem rPossible_iff_cases (I : Input) (Ks : List (List Fml))
    (h : ∀ W, (∀ d, W.ref d ∈ I.candOf d) → (∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)) →
      ((∀ c ∈ I.constraints, fsem I W I.laws [] c) ↔ ∃ K ∈ Ks, ∀ c ∈ K, fsem I W I.laws [] c))
    (σ : SlotInterp) (hσ : ∀ K ∈ Ks, ∀ n W args, σ n { I with constraints := K } W args ↔ σ n I W args)
    (r : Request) (a : Ans) :
    RPossible σ I r a ↔ ∃ K ∈ Ks, RPossible σ { I with constraints := K } r a := by
  have e (K) (hK : K ∈ Ks) (W : World) (φ : RFml) : ∀ env,
      rsem σ { I with constraints := K } W I.laws env φ ↔ rsem σ I W I.laws env φ := by
    induction φ with
    | base φ => exact fun env => fsem_congr I { I with constraints := K } rfl rfl W I.laws env φ
    | slot n args => exact fun env => hσ K hK n W _
    | _ => simp_all [rsem]
  have ea (K) (hK : K ∈ Ks) (W : World) : rAnswerOf σ { I with constraints := K } r W = rAnswerOf σ I r W := by
    classical exact if_congr (e K hK W r.presup []) (if_congr (e K hK W r.body []) rfl rfl) rfl
  simp only [RPossible, admissible_iff_cases I Ks h]
  constructor
  · rintro ⟨W, ⟨K, hK, hW⟩, ha⟩; exact ⟨K, hK, W, hW, (ea K hK W).trans ha⟩
  · rintro ⟨K, hK, W, hW, ha⟩; exact ⟨W, ⟨K, hK, hW⟩, (ea K hK W).symm.trans ha⟩

theorem implication_ne_lits (I : Input) {i j : ℕ} (hij : i ≠ j) (a b : ℕ) (v w : Bool) :
    ¬ ∃ L : List Lit, ∀ W, fsem I W I.laws [] (.or (.not (.attrIs a (.d i) v)) (.attrIs b (.d j) w)) ↔
      ∀ l ∈ L, l.Holds W := by
  rintro ⟨L, h⟩
  simp only [fsem, Tm.eval] at h
  have h0 := h ⟨fun d => if d = i then some 0 else none, fun _ => true, fun _ _ => v⟩
  simp only [hij.symm, if_true, if_false] at h0
  have : ¬ ∀ l ∈ L, l.Holds _ := mt h0.2 (by simp)
  push Not at this
  obtain ⟨⟨a', d, v', pos⟩, hl, -⟩ := this
  cases pos
  · by_cases hd : d = j
    · exact (h ⟨fun x => if x = j then some 0 else none, fun _ => true, fun _ _ => v'⟩).1 (by simp [hij]) _ hl
        ⟨0, by simp [hd]⟩
    · exact (h ⟨fun x => if x = j then some 1 else some 0, fun _ => true, fun _ y => if y = 1 then w else v'⟩).1
        (by simp) _ hl ⟨0, by simp [hd]⟩
  · obtain ⟨_, h', -⟩ := (h ⟨fun _ => none, fun _ => true, fun _ _ => true⟩).1 (by simp) _ hl
    cases h'

end Cascade.Ops.ConstraintCases
