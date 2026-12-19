import Cascade.Support
import Cascade.Answer.RelationalScope

/-!
# RR-13 Target B: the scope report of a relational question, read through supports (Cascade 1.0.1)

Research corollaries, not adopted mathematics.  Book I §15.5 states in prose that for a relational
question whose scope report is "rests on added supply", no support of the corresponding exclusion lies
inside the premises that were not added.  Here that is proved against the declarations.

**Premises as a catalogue in the sense of `Cascade.Support`.**  For a relational question `a` with `n`
constraint sentences, the premises are the numbers `i < n` (`Finset.range n`), the background is the
constraint-free model `(a.family.keepConstraints (fun _ => false)).denote`, and premise `i` holds of a
structure when it satisfies sentence `i` (`prem`).  By `Cascade.Answer.mem_keepConstraints_denote`, the
kept question's family is the family `fam` of the kept premises (`keep_denote_eq_fam`).

**The exclusion.**  The exclusion a reply makes is the exclusion of every answer outside its field:
`excluded a = (a.q.field a.family.denote)ᶜ`.  The core lemma (`verdict_keep_eq_iff_support`): keeping only
the premises in `K` leaves the verdict unchanged iff some support of that exclusion lies inside the kept
premises.  No hypothesis beyond the declarations is needed: the relational setting is functional by
definition (`RelationalCorrect` is an equation), the catalogue is finite, and the statement holds for
listed and interval families alike and for every verdict, *no admissible situation* included.

**The report.**
* `restsOnAdded_no_support`: "rests on added supply" ⇒ no support of the reply's exclusion lies inside the
  unadded premises; and pointwise (`restsOnAdded_answer`) some answer `b` excluded by the full catalogue is
  admitted without the added premises, and no support of the exclusion of `{b}` lies inside the unadded
  premises.
* `warranted_support`, `onlyWarranted_support`: a support lies inside the warranted premises.
* `dependsOnUnclassified_support`: no support inside the warranted premises, some inside the unadded
  ones, and every support inside the unadded premises contains an untagged premise.
* `excluded_of_determined`: for a determined verdict the exclusion is that of every other answer, the
  exclusion of `Corpus.Withdrawal.Recovers.rr13_determined_sub_iff_support`.
-/

namespace RR13.ScopeBridge
open Cascade Cascade.Answer Cascade.Language Cascade.Support

variable (a : RelationalAsk)

/-- The constraint-free model of a relational question: the background family. -/
def base : Set (Interp (codedSig a.arity) ℕ) := (a.family.keepConstraints (fun _ => false)).denote

/-- Premise `i`: the structure satisfies constraint sentence `i` (vacuous beyond the last sentence). -/
def prem : ℕ → Interp (codedSig a.arity) ℕ → Prop :=
  fun i J => ∀ h : i < a.family.constraints.length, sat J Assign.empty a.family.constraints[i]

/-- The catalogue: the numbers of the constraint sentences. -/
def cat : Finset ℕ := Finset.range a.family.constraints.length

/-- The premises kept by `K`. -/
def kept (K : ℕ → Bool) : Finset ℕ := (cat a).filter (fun i => K i = true)

/-- The exclusion a reply makes: every answer outside the field of the full family. -/
noncomputable def excluded : Set Cascade.Ans := (a.q.field a.family.denote)ᶜ

/-- The support relation of the reply's exclusion within the catalogue. -/
abbrev Supp (S : Set ℕ) : Prop := IsSupport (base a) (prem a) a.q.answer (excluded a) ↑(cat a) S

theorem kept_subset (K : ℕ → Bool) : kept a K ⊆ cat a := Finset.filter_subset _ _

/-- **The kept question's family is the family of the kept premises.** -/
theorem keep_denote_eq_fam (K : ℕ → Bool) :
    (a.family.keepConstraints K).denote = fam (base a) (prem a) ↑(kept a K) := by
  ext J
  rw [mem_keepConstraints_denote]
  simp only [fam, base, prem, kept, cat, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hk⟩
    exact ⟨hb, fun i ⟨hi, hK⟩ _ => hk i hi hK⟩
  · rintro ⟨hb, hk⟩
    exact ⟨hb, fun i hi hK => hk i ⟨hi, hK⟩ hi⟩

theorem keepConstraints_all {arity : ℕ → List ℕ} (f : RelationalFamily arity) :
    f.keepConstraints (fun _ => true) = f := by
  cases f <;> simp [RelationalFamily.keepConstraints, keepFrom_all]

theorem denote_eq_keep_all : a.family.denote = (a.family.keepConstraints (fun _ => true)).denote := by
  rw [keepConstraints_all]

theorem keep_superset (K : ℕ → Bool) : a.family.denote ⊆ (a.family.keepConstraints K).denote := by
  rw [denote_eq_keep_all, keep_denote_eq_fam, keep_denote_eq_fam]
  apply fam_anti
  intro i hi
  simp only [kept, Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
  exact ⟨hi.1, by simp⟩

/-- `Verdict.ofPoss` is injective. -/
theorem ofPoss_injective : Function.Injective Cascade.Verdict.ofPoss := by
  rintro ⟨y, n, i⟩ ⟨y', n', i'⟩ h
  cases y <;> cases n <;> cases i <;> cases y' <;> cases n' <;> cases i' <;>
    simp_all [Cascade.Verdict.ofPoss]

/-- **The verdict records the field exactly.** -/
theorem verdict_eq_iff_field_eq {σ : Signature} {E : Type} (q : Question σ) (Γ Γ' : Set (Interp σ E)) :
    q.verdict Γ = q.verdict Γ' ↔ q.field Γ = q.field Γ' := by
  refine ⟨fun h => ?_, q.verdict_eq_of_field_eq⟩
  have hp : q.poss Γ = q.poss Γ' := ofPoss_injective h
  ext b
  rw [← Question.poss_has_iff, ← Question.poss_has_iff, hp]

/-- **Core lemma.**  Keeping only the premises in `K` leaves the verdict unchanged iff some support of
the reply's exclusion lies inside the kept premises. -/
theorem verdict_keep_eq_iff_support (K : ℕ → Bool) :
    a.q.verdict (a.family.keepConstraints K).denote = a.q.verdict a.family.denote ↔
      ∃ S, Supp a S ∧ S ⊆ ↑(kept a K) := by
  rw [verdict_eq_iff_field_eq, ← recorded_iff_support (cat a) (kept a K) (kept_subset a K),
    excludes_iff_field, ← keep_denote_eq_fam]
  have hsup : a.q.field a.family.denote ⊆ a.q.field (a.family.keepConstraints K).denote :=
    Field.mono (keep_superset a K) _
  unfold excluded
  rw [Set.disjoint_compl_right_iff_subset]
  exact ⟨fun h => h.le, fun h => le_antisymm h hsup⟩

theorem fam_cat : fam (base a) (prem a) ↑(cat a) = a.family.denote := by
  rw [denote_eq_keep_all, keep_denote_eq_fam]
  congr 1; ext i; simp [kept]

/-- The full catalogue always makes the reply's exclusion. -/
theorem full_excludes : Excludes (base a) (prem a) a.q.answer (excluded a) ↑(cat a) := by
  rw [excludes_iff_field, fam_cat]
  exact disjoint_compl_right

/-! ## The report -/

section Report
variable {a} {p : RelationalPolicy} {tags : List Status} {v w : Verdict} {r : RelationalRoute}

theorem correct_iff (K : ℕ → Bool) (u : Verdict) :
    Setting.relational.Correct (relationalCatalogue.keep a K) u ↔
      u = a.q.verdict (a.family.keepConstraints K).denote :=
  keepPremises_correct_iff a K u

/-- **Rests on added supply ⇒ no support inside the unadded premises** (Book I §15.5). -/
theorem restsOnAdded_no_support (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .restsOnAdded w) :
    ∀ S, Supp a S → ¬ S ⊆ ↑(kept a (unaddedSet tags)) := by
  obtain ⟨hv, hne, hw⟩ := Setting.scope_restsOnAdded h hs
  rw [correct_iff] at hw
  have hv' : v = a.q.verdict a.family.denote := hv
  intro S hS hSK
  apply hne
  rw [hw, hv']
  exact (verdict_keep_eq_iff_support a _).2 ⟨S, hS, hSK⟩

/-- **Pointwise form**: some answer the reply excludes is admitted without the added premises, and no
support of its exclusion lies inside the unadded premises. -/
theorem restsOnAdded_answer (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .restsOnAdded w) :
    ∃ b : Cascade.Ans, Excludes (base a) (prem a) a.q.answer {b} ↑(cat a) ∧
      b ∈ a.q.field (a.family.keepConstraints (unaddedSet tags)).denote ∧
      ∀ S, IsSupport (base a) (prem a) a.q.answer {b} ↑(cat a) S → ¬ S ⊆ ↑(kept a (unaddedSet tags)) := by
  obtain ⟨hv, hne, hw⟩ := Setting.scope_restsOnAdded h hs
  rw [correct_iff] at hw
  have hv' : v = a.q.verdict a.family.denote := hv
  have hfield : a.q.field (a.family.keepConstraints (unaddedSet tags)).denote ≠ a.q.field a.family.denote := by
    intro he; apply hne; rw [hw, hv']; exact (verdict_eq_iff_field_eq _ _ _).2 he
  have hsup : a.q.field a.family.denote ⊆ a.q.field (a.family.keepConstraints (unaddedSet tags)).denote :=
    Field.mono (keep_superset a _) _
  obtain ⟨b, hbK, hbF⟩ : ∃ b, b ∈ a.q.field (a.family.keepConstraints (unaddedSet tags)).denote ∧
      b ∉ a.q.field a.family.denote := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hfield (le_antisymm hc hsup)
  refine ⟨b, ?_, hbK, fun S hS hSK => ?_⟩
  · rw [excludes_iff_field, fam_cat, Set.disjoint_singleton_right]; exact hbF
  · have hx := ((recorded_iff_support (cat a) (kept a (unaddedSet tags)) (kept_subset a _)).2 ⟨S, hS, hSK⟩)
    rw [excludes_iff_field, ← keep_denote_eq_fam, Set.disjoint_singleton_right] at hx
    exact hx hbK

/-- **Warranted premises suffice ⇒ a support lies inside the warranted premises.** -/
theorem warranted_support (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .warranted) :
    ∃ S, Supp a S ∧ S ⊆ ↑(kept a (warrantedSet tags)) := by
  obtain ⟨hv, hw⟩ := Setting.scope_warranted h hs
  rw [correct_iff] at hw
  have hv' : v = a.q.verdict a.family.denote := hv
  exact (verdict_keep_eq_iff_support a _).1 (hw ▸ hv')

/-- **All premises warranted ⇒ a support lies inside the warranted premises** (they are all of them). -/
theorem onlyWarranted_support (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .onlyWarranted) :
    ∃ S, Supp a S ∧ S ⊆ ↑(kept a (warrantedSet tags)) := by
  obtain ⟨-, hv, hw⟩ := Setting.scope_onlyWarranted h hs
  rw [correct_iff] at hw
  have hv' : v = a.q.verdict a.family.denote := hv
  exact (verdict_keep_eq_iff_support a _).1 (hw ▸ hv')

/-- **Depends on untagged premises**: no support inside the warranted premises, some support inside the
unadded ones, and every support inside the unadded premises contains an untagged premise. -/
theorem dependsOnUnclassified_support (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .dependsOnUnclassified w) :
    (∀ S, Supp a S → ¬ S ⊆ ↑(kept a (warrantedSet tags))) ∧
      (∃ S, Supp a S ∧ S ⊆ ↑(kept a (unaddedSet tags))) ∧
      ∀ S, Supp a S → S ⊆ ↑(kept a (unaddedSet tags)) → ∃ i ∈ S, statusAt tags i = .unknown := by
  obtain ⟨hv, hne, hw, hu, -⟩ := Setting.scope_dependsOnUnclassified h hs
  rw [correct_iff] at hw hu
  have hv' : v = a.q.verdict a.family.denote := hv
  have hnoW : ∀ S, Supp a S → ¬ S ⊆ ↑(kept a (warrantedSet tags)) := by
    intro S hS hSK
    apply hne
    rw [hw, hv']
    exact (verdict_keep_eq_iff_support a _).2 ⟨S, hS, hSK⟩
  refine ⟨hnoW, (verdict_keep_eq_iff_support a _).1 (hu ▸ hv'), fun S hS hSU => ?_⟩
  by_contra hc
  simp only [not_exists, not_and] at hc
  apply hnoW S hS
  intro i hi
  have hiU := hSU hi
  simp only [kept, Finset.coe_filter, Set.mem_ofPred_eq, unaddedSet, Bool.not_eq_true'] at hiU ⊢
  refine ⟨hiU.1, ?_⟩
  unfold warrantedSet
  rcases Status.trichotomy (statusAt tags i) with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
  · exact h1
  · rw [h2] at hiU; exact absurd hiU.2 (by decide)
  · exact absurd h3 (hc i hi)

end Report

/-- **For a determined verdict the reply's exclusion is the exclusion of every other answer**: the
exclusion of `Corpus.Withdrawal.Recovers.rr13_determined_sub_iff_support`. -/
theorem excluded_of_determined {x : Cascade.Ans} (h : a.q.verdict a.family.denote = .determined x) :
    excluded a = {b | b ≠ x} := by
  unfold excluded
  rw [(Question.verdict_determined_iff _ _ _).1 h]
  ext b; simp

end RR13.ScopeBridge
