import Cascade.Answer.Scope
import Cascade.Support

/-!
# The scope label is the location of the supports

A *premise-family catalogue* (`FamCat`) is a catalogue whose kept questions are the same underlying question over the
family that the kept premises admit (`Cascade.Support.fam`), and whose correct answer is an injective encoding of that
family's answer field.  For such a catalogue, when the question is answered and the scope is not `notAnalysed`, the
scope label says where the supports of the reply's exclusion lie (`label_iff`):

* `onlyWarranted` or `warranted`  ⟺  some support lies inside the warranted premises;
* `restsOnAdded _`               ⟺  no support lies inside the unadded premises;
* `dependsOnUnclassified _`      ⟺  none inside the warranted, some inside the unadded premises.

The exclusion is that of the complement of the full family's answer field.  Each label is read off a comparison run
(`run_eq_iff`); the converse holds because the three conditions on supports are exclusive and exhaustive, as warranted
premises are unadded.

The premises kept by `K` contain a support of the exclusion of a set of answers iff their answer field (`keptField`) is
disjoint from the set (`excludes_iff_support_in`).  A support of the exclusion of every answer but `x` exists iff the
full field lies in `{x}` (`support_ne_iff`).  Under `restsOnAdded _` some answer excluded by all premises is admitted
without the added ones, and no support of its exclusion lies inside the unadded premises (`restsOnAdded_exists_answer`).
If no support of the reply's exclusion lies inside the warranted premises, every one inside the unadded premises
contains an untagged premise (`exists_unknown_of_support`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.Scope.Converse
open Cascade Cascade.Answer Cascade.Support

/-- **A premise-family catalogue**: the kept question `keep q K` is answered correctly by exactly the
encoding of the answer field of the family that the kept premises (numbered below `size q`) admit, over
a background and premises fixed by `q`; the encoding is injective. -/
structure FamCat (S : Setting) (C : Catalogue S) where
  M : S.Q → Type
  B : S.Q → Type
  base : ∀ q, Set (M q)
  prem : ∀ q, ℕ → M q → Prop
  ask : ∀ q, M q → B q
  enc : ∀ q, Set (B q) → S.A
  enc_inj : ∀ q X Y, enc q X = enc q Y → X = Y
  correct : ∀ q K a, S.Correct (C.keep q K) a ↔
    a = enc q (Field (fam (base q) (prem q) {i | i < C.size q ∧ K i = true}) (ask q))

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S} (F : FamCat S C)

/-- The kept premise set as a finset. -/
def keptSet (q : S.Q) (K : ℕ → Bool) : Finset ℕ := (Finset.range (C.size q)).filter (fun i => K i = true)

theorem coe_keptSet (q : S.Q) (K : ℕ → Bool) :
    (↑(keptSet (C := C) q K) : Set ℕ) = {i | i < C.size q ∧ K i = true} := by
  ext i; simp [keptSet]

/-- The full family's answer field. -/
def FamCat.fullField (q : S.Q) : Set (F.B q) :=
  Field (fam (F.base q) (F.prem q) {i | i < C.size q ∧ (fun _ => true) i = true}) (F.ask q)

/-- The answer field of the premises kept by `K`. -/
def FamCat.keptField (q : S.Q) (K : ℕ → Bool) : Set (F.B q) :=
  Field (fam (F.base q) (F.prem q) {i | i < C.size q ∧ K i = true}) (F.ask q)
/-- **Some support of the reply's exclusion lies inside the premises kept by `K`.**  The exclusion is
of the complement of the full field, within the catalogue `0 … size q - 1`. -/
def FamCat.SuppIn (q : S.Q) (K : ℕ → Bool) : Prop :=
  ∃ T, IsSupport (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ
      (↑(Finset.range (C.size q))) T ∧ T ⊆ {i | i < C.size q ∧ K i = true}

theorem field_eq_iff_excludes (q : S.Q) (K : ℕ → Bool) :
    Field (fam (F.base q) (F.prem q) {i | i < C.size q ∧ K i = true}) (F.ask q) = F.fullField q ↔
      Excludes (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ {i | i < C.size q ∧ K i = true} := by
  rw [excludes_iff_field, Set.disjoint_compl_right_iff_subset]
  constructor
  · intro h; rw [h]
  · intro h
    apply Set.Subset.antisymm h
    apply field_anti
    intro i hi; exact ⟨hi.1, rfl⟩

theorem excludes_iff_suppIn (q : S.Q) (K : ℕ → Bool) :
    Excludes (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ {i | i < C.size q ∧ K i = true} ↔
      F.SuppIn q K := by
  have h := recorded_iff_support (base := F.base q) (prem := F.prem q) (q := F.ask q)
    (X := (F.fullField q)ᶜ) (Finset.range (C.size q)) (keptSet (C := C) q K)
    (Finset.filter_subset _ _)
  rw [coe_keptSet] at h
  exact h

theorem correct_full {q : S.Q} {a : S.A} (h : S.Correct q a) : a = F.enc q (F.fullField q) := by
  have := (F.correct q (fun _ => true) a).1 (by rw [C.keep_all]; exact h)
  exact this

theorem run_eq_iff {q : S.Q} {K : ℕ → Bool} {a c : S.A} (ha : S.Correct q a)
    (hc : S.Correct (C.keep q K) c) : c = a ↔ F.SuppIn q K := by
  rw [← excludes_iff_suppIn, ← field_eq_iff_excludes, (F.correct q K c).1 hc, correct_full F ha]
  constructor
  · intro h; exact F.enc_inj q _ _ h
  · intro h; rw [h]

theorem warranted_le_unadded (tags : List Status) (i : ℕ) (h : warrantedSet tags i = true) :
    unaddedSet tags i = true := by
  unfold warrantedSet at h; unfold unaddedSet
  cases e : statusAt tags i <;> simp_all [Status.warranted, Status.added]

theorem suppIn_mono {q : S.Q} {tags : List Status} (h : F.SuppIn q (warrantedSet tags)) :
    F.SuppIn q (unaddedSet tags) := by
  obtain ⟨T, hT, hsub⟩ := h
  exact ⟨T, hT, fun i hi => ⟨(hsub hi).1, warranted_le_unadded tags i (hsub hi).2⟩⟩

/-! ## Label ⇒ location -/

variable {p : S.Policy} {q : S.Q} {tags : List Status} {a : S.A} {r : S.Id}

theorem warrantedish_suppIn (h : S.askWith p q = .answered a r)
    (hs : (Setting.askScoped C p q tags).scope = .onlyWarranted ∨
      (Setting.askScoped C p q tags).scope = .warranted) :
    F.SuppIn q (warrantedSet tags) := by
  have ha := Setting.askWith_sound h
  rcases hs with hs | hs
  · obtain ⟨-, -, hw⟩ := Setting.scope_onlyWarranted h hs
    exact (run_eq_iff F ha hw).1 rfl
  · obtain ⟨-, hw⟩ := Setting.scope_warranted h hs
    exact (run_eq_iff F ha hw).1 rfl

theorem restsOnAdded_not_suppIn {b : S.A} (h : S.askWith p q = .answered a r)
    (hs : (Setting.askScoped C p q tags).scope = .restsOnAdded b) : ¬ F.SuppIn q (unaddedSet tags) := by
  have ha := Setting.askWith_sound h
  obtain ⟨-, hne, hu⟩ := Setting.scope_restsOnAdded h hs
  intro hsupp
  exact hne ((run_eq_iff F ha hu).2 hsupp)

theorem dependsOn_suppIn {b : S.A} (h : S.askWith p q = .answered a r)
    (hs : (Setting.askScoped C p q tags).scope = .dependsOnUnclassified b) :
    ¬ F.SuppIn q (warrantedSet tags) ∧ F.SuppIn q (unaddedSet tags) := by
  have ha := Setting.askWith_sound h
  obtain ⟨-, hne, hw, hu, -⟩ := Setting.scope_dependsOnUnclassified h hs
  exact ⟨fun hsupp => hne ((run_eq_iff F ha hw).2 hsupp), (run_eq_iff F ha hu).1 rfl⟩

/-! ## Location ⇒ label: the converse -/

theorem scope_cases (h : S.askWith p q = .answered a r)
    (hna : ∀ w, (Setting.askScoped C p q tags).scope ≠ .notAnalysed w) :
    (Setting.askScoped C p q tags).scope = .onlyWarranted ∨
      (Setting.askScoped C p q tags).scope = .warranted ∨
      (∃ b, (Setting.askScoped C p q tags).scope = .restsOnAdded b) ∨
      (∃ b, (Setting.askScoped C p q tags).scope = .dependsOnUnclassified b) := by
  have hno : (Setting.askScoped C p q tags).scope ≠ .noAnswer := by
    intro e
    obtain ⟨r', e'⟩ := Setting.scope_noAnswer_iff.1 e
    rw [h] at e'; cases e'
  generalize hsc : (Setting.askScoped C p q tags).scope = s at hna hno
  cases s with
  | onlyWarranted => exact Or.inl rfl
  | warranted => exact Or.inr (Or.inl rfl)
  | restsOnAdded b => exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
  | dependsOnUnclassified b => exact Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))
  | notAnalysed w => exact absurd rfl (hna w)
  | noAnswer => exact absurd rfl hno

theorem label_iff (h : S.askWith p q = .answered a r)
    (hna : ∀ w, (Setting.askScoped C p q tags).scope ≠ .notAnalysed w) :
    (((Setting.askScoped C p q tags).scope = .onlyWarranted ∨
        (Setting.askScoped C p q tags).scope = .warranted) ↔ F.SuppIn q (warrantedSet tags)) ∧
    ((∃ b, (Setting.askScoped C p q tags).scope = .restsOnAdded b) ↔ ¬ F.SuppIn q (unaddedSet tags)) ∧
    ((∃ b, (Setting.askScoped C p q tags).scope = .dependsOnUnclassified b) ↔
        (¬ F.SuppIn q (warrantedSet tags) ∧ F.SuppIn q (unaddedSet tags))) := by
  have hc := scope_cases h hna
  refine ⟨⟨warrantedish_suppIn F h, fun hw => ?_⟩,
    ⟨fun ⟨b, hb⟩ => restsOnAdded_not_suppIn F h hb, fun hu => ?_⟩,
    ⟨fun ⟨b, hb⟩ => dependsOn_suppIn F h hb, fun ⟨hw, hu⟩ => ?_⟩⟩
  · rcases hc with hc | hc | ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl hc
    · exact Or.inr hc
    · exact absurd (suppIn_mono F hw) (restsOnAdded_not_suppIn F h hb)
    · exact absurd hw (dependsOn_suppIn F h hb).1
  · rcases hc with hc | hc | hb | ⟨b, hb⟩
    · exact absurd (suppIn_mono F (warrantedish_suppIn F h (Or.inl hc))) hu
    · exact absurd (suppIn_mono F (warrantedish_suppIn F h (Or.inr hc))) hu
    · exact hb
    · exact absurd (dependsOn_suppIn F h hb).2 hu
  · rcases hc with hc | hc | ⟨b, hb⟩ | hb
    · exact absurd (warrantedish_suppIn F h (Or.inl hc)) hw
    · exact absurd (warrantedish_suppIn F h (Or.inr hc)) hw
    · exact absurd hu (restsOnAdded_not_suppIn F h hb)
    · exact hb

/-! ## Supports of other exclusions -/

theorem excludes_iff_support_in (q : S.Q) (K : ℕ → Bool) (X : Set (F.B q)) :
    (∃ T, IsSupport (F.base q) (F.prem q) (F.ask q) X ↑(Finset.range (C.size q)) T ∧
      T ⊆ {i | i < C.size q ∧ K i = true}) ↔ Disjoint (F.keptField q K) X := by
  have h := recorded_iff_support (base := F.base q) (prem := F.prem q) (q := F.ask q)
    (X := X) (Finset.range (C.size q)) (keptSet (C := C) q K) (Finset.filter_subset _ _)
  rw [coe_keptSet] at h
  rw [← h, excludes_iff_field]; rfl

theorem restsOnAdded_exists_answer {b : S.A} (h : S.askWith p q = .answered a r)
    (hs : (Setting.askScoped C p q tags).scope = .restsOnAdded b) :
    ∃ x ∈ F.keptField q (unaddedSet tags), x ∉ F.fullField q ∧
      ∀ T, IsSupport (F.base q) (F.prem q) (F.ask q) {x} ↑(Finset.range (C.size q)) T →
        ¬ T ⊆ {i | i < C.size q ∧ unaddedSet tags i = true} := by
  have hn := restsOnAdded_not_suppIn F h hs
  rw [← excludes_iff_suppIn, excludes_iff_field, Set.disjoint_compl_right_iff_subset, Set.not_subset] at hn
  obtain ⟨x, hx, hx'⟩ := hn
  refine ⟨x, hx, hx', fun T hT hs => ?_⟩
  exact Set.disjoint_singleton_right.1 ((excludes_iff_support_in F q _ {x}).1 ⟨T, hT, hs⟩) hx

theorem exists_unknown_of_support {T : Set ℕ} (hw : ¬ F.SuppIn q (warrantedSet tags))
    (hT : IsSupport (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ ↑(Finset.range (C.size q)) T)
    (hs : T ⊆ {i | i < C.size q ∧ unaddedSet tags i = true}) : ∃ i ∈ T, statusAt tags i = .unknown := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  refine hw ⟨T, hT, fun i hi => ⟨(hs hi).1, ?_⟩⟩
  have hu := (hs hi).2
  have := hc i hi
  unfold unaddedSet at hu; unfold warrantedSet
  cases e : statusAt tags i <;> simp_all [Status.warranted, Status.added]

theorem support_ne_iff (q : S.Q) (x : F.B q) :
    (∃ T, IsSupport (F.base q) (F.prem q) (F.ask q) {b | b ≠ x} ↑(Finset.range (C.size q)) T) ↔
      F.fullField q ⊆ {x} := by
  have h := excludes_iff_support_in F q (fun _ => true) {b | b ≠ x}
  rw [show Disjoint (F.keptField q fun _ => true) {b | b ≠ x} ↔ F.fullField q ⊆ {x} from
    ⟨fun h b hb => by_contra fun hn => Set.disjoint_left.1 h hb hn,
      fun h => Set.disjoint_left.2 fun b hb hn => hn (h hb)⟩] at h
  exact ⟨fun ⟨T, hT⟩ => h.1 ⟨T, hT, fun i hi => ⟨Finset.mem_range.1 (hT.1 hi), rfl⟩⟩,
    fun hf => (h.2 hf).imp fun _ h => h.1⟩

end Cascade.Answer.Scope.Converse
