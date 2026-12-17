import Cascade.Answer.Scope
import Cascade.Support

/-!
# B1A06.ScopeConverse — the scope label is exactly the location of supports

Book I §15.5.  A *premise-family catalogue* (`FamCat`) is a catalogue whose kept questions are the same
underlying question over the family the kept premises admit (`Cascade.Support.fam`), and whose
correct answer is an injective encoding of that family's answer field.  For such catalogues, whenever the
reply is answered and the comparison runs are not refused (scope ≠ `notAnalysed`), the scope label is
determined by where the supports of the reply's exclusion lie (`label_iff`):

* `onlyWarranted` or `warranted`  ⟺  some support lies inside the warranted premises;
* `restsOnAdded _`               ⟺  no support lies inside the unadded premises;
* `dependsOnUnclassified _`      ⟺  none inside the warranted, some inside the unadded premises.

The exclusion is that of the complement of the full family's answer field.  The forward directions are
RR-13's bridge (there for the relational catalogue); the converse is the partition argument: the three
support conditions are exclusive and exhaustive because warranted premises are unadded.
-/

set_option linter.unusedSectionVars false

namespace B1A06.ScopeConverse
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

/-- **Some support of the reply's exclusion lies inside the premises kept by `K`.**  The exclusion is
of the complement of the full field, within the catalogue `0 … size q - 1`. -/
def FamCat.SuppIn (q : S.Q) (K : ℕ → Bool) : Prop :=
  ∃ T, IsSupport (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ
      (↑(Finset.range (C.size q))) T ∧ T ⊆ {i | i < C.size q ∧ K i = true}

/-- The kept field equals the full field iff the kept premises exclude the full field's complement. -/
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

/-- The answer to `q` is the encoding of the full field. -/
theorem correct_full {q : S.Q} {a : S.A} (h : S.Correct q a) : a = F.enc q (F.fullField q) := by
  have := (F.correct q (fun _ => true) a).1 (by rw [C.keep_all]; exact h)
  exact this

/-- **A comparison run answers the reply's answer iff some support lies inside the kept premises.** -/
theorem run_eq_iff {q : S.Q} {K : ℕ → Bool} {a c : S.A} (ha : S.Correct q a)
    (hc : S.Correct (C.keep q K) c) : c = a ↔ F.SuppIn q K := by
  rw [← excludes_iff_suppIn, ← field_eq_iff_excludes, (F.correct q K c).1 hc, correct_full F ha]
  constructor
  · intro h; exact F.enc_inj q _ _ h
  · intro h; rw [h]

/-- Warranted premises are unadded. -/
theorem warranted_le_unadded (tags : List Status) (i : ℕ) (h : warrantedSet tags i = true) :
    unaddedSet tags i = true := by
  unfold warrantedSet at h; unfold unaddedSet
  cases e : statusAt tags i <;> simp_all [Status.warranted, Status.added]

theorem suppIn_mono {q : S.Q} {tags : List Status} (h : F.SuppIn q (warrantedSet tags)) :
    F.SuppIn q (unaddedSet tags) := by
  obtain ⟨T, hT, hsub⟩ := h
  exact ⟨T, hT, fun i hi => ⟨(hsub hi).1, warranted_le_unadded tags i (hsub hi).2⟩⟩

/-! ## Label ⇒ location (RR-13's direction, here for every premise-family catalogue) -/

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

omit [DecidableEq S.A] in
theorem dummy_omit : True := trivial

/-- An answered reply whose comparison runs were not refused has one of the four analysed labels. -/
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

/-- **The scope label is exactly the location of the supports** of the reply's exclusion, whenever the
reply is answered and no comparison run was refused. -/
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

end B1A06.ScopeConverse
