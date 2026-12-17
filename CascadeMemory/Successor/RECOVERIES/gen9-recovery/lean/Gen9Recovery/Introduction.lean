import Cascade.Family
import Cascade.Supply
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Statuses

/-!
# Gen9Recovery.Introduction — introducing a distinction: the regularity law and the no-information law

Recovered result (Gen 9, 1March10, `CascadeGen9.BookI.Distinctions` r1; "Owner regularity hypothesis H-I" as
the Steward's freeze names it): adding a distinction that only adds information within a fixed joint family
leaves every settled verdict of an unrelated question settled the same way.  Gen 9 proved, for a projection
`π : σ' → σ` and the four statuses of yes/no questions:

* `introduction_only_adds_information` — under `Extends π F F'` and an inhabited `F'`, entailed stays entailed,
  excluded stays excluded, nothing new becomes possible;
* `pullback_statuses_iff_covers` — **given** `Extends`, every question keeps all four statuses iff `CoversOld`.

Over Version N both are consequences of two laws of the answer field — the trace law `Field.comp` and
`Field.eq_iff_forall` — and hold for questions with **any** answer type:

* `Cascade.Supply.restricting_iff`, `determined_of_restricting` — the regularity law.  Gen 9's `Extends π Γ Γ'`
  ("every new situation projects to an old one") is Version N's `Cascade.Supply.Restricting Γ Γ' π`, which is
  the definition used below.
* `fields_eq_iff_image` — the no-information law: every question read through `π` keeps its field iff
  `π '' Γ' = Γ`, i.e. iff `Restricting ∧ CoversOld` (`image_eq_iff_restricting_covers`).
* `polar_fields_eq_iff_image` — yes/no questions already suffice, and `Extends` need **not** be assumed:
  it follows.  (Gen 9's iff assumed it.)
* `statuses_iff_image` — the Gen 9 statement itself, four statuses, without the `Extends` hypothesis.
* `img`, `fields_eq_iff_img`, `img_comp` — the **relational** form Gen 9 left open (CP03: "the status laws were
  never lifted to relations"): for a relation between new and old situations the same law holds with the
  relational image, and images compose.
* `expand_restricting`, `expand_fields_iff` — introducing a distinction with constraint `I` is N's
  `Cascade.Family.expand`; the no-information law there is N's `Cascade.Family.expand_all_questions_iff`.
* `witnessed_fields_iff` — witnessing the answer `r` of the introduced distinction keeps every field iff
  every old situation admits `r` (Gen 9 `witnessed_statuses_iff`).

The Gen 9 countermodels are already Version N's: necessity needs the full question vocabulary
(`Cascade.Answer.Field.fixed_question_blind`, `Cascade.Family.expand_fixed_not_necessary`).
-/

namespace Gen9Recovery.Introduction
open Cascade.Answer Cascade.Family Gen9Recovery.Statuses
open Cascade.Supply (Restricting)

variable {M M' A : Type} {π : M' → M} {Γ : Set M} {Γ' : Set M'}

/-- Every old situation has a new one above it (Gen 9 `CoversOld`). -/
def CoversOld (π : M' → M) (Γ : Set M) (Γ' : Set M') : Prop := ∀ s, s ∈ Γ → ∃ t, t ∈ Γ' ∧ π t = s

theorem coversOld_iff : CoversOld π Γ Γ' ↔ Γ ⊆ π '' Γ' := Iff.rfl

theorem image_eq_iff_restricting_covers :
    π '' Γ' = Γ ↔ Restricting Γ Γ' π ∧ CoversOld π Γ Γ' := by
  rw [coversOld_iff]; exact Set.Subset.antisymm_iff

/-! **Regularity.**  Introducing a distinction never adds a possible answer to an old question:
`Restricting Γ Γ' π → Field Γ' (q ∘ π) ⊆ Field Γ q` is the forward half of Version N's
`Cascade.Supply.restricting_iff`. -/

/-- **A settled answer stays settled the same way**, as long as some situation remains. -/
theorem determined_of_restricting (h : Restricting Γ Γ' π) (hne : Γ'.Nonempty) {q : M → A} {a : A}
    (hd : Field.Determined Γ q a) : Field.Determined Γ' (q ∘ π) a :=
  ⟨hne, fun t ht => hd.2 (π t) (h (Set.mem_image_of_mem π ht))⟩

/-- **The no-information law, for every answer type.** -/
theorem fields_eq_iff_image :
    (∀ (B : Type) (q : M → B), Field Γ' (q ∘ π) = Field Γ q) ↔ π '' Γ' = Γ := by
  simp only [Field.comp]; exact Field.eq_iff_forall

/-- **Yes/no questions suffice, and nothing need be assumed about the projection.** -/
theorem polar_fields_eq_iff_image :
    (∀ φ : M → Prop, Field Γ' (φ ∘ π) = Field Γ φ) ↔ π '' Γ' = Γ := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      have hmem : (True : Prop) ∈ Field Γ' ((fun s => s = π t) ∘ π) := ⟨t, ht, eq_true rfl⟩
      rw [h] at hmem
      obtain ⟨s, hs, he⟩ := hmem
      have : s = π t := of_eq_true he
      exact this ▸ hs
    · intro s hs
      have hmem : (True : Prop) ∈ Field Γ (fun s' => s' = s) := ⟨s, hs, eq_true rfl⟩
      rw [← h] at hmem
      obtain ⟨t, ht, he⟩ := hmem
      exact ⟨t, ht, of_eq_true he⟩
  · intro h φ
    rw [Field.comp, h]

/-- **The Gen 9 statement**, on the four statuses, without assuming `Extends`. -/
theorem statuses_iff_image :
    (∀ φ : M → Prop, (Inconsistent Γ ↔ Inconsistent Γ') ∧ (Entailed Γ φ ↔ Entailed Γ' (φ ∘ π)) ∧
        (Excluded Γ φ ↔ Excluded Γ' (φ ∘ π)) ∧ (Mixed Γ φ ↔ Mixed Γ' (φ ∘ π))) ↔ π '' Γ' = Γ := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      -- the question "is the situation π t?" is not excluded above, so it is not excluded below
      by_contra hnot
      have hne : ∃ m, m ∈ Γ := by
        by_contra hemp
        exact ((h fun _ => True).1.1 hemp) ⟨t, ht⟩
      have hex : Excluded Γ (fun s => s = π t) := ⟨hne, fun s hs he => hnot (he ▸ hs)⟩
      exact ((h _).2.2.1.1 hex).2 t ht rfl
    · intro s hs
      by_contra hnot
      have hne : ∃ t, t ∈ Γ' := by
        by_contra hemp
        exact ((h fun _ => True).1.2 hemp) ⟨s, hs⟩
      have hex : Excluded Γ' ((fun s' => s' = s) ∘ π) := ⟨hne, fun t ht he => hnot ⟨t, ht, he⟩⟩
      exact ((h _).2.2.1.2 hex).2 s hs rfl
  · intro h φ
    have hf : Field Γ φ = Field Γ' (φ ∘ π) := by rw [Field.comp, h]
    exact statuses_eq_of_field_eq hf

/-! ## The relational form -/

/-- The old situations related to some new situation of the family. -/
def img (ρ : M' → M → Prop) (Γ' : Set M') : Set M := {s | ∃ t, t ∈ Γ' ∧ ρ t s}

theorem img_graph (π : M' → M) (Γ' : Set M') : img (fun t s => π t = s) Γ' = π '' Γ' := rfl

/-- **The no-information law for a relation**: the related old situations answer every question as the old
family does iff they are the old family. -/
theorem fields_eq_iff_img {ρ : M' → M → Prop} :
    (∀ (B : Type) (q : M → B), Field (img ρ Γ') q = Field Γ q) ↔ img ρ Γ' = Γ := Field.eq_iff_forall

/-- Regularity for a relation: if every related old situation is admissible, no answer is added. -/
theorem field_img_sub {ρ : M' → M → Prop} (h : img ρ Γ' ⊆ Γ) (q : M → A) : Field (img ρ Γ') q ⊆ Field Γ q :=
  Field.mono h q

/-- Relational images compose. -/
theorem img_comp {M'' : Type} (ρ : M' → M → Prop) (ρ' : M'' → M' → Prop) (Γ'' : Set M'') :
    img (fun u s => ∃ t, ρ' u t ∧ ρ t s) Γ'' = img ρ (img ρ' Γ'') := by
  ext s
  constructor
  · rintro ⟨u, hu, t, hut, hts⟩; exact ⟨t, ⟨u, hu, hut⟩, hts⟩
  · rintro ⟨t, ⟨u, hu, hut⟩, hts⟩; exact ⟨u, hu, t, hut, hts⟩

/-! ## Introduction by a constraint is Version N's expansion -/

variable {R : Type}

theorem expand_restricting (Γ : Set M) (I : M → Set R) : Restricting Γ (expand Γ I) Prod.fst := by
  rintro _ ⟨t, h, rfl⟩; exact h.1

/-- Gen 9 `extend_statuses_iff`, as Version N has it: every old question keeps its field iff every old
situation admits some answer of the introduced distinction. -/
theorem expand_fields_iff {I : M → Set R} :
    (∀ (B : Type) (q : M → B), Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q) ↔ ∀ m ∈ Γ, (I m).Nonempty :=
  expand_all_questions_iff.symm

/-- The family after the introduced distinction is witnessed to answer `r`. -/
def witnessed (Γ : Set M) (I : M → Set R) (r : R) : Set (M × R) := {p | p ∈ expand Γ I ∧ p.2 = r}

/-- **Witnessing an answer keeps every old field iff every old situation admits that answer.** -/
theorem witnessed_fields_iff {I : M → Set R} {r : R} :
    (∀ (B : Type) (q : M → B), Field (witnessed Γ I r) (q ∘ Prod.fst) = Field Γ q) ↔ ∀ m ∈ Γ, r ∈ I m := by
  rw [fields_eq_iff_image]
  constructor
  · intro h m hm
    have : m ∈ Prod.fst '' witnessed Γ I r := by rw [h]; exact hm
    obtain ⟨⟨m', r'⟩, ⟨⟨-, hI⟩, hr⟩, hfst⟩ := this
    simp only at hI hr hfst
    subst hr; subst hfst; exact hI
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨p, ⟨⟨hp, -⟩, -⟩, rfl⟩; exact hp
    · intro m hm; exact ⟨(m, r), ⟨⟨hm, h m hm⟩, rfl⟩, rfl⟩

end Gen9Recovery.Introduction
