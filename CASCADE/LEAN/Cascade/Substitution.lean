import Cascade.Family
import Mathlib.Data.Set.Finite.Basic

/-!
# Cascade.Substitution — replacing deleted information by entailed facts of a vocabulary

A family `Γ` of situations is the result of several pieces of information.  Delete one of them: the
family grows to `Rest ⊇ Γ`.  Can the deleted information be *replaced* — for a question `q` — by a
fact stated in the vocabulary of a **view** `v : M → V` (what the remaining information talks
about), the fact being **entailed** by `Γ` (sound) and taken from a **grammar** `G ⊆ (V → Prop)` of
admissible facts?

* `Replaceable G Γ Rest v q`: `Γ` is a nonempty part of `Rest` (a deletion), and some single
  entailed fact `φ ∈ G` determines `q` over `{s ∈ Rest | φ (v s)}`; the answer is then `Γ`'s answer
  (`Replaceable.answer`).
* `JointlyReplaceable G Γ Rest v q`: `Γ` is a nonempty part of `Rest`, and the **whole entailed
  theory** — all entailed facts of `G` together — determines `q` over `Rest`, with `Γ`'s answer.
* `Indispensable G Γ Rest v q`: `Γ` is a nonempty part of `Rest`, and no single entailed fact
  replaces the deleted information.

Without the two conditions on `Γ` the bare clause "some entailed fact determines `q`"
(`FactDetermines`) does not say that the fact gives `Γ`'s answer: on an empty `Γ` every fact is
entailed (`FactDetermines.empty`), and for `Γ` outside `Rest` an entailed fact can determine an
answer `Γ` does not have (`FactDetermines.outside`).

## Results

* **Individual facts give joint replacement** (`jointly_of_replaceable`);
  the converse holds whenever the entailed theory has a strongest member (`replaceable_of_strongest`),
  in particular for every **finite grammar closed under conjunction and containing the true fact**
  (`strongest_of_finite`, `replaceable_iff_jointly_of_finite`) and for the **full grammar** of all
  facts about the view, whose strongest entailed fact is "the view is one that `Γ` realizes"
  (`strongest_univ`).
* **The profile criterion** (full grammar): the deleted information is replaceable iff every
  situation of `Rest` whose view some member of `Γ` has gives `Γ`'s answer (`replaceable_univ_iff`);
  it is **indispensable** iff some situation of `Rest` shares its view with a member of `Γ` and
  answers differently (`indispensable_univ_iff`).  Such a witness makes `q` underdetermined under
  **every** entailed fact of **every** grammar (`underdetermined_of_witness`,
  `indispensable_of_witness`); indispensability for the full grammar implies it for every grammar
  (`indispensable_mono`).
* **Joint is not individual** (`Cofinite.jointly_not_replaceable`): for an infinite grammar closed
  under finite conjunction ("avoid this finite set"), the entailed theory determines the question
  while no single entailed fact does.

The deletion itself is a premise (`Γ ⊆ Rest`, part of the definitions), not an operation: what
counts as "the information of one source" is supplied with `Rest` and `v`.  When the substituted facts may read several sources at
once (a joint view), the same theorems apply with that view.
-/

namespace Cascade.Substitution
open Cascade.Answer

variable {M V A : Type}

/-- The facts of the grammar `G` about the view `v` that every member of `Γ` satisfies. -/
def Entailed (G : Set (V → Prop)) (Γ : Set M) (v : M → V) : Set (V → Prop) :=
  {φ | φ ∈ G ∧ ∀ s ∈ Γ, φ (v s)}

/-- `Rest` with one fact `φ` about the view added. -/
def withFact (Rest : Set M) (v : M → V) (φ : V → Prop) : Set M := {s | s ∈ Rest ∧ φ (v s)}

/-- `Rest` with the whole entailed theory added. -/
def withTheory (G : Set (V → Prop)) (Γ Rest : Set M) (v : M → V) : Set M :=
  {s | s ∈ Rest ∧ ∀ φ ∈ Entailed G Γ v, φ (v s)}

/-- **Some entailed fact determines the question** over `Rest` narrowed by the fact.  Alone, this
does not say that the answer is `Γ`'s (`FactDetermines.empty`, `FactDetermines.outside`). -/
def FactDetermines (G : Set (V → Prop)) (Γ Rest : Set M) (v : M → V) (q : M → A) : Prop :=
  ∃ φ ∈ Entailed G Γ v, ∃ a, Field.Determined (withFact Rest v φ) q a

/-- **Replaceable by one fact**: `Γ` is a nonempty part of `Rest` (the family before the deletion),
and some single entailed fact of the grammar determines the question over `Rest` narrowed by it. -/
def Replaceable (G : Set (V → Prop)) (Γ Rest : Set M) (v : M → V) (q : M → A) : Prop :=
  Γ ⊆ Rest ∧ Γ.Nonempty ∧ FactDetermines G Γ Rest v q

/-- **Replaceable jointly**: `Γ` is a nonempty part of `Rest`, and the entailed theory as a whole
determines the question. -/
def JointlyReplaceable (G : Set (V → Prop)) (Γ Rest : Set M) (v : M → V) (q : M → A) : Prop :=
  Γ ⊆ Rest ∧ Γ.Nonempty ∧ ∃ a, Field.Determined (withTheory G Γ Rest v) q a

/-- The deleted information is **indispensable** relative to the grammar: `Γ` is a nonempty part of
`Rest`, and no single entailed fact determines the question. -/
def Indispensable (G : Set (V → Prop)) (Γ Rest : Set M) (v : M → V) (q : M → A) : Prop :=
  Γ ⊆ Rest ∧ Γ.Nonempty ∧ ¬ FactDetermines G Γ Rest v q

section General
variable {G : Set (V → Prop)} {Γ Rest : Set M} {v : M → V} {q : M → A}

theorem withTheory_subset {φ : V → Prop} (hφ : φ ∈ Entailed G Γ v) :
    withTheory G Γ Rest v ⊆ withFact Rest v φ :=
  fun _ hs => ⟨hs.1, hs.2 φ hφ⟩

theorem subset_withFact (hΓ : Γ ⊆ Rest) {φ : V → Prop} (hφ : ∀ s ∈ Γ, φ (v s)) :
    Γ ⊆ withFact Rest v φ :=
  fun s hs => ⟨hΓ hs, hφ s hs⟩

theorem subset_withTheory (hΓ : Γ ⊆ Rest) : Γ ⊆ withTheory G Γ Rest v :=
  fun s hs => ⟨hΓ hs, fun _ hφ => hφ.2 s hs⟩

theorem determined_of_subset {Γ₁ Γ₂ : Set M} {a : A} (h : Field.Determined Γ₂ q a) (hs : Γ₁ ⊆ Γ₂)
    (hne : Γ₁.Nonempty) : Field.Determined Γ₁ q a :=
  ⟨hne, fun s hs' => h.2 s (hs hs')⟩

/-- **A replacing fact gives `Γ`'s answer**: the answer it determines over the narrowed `Rest` is the
answer determined over `Γ`. -/
theorem Replaceable.answer (h : Replaceable G Γ Rest v q) :
    ∃ φ ∈ Entailed G Γ v, ∃ a, Field.Determined Γ q a ∧ Field.Determined (withFact Rest v φ) q a := by
  obtain ⟨hΓ, hne, φ, hφ, a, ha⟩ := h
  exact ⟨φ, hφ, a, determined_of_subset ha (subset_withFact hΓ hφ.2) hne, ha⟩

/-- **The entailed theory, when it replaces, gives `Γ`'s answer.** -/
theorem JointlyReplaceable.answer (h : JointlyReplaceable G Γ Rest v q) :
    ∃ a, Field.Determined Γ q a ∧ Field.Determined (withTheory G Γ Rest v) q a := by
  obtain ⟨hΓ, hne, a, ha⟩ := h
  exact ⟨a, determined_of_subset ha (subset_withTheory hΓ) hne, ha⟩

/-- For a nonempty part of `Rest`, replaceability is the bare clause. -/
theorem replaceable_iff (hΓ : Γ ⊆ Rest) (hne : Γ.Nonempty) :
    Replaceable G Γ Rest v q ↔ FactDetermines G Γ Rest v q :=
  ⟨fun h => h.2.2, fun h => ⟨hΓ, hne, h⟩⟩

/-- For a nonempty part of `Rest`, indispensability is the failure of replaceability. -/
theorem indispensable_iff (hΓ : Γ ⊆ Rest) (hne : Γ.Nonempty) :
    Indispensable G Γ Rest v q ↔ ¬ Replaceable G Γ Rest v q :=
  ⟨fun h hr => h.2.2 hr.2.2, fun h => ⟨hΓ, hne, fun hf => h ⟨hΓ, hne, hf⟩⟩⟩

/-- **Individual facts give joint replacement.** -/
theorem jointly_of_replaceable (h : Replaceable G Γ Rest v q) : JointlyReplaceable G Γ Rest v q := by
  obtain ⟨hΓ, hne, φ, hφ, a, ha⟩ := h
  obtain ⟨s, hs⟩ := hne
  exact ⟨hΓ, ⟨s, hs⟩, a, determined_of_subset ha (withTheory_subset hφ) ⟨s, subset_withTheory hΓ hs⟩⟩

/-- A strongest entailed fact: entailed, and implying every entailed fact. -/
def Strongest (G : Set (V → Prop)) (Γ : Set M) (v : M → V) (φ₀ : V → Prop) : Prop :=
  φ₀ ∈ Entailed G Γ v ∧ ∀ φ ∈ Entailed G Γ v, ∀ w, φ₀ w → φ w

theorem withFact_eq_withTheory {φ₀ : V → Prop} (h : Strongest G Γ v φ₀) :
    withFact Rest v φ₀ = withTheory G Γ Rest v := by
  ext s
  exact ⟨fun hs => ⟨hs.1, fun φ hφ => h.2 φ hφ _ hs.2⟩, fun hs => ⟨hs.1, hs.2 φ₀ h.1⟩⟩

/-- **Joint replacement gives an individual fact** when the entailed theory has a strongest member. -/
theorem replaceable_of_strongest {φ₀ : V → Prop} (h : Strongest G Γ v φ₀)
    (hj : JointlyReplaceable G Γ Rest v q) : Replaceable G Γ Rest v q := by
  obtain ⟨hΓ, hne, a, ha⟩ := hj
  exact ⟨hΓ, hne, φ₀, h.1, a, by rw [withFact_eq_withTheory h]; exact ha⟩

/-- A finite grammar closed under conjunction and containing the true fact has a strongest entailed
fact: the conjunction of its entailed facts. -/
theorem strongest_of_finite (hfin : G.Finite) (htop : (fun _ => True) ∈ G)
    (hand : ∀ φ ∈ G, ∀ ψ ∈ G, (fun w => φ w ∧ ψ w) ∈ G) : ∃ φ₀, Strongest G Γ v φ₀ := by
  have key : ∀ F : Set (V → Prop), F.Finite → F ⊆ Entailed G Γ v →
      ∃ φ₀ ∈ Entailed G Γ v, ∀ φ ∈ F, ∀ w, φ₀ w → φ w := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨fun _ => True, ⟨htop, fun _ _ => trivial⟩, fun _ h => h.elim⟩
    | @insert ψ F _ _ ih =>
      intro hsub
      obtain ⟨φ₀, hφ₀, hle⟩ := ih (fun φ hφ => hsub (Set.mem_insert_of_mem _ hφ))
      have hψ := hsub (Set.mem_insert _ _)
      refine ⟨fun w => φ₀ w ∧ ψ w, ⟨hand _ hφ₀.1 _ hψ.1, fun s hs => ⟨hφ₀.2 s hs, hψ.2 s hs⟩⟩, ?_⟩
      intro φ hφ w hw
      rcases hφ with rfl | hφ
      · exact hw.2
      · exact hle φ hφ w hw.1
  obtain ⟨φ₀, hφ₀, hle⟩ := key _ (hfin.subset (fun _ h => h.1)) le_rfl
  exact ⟨φ₀, hφ₀, hle⟩

/-- **For finite grammars closed under conjunction, one fact replaces iff the entailed theory
does.** -/
theorem replaceable_iff_jointly_of_finite (hfin : G.Finite)
    (htop : (fun _ => True) ∈ G) (hand : ∀ φ ∈ G, ∀ ψ ∈ G, (fun w => φ w ∧ ψ w) ∈ G) :
    Replaceable G Γ Rest v q ↔ JointlyReplaceable G Γ Rest v q := by
  obtain ⟨φ₀, h⟩ := strongest_of_finite (Γ := Γ) (v := v) hfin htop hand
  exact ⟨jointly_of_replaceable, replaceable_of_strongest h⟩

/-! ## The full grammar: the profile criterion -/

/-- In the full grammar the strongest entailed fact is "the view is realized by a member of `Γ`". -/
theorem strongest_univ : Strongest Set.univ Γ v (fun w => w ∈ v '' Γ) :=
  ⟨⟨trivial, fun s hs => ⟨s, hs, rfl⟩⟩, fun _ hφ _ ⟨t, ht, e⟩ => e ▸ hφ.2 t ht⟩

/-- A larger grammar replaces whatever a smaller one does. -/
theorem replaceable_mono {G G' : Set (V → Prop)} (hG : G ⊆ G') (h : Replaceable G Γ Rest v q) :
    Replaceable G' Γ Rest v q := by
  obtain ⟨hΓ, hne, φ, hφ, a, ha⟩ := h
  exact ⟨hΓ, hne, φ, ⟨hG hφ.1, hφ.2⟩, a, ha⟩

/-- Indispensability for the full grammar implies indispensability for every grammar. -/
theorem indispensable_mono (h : Indispensable Set.univ Γ Rest v q) : Indispensable G Γ Rest v q :=
  ⟨h.1, h.2.1, fun hf => h.2.2 (replaceable_mono (Set.subset_univ _) ⟨h.1, h.2.1, hf⟩).2.2⟩

/-- **The profile criterion.**  For `Γ ⊆ Rest` with determined answer `a`: some fact about the view
replaces the deleted information iff every situation of `Rest` whose view is realized in `Γ` gives
`a`. -/
theorem replaceable_univ_iff {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Replaceable Set.univ Γ Rest v q ↔ ∀ s ∈ Rest, (∃ t ∈ Γ, v t = v s) → q s = a := by
  constructor
  · rintro ⟨-, -, φ, hφ, b, hb⟩ s hs ⟨t, ht, e⟩
    have hb' : b = a := by
      obtain ⟨u, hu⟩ := hd.1
      rw [← hb.2 u (subset_withFact hΓ hφ.2 hu), hd.2 u hu]
    rw [← hb']
    exact hb.2 s ⟨hs, e ▸ hφ.2 t ht⟩
  · intro h
    refine ⟨hΓ, hd.1, _, strongest_univ.1, a, ?_⟩
    obtain ⟨u, hu⟩ := hd.1
    exact ⟨⟨u, hΓ hu, u, hu, rfl⟩, fun s ⟨hs, t, ht, e⟩ => h s hs ⟨t, ht, e⟩⟩

/-- **Indispensability, exactly** (full grammar): some situation of `Rest` shares its view with a
member of `Γ` and answers differently. -/
theorem indispensable_univ_iff {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Indispensable Set.univ Γ Rest v q ↔ ∃ s ∈ Rest, ∃ t ∈ Γ, v s = v t ∧ q s ≠ q t := by
  rw [indispensable_iff hΓ hd.1, replaceable_univ_iff hΓ hd]
  constructor
  · intro h
    by_contra hno
    apply h
    intro s hs ⟨t, ht, e⟩
    by_contra hne
    exact hno ⟨s, hs, t, ht, e.symm, by rw [hd.2 t ht]; exact hne⟩
  · rintro ⟨s, hs, t, ht, e, hne⟩ h
    exact hne ((h s hs ⟨t, ht, e.symm⟩).trans (hd.2 t ht).symm)

/-- **A witness defeats every entailed fact of every grammar**: if a situation of `Rest` shares its
view with a member of `Γ ⊆ Rest` and answers differently, the question is underdetermined under
every fact about the view that `Γ` entails. -/
theorem underdetermined_of_witness (hΓ : Γ ⊆ Rest) {s t : M} (hs : s ∈ Rest) (ht : t ∈ Γ)
    (e : v s = v t) (hne : q s ≠ q t) {φ : V → Prop} (hφ : ∀ u ∈ Γ, φ (v u)) :
    Field.Underdetermined (withFact Rest v φ) q :=
  ⟨s, ⟨hs, e ▸ hφ t ht⟩, t, subset_withFact hΓ hφ ht, hne⟩

theorem indispensable_of_witness (hΓ : Γ ⊆ Rest) {s t : M} (hs : s ∈ Rest) (ht : t ∈ Γ)
    (e : v s = v t) (hne : q s ≠ q t) : Indispensable G Γ Rest v q := by
  refine ⟨hΓ, ⟨t, ht⟩, ?_⟩
  rintro ⟨φ, hφ, a, ha⟩
  exact Field.determined_not_underdetermined ha (underdetermined_of_witness hΓ hs ht e hne hφ.2)

end General

/-! ## Why the definitions carry `Γ ⊆ Rest` and `Γ.Nonempty` -/

namespace FactDetermines

/-- **On an empty family every fact is entailed**: the true fact determines "which number?" over
`{0}`, while the empty family has no answer at all. -/
theorem empty :
    FactDetermines (Set.univ : Set (Unit → Prop)) (∅ : Set ℕ) ({0} : Set ℕ) (fun _ => ()) id ∧
      (¬ ∃ a, Field.Determined (∅ : Set ℕ) id a) ∧
      ¬ Replaceable (Set.univ : Set (Unit → Prop)) (∅ : Set ℕ) ({0} : Set ℕ) (fun _ => ()) id := by
  refine ⟨⟨fun _ => True, ⟨trivial, fun s hs => hs.elim⟩, 0, ⟨0, rfl, trivial⟩, fun s hs => hs.1⟩,
    fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, h0⟩ := h.1; simp at h0
  · obtain ⟨_, h0⟩ := h.2.1; simp at h0

/-- **Outside `Rest` an entailed fact can determine another answer**: with `Γ = {1}` and
`Rest = {0}`, the true fact determines the answer `0` over `Rest`, while `Γ`'s answer is `1`. -/
theorem outside :
    FactDetermines (Set.univ : Set (Unit → Prop)) ({1} : Set ℕ) ({0} : Set ℕ) (fun _ => ()) id ∧
      Field.Determined ({1} : Set ℕ) id 1 ∧
      Field.Determined (withFact ({0} : Set ℕ) (fun _ => ()) (fun _ => True)) id 0 ∧
      ¬ Replaceable (Set.univ : Set (Unit → Prop)) ({1} : Set ℕ) ({0} : Set ℕ) (fun _ => ()) id := by
  refine ⟨⟨fun _ => True, ⟨trivial, fun _ _ => trivial⟩, 0, ⟨0, rfl, trivial⟩, fun s hs => hs.1⟩,
    ⟨⟨1, rfl⟩, fun s hs => hs⟩, ⟨⟨0, rfl, trivial⟩, fun s hs => hs.1⟩, fun h => ?_⟩
  have := h.1 (rfl : (1 : ℕ) ∈ ({1} : Set ℕ))
  simp at this

end FactDetermines

/-! ## Joint is not individual -/

namespace Cofinite

/-- Facts "the view avoids the finite set `F`", for finite `F` not containing `0`. -/
def avoid : Set (ℕ → Prop) := {φ | ∃ F : Finset ℕ, 0 ∉ F ∧ φ = fun w => w ∉ F}

theorem top_mem : (fun _ => True) ∈ avoid := ⟨∅, by simp, by funext w; simp⟩

theorem and_mem : ∀ φ ∈ avoid, ∀ ψ ∈ avoid, (fun w => φ w ∧ ψ w) ∈ avoid := by
  rintro _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩
  exact ⟨F ∪ F', by simp [hF, hF'], by funext w; simp [not_or]⟩

/-- The family `{0}` inside all of `ℕ`, the question "is it `0`?". -/
def zero : Set ℕ := {0}

def isZero (n : ℕ) : Bool := decide (n = 0)

/-- **Jointly the entailed facts determine the question; no single one does**: the grammar is closed
under conjunction and contains the true fact, but is infinite. -/
theorem jointly_not_replaceable :
    JointlyReplaceable avoid zero Set.univ id isZero ∧ ¬ Replaceable avoid zero Set.univ id isZero := by
  constructor
  · refine ⟨Set.subset_univ _, ⟨0, rfl⟩, true, ⟨0, trivial, fun φ hφ => hφ.2 0 rfl⟩, fun s ⟨_, hs⟩ => ?_⟩
    by_contra hne
    have hs0 : s ≠ 0 := by intro h; subst h; exact hne rfl
    have := hs (fun w => w ∉ ({s} : Finset ℕ)) ⟨⟨{s}, by simp [Ne.symm hs0], rfl⟩,
      fun u hu => by simp [show u = 0 from hu, Ne.symm hs0]⟩
    exact this (by simp)
  · rintro ⟨-, -, φ, ⟨⟨F, hF, rfl⟩, -⟩, a, ha⟩
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (insert 0 F)
    have hm0 : m ≠ 0 := fun h => hm (by simp [h])
    have hmF : m ∉ F := fun h => hm (Finset.mem_insert_of_mem h)
    have h0 := ha.2 0 ⟨trivial, hF⟩
    have h1 := ha.2 m ⟨trivial, hmF⟩
    rw [← h1] at h0
    simp [isZero, hm0] at h0

end Cofinite

end Cascade.Substitution
