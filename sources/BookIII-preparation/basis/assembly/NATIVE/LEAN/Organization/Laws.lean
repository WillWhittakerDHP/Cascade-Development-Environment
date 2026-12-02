import Organization.Perspectives

/-!
# Organization.Laws — laws about unnamed bearers as constraints on admissible organizations

An organization of named bearers says nothing about bearers it does not name.  A **law** is
therefore not read off the organization: it is a supplied constraint on the *classifications of all
bearers* that are admissible.  Here classes do not depend on the perspective (`C`), which loses no
generality for the questions asked.

## Results

* **Deletion-stable semantics** (`adm_eq_inter`, `adm_cons_sub`, `adm_diff_cons`): the admissible
  family under a list of laws is the intersection of the families of the single laws (with the
  named data), so deleting a law removes exactly its own constraint and nothing else, and order and
  repetition of laws are irrelevant (`adm_congr`).
* **The named organization cannot fix a law** (`named_cannot_fix`): for any unnamed bearer and any
  signature there is an admissible classification (with no law) agreeing with the named data in
  which that bearer has that signature; its cell organization is a cycle-free Harel model with both
  disjointness clauses like every cell organization (`extension_cell_wf`).  Whatever holds of the
  named bearers' organization, it is compatible with an unnamed bearer violating the law
  (`named_reading_not_law`).
* **A law does inferential work about unnamed bearers** (`law_determines`, `law_nonvacuous`,
  `open_without_law`): under a cross-perspective implication law the question "is the unnamed
  bearer in `c'` if it is in `c`?" is determined (and the family is non-empty), while without the
  law both answers occur.
* **Universal pointwise laws are allowability constraints** (`imp_pointwise`): the implication law
  holds exactly when every bearer's signature lies in an allowed set, so it can be represented by
  `Perspectives.AllowOrg`; **existential laws are not** (`exists_not_pointwise`): no allowed set of
  signatures expresses "some bearer is in class `c`".  Allowed combinations and laws are different
  kinds of supply.
* A three-perspective instance (`T3`).
-/

namespace Organization.Laws
open Organization.Perspectives

variable {β P C : Type}

/-- A classification of all bearers, named or not: in perspective `p`, bearer `b` is in class `c`. -/
abbrev Classif (β P C : Type) := P → β → C → Prop

/-- A law: a constraint on admissible classifications. -/
abbrev Law (β P C : Type) := Classif β P C → Prop

/-- Agreement with the data supplied about the named bearers. -/
def Agrees (named : Set β) (c₀ c : Classif β P C) : Prop := ∀ p, ∀ b ∈ named, ∀ x, c p b x ↔ c₀ p b x

/-- **The admissible classifications**: agreeing with the named data and satisfying every law. -/
def Adm (named : Set β) (c₀ : Classif β P C) (Ls : List (Law β P C)) : Set (Classif β P C) :=
  {c | Agrees named c₀ c ∧ ∀ L ∈ Ls, L c}

/-! ## Deletion-stable semantics -/

/-- Deleting a law only enlarges the family. -/
theorem adm_cons_sub (named : Set β) (c₀ : Classif β P C) (L : Law β P C) (Ls : List (Law β P C)) :
    Adm named c₀ (L :: Ls) ⊆ Adm named c₀ Ls :=
  fun _ ⟨ha, hl⟩ => ⟨ha, fun L' h => hl L' (List.mem_cons_of_mem _ h)⟩

/-- Deleting a law re-admits exactly the classifications violating it. -/
theorem adm_diff_cons (named : Set β) (c₀ : Classif β P C) (L : Law β P C) (Ls : List (Law β P C)) :
    Adm named c₀ Ls \ Adm named c₀ (L :: Ls) = {c | c ∈ Adm named c₀ Ls ∧ ¬ L c} := by
  ext c
  simp only [Adm, Set.mem_diff, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp, not_and]
  constructor
  · rintro ⟨⟨ha, hl⟩, h⟩; exact ⟨⟨ha, hl⟩, fun hL => h ha hL hl⟩
  · rintro ⟨⟨ha, hl⟩, hn⟩; exact ⟨⟨ha, hl⟩, fun _ hL _ => hn hL⟩

/-- **The family is the intersection of the single laws' families.** -/
theorem adm_eq_inter (named : Set β) (c₀ : Classif β P C) (Ls : List (Law β P C)) :
    Adm named c₀ Ls = {c | Agrees named c₀ c} ∩ ⋂ L ∈ Ls, Adm named c₀ [L] := by
  ext c
  simp only [Adm, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, List.mem_singleton,
    forall_eq]
  constructor
  · rintro ⟨ha, hl⟩; exact ⟨ha, fun L hL => ⟨ha, hl L hL⟩⟩
  · rintro ⟨ha, hl⟩; exact ⟨ha, fun L hL => (hl L hL).2⟩

/-- Only which laws are supplied matters, not their order or repetition. -/
theorem adm_congr (named : Set β) (c₀ : Classif β P C) {Ls Ls' : List (Law β P C)}
    (h : ∀ L, L ∈ Ls ↔ L ∈ Ls') : Adm named c₀ Ls = Adm named c₀ Ls' := by
  ext c; simp only [Adm, Set.mem_setOf_eq]
  exact and_congr_right (fun _ => ⟨fun hl L hL => hl L ((h L).2 hL), fun hl L hL => hl L ((h L).1 hL)⟩)

/-! ## What the named organization cannot fix -/

open Classical in
/-- Extend the named data by giving the unnamed bearer `u` the signature `s` (other unnamed bearers
are in no class). -/
noncomputable def extend (named : Set β) (c₀ : Classif β P C) (u : β) (s : P → Set C) :
    Classif β P C :=
  fun p b x => if b = u then x ∈ s p else if b ∈ named then c₀ p b x else False

theorem extend_agrees {named : Set β} {c₀ : Classif β P C} {u : β} (hu : u ∉ named) (s : P → Set C) :
    Agrees named c₀ (extend named c₀ u s) := by
  intro p b hb x
  have hbu : b ≠ u := fun h => hu (h ▸ hb)
  simp [extend, hbu, hb]

theorem extend_at {named : Set β} {c₀ : Classif β P C} {u : β} (s : P → Set C) (p : P) (x : C) :
    extend named c₀ u s p u x ↔ x ∈ s p := by
  simp [extend]

/-- **The named organization cannot fix the signature of an unnamed bearer**: every signature is
realized by some admissible classification with no law. -/
theorem named_cannot_fix {named : Set β} (c₀ : Classif β P C) {u : β} (hu : u ∉ named)
    (s : P → Set C) :
    ∃ c ∈ Adm named c₀ [], sig (Cl := fun _ => C) c u = s :=
  ⟨extend named c₀ u s, ⟨extend_agrees hu s, fun _ h => absurd h (List.not_mem_nil)⟩, by
    funext p; ext x; exact extend_at s p x⟩

/-- Every such extension has a well-formed cell organization (as every classification does): the
organization's own well-formedness never excludes an unnamed bearer's signature. -/
theorem extension_cell_wf (c : Classif β P C) :
    Cascade.PriorArt.Harel.CycleFree (CellOrg (Cl := fun _ => C) c) ∧
      Cascade.PriorArt.Harel.ReflexiveOrthogonalDisjoint (CellOrg (Cl := fun _ => C) c) ∧
      Cascade.PriorArt.Harel.OrthogonalDisjoint (CellOrg (Cl := fun _ => C) c) :=
  ⟨cell_cycleFree _, cell_reflexiveOD _, cell_orthogonalDisjoint _⟩

/-- A cross-perspective implication law: whoever is in `x` of `p` is in `x'` of `p'`. -/
def ImpLaw (p : P) (x : C) (p' : P) (x' : C) : Law β P C := fun c => ∀ b, c p b x → c p' b x'

/-- **The named reading of a law is not the law**: the law read on the named bearers holds in an
extension that violates the law at an unnamed bearer. -/
theorem named_reading_not_law {named : Set β} (c₀ : Classif β P C) {u : β} (hu : u ∉ named)
    {p p' : P} {x x' : C} (hne : (p, x) ≠ (p', x')) :
    ∃ c ∈ Adm named c₀ [], (∀ b ∈ named, c p b x → c p' b x' ↔ (c₀ p b x → c₀ p' b x')) ∧
      ¬ ImpLaw p x p' x' c := by
  classical
  let s : P → Set C := fun q => if q = p then {x} else ∅
  refine ⟨extend named c₀ u s, ⟨extend_agrees hu s, fun _ h => absurd h (List.not_mem_nil)⟩,
    fun b hb => ?_, fun h => ?_⟩
  · have ha := extend_agrees (c₀ := c₀) hu s
    rw [ha p b hb x, ha p' b hb x']
  · have h1 : extend named c₀ u s p u x := by rw [extend_at]; simp [s]
    have h2 := h u h1
    rw [extend_at] at h2
    simp only [s] at h2
    split_ifs at h2 with hp
    · subst hp; exact hne (by simp only [Set.mem_singleton_iff] at h2; rw [h2])
    · exact h2

/-- **Under the law the question about the unnamed bearer is determined.** -/
theorem law_determines {named : Set β} {c₀ : Classif β P C} {u : β} {p p' : P} {x x' : C} :
    ∀ c ∈ Adm named c₀ [ImpLaw p x p' x'], c p u x → c p' u x' :=
  fun _ ⟨_, hl⟩ h => hl _ (List.mem_singleton_self _) u h

/-- …and the family under the law is not vacuous: if the named data obey the law, some admissible
classification has the unnamed bearer in `x`. -/
theorem law_nonvacuous {named : Set β} (c₀ : Classif β P C) {u : β} (hu : u ∉ named)
    {p p' : P} {x x' : C} (h₀ : ∀ b ∈ named, c₀ p b x → c₀ p' b x') :
    ∃ c ∈ Adm named c₀ [ImpLaw p x p' x'], c p u x := by
  classical
  let s : P → Set C := fun q => (if q = p then {x} else ∅) ∪ (if q = p' then {x'} else ∅)
  refine ⟨extend named c₀ u s, ⟨extend_agrees hu s, ?_⟩, by rw [extend_at]; simp [s]⟩
  intro L hL
  rw [List.mem_singleton] at hL; subst hL
  intro b hb
  by_cases hbu : b = u
  · subst hbu; rw [extend_at] at hb ⊢; simp [s]
  · by_cases hbn : b ∈ named
    · have ha := extend_agrees (c₀ := c₀) hu s
      rw [ha p b hbn x] at hb; rw [ha p' b hbn x']; exact h₀ b hbn hb
    · simp [extend, hbu, hbn] at hb

/-- **Without the law the question is open**: some admissible classification has the unnamed
bearer in `x` and not in `x'`. -/
theorem open_without_law {named : Set β} (c₀ : Classif β P C) {u : β} (hu : u ∉ named)
    {p p' : P} {x x' : C} (hne : (p, x) ≠ (p', x')) :
    ∃ c ∈ Adm named c₀ [], c p u x ∧ ¬ c p' u x' := by
  obtain ⟨c, hc, -, hn⟩ := named_reading_not_law c₀ hu hne
  classical
  -- reuse the explicit extension
  let s : P → Set C := fun q => if q = p then {x} else ∅
  refine ⟨extend named c₀ u s, ⟨extend_agrees hu s, fun _ h => absurd h (List.not_mem_nil)⟩,
    by rw [extend_at]; simp [s], ?_⟩
  rw [extend_at]; simp only [s]
  split_ifs with hp
  · subst hp; intro h; simp only [Set.mem_singleton_iff] at h; exact hne (by rw [h])
  · exact id

/-! ## Pointwise laws are allowability; existential laws are not -/

/-- A law is **pointwise** when it says exactly that every bearer's signature is allowed. -/
def Pointwise (L : Law β P C) : Prop :=
  ∃ A : Set (P → Set C), ∀ c, L c ↔ ∀ b, sig (Cl := fun _ => C) c b ∈ A

/-- **The implication law is the allowability constraint** `x ∈ s p → x' ∈ s p'`. -/
theorem imp_pointwise (p p' : P) (x x' : C) : Pointwise (β := β) (ImpLaw p x p' x') :=
  ⟨{s | x ∈ s p → x' ∈ s p'}, fun _ => Iff.rfl⟩

/-- An existential law: some bearer is in class `x` of perspective `p`. -/
def ExLaw (p : P) (x : C) : Law β P C := fun c => ∃ b, c p b x

/-- **An existential law is not an allowability constraint** (two bearers, one perspective, one
class). -/
theorem exists_not_pointwise : ¬ Pointwise (ExLaw (β := Bool) (P := Unit) (C := Unit) () ()) := by
  rintro ⟨A, hA⟩
  let both : Classif Bool Unit Unit := fun _ _ _ => True
  let none' : Classif Bool Unit Unit := fun _ _ _ => False
  let one : Classif Bool Unit Unit := fun _ b _ => b = true
  have s_none : sig (Cl := fun _ => Unit) none' false = sig (Cl := fun _ => Unit) one false := by
    funext p; ext x; simp [sig, none', one]
  have h1 := (hA one).1 ⟨true, rfl⟩
  have h0 : ¬ ∀ b, sig (Cl := fun _ => Unit) none' b ∈ A := fun h => by
    obtain ⟨b, hb⟩ := (hA none').2 h; exact hb
  apply h0
  intro b
  cases b
  · rw [s_none]; exact h1 false
  · have : sig (Cl := fun _ => Unit) none' true = sig (Cl := fun _ => Unit) none' false := by
      funext p; ext x; simp [sig, none']
    rw [this, s_none]; exact h1 false

/-! ## A three-perspective instance -/

/-! **T3**: perspectives `Fin 3`, classes `Bool`, named bearers `{0, 1}` (bearer `0` in
`(true, false, false)`, bearer `1` in `(false, true, false)`), unnamed bearer `7`; the law
"perspective-0 `true` implies perspective-2 `false`".  The law holds of the named bearers, is
not fixed by them, and determines the unnamed bearer's fuel class given its assembly class. -/
namespace T3
def named : Set Nat := {0, 1}
def c₀ : Classif Nat (Fin 3) Bool := fun p b x =>
  (b = 0 ∧ x = (p = 0)) ∨ (b = 1 ∧ x = (p = 1))
def L : Law Nat (Fin 3) Bool := ImpLaw 0 true 2 false

theorem named_obey : ∀ b ∈ named, c₀ 0 b true → c₀ 2 b false := by
  intro b hb h
  rcases hb with rfl | rfl
  · simp [c₀]
  · simp [c₀] at h

theorem unnamed : (7 : Nat) ∉ named := by simp [named]

theorem determined_and_nonvacuous :
    (∀ c ∈ Adm named c₀ [L], c 0 7 true → c 2 7 false) ∧ (∃ c ∈ Adm named c₀ [L], c 0 7 true) :=
  ⟨law_determines, law_nonvacuous c₀ unnamed named_obey⟩

theorem open_without :
    ∃ c ∈ Adm named c₀ [], c 0 7 true ∧ ¬ c 2 7 false :=
  open_without_law c₀ unnamed (by decide)

end T3

end Organization.Laws
