import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Prod

/-!
# Acceptance tests, grants, revocation and readings

Over an arbitrary type of cases `α`:

* `J : Set α`  open cases (what the evidence leaves possible);
* `D : Set α`  cases where the rule applies and is breached;
* `K : Set α`  cases covered by a grant.

* No correction is owed in any open case iff the grant covers the open breaches (`no_owed_iff`).  That it covers every
  open case is the same test if every open case is a breach (`inter_subset_iff_of_subset`), and not in general
  (`example_tests_separate`).
* Revoking a sufficient grant removes a pair of reading and duty iff all the open cases with some attained reading are
  breaches (`disappears_iff`).  More open cases give a larger set of pairs (`pairs_mono`).
* With two clauses, each relieved by its own authority, each open case can be relieved by one authority and no one
  authority relieve them all (`ex3_gap`).
* The authority for an act may read a predicate that the act itself changes.  Validity is then a proposition `v` with
  `v ↔ f v`, and `validity_iff` says when that equation has one solution, none, or two.
* A validity condition "the work does not comply", for work that complies if approved, has a consistent value iff the
  work complies unapproved (`exists_fixed_point_iff`); read off the work without the approval, it always has one
  (`issue_time_consistent`).
* A grant that identifies its joint and one that bounds the width come apart when the width is corrected past the bound
  (`identification_vs_limit`).
-/

namespace Cascade.Inquiry.Acceptance

/-! ## Separation of tests -/

section Separation
variable {α : Type*} (J D K : Set α)

theorem inter_subset_iff_of_subset (hJD : J ⊆ D) : J ∩ D ⊆ K ↔ J ⊆ K := by
  rw [Set.inter_eq_left.mpr hJD]

/-- Correction owed in case `c` under grant `K`.  `K` is unconditional and undated: a grant valid only in the cases `V`
relieves those in `K ∩ V`, and one no longer in force relieves none. -/
def owed (D K : Set α) (c : α) : Prop := c ∈ D ∧ c ∉ K

theorem no_owed_iff :
    (∀ c ∈ J, ¬ owed D K c) ↔ J ∩ D ⊆ K := by
  constructor
  · rintro h c ⟨hJ, hD⟩
    by_contra hK
    exact h c hJ ⟨hD, hK⟩
  · rintro h c hJ ⟨hD, hK⟩
    exact hK (h ⟨hJ, hD⟩)

end Separation

/-- Two joints: the retained one and the new one. -/
inductive Joint
  | retained
  | new
  deriving DecidableEq

open Joint

theorem example_tests_separate :
    (Set.univ : Set Joint) ∩ {new} ⊆ {new} ∧
    ¬ ((Set.univ : Set Joint) ⊆ {new}) := by
  refine ⟨Set.inter_subset_right, ?_⟩
  intro h
  have := h (Set.mem_univ retained)
  simp at this

/-! ## Revocation and readings -/

section Readings
variable {α ρ : Type*}

/-- The set of (reading, correction-owed) pairs over the open cases.  Where a case `c` may be read in several
ways, the cases are the pairs `(c, x)` in which `c` can read `x`, with `r = Prod.snd`. -/
def pairs (r : α → ρ) (J : Set α) (duty : α → Prop) : Set (ρ × Prop) :=
  (fun c => (r c, duty c)) '' J

/-- Pairs without grant. -/
def P0 (r : α → ρ) (J D : Set α) : Set (ρ × Prop) := pairs r J (· ∈ D)

/-- Pairs with grant `K`. -/
def P1 (r : α → ρ) (J D K : Set α) : Set (ρ × Prop) := pairs r J (owed D K)

theorem eq_False_iff (p : Prop) : p = False ↔ ¬ p :=
  ⟨fun h hp => h ▸ hp, eq_false⟩

theorem false_not_mem_pairs_iff (r : α → ρ) (J : Set α) (duty : α → Prop) (x : ρ) :
    (x, False) ∉ pairs r J duty ↔ ∀ c ∈ J, r c = x → duty c := by
  simp only [pairs, Set.mem_image, Prod.mk.injEq, not_exists, not_and]
  constructor
  · intro h c hc hx
    by_contra hd
    exact h c hc hx ((eq_False_iff _).mpr hd)
  · intro h c hc hx hd
    exact (eq_False_iff _).mp hd (h c hc hx)

theorem false_mem_pairs_of_none (r : α → ρ) (J : Set α) (duty : α → Prop)
    (h : ∀ c ∈ J, ¬ duty c) {x : ρ} (hx : x ∈ r '' J) : (x, False) ∈ pairs r J duty := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨c, hc, by simp [(eq_False_iff _).mpr (h c hc)]⟩

variable (r : α → ρ) (J D K : Set α)

theorem P1_eq (h : J ∩ D ⊆ K) : P1 r J D K = {p | p.1 ∈ r '' J ∧ p.2 = False} := by
  ext ⟨x, b⟩
  constructor
  · rintro ⟨c, hc, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨c, hc, rfl⟩, (eq_False_iff _).mpr (((no_owed_iff J D K).mpr h) c hc)⟩
  · rintro ⟨hx, rfl⟩
    exact false_mem_pairs_of_none r J _ ((no_owed_iff J D K).mpr h) hx

theorem false_mem_P1 (h : J ∩ D ⊆ K) {x : ρ} (hx : x ∈ r '' J) : (x, False) ∈ P1 r J D K :=
  false_mem_pairs_of_none r J _ ((no_owed_iff J D K).mpr h) hx

theorem false_not_mem_P0_iff (x : ρ) :
    (x, False) ∉ P0 r J D ↔ ∀ c ∈ J, r c = x → c ∈ D :=
  false_not_mem_pairs_iff r J (· ∈ D) x

/-- Some pair before is not among those after. -/
def Disappears (Pbefore Pafter : Set (ρ × Prop)) : Prop := ∃ p ∈ Pbefore, p ∉ Pafter

theorem disappears_iff (h : J ∩ D ⊆ K) :
    Disappears (P1 r J D K) (P0 r J D) ↔ ∃ x ∈ r '' J, ∀ c ∈ J, r c = x → c ∈ D := by
  rw [Disappears, P1_eq r J D K h]
  constructor
  · rintro ⟨⟨x, b⟩, ⟨hx, hb⟩, hn⟩
    simp only at hx hb
    subst hb
    exact ⟨x, hx, (false_not_mem_P0_iff r J D x).mp hn⟩
  · rintro ⟨x, hx, hall⟩
    exact ⟨(x, False), ⟨hx, rfl⟩, (false_not_mem_P0_iff r J D x).mpr hall⟩

theorem disappears_const_iff (x₀ : ρ) (hJ : J.Nonempty) (h : J ∩ D ⊆ K) :
    Disappears (P1 (fun _ => x₀) J D K) (P0 (fun _ => x₀) J D) ↔ J ⊆ D := by
  rw [disappears_iff _ J D K h]
  constructor
  · rintro ⟨x, ⟨c, _, rfl⟩, hall⟩ d hd
    exact hall d hd rfl
  · intro hJD
    obtain ⟨c, hc⟩ := hJ
    exact ⟨x₀, ⟨c, hc, rfl⟩, fun d hd _ => hJD hd⟩

theorem pairs_mono {J J' : Set α} (duty : α → Prop) (hJ : J ⊆ J') :
    pairs r J duty ⊆ pairs r J' duty :=
  Set.image_mono hJ

end Readings

/-! ## Two clauses, two authorities -/

section TwoAuthorities
variable {α : Type*}

/-- Correction owed when authority A's grant `KA` relieves only `D1`-breaches and
authority B's grant `KB` relieves only `D2`-breaches. -/
def owed2 (D1 D2 KA KB : Set α) (c : α) : Prop :=
  (c ∈ D1 ∧ c ∉ KA) ∨ (c ∈ D2 ∧ c ∉ KB)

/-- A pair of grants suffices for the open cases. -/
def Suffices2 (J D1 D2 KA KB : Set α) : Prop := ∀ c ∈ J, ¬ owed2 D1 D2 KA KB c

end TwoAuthorities

section TwoAuthoritiesExample

/-- Both joints are open; each breaches its own clause. -/
abbrev J3 : Set Joint := Set.univ
abbrev D1 : Set Joint := {retained}
abbrev D2 : Set Joint := {new}

theorem ex3_gap :
    (∀ c ∈ J3, (∃ KA, ¬ owed2 D1 D2 KA ∅ c) ∨ (∃ KB, ¬ owed2 D1 D2 ∅ KB c)) ∧
    ¬ (∃ KA, Suffices2 J3 D1 D2 KA ∅) ∧
    ¬ (∃ KB, Suffices2 J3 D1 D2 ∅ KB) ∧
    Suffices2 J3 D1 D2 Set.univ Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    cases c
    · exact Or.inl ⟨Set.univ, by simp [owed2]⟩
    · exact Or.inr ⟨Set.univ, by simp [owed2]⟩
  · rintro ⟨KA, h⟩
    exact h new trivial (Or.inr ⟨rfl, Set.notMem_empty _⟩)
  · rintro ⟨KB, h⟩
    exact h retained trivial (Or.inl ⟨rfl, Set.notMem_empty _⟩)
  · intro c _
    simp [owed2]

end TwoAuthoritiesExample

/-! ## Self-defeating authority -/

section SelfDefeating

theorem validity_iff (f : Prop → Prop) :
    ((∃! v, v ↔ f v) ↔ (f True ↔ f False)) ∧
    ((∀ v, ¬ (v ↔ f v)) ↔ ¬ f True ∧ f False) ∧
    ((∀ v, v ↔ f v) ↔ f True ∧ ¬ f False) := by
  simp only [ExistsUnique, Prop.forall, Prop.exists]
  by_cases h : f True <;> by_cases h' : f False <;> simp [h, h']

/-- Compliance of the work: "within the base limit, or approved". -/
def comp (base v : Prop) : Prop := base ∨ v

theorem exists_fixed_point_iff (base : Prop) : (∃ v : Prop, (v ↔ ¬ comp base v)) ↔ base := by
  have := (validity_iff fun v => ¬ comp base v).2.1
  simp only [← not_exists] at this
  simpa [comp] using not_congr this

theorem issue_time_consistent (base : Prop) :
    (∃ v : Prop, (v ↔ ¬ base)) ∧ ∀ v : Prop, (v ↔ ¬ base) → comp base v := by
  refine ⟨⟨¬ base, Iff.rfl⟩, fun v h => ?_⟩
  by_cases hb : base
  · exact Or.inl hb
  · exact Or.inr (h.mpr hb)

end SelfDefeating

/-! ## Grant by identification vs grant by limit -/

section Identification

/-- Grant identifying the joint. -/
def G1 (j0 c : Joint) : Prop := c = j0
/-- Grant by limit on a width reading. -/
def G2 (width : Joint → ℕ) (c : Joint) : Prop := width c ≤ 5

def widthReported : Joint → ℕ | retained => 3 | new => 4
def widthTrue : Joint → ℕ | retained => 3 | new => 6

theorem identification_vs_limit :
    G1 new new ∧ G2 widthReported new ∧ ¬ G2 widthTrue new := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [G2, widthReported, widthTrue]

example : G1 new new ∧ ¬ G1 new retained := ⟨rfl, by simp [G1]⟩

end Identification


end Cascade.Inquiry.Acceptance
