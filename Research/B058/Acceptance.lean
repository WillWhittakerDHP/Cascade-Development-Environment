import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Prod

/-!
# B058: acceptance tests, grants, revocation and readings

Self-contained set-level lemmas over an arbitrary type of cases `α`.

* `J : Set α`  open cases (what the evidence leaves possible);
* `D : Set α`  cases where the rule applies and is breached;
* `K : Set α`  cases covered by a grant.

Relation to existing Cascade results (not imported): the monotonicity in §2
(`pairs_mono`) is `Set.image_mono`, the same lemma behind
`Cascade.Support.field_anti` (there: more premises, smaller family, smaller field;
here: more open cases, larger pair set).
-/

namespace B058.Acceptance

/-! ## §1 Separation of tests -/

section Separation
variable {α : Type*} (J D K : Set α)

/-- If every open case is a breach case, "the grant covers the open breach cases"
and "the grant covers every open case" are the same test. -/
theorem inter_subset_iff_of_subset (hJD : J ⊆ D) : J ∩ D ⊆ K ↔ J ⊆ K := by
  rw [Set.inter_eq_left.mpr hJD]

/-- A breach is possible among the open cases iff the empty grant is not enough. -/
theorem inter_nonempty_iff_not_subset_empty :
    (J ∩ D).Nonempty ↔ ¬ (J ∩ D ⊆ ∅) := by
  rw [Set.subset_empty_iff, Set.nonempty_iff_ne_empty]

theorem subset_iff_forall : J ⊆ D ↔ ∀ c ∈ J, c ∈ D := Iff.rfl

/-- Correction owed in case `c` under grant `K`. -/
def owed (D K : Set α) (c : α) : Prop := c ∈ D ∧ c ∉ K

/-- "Correction would be due in every open case absent any grant" iff `J ⊆ D`. -/
theorem owed_everywhere_without_grant_iff :
    (∀ c ∈ J, owed D ∅ c) ↔ J ⊆ D := by
  simp [owed, Set.subset_def]

/-- "Correction would be due in some open case absent any grant" iff `J ∩ D` is nonempty. -/
theorem owed_somewhere_without_grant_iff :
    (∃ c ∈ J, owed D ∅ c) ↔ (J ∩ D).Nonempty := by
  simp [owed, Set.Nonempty]

/-- A grant `K` discharges every open case iff `J ∩ D ⊆ K`. -/
theorem no_owed_iff :
    (∀ c ∈ J, ¬ owed D K c) ↔ J ∩ D ⊆ K := by
  constructor
  · rintro h c ⟨hJ, hD⟩
    by_contra hK
    exact h c hJ ⟨hD, hK⟩
  · rintro h c hJ ⟨hD, hK⟩
    exact hK (h ⟨hJ, hD⟩)

end Separation

/-- Two joints: the retained one and the new (4 mm) one. -/
inductive Joint
  | retained
  | new
  deriving DecidableEq

open Joint

/-- §1(b): the coverage test can pass while the breach is not certain. -/
theorem example_cover_without_certain_breach :
    (Set.univ : Set Joint).Nonempty ∧
    (Set.univ : Set Joint) ∩ {new} ⊆ Set.univ ∧
    ¬ ((Set.univ : Set Joint) ⊆ {new}) := by
  refine ⟨⟨new, trivial⟩, Set.subset_univ _, ?_⟩
  intro h
  have := h (Set.mem_univ retained)
  simp at this

/-- §1(b'): without `J ⊆ D` the two tests genuinely separate:
`J ∩ D ⊆ K` holds but `J ⊆ K` fails (K = {new}). -/
theorem example_tests_separate :
    (Set.univ : Set Joint) ∩ {new} ⊆ {new} ∧
    ¬ ((Set.univ : Set Joint) ⊆ {new}) := by
  refine ⟨Set.inter_subset_right, ?_⟩
  intro h
  have := h (Set.mem_univ retained)
  simp at this

/-! ## §2 Revocation and readings -/

section Readings
variable {α ρ : Type*}

/-- The set of (reading, correction-owed) pairs over the open cases. -/
def pairs (r : α → ρ) (J : Set α) (duty : α → Prop) : Set (ρ × Prop) :=
  (fun c => (r c, duty c)) '' J

/-- Pairs without grant. -/
def P0 (r : α → ρ) (J D : Set α) : Set (ρ × Prop) := pairs r J (· ∈ D)

/-- Pairs with grant `K`. -/
def P1 (r : α → ρ) (J D K : Set α) : Set (ρ × Prop) := pairs r J (owed D K)

theorem eq_False_iff (p : Prop) : p = False ↔ ¬ p :=
  ⟨fun h hp => h ▸ hp, eq_false⟩

/-- General lemma: `(x, False)` is absent iff duty holds in every open case read as `x`. -/
theorem false_not_mem_pairs_iff (r : α → ρ) (J : Set α) (duty : α → Prop) (x : ρ) :
    (x, False) ∉ pairs r J duty ↔ ∀ c ∈ J, r c = x → duty c := by
  simp only [pairs, Set.mem_image, Prod.mk.injEq, not_exists, not_and]
  constructor
  · intro h c hc hx
    by_contra hd
    exact h c hc hx ((eq_False_iff _).mpr hd)
  · intro h c hc hx hd
    exact (eq_False_iff _).mp hd (h c hc hx)

/-- If no open case is owed, every reading of an open case pairs with `False`. -/
theorem false_mem_pairs_of_none (r : α → ρ) (J : Set α) (duty : α → Prop)
    (h : ∀ c ∈ J, ¬ duty c) {x : ρ} (hx : x ∈ r '' J) : (x, False) ∈ pairs r J duty := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨c, hc, by simp [(eq_False_iff _).mpr (h c hc)]⟩

variable (r : α → ρ) (J D K K' : Set α)

/-- With a sufficient grant every pair has `False` as its second component. -/
theorem P1_eq (h : J ∩ D ⊆ K) : P1 r J D K = {p | p.1 ∈ r '' J ∧ p.2 = False} := by
  ext ⟨x, b⟩
  constructor
  · rintro ⟨c, hc, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨c, hc, rfl⟩, (eq_False_iff _).mpr (((no_owed_iff J D K).mpr h) c hc)⟩
  · rintro ⟨hx, rfl⟩
    exact false_mem_pairs_of_none r J _ ((no_owed_iff J D K).mpr h) hx

/-- §2 main theorem, first half: with a sufficient grant, `(x, False) ∈ P1` for every reading. -/
theorem false_mem_P1 (h : J ∩ D ⊆ K) {x : ρ} (hx : x ∈ r '' J) : (x, False) ∈ P1 r J D K :=
  false_mem_pairs_of_none r J _ ((no_owed_iff J D K).mpr h) hx

/-- §2 main theorem, second half: `(x, False)` is absent from the no-grant pairs iff
every open case read as `x` is a breach case. -/
theorem false_not_mem_P0_iff (x : ρ) :
    (x, False) ∉ P0 r J D ↔ ∀ c ∈ J, r c = x → c ∈ D :=
  false_not_mem_pairs_iff r J (· ∈ D) x

/-- Some pair disappears when the (sufficient) grant `K` is revoked. -/
def Disappears (Pbefore Pafter : Set (ρ × Prop)) : Prop := ∃ p ∈ Pbefore, p ∉ Pafter

/-- Revoking a sufficient grant removes a pair iff some reading `x` of an open case
has every open case read as `x` in `D`. -/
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

/-- Corollary, constant reading: on a nonempty `J`, some pair disappears on revocation
iff `J ⊆ D`. -/
theorem disappears_const_iff (x₀ : ρ) (hJ : J.Nonempty) (h : J ∩ D ⊆ K) :
    Disappears (P1 (fun _ => x₀) J D K) (P0 (fun _ => x₀) J D) ↔ J ⊆ D := by
  rw [disappears_iff _ J D K h]
  constructor
  · rintro ⟨x, ⟨c, _, rfl⟩, hall⟩ d hd
    exact hall d hd rfl
  · intro hJD
    obtain ⟨c, hc⟩ := hJ
    exact ⟨x₀, ⟨c, hc, rfl⟩, fun d hd _ => hJD hd⟩

/-- "Other grant" refinement: with `K` and `K'` both in force (`J ∩ D ⊆ K`), revoking `K`
while `K'` remains: `(x, False)` is in the before-set, and it disappears iff every open case
read as `x` is a breach not covered by `K'`. -/
theorem other_grant (h : J ∩ D ⊆ K) {x : ρ} (hx : x ∈ r '' J) :
    (x, False) ∈ P1 r J D (K ∪ K') ∧
    ((x, False) ∉ P1 r J D K' ↔ ∀ c ∈ J, r c = x → c ∈ D ∧ c ∉ K') :=
  ⟨false_mem_P1 r J D (K ∪ K') (h.trans Set.subset_union_left) hx,
   false_not_mem_pairs_iff r J (owed D K') x⟩

/-- Monotonicity: growing only the open cases (duty fixed) only grows the pair set. -/
theorem pairs_mono {J J' : Set α} (duty : α → Prop) (hJ : J ⊆ J') :
    pairs r J duty ⊆ pairs r J' duty :=
  Set.image_mono hJ

/-- Hence withdrawing evidence alone (enlarging `J`) never makes a pair disappear. -/
theorem no_disappear_of_grow {J J' : Set α} (duty : α → Prop) (hJ : J ⊆ J') :
    ¬ Disappears (pairs r J duty) (pairs r J' duty) := by
  rintro ⟨p, hp, hn⟩
  exact hn (pairs_mono r duty hJ hp)

end Readings

/-! ## §3 Two clauses, two authorities -/

section TwoAuthorities
variable {α : Type*}

/-- Correction owed when authority A's grant `KA` relieves only `D1`-breaches and
authority B's grant `KB` relieves only `D2`-breaches. -/
def owed2 (D1 D2 KA KB : Set α) (c : α) : Prop :=
  (c ∈ D1 ∧ c ∉ KA) ∨ (c ∈ D2 ∧ c ∉ KB)

/-- A pair of grants suffices for the open cases. -/
def Suffices2 (J D1 D2 KA KB : Set α) : Prop := ∀ c ∈ J, ¬ owed2 D1 D2 KA KB c

/-- Breach certain iff correction owed in every open case absent any grant. -/
theorem owed2_everywhere_without_grant_iff (J D1 D2 : Set α) :
    (∀ c ∈ J, owed2 D1 D2 ∅ ∅ c) ↔ ∀ c ∈ J, c ∈ D1 ∨ c ∈ D2 := by
  simp [owed2]

end TwoAuthorities

section TwoAuthoritiesExample

/-- Instance: `J = univ`, `D1 = {retained}`, `D2 = {new}`. -/
abbrev J3 : Set Joint := Set.univ
abbrev D1 : Set Joint := {retained}
abbrev D2 : Set Joint := {new}

/-- (i) breach certain. -/
theorem ex3_breach_certain : ∀ c ∈ J3, c ∈ D1 ∨ c ∈ D2 := by
  intro c _; cases c <;> simp

/-- (ii) the ∀∃ / ∃∀ gap: each open case can be relieved by a single authority's grant,
no single-authority grant relieves all open cases, and the pair (univ, univ) does. -/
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

/-! ## §4 Self-defeating authority -/

section SelfDefeating

/-- Compliance of the work: "within the base limit, or approved". -/
def comp (base v : Prop) : Prop := base ∨ v

/-- (a) Authority evaluated throughout force (`v ↔ ¬ comp v`): with `¬ base` there is no
consistent validity value. -/
theorem no_fixed_point (base v : Prop) (hb : ¬ base) : ¬ (v ↔ ¬ comp base v) := by
  intro h
  unfold comp at h
  have hv : ¬ v := fun hv => h.mp hv (Or.inr hv)
  exact hv (h.mpr (fun hor => hor.elim hb hv))

/-- The hypothesis `¬ base` is needed: with `base` true, `v = False` is a fixed point. -/
theorem fixed_point_of_base : (False ↔ ¬ comp True False) := by
  simp [comp]

/-- Exact characterisation: a fixed point exists iff `base` holds. -/
theorem exists_fixed_point_iff (base : Prop) : (∃ v : Prop, (v ↔ ¬ comp base v)) ↔ base := by
  constructor
  · rintro ⟨v, h⟩
    by_contra hb
    exact no_fixed_point base v hb h
  · intro hb
    exact ⟨False, by simp [comp, hb]⟩

/-- (b) Authority evaluated at issue against the base predicate (`v ↔ ¬ base`): a consistent
solution exists, and every solution makes the work comply. -/
theorem issue_time_consistent (base : Prop) :
    (∃ v : Prop, (v ↔ ¬ base)) ∧ ∀ v : Prop, (v ↔ ¬ base) → comp base v := by
  refine ⟨⟨¬ base, Iff.rfl⟩, fun v h => ?_⟩
  by_cases hb : base
  · exact Or.inl hb
  · exact Or.inr (h.mpr hb)

end SelfDefeating

/-! ## §5 Grant by identification vs grant by limit -/

section Identification

/-- Grant identifying the joint. -/
def G1 (j0 c : Joint) : Prop := c = j0
/-- Grant by limit on a width reading. -/
def G2 (width : Joint → ℕ) (c : Joint) : Prop := width c ≤ 5

def widthReported : Joint → ℕ | retained => 3 | new => 4
def widthTrue : Joint → ℕ | retained => 3 | new => 6

/-- After the reading of the new joint is corrected to 6 mm, the identifying grant still
covers it, the limit grant covered it under the reported reading but not under the true one. -/
theorem identification_vs_limit :
    G1 new new ∧ G2 widthReported new ∧ ¬ G2 widthTrue new := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [G2, widthReported, widthTrue]

/-- Additional checks (axioms of the whole section are reported by `lean_check`). -/
example : G1 new new ∧ ¬ G1 new retained := ⟨rfl, by simp [G1]⟩

end Identification

#print axioms identification_vs_limit
#print axioms ex3_gap
#print axioms disappears_const_iff
#print axioms other_grant
#print axioms exists_fixed_point_iff
#print axioms issue_time_consistent
#print axioms example_tests_separate
#print axioms no_disappear_of_grow

end B058.Acceptance
