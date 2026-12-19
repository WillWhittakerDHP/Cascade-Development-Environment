import Mathlib
import Organization.Occurrence
import Cascade.Assembly

/-!
# B023 Target E: pairwise shadows of ternary relations, and keeping the occurrence node

A ternary relation `R : A → B → C → Prop`. Its **pairwise shadow** is the triple of its
three binary projections. The **join** of a triple `(P, Q, S)` is
`fun a b c => P a b ∧ Q a c ∧ S b c`.

* `join ∘ shadow` is a closure operator: `R ≤ join (shadow R)` and
  `shadow (join (shadow R)) = shadow R`. `join (shadow R)` is the largest relation with the
  shadow of `R`.
* `R` is **pairwise-decomposable** iff `join (shadow R) = R`, iff `R` is a join of some
  triple. Each fibre of `shadow` contains exactly one decomposable relation (its largest
  member), so `shadow` is injective on decomposable relations and `join ∘ shadow = id`
  exactly there.
* Parity (`Organization.Occurrence.Parity.par`, release 1.0.1) has the same shadow as the
  full relation on `Bool³` (from the release theorem `Organization.Occurrence.Parity.parity`),
  but differs from it: `shadow` is not injective and `par` is not decomposable.
* The cyclic triple `(≠, ≠, ≠)` on `Bool` (release `Cascade.Assembly.CyclicMarginals.cyclic`)
  has every pairwise relation total, but empty join; it is the shadow of no relation.
* Keeping the occurrence node: a ternary occurrence structure `ends : O → A × (B × C)`
  (release `Organization.Occurrence.img`) determines its relation exactly, and forgetting
  the occurrence node (pairwise co-occurrence) yields precisely the shadow.
-/

namespace Research.B023.PairwiseShadow

variable {A B C : Type}

/-- A triple of binary relations on the three pairs of positions. -/
@[ext] structure Triple (A B C : Type) where
  ab : A → B → Prop
  ac : A → C → Prop
  bc : B → C → Prop

/-- Componentwise inclusion of triples. -/
def Triple.Le (T T' : Triple A B C) : Prop :=
  (∀ a b, T.ab a b → T'.ab a b) ∧ (∀ a c, T.ac a c → T'.ac a c) ∧ (∀ b c, T.bc b c → T'.bc b c)

/-- The pairwise shadow (three binary projections) of a ternary relation. -/
def shadow (R : A → B → C → Prop) : Triple A B C :=
  ⟨fun a b => ∃ c, R a b c, fun a c => ∃ b, R a b c, fun b c => ∃ a, R a b c⟩

/-- The natural join of a triple. -/
def join (T : Triple A B C) : A → B → C → Prop := fun a b c => T.ab a b ∧ T.ac a c ∧ T.bc b c

theorem le_join_shadow (R : A → B → C → Prop) {a b c} (h : R a b c) :
    join (shadow R) a b c :=
  ⟨⟨c, h⟩, ⟨b, h⟩, ⟨a, h⟩⟩

theorem shadow_join_le (T : Triple A B C) : (shadow (join T)).Le T :=
  ⟨fun _ _ ⟨_, h⟩ => h.1, fun _ _ ⟨_, h⟩ => h.2.1, fun _ _ ⟨_, h⟩ => h.2.2⟩

theorem join_mono {T T' : Triple A B C} (h : T.Le T') {a b c} :
    join T a b c → join T' a b c :=
  fun ⟨h1, h2, h3⟩ => ⟨h.1 _ _ h1, h.2.1 _ _ h2, h.2.2 _ _ h3⟩

/-- `join ∘ shadow` is idempotent on shadows. -/
theorem shadow_join_shadow (R : A → B → C → Prop) : shadow (join (shadow R)) = shadow R := by
  ext a b
  · exact ⟨fun ⟨_, h⟩ => h.1, fun ⟨c, h⟩ => ⟨c, le_join_shadow R h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.2.1, fun ⟨c, h⟩ => ⟨c, le_join_shadow R h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.2.2, fun ⟨c, h⟩ => ⟨c, le_join_shadow R h⟩⟩

/- `join (shadow R)` is the largest relation with the same shadow as `R`: `le_join_shadow` at a
relation with that shadow. -/
example {R R' : A → B → C → Prop} (h : shadow R' = shadow R) {a b c}
    (hr : R' a b c) : join (shadow R) a b c := by
  rw [← h]; exact le_join_shadow R' hr

/-- Pairwise-decomposable: the relation is the join of its own shadow. -/
def Decomposable (R : A → B → C → Prop) : Prop := join (shadow R) = R

/-- Decomposable iff in the range of `join`. -/
theorem decomposable_iff_exists_join (R : A → B → C → Prop) :
    Decomposable R ↔ ∃ T : Triple A B C, join T = R := by
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨T, rfl⟩
    funext a b c
    apply propext
    exact ⟨fun h => join_mono (shadow_join_le T) h, fun h => le_join_shadow _ h⟩

theorem join_shadow_decomposable (R : A → B → C → Prop) : Decomposable (join (shadow R)) :=
  (decomposable_iff_exists_join _).2 ⟨_, rfl⟩

/-- **Injectivity on decomposable relations.** -/
theorem shadow_injOn_decomposable {R R' : A → B → C → Prop} (hR : Decomposable R)
    (hR' : Decomposable R') (h : shadow R = shadow R') : R = R' := by
  rw [← hR, ← hR', h]

/-- Each fibre of `shadow` has exactly one decomposable member, namely `join (shadow R)`. -/
theorem unique_decomposable_in_fibre (R : A → B → C → Prop) :
    ∃! R' : A → B → C → Prop, shadow R' = shadow R ∧ Decomposable R' :=
  ⟨join (shadow R), ⟨shadow_join_shadow R, join_shadow_decomposable R⟩,
    fun _ ⟨h1, h2⟩ => shadow_injOn_decomposable h2 (join_shadow_decomposable R)
      (h1.trans (shadow_join_shadow R).symm)⟩

/-! ## Parity: shadow is not injective -/

open Organization.Occurrence.Parity in
/-- The pairwise shadows of parity equal those of the full relation on `Bool³`
(derived from the release theorem `parity`). -/
theorem shadow_par_eq_top : shadow par = shadow (fun _ _ _ : Bool => True) := by
  obtain ⟨h1, h2, h3, -⟩ := parity
  ext a b
  · exact ⟨fun _ => ⟨false, trivial⟩, fun _ => h1 a b⟩
  · exact ⟨fun _ => ⟨false, trivial⟩, fun _ => h2 a b⟩
  · exact ⟨fun _ => ⟨false, trivial⟩, fun _ => h3 a b⟩

open Organization.Occurrence.Parity in
theorem par_ne_top : par ≠ fun _ _ _ : Bool => True := by
  intro h
  exact parity.2.2.2 (fun x y z => by rw [h]; trivial)

/-- **`shadow` is not injective.** -/
theorem shadow_not_injective : ¬ Function.Injective (shadow (A := Bool) (B := Bool) (C := Bool)) :=
  fun hinj => par_ne_top (hinj shadow_par_eq_top)

open Organization.Occurrence.Parity in
/-- Parity is not pairwise-decomposable: its join-of-shadows is the full relation. -/
theorem par_not_decomposable : ¬ Decomposable par := by
  intro h
  apply par_ne_top
  rw [← h, shadow_par_eq_top]
  funext a b c
  exact propext ⟨fun _ => trivial, fun _ => ⟨⟨c, trivial⟩, ⟨b, trivial⟩, ⟨a, trivial⟩⟩⟩

/-- The full relation is decomposable (it is the decomposable member of parity's fibre). -/
theorem top_decomposable : Decomposable (fun _ _ _ : Bool => True) := by
  funext a b c
  exact propext ⟨fun _ => trivial, fun _ => ⟨⟨c, trivial⟩, ⟨b, trivial⟩, ⟨a, trivial⟩⟩⟩

/-! ## The cyclic triple: total pairwise relations, empty join, no ternary relation -/

/-- The triple `(≠, ≠, ≠)` on `Bool`. -/
def neTriple : Triple Bool Bool Bool := ⟨(· ≠ ·), (· ≠ ·), (· ≠ ·)⟩

theorem join_neTriple_empty (a b c : Bool) : ¬ join neTriple a b c := by
  rintro ⟨h1, h2, h3⟩
  exact Cascade.Assembly.CyclicMarginals.cyclic.2.2.2 ⟨a, b, c, h1, h3, fun e => h2 e.symm⟩

/-- Every component of the cyclic triple is total (from the release theorem), yet it is the
shadow of no ternary relation. -/
theorem neTriple_total_not_shadow :
    (∀ x : Bool, ∃ y, neTriple.ab x y) ∧ ¬ ∃ R : Bool → Bool → Bool → Prop, shadow R = neTriple := by
  refine ⟨Cascade.Assembly.CyclicMarginals.cyclic.2.1, ?_⟩
  rintro ⟨R, hR⟩
  have hab : (shadow R).ab false true := by rw [hR]; exact Bool.false_ne_true
  obtain ⟨c, hc⟩ := hab
  have := le_join_shadow R hc
  rw [hR] at this
  exact join_neTriple_empty _ _ _ this

/-! ## Keeping the occurrence node -/

open Organization.Occurrence

/-- The relation carried by a ternary occurrence structure `ends : O → A × (B × C)`
(an occurrence node joined to its three argument positions), via the release's `img`. -/
def rel {O : Type} (ends : O → A × (B × C)) : A → B → C → Prop :=
  fun a b c => img ends a (b, c)

/-- The canonical occurrence structure of a relation: one occurrence per tuple. -/
def occOf (R : A → B → C → Prop) : {t : A × (B × C) // R t.1 t.2.1 t.2.2} → A × (B × C) :=
  Subtype.val

/-- The occurrence structure recovers the relation exactly. -/
theorem rel_occOf (R : A → B → C → Prop) : rel (occOf R) = R := by
  funext a b c
  apply propext
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩; exact ht
  · intro h; exact ⟨⟨(a, (b, c)), h⟩, rfl⟩

/-- Hence relations are determined by their occurrence structures' images (keeping the
occurrence node loses nothing). -/
theorem occ_determines {R R' : A → B → C → Prop}
    (h : rel (occOf R) = rel (occOf R')) : R = R' := by
  rwa [rel_occOf, rel_occOf] at h

/-- Forgetting the occurrence node: pairwise co-occurrence at two argument positions is
exactly the pairwise shadow of the carried relation. -/
theorem shadow_rel {O : Type} (ends : O → A × (B × C)) :
    shadow (rel ends) =
      ⟨fun a b => ∃ o, (ends o).1 = a ∧ (ends o).2.1 = b,
       fun a c => ∃ o, (ends o).1 = a ∧ (ends o).2.2 = c,
       fun b c => ∃ o, (ends o).2.1 = b ∧ (ends o).2.2 = c⟩ := by
  ext x y
  · constructor
    · rintro ⟨c, o, ho⟩; exact ⟨o, by rw [ho], by rw [ho]⟩
    · rintro ⟨o, rfl, rfl⟩; exact ⟨(ends o).2.2, o, rfl⟩
  · constructor
    · rintro ⟨b, o, ho⟩; exact ⟨o, by rw [ho], by rw [ho]⟩
    · rintro ⟨o, rfl, rfl⟩; exact ⟨(ends o).2.1, o, rfl⟩
  · constructor
    · rintro ⟨a, o, ho⟩; exact ⟨o, by rw [ho], by rw [ho]⟩
    · rintro ⟨o, rfl, rfl⟩; exact ⟨(ends o).1, o, rfl⟩

open Organization.Occurrence.Parity in
/-- **The parity witness, both ways.** The occurrence structures of `par` and of the full
relation on `Bool³` carry different relations, while their pairwise co-occurrence data
(their shadows) coincide. -/
theorem par_occurrence_vs_shadow :
    rel (occOf par) ≠ rel (occOf fun _ _ _ : Bool => True) ∧
      shadow (rel (occOf par)) = shadow (rel (occOf fun _ _ _ : Bool => True)) := by
  rw [rel_occOf, rel_occOf]
  exact ⟨par_ne_top, shadow_par_eq_top⟩

end Research.B023.PairwiseShadow
