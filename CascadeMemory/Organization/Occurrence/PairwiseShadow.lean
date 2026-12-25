import Mathlib
import Organization.Occurrence
import Cascade.Assembly

/-!
# Pairwise shadows of ternary relations, and keeping the occurrence node

A ternary relation `R : A → B → C → Prop`. Its **pairwise shadow** is the triple of its
three binary projections. The **join** of a triple `(P, Q, S)` is
`fun a b c => P a b ∧ Q a c ∧ S b c`.

* With componentwise inclusion on triples, `shadow` and `join` form a Galois connection (`shadow_gc`): `R` lies inside
  `join T` iff its shadow lies inside `T`.  So `join ∘ shadow` is a closure operator (`shadow_gc.closureOperator`),
  `join (shadow R)` is the largest relation with the shadow of `R`, and a triple is the shadow of some relation iff it
  is the shadow of its join (`shadow_gc.exists_eq_l`).
* `R` is **pairwise-decomposable** iff `join (shadow R) = R`, iff `R` is a join of some
  triple. Each fibre of `shadow` contains exactly one decomposable relation (its largest
  member), so `shadow` is injective on decomposable relations and `join ∘ shadow = id`
  exactly there.
* Parity (`Organization.Occurrence.Parity.par`) has the same shadow as the full relation on
  `Bool³` (by `Organization.Occurrence.Parity.parity`), but differs from it: `shadow` is not injective and `par` is
  not decomposable.
* A relation that is the only one with its shadow is decomposable (`decomposable_of_unique`).  The converse fails: the
  full relation on `Bool³` shares its shadow with parity (`decomposable_not_unique`).  The shadow is also injective on a
  class that contains a non-decomposable relation (`shadow_injOn_alt`).
* The cyclic triple `(≠, ≠, ≠)` on `Bool` (`Cascade.Assembly.CyclicMarginals.cyclic`)
  has every pairwise relation total, but empty join; it is the shadow of no relation.
* Keeping the occurrence node: a ternary occurrence structure `ends : O → A × (B × C)`
  (`Organization.Occurrence.img`) determines its relation, every relation is so obtained
  (`rel_occOf`), and pairwise co-occurrence at two argument positions is the shadow (`shadow_rel`).
-/

namespace Cascade.Organization.Occurrence.PairwiseShadow

variable {A B C : Type}

/-- A triple of binary relations on the three pairs of positions. -/
@[ext] structure Triple (A B C : Type) where
  ab : A → B → Prop
  ac : A → C → Prop
  bc : B → C → Prop

/-- Componentwise inclusion of triples. -/
instance : PartialOrder (Triple A B C) :=
  PartialOrder.lift (fun T => (T.ab, T.ac, T.bc)) fun _ _ h => by
    obtain ⟨h1, h⟩ := Prod.ext_iff.1 h; obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h; exact Triple.ext h1 h2 h3

/-- The pairwise shadow (three binary projections) of a ternary relation. -/
def shadow (R : A → B → C → Prop) : Triple A B C :=
  ⟨fun a b => ∃ c, R a b c, fun a c => ∃ b, R a b c, fun b c => ∃ a, R a b c⟩

/-- The natural join of a triple. -/
def join (T : Triple A B C) : A → B → C → Prop := fun a b c => T.ab a b ∧ T.ac a c ∧ T.bc b c

theorem shadow_gc : GaloisConnection (shadow (A := A) (B := B) (C := C)) join := fun _ _ =>
  ⟨fun h a b c r => ⟨h.1 a b ⟨c, r⟩, h.2.1 a c ⟨b, r⟩, h.2.2 b c ⟨a, r⟩⟩, fun h =>
    ⟨fun a b ⟨c, r⟩ => (h a b c r).1, fun a c ⟨b, r⟩ => (h a b c r).2.1, fun b c ⟨a, r⟩ => (h a b c r).2.2⟩⟩

/-- Pairwise-decomposable: the relation is the join of its own shadow. -/
def Decomposable (R : A → B → C → Prop) : Prop := join (shadow R) = R

theorem decomposable_iff_exists_join (R : A → B → C → Prop) :
    Decomposable R ↔ ∃ T : Triple A B C, join T = R :=
  ⟨fun h => ⟨_, h⟩, fun ⟨T, h⟩ => h ▸ shadow_gc.u_l_u_eq_u T⟩

theorem shadow_injOn_decomposable {R R' : A → B → C → Prop} (hR : Decomposable R)
    (hR' : Decomposable R') (h : shadow R = shadow R') : R = R' := by
  rw [← hR, ← hR', h]

theorem unique_decomposable_in_fibre (R : A → B → C → Prop) :
    ∃! R' : A → B → C → Prop, shadow R' = shadow R ∧ Decomposable R' :=
  ⟨_, ⟨shadow_gc.l_u_l_eq_l R, shadow_gc.u_l_u_eq_u _⟩, fun _ ⟨h1, h2⟩ => h2.symm.trans (congrArg join h1)⟩

/-! ## Parity: shadow is not injective -/

open Organization.Occurrence.Parity in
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

theorem shadow_not_injective : ¬ Function.Injective (shadow (A := Bool) (B := Bool) (C := Bool)) :=
  fun hinj => par_ne_top (hinj shadow_par_eq_top)

theorem top_decomposable : Decomposable (fun _ _ _ : Bool => True) :=
  le_antisymm (fun _ _ _ _ => trivial) (shadow_gc.le_u_l _)

open Organization.Occurrence.Parity in
theorem par_not_decomposable : ¬ Decomposable par :=
  fun h => par_ne_top (shadow_injOn_decomposable h top_decomposable shadow_par_eq_top)

theorem decomposable_of_unique {R : A → B → C → Prop}
    (h : ∀ R', shadow R' = shadow R → R' = R) : Decomposable R :=
  h _ (shadow_gc.l_u_l_eq_l R)

open Organization.Occurrence.Parity in
theorem decomposable_not_unique :
    Decomposable (fun _ _ _ : Bool => True) ∧
      ∃ R', R' ≠ (fun _ _ _ : Bool => True) ∧ shadow R' = shadow (fun _ _ _ : Bool => True) :=
  ⟨top_decomposable, par, par_ne_top, shadow_par_eq_top⟩

open Organization.Occurrence.Parity in
theorem shadow_injOn_alt :
    Set.InjOn (shadow (A := Bool) (B := Bool) (C := Bool))
      ({R | Decomposable R ∧ R ≠ fun _ _ _ => True} ∪ {par}) ∧ ¬ Decomposable par := by
  refine ⟨?_, par_not_decomposable⟩
  have key : ∀ R : Bool → Bool → Bool → Prop, Decomposable R →
      shadow R = shadow par → R = fun _ _ _ => True := fun R hR h =>
    shadow_injOn_decomposable hR top_decomposable (h.trans shadow_par_eq_top)
  rintro R (⟨hR, hRt⟩ | hR) R' (⟨hR', hR't⟩ | hR') h
  · exact shadow_injOn_decomposable hR hR' h
  · rw [Set.mem_singleton_iff] at hR'; subst hR'; exact absurd (key R hR h) hRt
  · rw [Set.mem_singleton_iff] at hR; subst hR; exact absurd (key R' hR' h.symm) hR't
  · rw [Set.mem_singleton_iff] at hR hR'; rw [hR, hR']

/-! ## The cyclic triple: total pairwise relations, empty join, no ternary relation -/

/-- The triple `(≠, ≠, ≠)` on `Bool`. -/
def neTriple : Triple Bool Bool Bool := ⟨(· ≠ ·), (· ≠ ·), (· ≠ ·)⟩

theorem join_neTriple_empty (a b c : Bool) : ¬ join neTriple a b c := by
  rintro ⟨h1, h2, h3⟩
  exact Cascade.Assembly.CyclicMarginals.cyclic.2.2.2 ⟨a, b, c, h1, h3, fun e => h2 e.symm⟩

theorem neTriple_total_not_shadow :
    (∀ x : Bool, ∃ y, neTriple.ab x y) ∧ ¬ ∃ R : Bool → Bool → Bool → Prop, shadow R = neTriple := by
  refine ⟨Cascade.Assembly.CyclicMarginals.cyclic.2.1, ?_⟩
  rintro ⟨R, hR⟩
  have hab : (shadow R).ab false true := by rw [hR]; exact Bool.false_ne_true
  obtain ⟨c, hc⟩ := hab
  have := shadow_gc.le_u_l R _ _ _ hc
  rw [hR] at this
  exact join_neTriple_empty _ _ _ this

/-! ## Keeping the occurrence node -/

open _root_.Organization.Occurrence

/-- The relation carried by a ternary occurrence structure `ends : O → A × (B × C)`
(an occurrence node joined to its three argument positions), via `img`. -/
def rel {O : Type} (ends : O → A × (B × C)) : A → B → C → Prop :=
  fun a b c => img ends a (b, c)

/-- The canonical occurrence structure of a relation: one occurrence per tuple. -/
def occOf (R : A → B → C → Prop) : {t : A × (B × C) // R t.1 t.2.1 t.2.2} → A × (B × C) :=
  Subtype.val

theorem rel_occOf (R : A → B → C → Prop) : rel (occOf R) = R := by
  funext a b c
  apply propext
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩; exact ht
  · intro h; exact ⟨⟨(a, (b, c)), h⟩, rfl⟩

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
theorem par_occurrence_vs_shadow :
    rel (occOf par) ≠ rel (occOf fun _ _ _ : Bool => True) ∧
      shadow (rel (occOf par)) = shadow (rel (occOf fun _ _ _ : Bool => True)) := by
  rw [rel_occOf, rel_occOf]
  exact ⟨par_ne_top, shadow_par_eq_top⟩

theorem shareW_partInc_iff {O P : Type} (ends : O → P × P) (a b : P) :
    _root_.Organization.Incidence.ShareW (partInc ends) a b ↔ ∃ i j : Bool, _root_.Organization.Incidence.ShareW
      (fun (p : Bool × P) o => (if p.1 then (ends o).1 else (ends o).2) = p.2) (i, a) (j, b) := by
  simp only [_root_.Organization.Incidence.ShareW, partInc, Bool.exists_bool]
  grind

end Cascade.Organization.Occurrence.PairwiseShadow
