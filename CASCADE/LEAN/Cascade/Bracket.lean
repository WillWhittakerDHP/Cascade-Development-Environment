import Mathlib.Logic.Relation

/-!
# Cascade.Bracket — deciding a family between a bottom and a top

Let `le` be any relation on situations and `Γ` a family.  A question `q` is **monotone** along `le`
(`Bracket.Mono`) when it is carried upward: `le x y → q x → q y`.  A situation `t` **tops** `Γ`
(`Bracket.Tops`) when every member lies below `t` and `t` lies below some member; `b` **bottoms** `Γ`
(`Bracket.Bottoms`) when `b` lies below every member and some member lies below `b`.  A member that
bounds the family is the typical case (`Bracket.tops_of_mem`, `Bracket.bottoms_of_mem`).

* **The bracket theorem** (`Bracket.decides`; halves `Bracket.exists_iff`, `Bracket.forall_iff`,
  `Bracket.exists_not_iff`).  If `t` tops `Γ`, every monotone question holds somewhere in `Γ` iff it
  holds at `t`; if `b` bottoms `Γ`, it holds everywhere in `Γ` iff it holds at `b`, and fails somewhere
  iff it fails at `b`.  Two evaluations decide the family, finite or not.
* **Its converse** (`Bracket.tops_iff`, `Bracket.bottoms_iff`, `Bracket.twoSearch_iff`).  For an
  arbitrary relation, two-point search with `(b, t)` is exact for **every** monotone question iff `b`
  bottoms and `t` tops `Γ` in the reflexive–transitive closure of `le`; for a preorder the closure is
  `le` itself (`Bracket.twoSearch_iff_of_preorder`).  No nonemptiness hypothesis is needed: exactness
  forces the family to be inhabited (`Bracket.Tops.nonempty`).  In a transitive relation, `t` tops `Γ`
  iff it is equivalent to a greatest member (`Bracket.tops_iff_equiv`; dually
  `Bracket.bottoms_iff_equiv`).
* **The closure is needed.**  For the raw relation the converse fails: with no reflexive pair the
  search can be exact while nothing lies below anything (`Bracket.converse_needs_refl`), and a
  reflexive but intransitive relation can make the search exact while a member is not below the top
  (`Bracket.converse_needs_trans`).

Instances: inclusion of sets (`Cascade.Family.twoSearch_exact_iff`), the homomorphism preorder of
interpretations (`Cascade.Language.extremal_decision`), and the polarity order of an interval family
(`Cascade.Language.interval_exists_iff`, `Cascade.Language.interval_forall_iff`).
-/

namespace Cascade.Bracket

variable {M : Type*}

/-- A question is **monotone** along `le`: it is carried from a situation to every situation above
it. -/
def Mono (le : M → M → Prop) (q : M → Prop) : Prop := ∀ x y, le x y → q x → q y

/-- `t` **tops** `Γ`: every member lies below `t`, and `t` lies below some member. -/
def Tops (le : M → M → Prop) (Γ : Set M) (t : M) : Prop := (∀ m ∈ Γ, le m t) ∧ ∃ m ∈ Γ, le t m

/-- `b` **bottoms** `Γ`: `b` lies below every member, and some member lies below `b`. -/
def Bottoms (le : M → M → Prop) (Γ : Set M) (b : M) : Prop := (∀ m ∈ Γ, le b m) ∧ ∃ m ∈ Γ, le m b

variable {le : M → M → Prop} {Γ : Set M} {b t : M} {q : M → Prop}

/-- A member above every member tops the family. -/
theorem tops_of_mem (ht : t ∈ Γ) (hup : ∀ m ∈ Γ, le m t) : Tops le Γ t := ⟨hup, t, ht, hup t ht⟩

/-- A member below every member bottoms the family. -/
theorem bottoms_of_mem (hb : b ∈ Γ) (hlow : ∀ m ∈ Γ, le b m) : Bottoms le Γ b :=
  ⟨hlow, b, hb, hlow b hb⟩

theorem Tops.nonempty (h : Tops le Γ t) : Γ.Nonempty := let ⟨m, hm, _⟩ := h.2; ⟨m, hm⟩

theorem Bottoms.nonempty (h : Bottoms le Γ b) : Γ.Nonempty := let ⟨m, hm, _⟩ := h.2; ⟨m, hm⟩

/-! ## The bracket theorem -/

/-- **Soundness of the upper search**: an upper bound sees every possible `yes`. -/
theorem exists_imp (hup : ∀ m ∈ Γ, le m t) (hq : Mono le q) : (∃ m ∈ Γ, q m) → q t :=
  fun ⟨m, hm, h⟩ => hq m t (hup m hm) h

/-- **Soundness of the lower search**: a lower bound sees every possible `no`. -/
theorem not_of_exists_not (hlow : ∀ m ∈ Γ, le b m) (hq : Mono le q) : (∃ m ∈ Γ, ¬ q m) → ¬ q b :=
  fun ⟨m, hm, h⟩ hb => h (hq b m (hlow m hm) hb)

/-- **Possibility at the top.** -/
theorem exists_iff (ht : Tops le Γ t) (hq : Mono le q) : (∃ m ∈ Γ, q m) ↔ q t :=
  ⟨exists_imp ht.1 hq, fun h => let ⟨m, hm, htm⟩ := ht.2; ⟨m, hm, hq t m htm h⟩⟩

/-- **Necessity at the bottom.** -/
theorem forall_iff (hb : Bottoms le Γ b) (hq : Mono le q) : (∀ m ∈ Γ, q m) ↔ q b :=
  ⟨fun h => let ⟨m, hm, hmb⟩ := hb.2; hq m b hmb (h m hm), fun h m hm => hq b m (hb.1 m hm) h⟩

/-- **Possible failure at the bottom.** -/
theorem exists_not_iff (hb : Bottoms le Γ b) (hq : Mono le q) : (∃ m ∈ Γ, ¬ q m) ↔ ¬ q b := by
  rw [← forall_iff hb hq]
  exact ⟨fun ⟨m, hm, h⟩ hall => h (hall m hm),
    fun h => Classical.byContradiction fun hno => h fun m hm =>
      Classical.byContradiction fun hqm => hno ⟨m, hm, hqm⟩⟩

/-- **The bracket theorem.**  For an arbitrary relation `le`, if `b` and `t` are members of `Γ`, `b`
lies below every member and every member lies below `t`, then every question monotone along `le`
holds somewhere in `Γ` iff it holds at `t`, fails somewhere iff it fails at `b`, and holds everywhere
iff it holds at `b`. -/
theorem decides (hb : b ∈ Γ) (ht : t ∈ Γ) (hlow : ∀ m ∈ Γ, le b m) (hup : ∀ m ∈ Γ, le m t)
    (hq : Mono le q) :
    ((∃ m ∈ Γ, q m) ↔ q t) ∧ ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b) ∧ ((∀ m ∈ Γ, q m) ↔ q b) :=
  ⟨exists_iff (tops_of_mem ht hup) hq, exists_not_iff (bottoms_of_mem hb hlow) hq,
    forall_iff (bottoms_of_mem hb hlow) hq⟩

/-! ## The converse -/

open Relation

/-- A question monotone along `le` is monotone along its reflexive–transitive closure, and
conversely. -/
theorem mono_iff_closure : Mono le q ↔ Mono (ReflTransGen le) q := by
  constructor
  · intro hq x y hxy hx
    induction hxy with
    | refl => exact hx
    | tail _ hyz ih => exact hq _ _ hyz ih
  · intro hq x y hxy; exact hq x y (ReflTransGen.single hxy)

/-- **The upper half of the converse.**  For an arbitrary relation, the top search at `t` is exact
for every monotone question iff `t` tops `Γ` in the reflexive–transitive closure of `le`. -/
theorem tops_iff :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t)) ↔ Tops (ReflTransGen le) Γ t := by
  constructor
  · intro h
    refine ⟨fun m hm => ?_, ?_⟩
    · have hq : Mono le (fun x => ¬ ReflTransGen le x t) :=
        fun x y hxy hx hy => hx (ReflTransGen.head hxy hy)
      exact Classical.byContradiction fun hmt => ((h _ hq).1 ⟨m, hm, hmt⟩) ReflTransGen.refl
    · have hq : Mono le (fun x => ReflTransGen le t x) := fun _ _ hxy hx => hx.tail hxy
      exact (h _ hq).2 ReflTransGen.refl
  · intro ht q hq
    exact exists_iff ht (mono_iff_closure.1 hq)

/-- **The lower half of the converse.**  For an arbitrary relation, the bottom search at `b` is exact
for every monotone question iff `b` bottoms `Γ` in the reflexive–transitive closure of `le`. -/
theorem bottoms_iff :
    (∀ q, Mono le q → ((∀ m ∈ Γ, q m) ↔ q b)) ↔ Bottoms (ReflTransGen le) Γ b := by
  constructor
  · intro h
    refine ⟨fun m hm => ?_, ?_⟩
    · have hq : Mono le (fun x => ReflTransGen le b x) := fun _ _ hxy hx => hx.tail hxy
      exact (h _ hq).2 ReflTransGen.refl m hm
    · have hq : Mono le (fun x => ¬ ReflTransGen le x b) :=
        fun x y hxy hx hy => hx (ReflTransGen.head hxy hy)
      exact Classical.byContradiction fun hno =>
        ((h _ hq).1 fun m hm hmb => hno ⟨m, hm, hmb⟩) ReflTransGen.refl
  · intro hb q hq
    exact forall_iff hb (mono_iff_closure.1 hq)

/-- The lower half in the form "fails somewhere iff fails at `b`". -/
theorem bottoms_iff' :
    (∀ q, Mono le q → ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b)) ↔ Bottoms (ReflTransGen le) Γ b := by
  rw [← bottoms_iff]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  have e : (∃ m ∈ Γ, ¬ q m) ↔ ¬ ∀ m ∈ Γ, q m :=
    ⟨fun ⟨m, hm, h⟩ hall => h (hall m hm), fun h => Classical.byContradiction fun hno => h fun m hm =>
      Classical.byContradiction fun hqm => hno ⟨m, hm, hqm⟩⟩
  rw [e]
  exact ⟨fun h => ⟨fun ha => Classical.byContradiction fun hb => h.2 hb ha,
      fun hb => Classical.byContradiction fun ha => h.1 ha hb⟩,
    fun h => ⟨fun na hb => na (h.2 hb), fun nb ha => nb (h.1 ha)⟩⟩

/-- **Two-point search is exact for every monotone question iff the pair brackets the family**
(arbitrary relation; reflexive–transitive closure). -/
theorem twoSearch_iff :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t) ∧ ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b)) ↔
      Bottoms (ReflTransGen le) Γ b ∧ Tops (ReflTransGen le) Γ t := by
  rw [← tops_iff, ← bottoms_iff']
  exact ⟨fun h => ⟨fun q hq => (h q hq).2, fun q hq => (h q hq).1⟩,
    fun h q hq => ⟨h.2 q hq, h.1 q hq⟩⟩

/-- For a preorder the reflexive–transitive closure is the relation itself. -/
theorem closure_eq_of_preorder (hrefl : ∀ x, le x x)
    (htrans : ∀ x y z, le x y → le y z → le x z) : ReflTransGen le = le := by
  funext x y
  apply propext
  constructor
  · intro h
    induction h with
    | refl => exact hrefl _
    | tail _ hyz ih => exact htrans _ _ _ ih hyz
  · exact ReflTransGen.single

/-- **The converse for a preorder.**  Two-point search with `(b, t)` decides every monotone question
exactly iff `b` is a lower bound of `Γ` lying above some member and `t` an upper bound lying below some
member. -/
theorem twoSearch_iff_of_preorder (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z) :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t) ∧ ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b)) ↔
      Bottoms le Γ b ∧ Tops le Γ t := by
  rw [twoSearch_iff, closure_eq_of_preorder hrefl htrans]

/-- In a transitive relation, `t` tops `Γ` iff `t` is equivalent to a greatest member. -/
theorem tops_iff_equiv (htrans : ∀ x y z, le x y → le y z → le x z) :
    Tops le Γ t ↔ ∃ m ∈ Γ, (∀ m' ∈ Γ, le m' m) ∧ le m t ∧ le t m := by
  constructor
  · rintro ⟨hup, m, hm, htm⟩
    exact ⟨m, hm, fun m' hm' => htrans _ _ _ (hup m' hm') htm, hup m hm, htm⟩
  · rintro ⟨m, hm, hgr, hmt, htm⟩
    exact ⟨fun m' hm' => htrans _ _ _ (hgr m' hm') hmt, m, hm, htm⟩

/-- In a transitive relation, `b` bottoms `Γ` iff `b` is equivalent to a least member. -/
theorem bottoms_iff_equiv (htrans : ∀ x y z, le x y → le y z → le x z) :
    Bottoms le Γ b ↔ ∃ m ∈ Γ, (∀ m' ∈ Γ, le m m') ∧ le m b ∧ le b m := by
  constructor
  · rintro ⟨hlow, m, hm, hmb⟩
    exact ⟨m, hm, fun m' hm' => htrans _ _ _ hmb (hlow m' hm'), hmb, hlow m hm⟩
  · rintro ⟨m, hm, hle, hmb, hbm⟩
    exact ⟨fun m' hm' => htrans _ _ _ hbm (hle m' hm'), m, hm, hmb⟩

/-! ## The closure is needed for the raw relation -/

/-- **Without reflexivity the raw condition is not necessary**: for the empty relation on one point,
every question is monotone and the search at the point is exact, yet the point is not below any
member. -/
theorem converse_needs_refl :
    ∃ (le : Unit → Unit → Prop) (Γ : Set Unit) (t : Unit),
      (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t)) ∧ ¬ Tops le Γ t :=
  ⟨fun _ _ => False, Set.univ, (), fun _ _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), trivial, h⟩⟩,
    fun h => h.1 () trivial⟩

/-- The reflexive relation on `Fin 3` with the two steps `0 → 1 → 2` and no step `0 → 2`. -/
def steps (x y : Fin 3) : Prop := x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

/-- **Without transitivity the raw condition is not necessary**: along `steps`, the search at `2` is
exact for every monotone question over all of `Fin 3`, yet `0` is not below `2`. -/
theorem converse_needs_trans :
    (∀ q, Mono steps q → ((∃ m ∈ (Set.univ : Set (Fin 3)), q m) ↔ q 2)) ∧
      ¬ Tops steps Set.univ 2 := by
  refine ⟨fun q hq => ⟨?_, fun h => ⟨2, trivial, h⟩⟩, fun h => ?_⟩
  · rintro ⟨m, -, hm⟩
    have h12 : q 1 → q 2 := hq 1 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have h01 : q 0 → q 1 := hq 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    match m, hm with
    | 0, hm => exact h12 (h01 hm)
    | 1, hm => exact h12 hm
    | 2, hm => exact hm
  · rcases h.1 0 trivial with h | ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

end Cascade.Bracket
