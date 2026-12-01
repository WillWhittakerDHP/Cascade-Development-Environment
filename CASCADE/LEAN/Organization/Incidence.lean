import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-!
# Organization.Incidence — one incidence relation and what it can and cannot distinguish

An **incidence** is a relation `I : M → W → Prop` between a participant carrier `M` and a whole
carrier `W`.  Nothing is assumed about either carrier: a "whole" is only something participants
can be incident to.  The fibre of a whole is `fib I w = {m | I m w}`.

## What is proved
* **The two projections** (`ShareW`: shared whole on `M`, the composite `I ; Iᵒᵖ`; `ShareM`: shared
  member on `W`, the composite `Iᵒᵖ ; I`) are symmetric (`shareM_symm`), reflexive **exactly** on
  the inhabited side (`shareM_self_iff`: a whole shares a member with itself iff its fibre is
  nonempty — distinct empty wholes show it, `EmptyWholes`), and not transitive (`OverlapChain`).  Their
  transitive closures are equivalence relations on the inhabited side (`shareM_tc_equivalence`),
  and only there.
* **Extension versus identity.**  `fib I` is injective exactly when no two wholes have the same
  fibre (`Extensional`); two distinct empty wholes refute it (`EmptyWholes.not_extensional`).  A predicate
  of wholes factors through the fibre iff it is invariant under equal fibres
  (`factors_through_fib_iff`); `ShareM` is of that kind (`shareM_fib_invariant`; fibre inclusion and
  the quantified lifts of `Organization.Lift`, which read wholes only through their fibres, are
  fibre-invariant by definition, not by a separate theorem here), while *equality of wholes* is
  not (`EmptyWholes.eq_not_extensional`).  So a
  class of queries is answerable from extensions exactly when each of its queries is
  fibre-invariant; names matter for the rest.
* **The polarity (Galois connection) of an incidence** — prior art: Birkhoff's polarities
  (*Lattice Theory*, 1940) and Ganter–Wille formal concept analysis (1999).  `up U` is the set of
  wholes containing all of `U`, `down V` the set of participants in all of `V`; `U ⊆ down V ↔
  V ⊆ up U` (`polarity`).  `down ∘ up` is a closure operator (`cl_extensive`, `cl_mono`,
  `cl_idem`) whose closed sets are exactly the intersections of fibres (`cl_eq_sInter`), every
  fibre is closed (`fib_closed`), and closed sets are closed under intersection
  (`closed_inter`).  This is the "grouping determined by the incidence": the smallest
  set of participants that every whole containing `U` contains.  It is distinct from Book I's
  family hull `Cascade.Family.hull_gc`, which is a Galois connection between *families of
  situations* and intervals, not between participants and wholes of one situation.
* **Existential and universal images** form the covariant adjunction
  `exImg U ⊆ V ↔ U ⊆ allPre V` (`img_gc`), with the empty-fibre behaviour made explicit
  (`allPre_of_no_whole`: a participant incident to nothing is in every universal preimage).
* **Hierarchy.**  For an immediate-subwhole relation `child` (`child w v`: `v` is an immediate
  subwhole of `w`), inherited membership `IStar` (through `σ*`, reflexive) contains immediate
  membership; they coincide **iff** the incidence is nest-closed (`istar_eq_iff_nestClosed`).
  The strict variant `IPlus` (through `σ⁺`) need not contain immediate membership
  (`Nesting.iplus_misses_immediate`), so σ⁺ and σ* give different inherited memberships.
  An inhabited shared subwhole gives a shared inherited member
  (`share_of_inhabited_sharedSub`); a shared *empty* subwhole gives none (`Nesting.empty_shared_sub`).
  Two fibres can overlap with **neither containing the other**, with one inhabited and one empty
  shared subwhole (`SharedSubwholes`); the smaller `Nesting` fixture has two wholes with equal
  fibres.
* **Co-membership is not adjacency.**  One incidence is compatible with different link relations
  among its participants, and a route grammar that counts co-membership as a step reaches what the
  links alone do not (`CoMembership`).
-/

namespace Organization.Incidence


section General

variable {M : Type} {W : Type} (I : M → W → Prop)

/-- The fibre of a whole: its participants. -/
def fib (w : W) : Set M := {m | I m w}

/-- The wholes a participant is incident to. -/
def wholesOf (m : M) : Set W := {w | I m w}

/-- Shared member, on wholes: `Iᵒᵖ ; I`. -/
def ShareM (w w' : W) : Prop := ∃ m, I m w ∧ I m w'

/-- Shared whole (co-membership), on participants: `I ; Iᵒᵖ`. -/
def ShareW (m m' : M) : Prop := ∃ w, I m w ∧ I m' w

/-- The dual incidence swaps the carriers. -/
def dual : W → M → Prop := fun w m => I m w

theorem shareW_dual (w w' : W) : ShareW (dual I) w w' ↔ ShareM I w w' := Iff.rfl
theorem shareM_dual (m m' : M) : ShareM (dual I) m m' ↔ ShareW I m m' := Iff.rfl

theorem shareM_symm {w w' : W} : ShareM I w w' → ShareM I w' w :=
  fun ⟨m, h, h'⟩ => ⟨m, h', h⟩

theorem shareW_symm {m m' : M} : ShareW I m m' → ShareW I m' m :=
  fun ⟨w, h, h'⟩ => ⟨w, h', h⟩

/-- **Reflexivity holds exactly on inhabited wholes.** -/
theorem shareM_self_iff (w : W) : ShareM I w w ↔ (fib I w).Nonempty :=
  ⟨fun ⟨m, h, _⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨m, h, h⟩⟩

theorem shareW_self_iff (m : M) : ShareW I m m ↔ (wholesOf I m).Nonempty :=
  ⟨fun ⟨w, h, _⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, h, h⟩⟩

theorem shareM_left_inhabited {w w' : W} (h : ShareM I w w') : (fib I w).Nonempty :=
  let ⟨m, hm, _⟩ := h; ⟨m, hm⟩

/-- The transitive closure of shared membership never reaches an empty whole. -/
theorem shareM_tc_inhabited {w w' : W} (h : Relation.TransGen (ShareM I) w w') :
    (fib I w).Nonempty ∧ (fib I w').Nonempty := by
  induction h with
  | single h => exact ⟨shareM_left_inhabited I h, shareM_left_inhabited I (shareM_symm I h)⟩
  | tail _ h ih => exact ⟨ih.1, shareM_left_inhabited I (shareM_symm I h)⟩

theorem shareM_tc_symm {w w' : W} (h : Relation.TransGen (ShareM I) w w') :
    Relation.TransGen (ShareM I) w' w := by
  induction h with
  | single h => exact Relation.TransGen.single (shareM_symm I h)
  | tail _ h ih => exact Relation.TransGen.head (shareM_symm I h) ih

/-- The inhabited wholes. -/
def Inhabited' : Type := {w : W // (fib I w).Nonempty}

/-- **The transitive closure of shared membership is an equivalence on inhabited wholes.** -/
theorem shareM_tc_equivalence :
    Equivalence (fun a b : Inhabited' I => Relation.TransGen (ShareM I) a.1 b.1) where
  refl a := Relation.TransGen.single ((shareM_self_iff I a.1).2 a.2)
  symm h := shareM_tc_symm I h
  trans h h' := Relation.TransGen.trans h h'

/-! ## Extension versus identity -/

/-- Distinct wholes have distinct fibres. -/
def Extensional : Prop := Function.Injective (fib I)

/-- A predicate of wholes factors through the fibre iff it is invariant under equal fibres. -/
theorem factors_through_fib_iff (Φ : W → Prop) :
    (∃ φ : Set M → Prop, ∀ w, Φ w ↔ φ (fib I w)) ↔
      ∀ w w', fib I w = fib I w' → (Φ w ↔ Φ w') := by
  constructor
  · rintro ⟨φ, hφ⟩ w w' he; rw [hφ, hφ, he]
  · intro h
    refine ⟨fun S => ∃ w, fib I w = S ∧ Φ w, fun w => ⟨fun hw => ⟨w, rfl, hw⟩, ?_⟩⟩
    rintro ⟨w', he, hw'⟩; exact (h w' w he).1 hw'

/-- Shared membership is a function of the two fibres. -/
theorem shareM_fib_invariant {w₁ w₂ w₁' w₂' : W} (h₁ : fib I w₁ = fib I w₁')
    (h₂ : fib I w₂ = fib I w₂') : ShareM I w₁ w₂ ↔ ShareM I w₁' w₂' := by
  constructor
  · rintro ⟨m, a, b⟩
    refine ⟨m, ?_, ?_⟩
    · have : m ∈ fib I w₁ := a; rw [h₁] at this; exact this
    · have : m ∈ fib I w₂ := b; rw [h₂] at this; exact this
  · rintro ⟨m, a, b⟩
    refine ⟨m, ?_, ?_⟩
    · have : m ∈ fib I w₁' := a; rw [← h₁] at this; exact this
    · have : m ∈ fib I w₂' := b; rw [← h₂] at this; exact this

/-! ## The polarity of an incidence -/

/-- Wholes containing every participant of `U`. -/
def up (U : Set M) : Set W := {w | U ⊆ fib I w}

/-- Participants incident to every whole of `V`. -/
def down (V : Set W) : Set M := {m | ∀ w ∈ V, I m w}

/-- **The polarity**: `U ⊆ down V ↔ V ⊆ up U`. -/
theorem polarity (U : Set M) (V : Set W) : U ⊆ down I V ↔ V ⊆ up I U :=
  ⟨fun h _ hw _ hm => h hm _ hw, fun h _ hm _ hw => h hw hm⟩

/-- The same statement as a Mathlib Galois connection into the order dual. -/
theorem polarity_gc :
    GaloisConnection (fun U : Set M => OrderDual.toDual (up I U))
      (fun V : (Set W)ᵒᵈ => down I (OrderDual.ofDual V)) :=
  fun U V => ((polarity I U (OrderDual.ofDual V)).trans Iff.rfl).symm

/-- The closure of a set of participants: those in every whole that contains all of it. -/
def cl (U : Set M) : Set M := down I (up I U)

theorem cl_extensive (U : Set M) : U ⊆ cl I U := fun _ hm _ hw => hw hm

theorem cl_mono {U U' : Set M} (h : U ⊆ U') : cl I U ⊆ cl I U' :=
  fun _ hm w hw => hm w (fun _ hx => hw (h hx))

theorem up_down_up (U : Set M) : up I (cl I U) = up I U := by
  ext w; constructor
  · intro h _ hm; exact h (cl_extensive I U hm)
  · intro h _ hm; exact hm w h

theorem cl_idem (U : Set M) : cl I (cl I U) = cl I U := by
  show down I (up I (cl I U)) = cl I U
  rw [up_down_up]; rfl

/-- **Closed sets are intersections of fibres** (with the convention `⋂ ∅ = univ`). -/
theorem cl_eq_sInter (U : Set M) : cl I U = ⋂₀ (fib I '' up I U) := by
  ext m; simp only [cl, down, Set.mem_sInter, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro h _ ⟨w, hw, rfl⟩; exact h w hw
  · intro h w hw; exact h _ ⟨w, hw, rfl⟩

/-- Every fibre is closed. -/
theorem fib_closed (w : W) : cl I (fib I w) = fib I w := by
  apply Set.Subset.antisymm _ (cl_extensive I _)
  intro m hm; exact hm w (fun _ hx => hx)

/-- Closed sets are closed under intersection. -/
theorem closed_inter {U U' : Set M} (hU : cl I U = U) (hU' : cl I U' = U') :
    cl I (U ∩ U') = U ∩ U' := by
  apply Set.Subset.antisymm _ (cl_extensive I _)
  intro m hm
  refine ⟨?_, ?_⟩
  · rw [← hU]; exact cl_mono I Set.inter_subset_left hm
  · rw [← hU']; exact cl_mono I Set.inter_subset_right hm

/-! ## Existential and universal images -/

/-- Wholes some participant of `U` is incident to. -/
def exImg (U : Set M) : Set W := {w | ∃ m ∈ U, I m w}

/-- Participants all of whose wholes lie in `V`. -/
def allPre (V : Set W) : Set M := {m | ∀ w, I m w → w ∈ V}

/-- **The covariant adjunction** `exImg ⊣ allPre`. -/
theorem img_gc : GaloisConnection (exImg I) (allPre I) := by
  intro U V
  constructor
  · intro h m hm w hw; exact h ⟨m, hm, hw⟩
  · rintro h w ⟨m, hm, hw⟩; exact h hm w hw

/-- A participant incident to nothing lies in every universal preimage (vacuity). -/
theorem allPre_of_no_whole {m : M} (h : wholesOf I m = ∅) (V : Set W) : m ∈ allPre I V := by
  intro w hw
  have : w ∈ wholesOf I m := hw
  rw [h] at this; exact absurd this (Set.notMem_empty w)

theorem exImg_union (U U' : Set M) : exImg I (U ∪ U') = exImg I U ∪ exImg I U' :=
  (img_gc I).l_sup

/-! ## Hierarchy: immediate and inherited membership -/

section Hierarchy
variable (child : W → W → Prop)

/-- Inherited membership through reflexive descendants (`σ*`): `m` is immediately in some `v`
with `v` a reflexive descendant of `w`. -/
def IStar (m : M) (w : W) : Prop := ∃ v, I m v ∧ Relation.ReflTransGen child w v

/-- Inherited membership through strict descendants (`σ⁺`). -/
def IPlus (m : M) (w : W) : Prop := ∃ v, I m v ∧ Relation.TransGen child w v

theorem le_istar {m : M} {w : W} (h : I m w) : IStar I child m w := ⟨w, h, .refl⟩

theorem istar_iff_or_iplus (m : M) (w : W) : IStar I child m w ↔ I m w ∨ IPlus I child m w := by
  constructor
  · rintro ⟨v, hm, hv⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hv with rfl | hv
    · exact Or.inl hm
    · exact Or.inr ⟨v, hm, hv⟩
  · rintro (h | ⟨v, hm, hv⟩)
    · exact le_istar I child h
    · exact ⟨v, hm, hv.to_reflTransGen⟩

/-- Nest-closure: immediate membership already propagates to the parent. -/
def NestClosed : Prop := ∀ w v, child w v → fib I v ⊆ fib I w

/-- **Inherited membership coincides with immediate membership iff the incidence is nest-closed.** -/
theorem istar_eq_iff_nestClosed : (∀ m w, IStar I child m w → I m w) ↔ NestClosed I child := by
  constructor
  · intro h w v hc m hm; exact h m w ⟨v, hm, Relation.ReflTransGen.single hc⟩
  · intro h m w ⟨v, hm, hv⟩
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact hm
    | head hc _ ih => exact h _ _ hc ih

/-- A shared subwhole (reflexive). -/
def SharedSub (w w' : W) : Prop := ∃ v, Relation.ReflTransGen child w v ∧ Relation.ReflTransGen child w' v

/-- **An inhabited shared subwhole yields inherited overlap.**  Inhabitation is the exact extra
premise: a shared empty subwhole yields nothing (`Nesting.empty_shared_sub`, `SharedSubwholes.nonempty_vs_empty_shared`),
and inherited overlap can hold with no inhabited shared subwhole (the small example
`Nesting.overlap_without_sharedSub`, whose two wholes have equal fibres), so neither
direction of "shared subwhole ↔ overlap" holds without it. -/
theorem share_of_inhabited_sharedSub {w w' v : W} (hw : Relation.ReflTransGen child w v)
    (hw' : Relation.ReflTransGen child w' v) {m : M} (hm : IStar I child m v) :
    ShareM (IStar I child) w w' := by
  obtain ⟨u, hmu, hvu⟩ := hm
  exact ⟨m, ⟨u, hmu, hw.trans hvu⟩, ⟨u, hmu, hw'.trans hvu⟩⟩

end Hierarchy

end General

/-! ## Separating examples -/

/-! **Two distinct empty wholes.** -/
namespace EmptyWholes
def I : Unit → Bool → Prop := fun _ _ => False

theorem not_extensional : ¬ Extensional I := by
  intro h
  have : (true : Bool) = false := h (by ext m; simp [fib, I])
  exact absurd this (by decide)

/-- Equality of wholes is not fibre-invariant. -/
theorem eq_not_extensional :
    ¬ ∃ φ : Set Unit → Prop, ∀ w, (w = true) ↔ φ (fib I w) := by
  rintro ⟨φ, hφ⟩
  have h1 := (hφ true).1 rfl
  have hf : fib I true = fib I false := by ext m; simp [fib, I]
  rw [hf] at h1
  exact absurd ((hφ false).2 h1) (by decide)

/-- Reflexivity of shared membership fails at an empty whole. -/
theorem not_self : ¬ ShareM I true true := fun ⟨_, h, _⟩ => h

/-- Universal statements about an empty whole are vacuous. -/
theorem vacuous (P : Unit → Prop) : ∀ m ∈ fib I true, P m := fun _ h => h.elim
end EmptyWholes

/-! **Fibres `{a}`, `{a,b}`, `{b}`**: shared membership is not transitive. -/
namespace OverlapChain
/-- Participants `0 = a`, `1 = b`; wholes `0 = {a}`, `1 = {a,b}`, `2 = {b}`. -/
def I : Fin 2 → Fin 3 → Prop := fun m w => (w = 0 ∧ m = 0) ∨ w = 1 ∨ (w = 2 ∧ m = 1)

theorem not_transitive : ShareM I 0 1 ∧ ShareM I 1 2 ∧ ¬ ShareM I 0 2 := by
  refine ⟨⟨0, by simp [I], by simp [I]⟩, ⟨1, by simp [I], by simp [I]⟩, ?_⟩
  rintro ⟨m, h0, h2⟩; fin_cases m <;> simp_all [I]

/-- Closure adds a different relation: `0` and `2` are related by the closure only. -/
theorem closure_adds : Relation.TransGen (ShareM I) 0 2 ∧ ¬ ShareM I 0 2 :=
  ⟨Relation.TransGen.tail (Relation.TransGen.single not_transitive.1) not_transitive.2.1,
    not_transitive.2.2⟩
end OverlapChain

/-! **Nesting**: shared subwholes, inherited membership, σ⁺ versus σ*. -/
namespace Nesting
/-- Wholes `0`, `1` with a shared immediate subwhole `2` that is **empty**; participant `1` is
immediately in `0` and `1`, participant `0` only in `3`.  (The two overlapping wholes have equal
fibres: this fixture is a control for σ⁺ versus σ\* and for the empty shared subwhole only.) -/
def child : Fin 4 → Fin 4 → Prop := fun w v => (w = 0 ∧ v = 2) ∨ (w = 1 ∧ v = 2)
/-- `m0 ∈ 3` only; `m1 ∈ 0` and `m1 ∈ 1`. -/
def I : Fin 2 → Fin 4 → Prop := fun m w => (m = 0 ∧ w = 3) ∨ (m = 1 ∧ (w = 0 ∨ w = 1))

theorem rtg_child_cases {w v : Fin 4} (h : Relation.ReflTransGen child w v) :
    w = v ∨ v = 2 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hc _ => exact Or.inr (by rcases hc with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h)

/-- A shared subwhole that is empty gives no shared inherited member through it. -/
theorem empty_shared_sub :
    SharedSub child 0 1 ∧ ¬ ∃ m, IStar I child m 2 := by
  refine ⟨⟨2, .single (Or.inl ⟨rfl, rfl⟩), .single (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
  rintro ⟨m, v, hm, hv⟩
  rcases rtg_child_cases hv with rfl | rfl <;> fin_cases m <;> simp_all [I]

/-- Overlap (a shared immediate member) without a shared **inhabited** subwhole other than
through identity: `0` and `1` share participant `1`, but their only shared subwhole `2` is empty. -/
theorem overlap_without_sharedSub :
    ShareM I 0 1 ∧ ∀ v, Relation.ReflTransGen child 0 v → Relation.ReflTransGen child 1 v →
      ¬ ∃ m, IStar I child m v := by
  refine ⟨⟨1, by simp [I], by simp [I]⟩, fun v h0 h1 ⟨m, u, hm, hu⟩ => ?_⟩
  rcases rtg_child_cases h0 with rfl | rfl
  · rcases rtg_child_cases h1 with h | h <;> exact absurd h (by decide)
  · rcases rtg_child_cases hu with rfl | rfl <;> fin_cases m <;> simp_all [I]

/-- σ⁺-inherited membership misses immediate membership. -/
theorem tg_child_end {w v : Fin 4} (h : Relation.TransGen child w v) : v = 2 := by
  induction h with
  | single hc => rcases hc with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  | tail _ hc _ => rcases hc with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h

theorem iplus_misses_immediate : I 1 0 ∧ ¬ IPlus I child 1 0 := by
  refine ⟨by simp [I], ?_⟩
  rintro ⟨v, hm, hv⟩
  have := tg_child_end hv
  subst this; simp [I] at hm

end Nesting

/-! **Overlap without containment**: fibres `{a, b}` and `{b, c}` overlap and neither contains
the other; `2` is an inhabited shared subwhole, `3` an empty one. -/
namespace SharedSubwholes
/-- Wholes `0 = {a, b}`, `1 = {b, c}`, shared subwholes `2` (inhabited by `b`) and `3` (empty);
participants `0 = a`, `1 = b`, `2 = c`. -/
def child : Fin 4 → Fin 4 → Prop := fun w v => (w = 0 ∨ w = 1) ∧ (v = 2 ∨ v = 3)
def I : Fin 3 → Fin 4 → Prop := fun m w =>
  (w = 0 ∧ (m = 0 ∨ m = 1)) ∨ (w = 1 ∧ (m = 1 ∨ m = 2)) ∨ (w = 2 ∧ m = 1)

theorem overlap_no_containment :
    ShareM I 0 1 ∧ ¬ fib I 0 ⊆ fib I 1 ∧ ¬ fib I 1 ⊆ fib I 0 := by
  refine ⟨⟨1, by simp [I], by simp [I]⟩, fun h => ?_, fun h => ?_⟩
  · have := h (show (0 : Fin 3) ∈ fib I 0 by simp [fib, I]); simp [fib, I] at this
  · have := h (show (2 : Fin 3) ∈ fib I 1 by simp [fib, I]); simp [fib, I] at this

theorem nonempty_vs_empty_shared :
    (SharedSub child 0 1 ∧ ∃ m, IStar I child m 2) ∧
    (Relation.ReflTransGen child 0 3 ∧ Relation.ReflTransGen child 1 3 ∧ ¬ ∃ m, I m 3) := by
  refine ⟨⟨⟨2, .single ⟨Or.inl rfl, Or.inl rfl⟩, .single ⟨Or.inr rfl, Or.inl rfl⟩⟩,
    1, 2, by simp [I], .refl⟩, .single ⟨Or.inl rfl, Or.inr rfl⟩,
    .single ⟨Or.inr rfl, Or.inr rfl⟩, ?_⟩
  rintro ⟨m, hm⟩; fin_cases m <;> simp [I] at hm

/-- The inhabited shared subwhole yields inherited overlap through it. -/
theorem inherited_overlap : ShareM (IStar I child) 0 1 :=
  share_of_inhabited_sharedSub I child (.single ⟨Or.inl rfl, Or.inl rfl⟩)
    (.single ⟨Or.inr rfl, Or.inl rfl⟩) (m := 1) ⟨2, by simp [I], .refl⟩
end SharedSubwholes

/-! **Co-membership is not adjacency**: one incidence, different links. -/
namespace CoMembership
/-- Three members in one whole. -/
def I : Fin 3 → Unit → Prop := fun _ _ => True
/-- Primitive links: `0 — 1` in `L₁`, nothing in `L₂`. -/
def L₁ : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
def L₂ : Fin 3 → Fin 3 → Prop := fun _ _ => False

theorem same_incidence_different_links :
    -- incidence grammar: co-members, in both (the incidence is the same object)
    ShareW I 0 1 ∧ ShareW I 0 2 ∧
    -- link grammar: adjacent under `L₁`, not under `L₂`; `0, 2` co-members but not adjacent
      L₁ 0 1 ∧ ¬ L₂ 0 1 ∧ ¬ Relation.TransGen L₁ 0 2 := by
  refine ⟨⟨(), trivial, trivial⟩, ⟨(), trivial, trivial⟩, Or.inl ⟨rfl, rfl⟩, id, ?_⟩
  have key : ∀ y, Relation.TransGen L₁ 0 y → y = 0 ∨ y = 1 := by
    intro y h
    induction h with
    | single h => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    | tail _ h ih => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  intro h; rcases key 2 h with h | h <;> exact absurd h (by decide)
/-- **A combined route grammar**: steps are links *or* co-membership.  In
it, `0` reaches `2` — but only because the grammar declares co-membership a step; the links alone
never reach `2`.  Adjacency is not derived from co-membership; it is imported by the grammar. -/
theorem combined_grammar_imports_adjacency :
    Relation.TransGen (fun x y => L₁ x y ∨ ShareW I x y) 0 2 ∧ ¬ Relation.TransGen L₁ 0 2 ∧
      ¬ Relation.TransGen (fun x y => L₂ x y ∨ False) 0 2 := by
  refine ⟨.single (Or.inr ⟨(), trivial, trivial⟩), (same_incidence_different_links).2.2.2.2, ?_⟩
  intro h
  have key : ∀ y, Relation.TransGen (fun x y => L₂ x y ∨ False) 0 y → False := by
    intro y h
    induction h with
    | single h => rcases h with h | h <;> exact h
    | tail _ h _ => rcases h with h | h <;> exact h
  exact key 2 h
end CoMembership

end Organization.Incidence
