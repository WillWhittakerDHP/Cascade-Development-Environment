import Cascade.Relational
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card

/-!
# When every walk of the image relation is the image of a walk

A map `f` carries a step relation `R` to `push f R`, whose walks may use different members of a fibre to enter and to
leave it.  `WalksLift f R` says that every walk of `push f R`, given by its list of places, is the image of one walk
of `R`.

`starts f R l` is the set of first places of the walks with image `l`.  It is computed from the end of `l`
(`starts_cons`), so lifting is a reachability question about sets inside fibres (`walksLift_iff_reachable`).  Over a
finite domain a walk that does not lift can be shortened until its proper final parts have different sets of starts.
Hence it is enough to test the walks with at most one place more than there are nonempty sets inside a fibre
(`walksLift_iff_bounded`), in particular those of at most `2 ^ Nat.card X` places (`walksLift_iff_two_pow`), and
lifting is decidable (`decidableWalksLift`).

Lifting does not change when all steps are reversed (`walksLift_swap`) or when the domain is replaced along a
surjection (`walksLift_comp_iff`).  For surjective `f` it follows from the back condition `Cascade.Relational.Back`
required only at places that some step enters (`walksLift_of_back_at_targets`), or from its mirror at places that some
step leaves (`walksLift_of_forth_at_sources`); the restricted condition is weaker (`back_at_targets_not_back`), and
the mirror does not imply it (`forth_at_sources_not_back_at_targets`).

Without surjectivity these conditions lift walks with one end prescribed.  Under the back condition a walk of
`push f R` that begins at `f a` lifts to a walk that begins at `a` (`exists_lift_from_of_back`); if the condition is
required only at places that some step enters, this holds when some step enters `a`
(`exists_lift_from_of_back_at_targets`).  Under the mirrors a walk that ends at `f a` lifts to a walk that ends at `a`,
for every `a` (`exists_lift_to_of_back_swap`) or when some step leaves `a` (`exists_lift_to_of_forth_at_sources`).
These are cases of `exists_lift_from` and `exists_lift_to`, for walks of any relation `Q`, where the places at which
steps are lifted, and the places to which the lifted steps lead, satisfy a predicate `P`.  If places with `P` lie over
every place, `exists_lift_of_invariant` lifts every walk of `Q`.
-/

set_option autoImplicit false

namespace Cascade.Excursion.WalkLifting

open Relation Cascade.Relational

variable {X Y Z : Type} {f : X → Y} {R : X → X → Prop}

/-- Every walk of the image relation is the image of a walk. -/
def WalksLift (f : X → Y) (R : X → X → Prop) : Prop :=
  ∀ l : List Y, l.IsChain (push f R) → ∃ m : List X, m.map f = l ∧ m.IsChain R

/-- The first places of the walks with image `l`. -/
def starts (f : X → Y) (R : X → X → Prop) (l : List Y) : Set X :=
  {x | ∃ m : List X, (x :: m).map f = l ∧ (x :: m).IsChain R}

/-- The members of the fibre of `y` with a step into `S`. -/
def before (f : X → Y) (R : X → X → Prop) (y : Y) (S : Set X) : Set X := {x | f x = y ∧ ∃ x' ∈ S, R x x'}

theorem starts_singleton (y : Y) : starts f R [y] = f ⁻¹' {y} := by
  ext x
  constructor
  · rintro ⟨m, h, -⟩
    exact (List.cons.inj h).1
  · rintro rfl
    exact ⟨[], rfl, .singleton x⟩

theorem starts_cons (y : Y) {l : List Y} (hl : l ≠ []) : starts f R (y :: l) = before f R y (starts f R l) := by
  ext x
  constructor
  · rintro ⟨m, h, hm⟩
    obtain ⟨hx, rfl⟩ := List.cons.inj h
    match m, hl, hm with
    | x' :: m, _, hm =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hm
      exact ⟨hx, x', ⟨m, rfl, h2⟩, h1⟩
  · rintro ⟨rfl, x', ⟨m, rfl, hm⟩, h⟩
    exact ⟨x' :: m, rfl, List.isChain_cons_cons.2 ⟨h, hm⟩⟩

theorem head_of_mem_starts {l : List Y} {x : X} (h : x ∈ starts f R l) : l.head? = some (f x) := by
  obtain ⟨m, rfl, -⟩ := h
  rfl

theorem starts_nonempty_iff {l : List Y} (hl : l ≠ []) :
    (starts f R l).Nonempty ↔ ∃ m : List X, m.map f = l ∧ m.IsChain R := by
  constructor
  · rintro ⟨x, m, h⟩
    exact ⟨x :: m, h⟩
  · rintro ⟨m, rfl, hm⟩
    match m, hl, hm with
    | x :: m, _, hm => exact ⟨x, m, rfl, hm⟩

theorem starts_append_congr {l l' : List Y} (hl : l ≠ []) (hl' : l' ≠ []) (h : starts f R l = starts f R l') :
    ∀ p : List Y, starts f R (p ++ l) = starts f R (p ++ l')
  | [] => h
  | y :: p => by
    rw [List.cons_append, List.cons_append, starts_cons y (by simp [hl]), starts_cons y (by simp [hl']),
      starts_append_congr hl hl' h p]

/-- One more place `t.1` in front of a walk that begins at `s.1`; the second components are the starts of its lifts. -/
def Prepend (f : X → Y) (R : X → X → Prop) (s t : Y × Set X) : Prop :=
  push f R t.1 s.1 ∧ t.2 = before f R t.1 s.2

theorem reachable_iff {s : Y × Set X} :
    (∃ y, ReflTransGen (Prepend f R) (y, f ⁻¹' {y}) s) ↔
      ∃ l : List Y, (s.1 :: l).IsChain (push f R) ∧ s.2 = starts f R (s.1 :: l) := by
  constructor
  · rintro ⟨y, h⟩
    induction h with
    | refl => exact ⟨[], .singleton _, (starts_singleton y).symm⟩
    | @tail s t _ hst ih =>
      obtain ⟨l, hl, hs⟩ := ih
      exact ⟨s.1 :: l, List.isChain_cons_cons.2 ⟨hst.1, hl⟩, by rw [starts_cons _ (by simp), ← hs, hst.2]⟩
  · obtain ⟨y, S⟩ := s
    rintro ⟨l, hl, hS⟩
    dsimp only at hl hS
    subst hS
    induction l generalizing y with
    | nil => exact ⟨y, by rw [starts_singleton]⟩
    | cons z l ih =>
      obtain ⟨h, hl⟩ := List.isChain_cons_cons.1 hl
      obtain ⟨w, hw⟩ := ih z hl
      exact ⟨w, hw.tail ⟨h, starts_cons y (by simp)⟩⟩

theorem walksLift_iff_reachable :
    WalksLift f R ↔ ∀ y s, ReflTransGen (Prepend f R) (y, f ⁻¹' {y}) s → s.2.Nonempty := by
  constructor
  · intro h y s hs
    obtain ⟨l, hl, e⟩ := reachable_iff.1 ⟨y, hs⟩
    exact e ▸ (starts_nonempty_iff (by simp)).2 (h _ hl)
  · intro h l hl
    match l, hl with
    | [], _ => exact ⟨[], rfl, .nil⟩
    | y :: l, hl =>
      obtain ⟨z, hz⟩ := reachable_iff (s := (y, starts f R (y :: l))).2 ⟨l, hl, rfl⟩
      exact (starts_nonempty_iff (by simp)).1 (h z _ hz)

/-! ## A bound on the walks to test -/

/-- The nonempty sets inside one fibre. -/
def FibreSets (f : X → Y) : Set (Set X) := {S | S.Nonempty ∧ ∃ y, S ⊆ f ⁻¹' {y}}

theorem walksLift_iff_bounded [Finite X] :
    WalksLift f R ↔ ∀ l : List Y, l.length ≤ Nat.card (FibreSets f) + 1 → l.IsChain (push f R) →
      ∃ m : List X, m.map f = l ∧ m.IsChain R := by
  refine ⟨fun h l _ => h l, fun h l => ?_⟩
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  intro hl
  by_cases hb : l.length ≤ Nat.card (FibreSets f) + 1
  · exact h l hb hl
  have ne {i : ℕ} (hi : i < l.length) : l.drop i ≠ [] := by simpa using hi
  have good (i : Fin (l.length - 1)) : (starts f R (l.drop (i + 1))).Nonempty :=
    (starts_nonempty_iff (ne (by omega))).2 (ih _ (by simp; omega) _ rfl (hl.drop _))
  let g (i : Fin (l.length - 1)) : FibreSets f := ⟨starts f R (l.drop (i + 1)), good i, by
    obtain ⟨x, hx⟩ := good i
    exact ⟨f x, fun z hz => Option.some.inj ((head_of_mem_starts hz).symm.trans (head_of_mem_starts hx))⟩⟩
  obtain ⟨i, j, hij, e⟩ : ∃ i j, i < j ∧ g i = g j := by
    by_contra! hc
    have hg : Function.Injective g := fun i j e => by
      rcases lt_trichotomy i j with hij | rfl | hij
      exacts [(hc i j hij e).elim, rfl, (hc j i hij e.symm).elim]
    have := Nat.card_le_card_of_injective g hg
    rw [Nat.card_fin] at this
    omega
  have e : starts f R (l.drop (i + 1)) = starts f R (l.drop (j + 1)) := congrArg Subtype.val e
  have hj : j.1 + 1 < l.length := by omega
  have hhead : (l.drop (i + 1)).head? = (l.drop (j + 1)).head? := by
    obtain ⟨x, hx⟩ := good i
    rw [head_of_mem_starts hx, head_of_mem_starts (e ▸ hx)]
  have hs := starts_append_congr (ne (by omega)) (ne hj) e (l.take (i + 1))
  rw [List.take_append_drop] at hs
  have hc : (l.take (i + 1) ++ l.drop (j + 1)).IsChain (push f R) := by
    have := hl
    rw [← List.take_append_drop (i + 1) l, List.isChain_append] at this
    exact List.isChain_append.2 ⟨this.1, hl.drop _, hhead ▸ this.2.2⟩
  have := ih _ (by simp only [List.length_append, List.length_take, List.length_drop]; omega) _ rfl hc
  rwa [← starts_nonempty_iff (by simp [ne hj]), ← hs, starts_nonempty_iff (by rintro rfl; simp at hj)] at this

theorem card_fibreSets_lt [Finite X] : Nat.card (FibreSets f) < 2 ^ Nat.card X := by
  have := Fintype.ofFinite X
  have h : Nat.card (Set X) = 2 ^ Nat.card X := by simp [Nat.card_eq_fintype_card]
  rw [← h, ← Set.ncard_univ (Set X)]
  rw [show Nat.card (FibreSets f) = (FibreSets f).ncard from rfl]
  exact Set.ncard_lt_ncard ((Set.ssubset_univ_iff).2 fun e => by
    have : (∅ : Set X) ∈ FibreSets f := e ▸ Set.mem_univ _
    exact Set.not_nonempty_empty this.1)

theorem walksLift_iff_two_pow [Finite X] :
    WalksLift f R ↔ ∀ l : List Y, l.length ≤ 2 ^ Nat.card X → l.IsChain (push f R) →
      ∃ m : List X, m.map f = l ∧ m.IsChain R :=
  ⟨fun h l _ => h l, fun h => walksLift_iff_bounded.2 fun l hl =>
    h l (hl.trans (Nat.succ_le_of_lt card_fibreSets_lt))⟩

/-- Lifting is decided by the walks of at most `2 ^ Fintype.card X` places. -/
def decidableWalksLift [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableRel R] : Decidable (WalksLift f R) :=
  haveI : DecidableRel (push f R) := fun x y =>
    inferInstanceAs (Decidable (∃ a a', f a = x ∧ f a' = y ∧ R a a'))
  decidable_of_iff (∀ n < 2 ^ Fintype.card X + 1, ∀ v : Fin n → Y, (List.ofFn v).IsChain (push f R) →
      ∃ w : Fin n → X, (∀ i, f (w i) = v i) ∧ (List.ofFn w).IsChain R) <| by
    rw [walksLift_iff_two_pow, Nat.card_eq_fintype_card]
    constructor
    · intro h l hn hl
      obtain ⟨w, hw, hc⟩ := h l.length (by omega) l.get (by rwa [List.ofFn_get])
      refine ⟨List.ofFn w, ?_, hc⟩
      rw [List.map_ofFn, show f ∘ w = l.get from funext hw, List.ofFn_get]
    · intro h n hn v hv
      obtain ⟨m, hm, hc⟩ := h (List.ofFn v) (by simp; omega) hv
      obtain rfl : m.length = n := by simpa using congrArg List.length hm
      refine ⟨m.get, fun i => ?_, by rwa [List.ofFn_get]⟩
      have : List.ofFn (f ∘ m.get) = List.ofFn v := by rw [← List.map_ofFn, List.ofFn_get, hm]
      exact congrFun (List.ofFn_injective this) i

/-! ## Invariance -/

theorem WalksLift.surjective (h : WalksLift f R) : Function.Surjective f := by
  intro y
  obtain ⟨m, hm, -⟩ := h [y] (.singleton y)
  match m, hm with
  | x :: _, hm => exact ⟨x, (List.cons.inj hm).1⟩

theorem push_swap : push f (Function.swap R) = Function.swap (push f R) := by
  ext y z
  exact ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h⟩, fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h⟩⟩

theorem walksLift_swap : WalksLift f (Function.swap R) ↔ WalksLift f R := by
  have key {R : X → X → Prop} (h : WalksLift f R) : WalksLift f (Function.swap R) := by
    intro l hl
    rw [push_swap] at hl
    obtain ⟨m, hm, hc⟩ := h l.reverse (List.isChain_reverse.2 hl)
    exact ⟨m.reverse, by rw [List.map_reverse, hm, List.reverse_reverse], List.isChain_reverse.2 hc⟩
  exact ⟨key, key⟩

theorem walksLift_comp_iff {e : Z → X} (he : Function.Surjective e) :
    WalksLift (f ∘ e) (pull e R) ↔ WalksLift f R := by
  have hp : push (f ∘ e) (pull e R) = push f R := by
    ext y z
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨e a, e b, ha, hb, h⟩
    · rintro ⟨a, b, ha, hb, h⟩
      obtain ⟨a, rfl⟩ := he a
      obtain ⟨b, rfl⟩ := he b
      exact ⟨a, b, ha, hb, h⟩
  unfold WalksLift
  rw [hp]
  refine forall₂_congr fun l _ => ⟨fun ⟨m, hm, hc⟩ => ⟨m.map e, by rw [List.map_map, hm], ?_⟩, fun ⟨m, hm, hc⟩ => ?_⟩
  · exact (List.isChain_map e).2 hc
  · obtain ⟨m, rfl⟩ := List.map_surjective_iff.2 he m
    exact ⟨m, by rw [← hm, List.map_map], (List.isChain_map e).1 hc⟩

/-! ## Lifts with a prescribed first or last place -/

section Invariant
variable {Q : Y → Y → Prop} {P : X → Prop}

theorem exists_lift_from (h : ∀ a, P a → ∀ y, Q (f a) y → ∃ c, f c = y ∧ R a c ∧ P c) {a : X} (ha : P a)
    {l : List Y} (hl : (f a :: l).IsChain Q) : ∃ m : List X, m.map f = l ∧ (a :: m).IsChain R := by
  induction l generalizing a with
  | nil => exact ⟨[], rfl, .singleton a⟩
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨c, rfl, hac, hP⟩ := h a ha y hy
    obtain ⟨m, rfl, hc⟩ := ih hP hl
    exact ⟨c :: m, rfl, List.isChain_cons_cons.2 ⟨hac, hc⟩⟩

theorem exists_lift_to (h : ∀ a, P a → ∀ y, Q y (f a) → ∃ c, f c = y ∧ R c a ∧ P c) {a : X} (ha : P a)
    {l : List Y} (hl : (l ++ [f a]).IsChain Q) : ∃ m : List X, m.map f = l ∧ (m ++ [a]).IsChain R := by
  have hl : (f a :: l.reverse).IsChain (Function.swap Q) := by
    rw [← List.reverse_concat', List.isChain_reverse]
    exact hl
  obtain ⟨m, hm, hc⟩ := exists_lift_from (R := Function.swap R) h ha hl
  refine ⟨m.reverse, by rw [List.map_reverse, hm, List.reverse_reverse], ?_⟩
  rw [← List.reverse_cons]
  exact List.isChain_reverse.2 hc

theorem exists_lift_of_invariant (h0 : ∀ y, ∃ x, P x ∧ f x = y)
    (h : ∀ a, P a → ∀ y, Q y (f a) → ∃ c, f c = y ∧ R c a ∧ P c) (l : List Y) (hl : l.IsChain Q) :
    ∃ m : List X, m.map f = l ∧ m.IsChain R := by
  rcases List.eq_nil_or_concat' l with rfl | ⟨l, y, rfl⟩
  · exact ⟨[], rfl, .nil⟩
  · obtain ⟨a, ha, rfl⟩ := h0 y
    obtain ⟨m, rfl, hc⟩ := exists_lift_to h ha hl
    exact ⟨m ++ [a], by simp, hc⟩

end Invariant

theorem exists_lift_from_of_back_at_targets
    (h : ∀ w a b c, R w a → f a = f b → R b c → ∃ c', f c' = f c ∧ R a c') {a : X} (ha : ∃ w, R w a) {l : List Y}
    (hl : (f a :: l).IsChain (push f R)) : ∃ m : List X, m.map f = l ∧ (a :: m).IsChain R :=
  exists_lift_from (P := fun a => ∃ w, R w a) (fun a ⟨w, hw⟩ _ ⟨b, c, hb, hc, hbc⟩ =>
    let ⟨c', hc', hac⟩ := h w a b c hw hb.symm hbc
    ⟨c', hc'.trans hc, hac, a, hac⟩) ha hl

theorem exists_lift_to_of_forth_at_sources
    (h : ∀ w a b c, R a w → f a = f b → R c b → ∃ c', f c' = f c ∧ R c' a) {a : X} (ha : ∃ w, R a w) {l : List Y}
    (hl : (l ++ [f a]).IsChain (push f R)) : ∃ m : List X, m.map f = l ∧ (m ++ [a]).IsChain R :=
  exists_lift_to (P := fun a => ∃ w, R a w) (fun a ⟨w, hw⟩ _ ⟨c, b, hc, hb, hcb⟩ =>
    let ⟨c', hc', hca⟩ := h w a b c hw hb.symm hcb
    ⟨c', hc'.trans hc, hca, a, hca⟩) ha hl

theorem exists_lift_from_of_back (h : Back f R) {a : X} {l : List Y} (hl : (f a :: l).IsChain (push f R)) :
    ∃ m : List X, m.map f = l ∧ (a :: m).IsChain R :=
  exists_lift_from (P := fun _ => True) (fun a _ _ ⟨b, c, hb, hc, hbc⟩ =>
    let ⟨c', hc', hac⟩ := h a b c hb.symm hbc
    ⟨c', hc'.trans hc, hac, trivial⟩) trivial hl

theorem exists_lift_to_of_back_swap (h : Back f (Function.swap R)) {a : X} {l : List Y}
    (hl : (l ++ [f a]).IsChain (push f R)) : ∃ m : List X, m.map f = l ∧ (m ++ [a]).IsChain R :=
  exists_lift_to (P := fun _ => True) (fun a _ _ ⟨c, b, hc, hb, hcb⟩ =>
    let ⟨c', hc', hca⟩ := h a b c hb.symm hcb
    ⟨c', hc'.trans hc, hca, trivial⟩) trivial hl

/-! ## Sufficient conditions -/

theorem walksLift_of_back_at_targets (hf : Function.Surjective f)
    (h : ∀ w a b c, R w a → f a = f b → R b c → ∃ c', f c' = f c ∧ R a c') : WalksLift f R := by
  intro l hl
  match l, hl with
  | [], _ => exact ⟨[], rfl, .nil⟩
  | [y], _ =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨[x], rfl, .singleton x⟩
  | y :: z :: l, hl =>
    obtain ⟨⟨a, b, rfl, rfl, hab⟩, hl'⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨m, hm, hc⟩ := exists_lift_from_of_back_at_targets h ⟨a, hab⟩ hl'
    exact ⟨a :: b :: m, by simp [hm], List.isChain_cons_cons.2 ⟨hab, hc⟩⟩

theorem walksLift_of_forth_at_sources (hf : Function.Surjective f)
    (h : ∀ w a b c, R a w → f a = f b → R c b → ∃ c', f c' = f c ∧ R c' a) : WalksLift f R :=
  walksLift_swap.1 (walksLift_of_back_at_targets hf h)

theorem back_at_targets_not_back :
    let f : Bool → Unit := fun _ => ()
    let R : Bool → Bool → Prop := fun a b => a = true ∧ b = true
    (∀ w a b c, R w a → f a = f b → R b c → ∃ c', f c' = f c ∧ R a c') ∧ ¬ Back f R :=
  ⟨fun _ _ _ _ h _ _ => ⟨true, rfl, h.2, rfl⟩, fun h => by
    obtain ⟨_, -, h, -⟩ := h false true true rfl ⟨rfl, rfl⟩
    exact Bool.false_ne_true h⟩

theorem forth_at_sources_not_back_at_targets :
    let f : Bool → Unit := fun _ => ()
    let R : Bool → Bool → Prop := fun a _ => a = false
    (∀ w a b c, R a w → f a = f b → R c b → ∃ c', f c' = f c ∧ R c' a) ∧
      ¬ ∀ w a b c, R w a → f a = f b → R b c → ∃ c', f c' = f c ∧ R a c' := by
  decide

end Cascade.Excursion.WalkLifting
