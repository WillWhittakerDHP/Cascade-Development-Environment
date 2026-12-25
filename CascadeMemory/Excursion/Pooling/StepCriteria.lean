import CascadeMemory.Excursion.Pooling.PooledReach
import CascadeMemory.Excursion.WalkLifting.CoarseWalks
import CascadeMemory.Relational.ExactQuotientReach

/-!
# Pooled reach, pooled walks and one member

For a nonempty family, pooled reach is reach within one member exactly when a single step of any member can always be
added after, or before, reach within one member (`pooled_exact_iff_append`, `pooled_exact_iff_prepend`).  It is not
enough that two successive steps can be replaced (`two_steps_not_sufficient`).  With at most two places pooled reach of
a nonempty family is always exact (`pooled_exact_of_two_places`); for two or more members and more than two places it
can fail (`forall_pooled_exact_iff`).

A stronger condition is that every pooled walk is a walk of one member.  It makes pooled reach exact
(`pooled_exact_of_chains_in_one`), but exact pooled reach does not give it (`reach_exact_not_chains_in_one`), and it
does not make the family directed (`chains_in_one_not_directed`).

Forgetting the member in the disjoint sum of the family is a quotient whose steps are the pooled steps (`push_keep`).
Reach in one member is the image of reach (`push_rtc_keep`), and every pooled walk of a nonempty family is a walk of
one member iff `WalkLifting.WalksLift` holds for this quotient (`chains_in_one_iff_walksLift`).  Pooled reach is exact
iff the quotient's reach is the image of reach (`poolExact_iff_reachExact`).  For the images of
walks along a map, the walks of a nonempty directed family lift to one member exactly when they lift to the pooled
steps (`walksLiftInOne_iff_of_directed`).

The members need not be directed for their reach relations to be (`closure_directed_not_directed`), and the pooled
steps do not determine reach within one member (`pooledStep_not_determines`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Pooling

open Relation Cascade.Relational WalkLifting

section General
variable {X C : Type*} {R : C → X → X → Prop}

theorem pooled_exact_iff_append [Nonempty C] :
    PoolExact R ↔ ∀ c d x y z, ReflTransGen (R c) x y → R d y z → ReachInOne R x z := by
  constructor
  · exact fun h c d x y z hxy hyz => (h x z).1 ((ReachInOne.pooled ⟨c, hxy⟩).tail ⟨d, hyz⟩)
  · refine fun h x y => ⟨fun hxy => ?_, ReachInOne.pooled⟩
    induction hxy with
    | refl => exact ⟨Classical.arbitrary C, .refl⟩
    | tail _ hs ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := hs
      exact h c d _ _ _ hc hd

theorem pooled_exact_iff_prepend [Nonempty C] :
    PoolExact R ↔ ∀ c d x y z, R c x y → ReflTransGen (R d) y z → ReachInOne R x z := by
  constructor
  · exact fun h c d x y z hxy hyz => (h x z).1 ((ReachInOne.pooled ⟨d, hyz⟩).head ⟨c, hxy⟩)
  · refine fun h x y => ⟨fun hxy => ?_, ReachInOne.pooled⟩
    induction hxy using ReflTransGen.head_induction_on with
    | refl => exact ⟨Classical.arbitrary C, .refl⟩
    | head hs _ ih =>
      obtain ⟨c, hc⟩ := hs
      obtain ⟨d, hd⟩ := ih
      exact h c d _ _ _ hc hd

theorem pooled_exact_of_two_places [Nonempty C] (h2 : ∀ a b c : X, a = b ∨ b = c ∨ a = c) : PoolExact R := by
  refine pooled_exact_iff_append.2 fun c d x y z hxy hyz => ?_
  rcases h2 x y z with rfl | rfl | rfl
  exacts [⟨d, .single hyz⟩, ⟨c, hxy⟩, ⟨c, .refl⟩]

theorem forall_pooled_exact_iff [Nontrivial C] :
    (∀ R : C → X → X → Prop, PoolExact R) ↔ ∀ a b c : X, a = b ∨ b = c ∨ a = c := by
  constructor
  · intro h a b c
    by_contra! hne
    obtain ⟨hab, hbc, hac⟩ := hne
    obtain ⟨i, j, hij⟩ := exists_pair_ne C
    let R : C → X → X → Prop := fun k x y => (k = i ∧ x = a ∧ y = b) ∨ (k = j ∧ x = b ∧ y = c)
    obtain ⟨k, hk⟩ := (h R a c).1 ((ReflTransGen.single ⟨i, .inl ⟨rfl, rfl, rfl⟩⟩).tail
      (⟨j, .inr ⟨rfl, rfl, rfl⟩⟩ : PooledStep R b c))
    by_cases hk' : k = i
    · have : ∀ y, ReflTransGen (R k) a y → y = a ∨ y = b := by
        intro y hy
        induction hy with
        | refl => exact .inl rfl
        | tail _ hs _ =>
          rcases hs with ⟨-, -, rfl⟩ | ⟨e, -, -⟩
          · exact .inr rfl
          · exact absurd (hk'.symm.trans e) hij
      rcases this c hk with e | e
      exacts [hac e.symm, hbc e.symm]
    · rcases hk.cases_head with e | ⟨_, hs, _⟩
      · exact hac e
      · rcases hs with ⟨e, -⟩ | ⟨-, e, -⟩
        exacts [hk' e, hab e]
  · exact fun h2 R => pooled_exact_of_two_places h2

theorem pooled_exact_of_chains_in_one (h : ∀ l : List X, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c)) :
    PoolExact R := by
  refine fun x y => ⟨fun hxy => ?_, ReachInOne.pooled⟩
  obtain ⟨l, hl, e⟩ := List.exists_isChain_cons_of_relationReflTransGen hxy
  obtain ⟨c, hc⟩ := h _ hl
  exact ⟨c, e ▸ List.relationReflTransGen_of_exists_isChain_cons l hc rfl⟩

end General

section Lifting
variable {X Y C : Type} {R : C → X → X → Prop}

/-- Every walk of the image of the pooled steps is the image of a walk of one member. -/
def WalksLiftInOne (f : X → Y) (R : C → X → X → Prop) : Prop :=
  ∀ l : List Y, l.IsChain (push f (PooledStep R)) → ∃ c, ∃ m : List X, m.map f = l ∧ m.IsChain (R c)

theorem WalksLiftInOne.walksLift {f : X → Y} (h : WalksLiftInOne f R) : WalksLift f (PooledStep R) := fun l hl =>
  let ⟨c, m, hm, hc⟩ := h l hl
  ⟨m, hm, hc.imp fun _ _ h => ⟨c, h⟩⟩

theorem walksLiftInOne_iff_of_directed [Nonempty C] {f : X → Y} (hd : Directed (· ≤ ·) R) :
    WalksLiftInOne f R ↔ WalksLift f (PooledStep R) := by
  refine ⟨WalksLiftInOne.walksLift, fun h l hl => ?_⟩
  obtain ⟨m, hm, hc⟩ := h l hl
  obtain ⟨c, hc⟩ := chain_in_one_of_directed hd m hc
  exact ⟨c, m, hm, hc⟩

theorem push_keep : push Sigma.snd (Keep R) = PooledStep R := by
  ext x y
  constructor
  · rintro ⟨_, _, rfl, rfl, ⟨h⟩⟩
    exact ⟨_, h⟩
  · rintro ⟨c, h⟩
    exact ⟨⟨c, x⟩, ⟨c, y⟩, rfl, rfl, ⟨h⟩⟩

theorem push_rtc_keep : push Sigma.snd (ReflTransGen (Keep R)) = ReachInOne R := by
  ext x y
  constructor
  · rintro ⟨⟨c, x⟩, _, rfl, rfl, h⟩
    obtain ⟨y, rfl, h'⟩ := rtc_keep_iff.1 h
    exact ⟨c, h'⟩
  · rintro ⟨c, h⟩
    exact ⟨⟨c, x⟩, ⟨c, y⟩, rfl, rfl, rtc_keep_iff.2 ⟨y, rfl, h⟩⟩

theorem poolExact_iff_reachExact : PoolExact R ↔ ReachExact Sigma.snd (Keep R) := by
  simp only [ReachExact, push_keep, push_rtc_keep]
  exact ⟨fun h x y => (h x y).1, fun h x y => ⟨h x y, ReachInOne.pooled⟩⟩

theorem chains_in_one_iff_walksLift [Nonempty C] :
    (∀ l : List X, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c)) ↔ WalksLift Sigma.snd (Keep R) := by
  unfold WalksLift
  rw [push_keep]
  refine forall₂_congr fun l _ =>
    ⟨fun ⟨c, hc⟩ => ⟨l.map (Sigma.mk c), by simp [Function.comp_def], ?_⟩, fun ⟨m, hm, hc⟩ => ?_⟩
  · exact (List.isChain_map _).2 (hc.imp fun _ _ h => ⟨h⟩)
  · subst hm
    match m, hc with
    | [], _ => exact ⟨Classical.arbitrary C, .nil⟩
    | ⟨c, x⟩ :: m, hc =>
      obtain ⟨l, rfl, hl⟩ := isChain_keep hc
      exact ⟨c, by simpa [Function.comp_def] using hl⟩

end Lifting

namespace Examples

/-- One member has the steps `1 → 0 → 2`, the other `0 → 2 → 3`.  Two successive steps lead from `1` to `2` or from
`0` to `3`; no member leads from `1` to `3`. -/
def overlapping : Bool → Fin 4 → Fin 4 → Prop
  | false => fun x y => x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 2
  | true => fun x y => x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 3

theorem two_steps_not_sufficient :
    (∀ c d x y z, overlapping c x y → overlapping d y z → ReachInOne overlapping x z) ∧
      ¬ PoolExact overlapping := by
  have h10 : overlapping false 1 0 := .inl ⟨rfl, rfl⟩
  have h02 : overlapping false 0 2 := .inr ⟨rfl, rfl⟩
  have h02' : overlapping true 0 2 := .inl ⟨rfl, rfl⟩
  have h23 : overlapping true 2 3 := .inr ⟨rfl, rfl⟩
  constructor
  · intro c d x y z hxy hyz
    have : x = 1 ∧ z = 2 ∨ x = 0 ∧ z = 3 := by
      cases c <;> cases d <;> simp only [overlapping] at hxy hyz <;> omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨false, .tail (.single h10) h02⟩
    · exact ⟨true, .tail (.single h02') h23⟩
  · intro h
    obtain ⟨c, hc⟩ := (h 1 3).1 (((ReflTransGen.single ⟨false, h10⟩).tail ⟨false, h02⟩).tail ⟨true, h23⟩)
    cases c
    · have : ∀ y, ReflTransGen (overlapping false) 1 y → y ≠ 3 := by
        intro y hy
        induction hy with
        | refl => decide
        | tail _ hs _ => simp only [overlapping] at hs; omega
      exact this 3 hc rfl
    · rcases hc.cases_head with h | ⟨y, h, -⟩
      · exact absurd h (by decide)
      · simp only [overlapping] at h; omega

/-- One member has the step `0 → 1`, the other `0 → 2` and `1 → 2`. -/
def shortcut : Bool → Fin 3 → Fin 3 → Prop
  | false => step 0 1
  | true => fun x y => x ≠ 2 ∧ y = 2

theorem reach_exact_not_chains_in_one :
    PoolExact shortcut ∧
      ¬ ∀ l : List (Fin 3), l.IsChain (PooledStep shortcut) → ∃ c, l.IsChain (shortcut c) := by
  constructor
  · refine pooled_exact_iff_append.2 fun c d x y z hxy hyz => ?_
    cases d
    · obtain ⟨rfl, rfl⟩ := hyz
      rcases hxy.cases_tail with rfl | ⟨w, -, h⟩
      · exact ⟨false, .single ⟨rfl, rfl⟩⟩
      · cases c
        · exact absurd h.2 (by decide)
        · exact absurd h.2 (by decide)
    · obtain ⟨-, rfl⟩ := hyz
      by_cases hx : x = 2
      · exact hx ▸ ⟨true, .refl⟩
      · exact ⟨true, .single ⟨hx, rfl⟩⟩
  · intro h
    obtain ⟨c, hc⟩ := h [0, 1, 2] (List.isChain_cons_cons.2 ⟨⟨false, rfl, rfl⟩,
      List.isChain_cons_cons.2 ⟨⟨true, by decide, rfl⟩, .singleton _⟩⟩)
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨h2, -⟩ := List.isChain_cons_cons.1 h2
    cases c
    · exact absurd h2.1 (by decide)
    · exact absurd h1.2 (by decide)

theorem chains_in_one_not_directed :
    let R : Bool → Bool → Bool → Prop := fun c x y => x = c ∧ y = c
    (∀ l : List Bool, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c)) ∧ ¬ Directed (· ≤ ·) R := by
  intro R
  constructor
  · rintro (_ | ⟨x, l⟩) hl
    · exact ⟨true, .nil⟩
    refine ⟨x, ?_⟩
    induction l generalizing x with
    | nil => exact .singleton x
    | cons y l ih =>
      obtain ⟨⟨c, rfl, rfl⟩, hl'⟩ := List.isChain_cons_cons.1 hl
      exact List.isChain_cons_cons.2 ⟨⟨rfl, rfl⟩, ih _ hl'⟩
  · intro h
    obtain ⟨c, h1, h2⟩ := h false true
    exact Bool.false_ne_true ((h1 _ _ ⟨rfl, rfl⟩).1.trans (h2 _ _ ⟨rfl, rfl⟩).1.symm)

theorem closure_directed_not_directed :
    let R : Bool → Fin 3 → Fin 3 → Prop := fun c => if c then step 0 2 else fun x y => y.val = x.val + 1
    Directed (· ≤ ·) (fun c => ReflTransGen (R c)) ∧ ¬ Directed (· ≤ ·) R := by
  intro R
  constructor
  · have h : ReflTransGen (R true) ≤ ReflTransGen (R false) := by
      intro x y hxy
      rcases (reach_step (by decide)).1 hxy with rfl | ⟨rfl, rfl⟩
      · exact .refl
      · exact .tail (.single (show R false 0 1 from rfl)) (show R false 1 2 from rfl)
    exact fun c d => ⟨false, by cases c; exacts [le_rfl, h], by cases d; exacts [le_rfl, h]⟩
  · intro h
    obtain ⟨c, h1, h2⟩ := h false true
    have a : R c 0 1 := h1 _ _ (show R false 0 1 from rfl)
    have b : R c 0 2 := h2 _ _ (show R true 0 2 from ⟨rfl, rfl⟩)
    cases c
    · exact absurd (show (2 : Fin 3).val = (0 : Fin 3).val + 1 from b) (by decide)
    · exact absurd (show step 0 2 0 1 from a).2 (by decide)

theorem pooledStep_not_determines :
    PooledStep (fun _ : Unit => PooledStep Splice.two) = PooledStep Splice.two ∧
      ReachInOne (fun _ : Unit => PooledStep Splice.two) ≠ ReachInOne Splice.two := by
  have e : PooledStep (fun _ : Unit => PooledStep Splice.two) = PooledStep Splice.two := by
    ext x y
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  refine ⟨e, fun h => Splice.not_exact fun x y => ?_⟩
  rw [← h]
  exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

end Examples

end Cascade.Excursion.Pooling
