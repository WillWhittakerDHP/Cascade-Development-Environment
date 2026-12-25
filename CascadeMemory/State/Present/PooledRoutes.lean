import CascadeMemory.State.Present.Stages

/-!
# When a route pooled from several stages is a route at one stage

`R c` holds the links at stage `c`.  Over a nonempty preorder of stages, every family of links that persist to later
stages has its pooled paths, or its pooled reachability, at one stage iff every two stages have a common upper bound
(`one_stage_tfae`).  The same condition is equivalent to this: for every family of answers that persist, any finite set
of answers each given at some stage is given at one stage (`pooled_answers_iff_directed`).  The pooled reachability of
one family can be reachability at single stages although the reachability relations of its stages are not directed
(`Excursion.Pooling.Examples.reach_exact_not_directed`).

When links need not persist, let `K c` hold the links known to be at stage `c` and `U` those known only to be at some
stage.  Suppose every link is recorded, and a link that is not in `U` is only at the stages `c` where `K c` has it.
Then a route at one stage from `a` to `b` is possible iff for some `c` the links in `K c` or `U` join `a` to `b`.  It is
certain iff, however one chooses for each stage a set closed under that stage's dated links that holds `a` and not `b`,
one undated link leaves all the chosen sets (`partly_dated_links`).  With no link dated and two stages or more, a route
is certain iff `a = b` or a single recorded link joins `a` to `b` (`undated_links`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Stages

open Relation Excursion.Pooling

theorem one_stage_tfae {C : Type} [Preorder C] [Nonempty C] :
    [∀ (X : Type) (R : C → X → X → Prop), Monotone R →
        ∀ l : List X, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c),
      ∀ (X : Type) (R : C → X → X → Prop), Monotone R → ∀ a b, ReflTransGen (PooledStep R) a b → ReachInOne R a b,
      ∀ s t : C, ∃ u, s ≤ u ∧ t ≤ u].TFAE := by
  have dir (h : ∀ s t : C, ∃ u, s ≤ u ∧ t ≤ u) {X : Type} {R : C → X → X → Prop} (hR : Monotone R) :
      Directed (· ≤ ·) R := fun s t => let ⟨u, hs, ht⟩ := h s t; ⟨u, hR hs, hR ht⟩
  tfae_have 3 → 1 := fun h _ _ hR => chain_in_one_of_directed (dir h hR)
  tfae_have 1 → 2 := fun h X R hR a b hab => by
    obtain ⟨l, hl, hb⟩ := List.exists_isChain_cons_of_relationReflTransGen hab
    obtain ⟨c, hc⟩ := h X R hR _ hl
    exact ⟨c, hb ▸ List.relationReflTransGen_of_exists_isChain_cons l hc rfl⟩
  tfae_have 2 → 3 := fun h s t => by
    let R : C → Fin 3 → Fin 3 → Prop := fun c a b => (s ≤ c ∧ a = 0 ∧ b = 1) ∨ (t ≤ c ∧ a = 1 ∧ b = 2)
    have hR : Monotone R := fun c d hcd a b =>
      Or.imp (And.imp_left (le_trans · hcd)) (And.imp_left (le_trans · hcd))
    obtain ⟨c, hc⟩ := h _ R hR 0 2
      ((ReflTransGen.single ⟨s, .inl ⟨le_rfl, rfl, rfl⟩⟩).tail ⟨t, .inr ⟨le_rfl, rfl, rfl⟩⟩)
    have key (y) (hy : ReflTransGen (R c) 0 y) : (y ≠ 0 → s ≤ c) ∧ (y = 2 → t ≤ c) := by
      induction hy with
      | refl => simp
      | tail _ hs ih => rcases hs with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> simp_all
    exact ⟨c, (key 2 hc).1 (by decide), (key 2 hc).2 rfl⟩
  tfae_finish

theorem pooled_answers_iff_directed {C : Type} [Preorder C] [Nonempty C] :
    (∀ (Q : Type) (A : C → Q → Prop), Monotone A → ∀ F : Finset Q, (∀ q ∈ F, ∃ c, A c q) → ∃ c, ∀ q ∈ F, A c q) ↔
      ∀ s t : C, ∃ u, s ≤ u ∧ t ≤ u := by
  classical
  constructor
  · intro h s t
    obtain ⟨u, hu⟩ := h C (fun c q => q ≤ c) (fun _ _ hcd _ hq => le_trans hq hcd) {s, t} fun q _ => ⟨q, le_rfl⟩
    exact ⟨u, hu s (by simp), hu t (by simp)⟩
  · intro h Q A hA F hF
    choose! c hc using hF
    obtain ⟨u, hu⟩ := Directed.finset_le (r := (· ≤ ·)) (f := id) h (F.image c)
    exact ⟨u, fun q hq => hA (hu _ (Finset.mem_image_of_mem c hq)) q (hc q hq)⟩

theorem partly_dated_links {C X : Type} (K : C → X → X → Prop) (U : X → X → Prop) (a b : X) :
    let Fits (R : C → X → X → Prop) : Prop :=
      (∀ c, K c ≤ R c) ∧ (∀ c, R c ≤ K c ⊔ U) ∧ U ≤ PooledStep R
    ((∀ R, Fits R → ReachInOne R a b) ↔
        ∀ S : C → Set X, (∀ c, a ∈ S c ∧ b ∉ S c ∧ ∀ x y, K c x y → x ∈ S c → y ∈ S c) →
          ∃ x y, U x y ∧ ∀ c, x ∈ S c ∧ y ∉ S c) ∧
      ((∃ R, Fits R ∧ ReachInOne R a b) ↔ ∃ c, ReflTransGen (K c ⊔ U) a b) := by
  refine ⟨⟨fun h S hS => ?_, fun h R ⟨hK, _, hU⟩ => ?_⟩, ?_, fun ⟨c, h⟩ =>
    ⟨fun c => K c ⊔ U, ⟨fun _ => le_sup_left, fun _ => le_rfl, fun _ _ h => ⟨c, .inr h⟩⟩, c, h⟩⟩
  · by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := h (fun c x y => K c x y ∨ U x y ∧ (x ∈ S c → y ∈ S c))
      ⟨fun _ _ _ => .inl, fun _ _ _ => Or.imp_right And.left,
        fun x y h => (hn x y h).imp fun _ hc => .inr ⟨h, hc⟩⟩
    have key (y) (hy : ReflTransGen (fun x y => K c x y ∨ U x y ∧ (x ∈ S c → y ∈ S c)) a y) : y ∈ S c := by
      induction hy with
      | refl => exact (hS c).1
      | tail _ hs ih => exact hs.elim (fun k => (hS c).2.2 _ _ k ih) (fun k => k.2 ih)
    exact (hS c).2.1 (key b hc)
  · by_contra hn
    obtain ⟨x, y, hxy, hs⟩ := h (fun c => {y | ReflTransGen (R c) a y})
      (fun c => ⟨.refl, fun h => hn ⟨c, h⟩, fun x y k hx => hx.tail (hK c x y k)⟩)
    obtain ⟨c, hc⟩ := hU x y hxy
    exact (hs c).2 ((hs c).1.tail hc)
  · rintro ⟨R, ⟨_, hR, _⟩, c, h⟩
    exact ⟨c, ReflTransGen.mono (hR c) _ _ h⟩

theorem undated_links {C X : Type} [Nontrivial C] (E : X → X → Prop) (a b : X) :
    ((∀ R : C → X → X → Prop, PooledStep R = E → ReachInOne R a b) ↔ a = b ∨ E a b) ∧
      ((∃ R : C → X → X → Prop, PooledStep R = E ∧ ReachInOne R a b) ↔ ReflTransGen E a b) := by
  obtain ⟨c, d, hcd⟩ := exists_pair_ne C
  have fits (R : C → X → X → Prop) : PooledStep R = E ↔
      (∀ c, (⊥ : X → X → Prop) ≤ R c) ∧ (∀ c, R c ≤ ⊥ ⊔ E) ∧ E ≤ PooledStep R := by
    simp only [bot_le, implies_true, true_and, bot_sup_eq]
    exact ⟨fun h => ⟨fun c x y hr => h ▸ ⟨c, hr⟩, h.ge⟩, fun h => le_antisymm (fun x y ⟨c, hr⟩ => h.1 c x y hr) h.2⟩
  have := partly_dated_links (fun _ : C => ⊥) E a b
  simp only [fits]
  refine ⟨this.1.trans ⟨fun h => ?_, ?_⟩, this.2.trans (by simp)⟩
  · by_cases hab : a = b
    · exact .inl hab
    · classical
      obtain ⟨x, y, hE, hs⟩ := h (fun e => if e = c then {a} else {b}ᶜ) (fun e => by
        split_ifs <;> simp [hab, Ne.symm hab])
      have h1 := hs c
      have h2 := hs d
      simp only [if_true, if_neg hcd.symm, Set.mem_singleton_iff, Set.mem_compl_iff, not_not] at h1 h2
      exact .inr (h1.1 ▸ h2.2 ▸ hE)
  · rintro (rfl | h) S hS
    · exact absurd (hS c).1 (hS c).2.1
    · exact ⟨a, b, h, fun e => ⟨(hS e).1, (hS e).2.1⟩⟩

theorem reachInOne_of_undated_link {C X : Type} {R : C → X → X → Prop} {a x y b : X} (h : PooledStep R x y)
    (ha : ∀ c, ReflTransGen (R c) a x) (hb : ∀ c, ReflTransGen (R c) y b) : ReachInOne R a b :=
  let ⟨c, hc⟩ := h
  ⟨c, ((ha c).tail hc).trans (hb c)⟩

end Cascade.State.Present.Stages
