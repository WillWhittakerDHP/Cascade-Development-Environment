import CascadeMemory.Form.Graph.Certificates.CutsAndBundlesLimits
import CascadeMemory.Settling.Obstructions.MonotoneHardness

/-!
# Forbidden bundles: maximal installations, simple paths, forbidden pairs

The maximal installations between known edges and a pool containing them are the pool minus a minimal set
of optional edges that meets every bundle lying in the pool (`maximal_between_iff`). A single bundle in the pool with
two optional edges therefore leaves no greatest installation (`not_isGreatest_between`), and the installations are not
an interval (`between_ne_Icc`). For finitely many pairwise disjoint finite bundles of optional edges in the pool, the
number of maximal installations is the product of the sizes of the bundles, so `2 ^ n` for `n` pairs
(`ncard_maximal_between_of_disjoint`). A list of installations answers every monotone question about a finite family iff
each listed one lies in a member and every maximal member is listed (`monotone_test_exact_iff`).

Possible reach is the existence of a simple path whose edges are allowed (`exists_reach_iff_exists_simple`), or allowed
together with the known edges (`exists_between_reach_iff_simple`), also with a cap on the number of optional edges
(`exists_capped_reach_iff_simple`). A walk avoiding forbidden pairs of vertices is an installation avoiding forbidden
pairs of edges in the network with every vertex split (`exists_avoiding_pairs_iff_splitPool`); pairs without a common
vertex give disjoint pairs of edges (`disjoint_through_iff`), and splitting keeps a network acyclic
(`splitPool_acyclic`). When steps go up in a linear order and no two forbidden pairs cross, a safe route
is characterized by safe routes between other ends (`safeRoute_iff_of_no_partner`, `safeRoute_iff_of_partner`).
`safeRoute_hard` states that finding one is NP-hard in general, even if no forbidden pair lies inside another (Kováč)
and no two of them share a vertex.

The profile at every set of available sources is exactly what endpoint answers need through acceptances and changes of
source (`verdicts_exact_iff_profile_models`). A constraint containing another that rests on at least the same sources
is redundant (`models_insert_of_subset`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation
open Cascade.Excursion.Confinement (NoExit)

variable {V : Type*}

theorem models_insert_of_subset {Src : Type*} (U : Set (V × V)) {P : Set (Set (V × V) × Set Src)}
    {B B' : Set (V × V)} {S S' : Set Src} (h : (B, S) ∈ P) (hB : B ⊆ B') (hS : S' ⊆ S)
    (A : Set Src) : Models U (insert (B', S') P) A = Models U P A := by
  ext F
  refine and_congr_right fun _ => ⟨fun hF C ⟨T, hT, hA⟩ => hF C ⟨T, .inr hT, hA⟩, ?_⟩
  rintro hF C ⟨T, hT | hT, hA⟩ hC
  · cases hT
    exact hF B ⟨S, h, hA.mono (Set.inter_subset_inter_left _ hS)⟩ (hB.trans hC)
  · exact hF C ⟨T, hT, hA⟩ hC

theorem verdicts_exact_iff_profile_models {Src : Type*} (U U' : Set (V × V))
    (P P' : Set (Set (V × V) × Set Src)) :
    (∀ A l ψ, (Possible ψ (acceptAll l (Models U P A)) ↔ Possible ψ (acceptAll l (Models U' P' A))) ∧
      (Necessary ψ (acceptAll l (Models U P A)) ↔ Necessary ψ (acceptAll l (Models U' P' A)))) ↔
      ∀ A, Profile (Models U P A) = Profile (Models U' P' A) := by
  refine ⟨fun h A => Set.ext fun ρ => ?_, fun h A => verdicts_after_acceptAll (h A)⟩
  simpa [acceptAll, possible_iff_profile] using (h A [] (· = ρ)).1

/-! ## Maximal installations -/

theorem maximal_between_iff {K U : Set (V × V)} (hKU : K ⊆ U) (Bs : Set (Set (V × V)))
    (F : Set (V × V)) :
    Maximal (· ∈ Between K U Bs) F ↔
      ∃ H, Minimal (fun H => H ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ H).Nonempty) H ∧ F = U \ H := by
  have fwd : ∀ {F}, F ∈ Between K U Bs →
      U \ F ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ (U \ F)).Nonempty := fun ⟨hK, _, hA⟩ =>
    ⟨Set.sdiff_subset_sdiff_right hK, fun B hB hBU =>
      let ⟨e, he, heF⟩ := Set.not_subset.1 (hA B hB)
      ⟨e, he, hBU he, heF⟩⟩
  have bwd : ∀ {H}, (H ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ H).Nonempty) → U \ H ∈ Between K U Bs :=
    fun ⟨hH, hB⟩ => ⟨fun _ he => ⟨hKU he, fun h => (hH h).2 he⟩, Set.sdiff_subset, fun B hBs hBH =>
      let ⟨_, he, heH⟩ := hB B hBs (hBH.trans Set.sdiff_subset)
      (hBH he).2 heH⟩
  constructor
  · refine fun hF => ⟨U \ F, ⟨fwd hF.prop, fun H hH hle e he => ?_⟩,
      (Set.sdiff_sdiff_cancel_left hF.prop.2.1).symm⟩
    by_contra heH
    exact he.2 (hF.le_of_ge (bwd hH) (fun x hx => ⟨hF.prop.2.1 hx, fun h => (hle h).2 hx⟩) ⟨he.1, heH⟩)
  · rintro ⟨H, hH, rfl⟩
    refine ⟨bwd hH.prop, fun G hG hle e he => ⟨hG.2.1 he, fun heH => ?_⟩⟩
    exact (hH.le_of_le (fwd hG) (fun x hx => by_contra fun h => hx.2 (hle ⟨hx.1, h⟩)) heH).2 he

theorem ncard_maximal_between_of_disjoint {J : Type*} [Fintype J] {K U : Set (V × V)} (hKU : K ⊆ U)
    {B : J → Set (V × V)} (hB : ∀ i, B i ⊆ U \ K) (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    {F | Maximal (· ∈ Between K U (Set.range B)) F}.ncard = ∏ i, (B i).ncard := by
  have key : ∀ (c : ∀ i, B i) {i j}, (c j).1 ∈ B i → j = i := fun c i j h => by_contra fun hij =>
    Set.disjoint_left.1 (hd hij) (c j).2 h
  have hU : ∀ c : ∀ i, B i, Set.range (fun i => (c i).1) ⊆ U := by
    rintro c _ ⟨i, rfl⟩
    exact (hB i (c i).2).1
  have inj : Function.Injective fun c : ∀ i, B i => U \ Set.range fun i => (c i).1 := fun c d h => by
    have h' : Set.range (fun i => (c i).1) = Set.range fun i => (d i).1 := by
      rw [← Set.sdiff_sdiff_cancel_left (hU c), ← Set.sdiff_sdiff_cancel_left (hU d)]
      exact congrArg (U \ ·) h
    funext i
    obtain ⟨j, hj⟩ : (c i).1 ∈ Set.range fun i => (d i).1 := h' ▸ ⟨i, rfl⟩
    obtain rfl := key d (i := i) (hj ▸ (c i).2)
    exact Subtype.ext hj.symm
  have hr : {F | Maximal (· ∈ Between K U (Set.range B)) F} =
      Set.range fun c : ∀ i, B i => U \ Set.range fun i => (c i).1 := by
    ext F
    refine (maximal_between_iff hKU _ F).trans ⟨?_, ?_⟩
    · rintro ⟨H, hH, rfl⟩
      choose c hc hcH using fun i => hH.prop.2 (B i) ⟨i, rfl⟩ fun x hx => (hB i hx).1
      have hle : Set.range c ⊆ H := Set.range_subset_iff.2 hcH
      refine ⟨fun i => ⟨c i, hc i⟩, congrArg (U \ ·) (hle.antisymm (hH.le_of_le ⟨hle.trans hH.prop.1, ?_⟩ hle))⟩
      rintro _ ⟨i, rfl⟩ _
      exact ⟨c i, hc i, i, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨_, ⟨⟨Set.range_subset_iff.2 fun i => hB i (c i).2, ?_⟩, ?_⟩, rfl⟩
      · rintro _ ⟨i, rfl⟩ _
        exact ⟨c i, (c i).2, i, rfl⟩
      · rintro H ⟨_, hH⟩ hle _ ⟨i, rfl⟩
        obtain ⟨x, hx, hxH⟩ := hH (B i) ⟨i, rfl⟩ fun x hx => (hB i hx).1
        obtain ⟨j, rfl⟩ := hle hxH
        obtain rfl := key c hx
        exact hxH
  rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_pi]
  simp only [Nat.card_coe_set_eq]

theorem maximal_between_sdiff_singleton {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U)
    {e : V × V} (he : e ∈ B \ K) : Maximal (· ∈ Between K U {B}) (U \ {e}) := by
  refine (maximal_between_iff hKU _ _).2 ⟨{e}, ⟨⟨by simpa using ⟨hBU he.1, he.2⟩, ?_⟩, ?_⟩, rfl⟩
  · rintro _ rfl _
    exact ⟨e, he.1, rfl⟩
  · rintro H ⟨_, hH⟩ hle _ rfl
    obtain ⟨x, _, hx⟩ := hH B rfl hBU
    exact hle hx ▸ hx

theorem not_isGreatest_between {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U) {e e' : V × V}
    (he : e ∈ B \ K) (he' : e' ∈ B \ K) (hne : e ≠ e') (M : Set (V × V)) :
    ¬ IsGreatest (Between K U {B}) M := fun hM => by
  have h := hM.2 (maximal_between_sdiff_singleton hKU hBU he).prop
  have h' := hM.2 (maximal_between_sdiff_singleton hKU hBU he').prop
  refine hM.1.2.2 B rfl fun x hx => ?_
  by_cases hxe : x = e
  · exact h' ⟨hBU hx, fun h => hne (hxe.symm.trans h)⟩
  · exact h ⟨hBU hx, hxe⟩

theorem between_ne_Icc {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U) {e e' : V × V}
    (he : e ∈ B \ K) (he' : e' ∈ B \ K) (hne : e ≠ e') (L M : Set (V × V)) :
    Between K U {B} ≠ Set.Icc L M := fun h => by
  have hm := h ▸ (maximal_between_sdiff_singleton hKU hBU he).prop
  exact not_isGreatest_between hKU hBU he he' hne M (h ▸ isGreatest_Icc (hm.1.trans hm.2))

/-! ## Simple paths -/

/-- The vertices of a walk, in order. -/
def Walk.support {x y : V} : Walk x y → List V
  | .nil v => [v]
  | .cons a p => a :: p.support

theorem Walk.exists_nodup {x y : V} (p : Walk x y) :
    ∃ q : Walk x y, q.support.Nodup ∧ q.edges ⊆ p.edges := by
  have cut : ∀ {a x y : V} (q : Walk x y), a ∈ q.support → q.support.Nodup →
      ∃ r : Walk a y, r.support.Nodup ∧ r.edges ⊆ q.edges := by
    intro a x y q
    induction q with
    | nil v => intro ha hq; cases List.mem_singleton.1 ha; exact ⟨_, hq, subset_rfl⟩
    | cons b q ih =>
      intro ha hq
      obtain rfl | ha := List.mem_cons.1 ha
      · exact ⟨_, hq, subset_rfl⟩
      · obtain ⟨r, hr, hs⟩ := ih ha (List.nodup_cons.1 hq).2
        exact ⟨r, hr, hs.trans (Set.subset_insert _ _)⟩
  induction p with
  | nil v => exact ⟨.nil v, by simp [Walk.support], subset_rfl⟩
  | cons a p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    by_cases ha : a ∈ q.support
    · obtain ⟨r, hr, hrs⟩ := cut q ha hq
      exact ⟨r, hr, (hrs.trans hs).trans (Set.subset_insert _ _)⟩
    · exact ⟨.cons a q, List.nodup_cons.2 ⟨ha, hq⟩, Set.insert_subset_insert hs⟩

theorem exists_reach_iff_simple_of_known {A : Set (Set (V × V))} {K : Set (V × V)}
    (hA : ∀ F G, K ⊆ G → G ⊆ F → F ∈ A → G ∈ A) (s t : V) :
    (∃ F ∈ A, K ⊆ F ∧ Reach F s t) ↔ ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ A := by
  constructor
  · rintro ⟨F, hF, hK, h⟩
    obtain ⟨p, hp⟩ := h.exists_walk
    obtain ⟨q, hq, hs⟩ := p.exists_nodup
    exact ⟨q, hq, hA _ _ Set.subset_union_left (Set.union_subset hK (hs.trans hp)) hF⟩
  · rintro ⟨p, _, hp⟩
    exact ⟨_, hp, Set.subset_union_left, p.reach.mono Set.subset_union_right⟩

theorem exists_reach_iff_exists_simple {A : Set (Set (V × V))} (hA : IsLowerSet A) (s t : V) :
    (∃ F ∈ A, Reach F s t) ↔ ∃ p : Walk s t, p.support.Nodup ∧ p.edges ∈ A := by
  simpa using exists_reach_iff_simple_of_known (K := ∅) (fun _ _ _ h => hA h) s t

theorem exists_capped_reach_iff_simple (K U : Set (V × V)) (Bs : Set (Set (V × V))) (k : ℕ∞) (s t : V) :
    (∃ F ∈ Between K U Bs, (F \ K).encard ≤ k ∧ Reach F s t) ↔
      ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ Between K U Bs ∧ (p.edges \ K).encard ≤ k := by
  have h := exists_reach_iff_simple_of_known (K := K) (A := {F ∈ Between K U Bs | (F \ K).encard ≤ k})
    (fun F G hK hG hF => ⟨⟨hK, hG.trans hF.1.2.1, fun B hB h => hF.1.2.2 B hB (h.trans hG)⟩,
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_left hG)).trans hF.2⟩) s t
  simp only [Set.mem_ofPred_eq, Set.union_sdiff_left] at h
  rw [← h]
  exact ⟨fun ⟨F, hF, hk, hr⟩ => ⟨F, ⟨hF, hk⟩, hF.1, hr⟩, fun ⟨F, hF, _, hr⟩ => ⟨F, hF.1, hF.2, hr⟩⟩

theorem exists_between_reach_iff_simple (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V) :
    (∃ F ∈ Between K U Bs, Reach F s t) ↔
      ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ Between K U Bs := by
  simpa using exists_capped_reach_iff_simple K U Bs ⊤ s t

/-! ## Which tests are exact -/

theorem monotone_test_exact_iff {α : Type*} [PartialOrder α] {A : Set α} (hA : A.Finite) (T : Set α) :
    (∀ q : α → Prop, Monotone q → ((∃ F ∈ A, q F) ↔ ∃ G ∈ T, q G)) ↔
      (∀ G ∈ T, ∃ F ∈ A, G ≤ F) ∧ ∀ F, Maximal (· ∈ A) F → F ∈ T := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ q hq => ⟨fun ⟨F, hF, hqF⟩ => ?_, fun ⟨G, hG, hqG⟩ => ?_⟩⟩
  · have h1 : ∀ G ∈ T, ∃ F ∈ A, G ≤ F := fun G hG =>
      (h (G ≤ ·) fun _ _ h h' => h'.trans h).2 ⟨G, hG, le_rfl⟩
    refine ⟨h1, fun F hF => ?_⟩
    obtain ⟨G, hG, hFG⟩ := (h (F ≤ ·) fun _ _ h h' => h'.trans h).1 ⟨F, hF.prop, le_rfl⟩
    obtain ⟨F', hF', hGF⟩ := h1 G hG
    exact hFG.antisymm (hGF.trans (hF.le_of_ge hF' (hFG.trans hGF))) ▸ hG
  · obtain ⟨M, hM, hmax⟩ := hA.exists_le_maximal hF
    exact ⟨M, h2 M hmax, hq hM hqF⟩
  · obtain ⟨F, hF, hle⟩ := h1 G hG
    exact ⟨F, hF, hq hle hqG⟩

/-! ## Forbidden pairs of vertices -/

/-- The edge that stands for passing through `v` once `v` is split into an entrance `(v, false)` and an
exit `(v, true)`. -/
def through (v : V) : (V × Bool) × (V × Bool) := ((v, false), (v, true))

/-- The pool `R` with every vertex split. -/
def splitPool (R : Set (V × V)) : Set ((V × Bool) × (V × Bool)) :=
  Set.range through ∪ (fun e => ((e.1, true), (e.2, false))) '' R

theorem disjoint_through_iff {a b c d : V} :
    Disjoint ({through a, through b} : Set ((V × Bool) × (V × Bool))) {through c, through d} ↔
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, through,
    Prod.mk.injEq, and_true, and_self, not_or, and_assoc, ne_eq]

theorem exists_avoiding_pairs_iff_splitPool (R Q : Set (V × V)) (s t : V) :
    (∃ W : Set V, (∀ q ∈ Q, ¬ (q.1 ∈ W ∧ q.2 ∈ W)) ∧ s ∈ W ∧ Reach (R ∩ W ×ˢ W) s t) ↔
      ∃ F ⊆ splitPool R, F ∈ AllowedBy ((fun q => {through q.1, through q.2}) '' Q) ∧
        Reach F (s, false) (t, true) := by
  constructor
  · rintro ⟨W, hQ, hs, h⟩
    refine ⟨through '' W ∪ (fun e => ((e.1, true), (e.2, false))) '' (R ∩ W ×ˢ W),
      Set.union_subset_union (Set.image_subset_range _ _) (Set.image_mono Set.inter_subset_left),
      ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ hB
      have mem : ∀ v, through v ∈ through '' W ∪
          (fun e => ((e.1, true), (e.2, false))) '' (R ∩ W ×ˢ W) → v ∈ W := by
        simp [through]
      exact hQ q hq ⟨mem _ (hB (by simp)), mem _ (hB (by simp))⟩
    · induction h with
      | refl => exact .single (.inl ⟨s, hs, rfl⟩)
      | tail _ e ih => exact (ih.tail (.inr ⟨_, e, rfl⟩)).tail (.inl ⟨_, e.2.2, rfl⟩)
  · rintro ⟨F, hF, hB, h⟩
    refine ⟨{v | through v ∈ F}, fun q hq hW => hB _ ⟨q, hq, rfl⟩ (Set.pair_subset hW.1 hW.2), ?_⟩
    have := NoExit.mem (U := {x : V × Bool | (x.2 = false ∧ (x.1 = s ∨ ∃ u, (u, x.1) ∈ R ∧ through s ∈ F ∧
        through u ∈ F ∧ Reach (R ∩ {v | through v ∈ F} ×ˢ {v | through v ∈ F}) s u)) ∨
        (x.2 = true ∧ through s ∈ F ∧ through x.1 ∈ F ∧
          Reach (R ∩ {v | through v ∈ F} ×ˢ {v | through v ∈ F}) s x.1)}) ?_ (.inl ⟨rfl, .inl rfl⟩) h
    · obtain ⟨h, _⟩ | ⟨_, hs, _, hr⟩ := this
      · cases h
      · exact ⟨hs, hr⟩
    · intro x y hx e
      obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := hF e <;> cases hv
      · obtain ⟨_, rfl | ⟨u, hR, hs, hu, hr⟩⟩ | ⟨h, _⟩ := hx
        · exact .inr ⟨rfl, e, e, .refl⟩
        · exact .inr ⟨rfl, hs, e, hr.tail ⟨hR, hu, e⟩⟩
        · cases h
      · obtain ⟨h, _⟩ | ⟨_, hs, hu, hr⟩ := hx
        · cases h
        · exact .inl ⟨rfl, .inr ⟨u, hR, hs, hu, hr⟩⟩

theorem splitPool_acyclic {R : Set (V × V)} (h : ∀ v, ¬ TransGen (fun a b => (a, b) ∈ R) v v)
    (x : V × Bool) : ¬ TransGen (fun a b => (a, b) ∈ splitPool R) x x := by
  suffices ∀ y, TransGen (fun a b => (a, b) ∈ splitPool R) x y →
      TransGen (fun a b => (a, b) ∈ R) x.1 y.1 ∨ x.1 = y.1 ∧ x.2 = false ∧ y.2 = true from fun hx =>
    (this x hx).elim (h _) fun ⟨_, h0, h1⟩ => by simp [h0] at h1
  intro y hy
  induction hy with
  | single e =>
    obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := e <;> cases hv
    exacts [.inr ⟨rfl, rfl, rfl⟩, .inl (.single hR)]
  | tail _ e ih =>
    obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := e <;> cases hv
    · exact ih.elim .inl fun ⟨_, _, h⟩ => by cases h
    · exact .inl (ih.elim (·.tail hR) fun ⟨h, _⟩ => .single (h ▸ hR))

/-! ## Forbidden pairs that do not cross -/

/-- There is a route of `R` from `s` to `t` that never passes through both vertices of a pair in `Q`. -/
def SafeRoute (R Q : Set (V × V)) (s t : V) : Prop :=
  ∃ p : Walk s t, p.edges ⊆ R ∧ ∀ q ∈ Q, ¬ (q.1 ∈ p.support ∧ q.2 ∈ p.support)

section NonCrossing

variable [LinearOrder V] {R Q : Set (V × V)}

omit [LinearOrder V] in
theorem Walk.start_mem_support {x y : V} (p : Walk x y) : x ∈ p.support := by
  cases p <;> simp [Walk.support]

theorem Walk.le_of_mem_support (hR : ∀ e ∈ R, e.1 < e.2) {s t : V} (p : Walk s t) (hp : p.edges ⊆ R) :
    ∀ w ∈ p.support, s ≤ w ∧ w ≤ t := by
  induction p with
  | nil v => simp [Walk.support]
  | @cons b c a p ih =>
    obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
    have hb : b ∈ p.support := p.start_mem_support
    have hab : a < b := hR _ he
    intro w hw
    obtain (hw : w = a) | hw := List.mem_cons.1 hw
    · exact ⟨hw.ge, hw.le.trans (hab.le.trans (ih hp b hb).2)⟩
    · exact ⟨hab.le.trans (ih hp w hw).1, (ih hp w hw).2⟩

theorem safeRoute_iff_of_no_partner (hR : ∀ e ∈ R, e.1 < e.2) (hQ : ∀ q ∈ Q, q.1 < q.2) {s t : V}
    (hs : ∀ y, (s, y) ∈ Q → t < y) :
    SafeRoute R Q s t ↔ s = t ∨ ∃ w, (s, w) ∈ R ∧ SafeRoute R Q w t := by
  constructor
  · rintro ⟨p, hp, hq⟩
    cases p with
    | nil => exact .inl rfl
    | cons a p =>
      obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
      exact .inr ⟨_, he, p, hp, fun q h hh => hq q h
        ⟨List.mem_cons_of_mem _ hh.1, List.mem_cons_of_mem _ hh.2⟩⟩
  · rintro (rfl | ⟨w, he, p, hp, hq⟩)
    · refine ⟨.nil s, by simp [Walk.edges], fun q h hh => (hQ q h).ne ?_⟩
      simp only [Walk.support, List.mem_singleton] at hh
      exact hh.1.trans hh.2.symm
    · have hle := p.le_of_mem_support hR hp
      have hsw : s < w := hR _ he
      refine ⟨.cons s p, Set.insert_subset he hp, fun ⟨a, b⟩ h ⟨ha, hb⟩ => ?_⟩
      have hab : a < b := hQ _ h
      obtain (ha : a = s) | ha := List.mem_cons.1 ha <;> obtain (hb : b = s) | hb := List.mem_cons.1 hb
      · exact hab.ne (ha.trans hb.symm)
      · exact (hs b (ha ▸ h)).not_ge (hle b hb).2
      · exact (hab.trans (hb ▸ hsw)).not_ge (hle a ha).1
      · exact hq _ h ⟨ha, hb⟩

theorem safeRoute_iff_of_partner (hR : ∀ e ∈ R, e.1 < e.2) (hQ : ∀ q ∈ Q, q.1 < q.2)
    (hcross : ∀ q ∈ Q, ∀ q' ∈ Q, ¬ (q.1 < q'.1 ∧ q'.1 < q.2 ∧ q.2 < q'.2)) {s x t : V}
    (hx : (s, x) ∈ Q) (hxt : x < t) (hmax : ∀ y, (s, y) ∈ Q → y ≤ x ∨ t < y) :
    SafeRoute R Q s t ↔
      ∃ a b, (a, b) ∈ R ∧ a < x ∧ x < b ∧ SafeRoute R Q s a ∧ SafeRoute R Q b t := by
  have split : ∀ {s t : V} (p : Walk s t), p.edges ⊆ R → x ∉ p.support → s < x → x < t →
      ∃ a b, (a, b) ∈ R ∧ a < x ∧ x < b ∧ ∃ (p₁ : Walk s a) (p₂ : Walk b t), p₁.edges ⊆ R ∧ p₂.edges ⊆ R ∧
        p₁.support ⊆ p.support ∧ p₂.support ⊆ p.support := by
    intro s t p
    induction p with
    | nil v => exact fun _ _ h h' => absurd (h.trans h') (lt_irrefl _)
    | @cons b c a p ih =>
      intro hp hxp hs ht
      obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
      have hxp' : x ∉ p.support := fun h => hxp (List.mem_cons_of_mem _ h)
      have hb : b ∈ p.support := p.start_mem_support
      obtain hbx | hbx := lt_or_gt_of_ne (fun h : b = x => hxp' (h ▸ hb))
      · obtain ⟨u, v, hR', hu, hv, p₁, p₂, h1, h2, h3, h4⟩ := ih hp hxp' hbx ht
        exact ⟨u, v, hR', hu, hv, .cons a p₁, p₂, Set.insert_subset he h1, h2,
          List.cons_subset_cons _ h3, fun _ h => List.mem_cons_of_mem _ (h4 h)⟩
      · exact ⟨a, b, he, hs, hbx, .nil a, p, by simp [Walk.edges], hp, by simp [Walk.support],
          fun _ h => List.mem_cons_of_mem _ h⟩
  have join : ∀ {s a b t : V} (p₁ : Walk s a) (p₂ : Walk b t), (a, b) ∈ R → p₁.edges ⊆ R → p₂.edges ⊆ R →
      ∃ p : Walk s t, p.edges ⊆ R ∧ ∀ w ∈ p.support, w ∈ p₁.support ∨ w ∈ p₂.support := by
    intro s a b t p₁ p₂ he h1 h2
    induction p₁ with
    | nil v => exact ⟨.cons v p₂, Set.insert_subset he h2, by simp [Walk.support]⟩
    | cons c p₁ ih =>
      obtain ⟨hc, h1⟩ := Set.insert_subset_iff.1 h1
      obtain ⟨p, hp, hs⟩ := ih he h1
      refine ⟨.cons c p, Set.insert_subset hc hp, fun w hw => ?_⟩
      obtain rfl | hw := List.mem_cons.1 hw
      · exact .inl List.mem_cons_self
      · exact (hs w hw).imp_left (List.mem_cons_of_mem _)
  constructor
  · rintro ⟨p, hp, hq⟩
    have hs : s ∈ p.support := p.start_mem_support
    obtain ⟨a, b, he, ha, hb, p₁, p₂, h1, h2, h3, h4⟩ :=
      split p hp (fun h => hq _ hx ⟨hs, h⟩) (hQ _ hx) hxt
    exact ⟨a, b, he, ha, hb, ⟨p₁, h1, fun q h hh => hq q h ⟨h3 hh.1, h3 hh.2⟩⟩,
      p₂, h2, fun q h hh => hq q h ⟨h4 hh.1, h4 hh.2⟩⟩
  · rintro ⟨a, b, he, ha, hb, ⟨p₁, h1, hq1⟩, p₂, h2, hq2⟩
    obtain ⟨p, hp, hs⟩ := join p₁ p₂ he h1 h2
    refine ⟨p, hp, fun ⟨c, d⟩ h ⟨hc, hd⟩ => ?_⟩
    have hcd : c < d := hQ _ h
    obtain hc | hc := hs c hc <;> obtain hd | hd := hs d hd
    · exact hq1 _ h ⟨hc, hd⟩
    · have hc' := p₁.le_of_mem_support hR h1 c hc
      have hd' := p₂.le_of_mem_support hR h2 d hd
      have hxd : x < d := hb.trans_le hd'.1
      obtain rfl | hsc := hc'.1.eq_or_lt
      · exact (hmax d h).elim hxd.not_ge hd'.2.not_gt
      · exact hcross _ hx _ h ⟨hsc, hc'.2.trans_lt ha, hxd⟩
    · exact (((p₁.le_of_mem_support hR h1 d hd).2.trans_lt ha).trans hb).not_ge
        ((p₂.le_of_mem_support hR h2 c hc).1.trans hcd.le)
    · exact hq2 _ h ⟨hc, hd⟩

end NonCrossing

/-- The steps of a finite network on numbers, the forbidden pairs, and two ends. -/
structure RouteInstance where
  (steps pairs : List (ℕ × ℕ))
  (s t : ℕ)

/-- All numbers in unary, each pair marked and each list closed. -/
def RouteInstance.bits (I : RouteInstance) : List Bool :=
  ([I.steps, I.pairs].flatMap fun l =>
    l.flatMap (fun e => true :: (Settling.Obstructions.unary e.1 ++ Settling.Obstructions.unary e.2)) ++ [false]) ++
    Settling.Obstructions.unary I.s ++ Settling.Obstructions.unary I.t

/-- Set cover reduces to finding a safe route when the steps go up, the pairs are written in increasing order, no pair
lies strictly inside another and different pairs share no vertex. -/
def safeRoute_hard : Wanted := ⟨Settling.Obstructions.CoverReduces RouteInstance.bits fun I =>
  (∀ e ∈ I.steps, e.1 < e.2) ∧ (∀ q ∈ I.pairs, q.1 < q.2) ∧
    (∀ q ∈ I.pairs, ∀ q' ∈ I.pairs, ¬ (q.1 < q'.1 ∧ q'.2 < q.2)) ∧
      (∀ q ∈ I.pairs, ∀ q' ∈ I.pairs, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.1 ∧ q.2 ≠ q'.2) ∧
      SafeRoute {e | e ∈ I.steps} {q | q ∈ I.pairs} I.s I.t⟩

end Cascade.Form.Graph.Certificates.CutsAndBundles
