import CascadeMemory.Withdrawal.Records.Grounds
import CascadeMemory.Withdrawal.Records.SeparatingMessages

/-!
# Records of the exact size

`Nat.clog 2 M` bits are what `M` classes need (`exists_bits_iff`).  Over families that survive every loss of fewer than
`h` sources, `1 ≤ h ≤ d`, every set of `h`-sets is an answer table (`rankTables_eq`), and for `2 ≤ h` a single ground
gives only one (`rankTables_one`).  So the table attains the bound of `record_card_ge`, and a record of that size tells
two such families apart only by their tables (`same_state_iff`).

Over all families, for `1 ≤ h ≤ d`, the answers up to rank `h` take more than `2 ^ d.choose h` values
(`two_pow_lt_tables`): their values are the lower sets of sets of at most `h` sources (`range_tables_upTo`), of which
there are `1 + ∑ j ≤ d, d.choose j * 2 ^ j.choose 2` for `h = 2` (`encard_tables_upTo_two`), so `114` for `d = 4`
(`encard_tables_four_two`).  When any set may be withdrawn, the minimal grounds are the record: they are equal exactly
when all answers are (`survives_iff_minimals_eq`), and they range over the antichains (`range_minimals`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Finset

theorem exists_bits_iff {S C : Type*} (f : S → C) [Finite (Set.range f)] {b : ℕ} :
    (∃ r : S → Fin b → Bool, ∀ s s', r s = r s' → f s = f s') ↔ Nat.clog 2 (Nat.card (Set.range f)) ≤ b := by
  rw [exists_separating_iff, Nat.clog_le_iff_le_pow one_lt_two, Nat.card_coe_set_eq,
    ← (Set.toFinite (Set.range f)).cast_ncard_eq, Nat.cast_le]
  simp

variable {d : ℕ}

/-- The answers on `h`-sets, as the set of those survived, that at most `m` grounds can give while surviving every loss
of fewer than `h` sources. -/
def rankTables (d h m : ℕ) : Set (Finset (Finset (Fin d))) :=
  {W | ∃ G, G.card ≤ m ∧ ResilientBelow h G ∧ W = {S ∈ powersetCard h (univ : Finset (Fin d)) | survives G S}}

theorem rank_realize {h : ℕ} (h1 : 1 ≤ h) {W : Finset (Finset (Fin d))} (hW : W ⊆ powersetCard h univ) :
    {S ∈ powersetCard h (univ : Finset (Fin d)) | survives (realize h W) S} = W := by
  ext S
  rw [mem_filter, mem_powersetCard_univ]
  exact ⟨fun h => (realize_rank_eq h1 hW S h.1).1 h.2, fun h =>
    have hS := mem_powersetCard_univ.1 (hW h); ⟨hS, (realize_rank_eq h1 hW S hS).2 h⟩⟩

theorem rankTables_eq {h m : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) (hm : d.choose h + d.choose (h - 1) ≤ m) :
    rankTables d h m = (powersetCard h (univ : Finset (Fin d))).powerset := by
  ext W
  rw [mem_coe, mem_powerset, rankTables, Set.mem_ofPred_eq]
  refine ⟨fun ⟨G, _, _, e⟩ => e ▸ filter_subset _ _, fun hW => ⟨realize h W, ?_, realize_survives_small hd W,
    (rank_realize h1 hW).symm⟩⟩
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (le_trans ?_ hm))
  simpa using card_le_card hW

theorem rankTables_one {h : ℕ} (h2 : 2 ≤ h) : rankTables d h 1 = {powersetCard h univ} := by
  have key : ResilientBelow h ({∅} : Finset (Finset (Fin d))) := fun T _ => ⟨∅, by simp, disjoint_empty_left T⟩
  have full : {S ∈ powersetCard h (univ : Finset (Fin d)) | survives {∅} S} = powersetCard h univ :=
    filter_true_of_mem fun S _ => ⟨∅, by simp, disjoint_empty_left S⟩
  ext W
  rw [rankTables, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, hG, hr, rfl⟩
    obtain ⟨A, hA, -⟩ := hr ∅ (by simp; omega)
    obtain rfl : G = {A} := (card_le_one_iff_subset_singleton.1 hG |>.elim fun B hB => by
      obtain rfl := mem_singleton.1 (hB hA); exact hB.antisymm (by simpa using hA))
    obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨B, hB, hd⟩ := hr {x} (by simp; omega)
      obtain rfl := mem_singleton.1 hB
      exact disjoint_singleton_right.1 hd hx
    exact full
  · rintro rfl
    exact ⟨{∅}, by simp, key, full.symm⟩

theorem same_state_iff {h : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) {σ : Type*} [Fintype σ]
    (hσ : Fintype.card σ = 2 ^ d.choose h) (r : Finset (Finset (Fin d)) → σ) (ans : σ → Finset (Fin d) → Prop)
    (hans : ∀ G, ResilientBelow h G → ∀ S : Finset (Fin d), S.card = h → (ans (r G) S ↔ survives G S))
    {G G' : Finset (Finset (Fin d))} (hG : ResilientBelow h G) (hG' : ResilientBelow h G') :
    r G = r G' ↔ ∀ S : Finset (Fin d), S.card = h → (survives G S ↔ survives G' S) := by
  have tab {G G'} (hG : ResilientBelow h G) (hG' : ResilientBelow h G') (e : r G = r G') (S : Finset (Fin d))
      (hS : S.card = h) : survives G S ↔ survives G' S := by
    rw [← hans G hG S hS, e, hans G' hG' S hS]
  refine ⟨tab hG hG', fun h' => ?_⟩
  let f : (powersetCard h (univ : Finset (Fin d))).powerset → σ := fun W => r (realize h W)
  have res W := realize_survives_small hd (d := d) W
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun W W' e => Subtype.ext ?_, by rw [Fintype.card_coe, hσ]; simp⟩
    rw [← rank_realize h1 (mem_powerset.1 W.2), ← rank_realize h1 (mem_powerset.1 W'.2)]
    exact filter_congr fun S hS => tab (res _) (res _) e S (mem_powersetCard_univ.1 hS)
  obtain ⟨W, hW⟩ := hf.2 (r G)
  obtain ⟨W', hW'⟩ := hf.2 (r G')
  rw [← hW, ← hW', show W = W' from Subtype.ext ?_]
  rw [← rank_realize h1 (mem_powerset.1 W.2), ← rank_realize h1 (mem_powerset.1 W'.2)]
  refine filter_congr fun S hS => ?_
  have hS := mem_powersetCard_univ.1 hS
  rw [tab (res _) hG hW S hS, tab (res _) hG' hW' S hS, h' S hS]

theorem two_pow_lt_tables {h : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) :
    2 ^ d.choose h < (univ.image fun G : Finset (Finset (Fin d)) => {S | S.card ≤ h ∧ survives G S}.toFinset).card := by
  let t (G : Finset (Finset (Fin d))) := {S | S.card ≤ h ∧ survives G S}.toFinset
  have hinj : Set.InjOn (fun W => t (realize h W)) (powersetCard h (univ : Finset (Fin d))).powerset := by
    intro W hW W' hW' e
    rw [← rank_realize h1 (mem_powerset.1 hW), ← rank_realize h1 (mem_powerset.1 hW')]
    refine filter_congr fun S hS => ?_
    have hS := (mem_powersetCard_univ.1 hS).le
    simpa [t, hS] using congrArg (S ∈ ·) e
  rw [show 2 ^ d.choose h = (powersetCard h (univ : Finset (Fin d))).powerset.card by simp, ← card_image_of_injOn hinj]
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨t ∅, mem_image_of_mem t (mem_univ _), fun hx => ?_⟩)
  · obtain ⟨W, -, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem t (mem_univ _)
  · obtain ⟨W, -, e⟩ := mem_image.1 hx
    have := congrArg (∅ ∈ ·) e
    simp [t, realize_survives_small hd W ∅ (by simp; omega)] at this
    simp [survives] at this

theorem minimals_eq_self {G : Finset (Finset (Fin d))} (h : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))) :
    minimals G = G :=
  filter_true_of_mem fun _ hA _ hB hBA => h.eq hB hA hBA

theorem range_minimals : Set.range (minimals (d := d)) =
    {G : Finset (Finset (Fin d)) | IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))} := by
  ext G
  refine ⟨?_, fun h => ⟨G, minimals_eq_self h⟩⟩
  rintro ⟨G, rfl⟩ A hA B hB hne hAB
  exact hne ((mem_filter.1 hB).2 A (mem_filter.1 hA).1 hAB)

theorem survives_iff_minimals_eq {G G' : Finset (Finset (Fin d))} :
    (∀ S, survives G S ↔ survives G' S) ↔ minimals G = minimals G' := by
  refine ⟨fun h => ?_, fun h S => by rw [← survives_minimals G, h, survives_minimals]⟩
  have below {G G' : Finset (Finset (Fin d))} (h : ∀ S, survives G S ↔ survives G' S) {A} (hA : A ∈ G) :
      ∃ B ∈ G', B ⊆ A := by
    obtain ⟨B, hB, hd⟩ := (h (univ \ A)).1 ⟨A, hA, disjoint_sdiff⟩
    exact ⟨B, hB, fun x hx => by_contra fun hn => disjoint_left.1 hd hx (by simpa using hn)⟩
  have sub {G G' : Finset (Finset (Fin d))} (h : ∀ S, survives G S ↔ survives G' S) : minimals G ⊆ minimals G' := by
    intro A hA
    obtain ⟨hAG, hmin⟩ := mem_filter.1 hA
    obtain ⟨B, hB, hBA⟩ := below h hAG
    have min {B} (hB : B ∈ G') (hBA : B ⊆ A) : B = A := by
      obtain ⟨C, hC, hCB⟩ := below (fun S => (h S).symm) hB
      exact hBA.antisymm (hmin C hC (hCB.trans hBA) ▸ hCB)
    exact mem_filter.2 ⟨min hB hBA ▸ hB, fun C hC => min hC⟩
  exact (sub h).antisymm (sub fun S => (h S).symm)

theorem antichains_card_le {σ : Type*} [Finite σ] (r : Finset (Finset (Fin d)) → σ) (ans : σ → Finset (Fin d) → Prop)
    (hans : ∀ G S, ans (r G) S ↔ survives G S) :
    Nat.card {G : Finset (Finset (Fin d)) // IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))} ≤ Nat.card σ :=
  Nat.card_le_card_of_injective (fun G => r G) fun G G' e => Subtype.ext <| by
    rw [← minimals_eq_self G.2, ← minimals_eq_self G'.2, ← survives_iff_minimals_eq]
    exact fun S => by rw [← hans, ← hans]; exact iff_of_eq (congrArg (ans · S) e)

theorem range_tables_upTo (h : ℕ) :
    Set.range (fun G : Finset (Finset (Fin d)) => {S ∈ (univ : Finset (Finset (Fin d))) | S.card ≤ h ∧ survives G S}) =
      {W | (∀ S ∈ W, S.card ≤ h) ∧ ∀ S ∈ W, ∀ T ⊆ S, T ∈ W} := by
  ext W
  constructor
  · rintro ⟨G, rfl⟩
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
    exact ⟨fun S hS => hS.1, fun S hS T hT => ⟨(card_le_card hT).trans hS.1, survives_antitone G hT hS.2⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨canonical (· ∈ W), ?_⟩
    ext S
    simp only [mem_filter, mem_univ, true_and, ← antitone_eq_survives (· ∈ W) fun S T hST hT => h2 T hT S hST]
    exact and_iff_right_of_imp (h1 S)

theorem encard_tables_upTo_two :
    (Set.range fun G : Finset (Finset (Fin d)) =>
      {S ∈ (univ : Finset (Finset (Fin d))) | S.card ≤ 2 ∧ survives G S}).encard =
      (1 + ∑ j ∈ range (d + 1), d.choose j * 2 ^ j.choose 2 : ℕ) := by
  -- a nonempty table is a set of vertices with a graph on it
  let P := (univ : Finset (Finset (Fin d))).sigma fun V => (powersetCard 2 V).powerset
  let g (x : Σ _ : Finset (Fin d), Finset (Finset (Fin d))) := insert ∅ (x.1.image singleton ∪ x.2)
  have mem {x} (hx : x ∈ P) {S} (hS : S ∈ x.2) : S ⊆ x.1 ∧ S.card = 2 :=
    mem_powersetCard.1 (mem_powerset.1 (mem_sigma.1 hx).2 hS)
  have vert {x} (hx : x ∈ P) (i) : {i} ∈ g x ↔ i ∈ x.1 := by
    simp only [g, mem_insert, singleton_ne_empty, false_or, mem_union, mem_image, singleton_inj, exists_eq_right]
    exact or_iff_left fun h => by simpa using (mem hx h).2
  have edge {x} (hx : x ∈ P) (S) : S ∈ x.2 ↔ S ∈ g x ∧ S.card = 2 := by
    simp only [g, mem_insert, mem_union, mem_image]
    refine ⟨fun h => ⟨.inr (.inr h), (mem hx h).2⟩, ?_⟩
    rintro ⟨rfl | ⟨i, -, rfl⟩ | h, h2⟩
    · simp at h2
    · simp at h2
    · exact h
  have hg : Set.InjOn g P := by
    rintro ⟨V, E⟩ hx ⟨V', E'⟩ hy e
    obtain rfl : V = V' := by ext i; rw [← vert hx, ← vert hy]; exact iff_of_eq (congrArg ({i} ∈ ·) e)
    obtain rfl : E = E' := by ext S; rw [edge hx, edge hy]; exact iff_of_eq (congrArg (S ∈ · ∧ S.card = 2) e)
    rfl
  have hr : {W : Finset (Finset (Fin d)) | (∀ S ∈ W, S.card ≤ 2) ∧ ∀ S ∈ W, ∀ T ⊆ S, T ∈ W} =
      (insert ∅ (P.image g) : Finset _) := by
    ext W
    simp only [Set.mem_ofPred_eq, coe_insert, Set.mem_insert_iff, mem_coe, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl | ⟨S₀, h0⟩ := W.eq_empty_or_nonempty
      · exact .inl rfl
      refine .inr ⟨⟨({i | {i} ∈ W} : Finset (Fin d)), {S ∈ W | S.card = 2}⟩, ?_, ?_⟩
      · refine mem_sigma.2 ⟨mem_univ _, mem_powerset.2 fun S hS => mem_powersetCard.2 ⟨fun i hi => ?_, ?_⟩⟩
        · simpa using h2 S (mem_filter.1 hS).1 {i} (by simpa using hi)
        · exact (mem_filter.1 hS).2
      · ext S
        simp only [g, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩ | h)
          exacts [h2 _ h0 _ (empty_subset _), hi, h.1]
        · intro hS
          have := h1 S hS
          interval_cases hc : S.card
          · exact .inl (card_eq_zero.1 hc)
          · obtain ⟨i, rfl⟩ := card_eq_one.1 hc
            exact .inr (.inl ⟨i, hS, rfl⟩)
          · exact .inr (.inr ⟨hS, rfl⟩)
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · simp
      have hc : ∀ S ∈ g x, S.card ≤ 2 := by
        intro S hS
        simp only [g, mem_insert, mem_union, mem_image] at hS
        obtain rfl | ⟨i, -, rfl⟩ | h := hS
        exacts [by simp, by simp, (mem hx h).2.le]
      refine ⟨hc, fun S hS T hT => ?_⟩
      have h0 : ∅ ∈ g x := mem_insert_self _ _
      obtain rfl | hne := eq_or_ne T S
      · exact hS
      have hlt := card_lt_card (hT.ssubset_of_ne hne)
      have : T.card ≤ 1 := by have := hc S hS; omega
      obtain rfl | ⟨i, rfl⟩ := (Nat.le_one_iff_eq_zero_or_eq_one.1 this).imp card_eq_zero.1 card_eq_one.1
      · exact h0
      refine (vert hx i).2 ?_
      have hi : i ∈ S := hT (mem_singleton_self i)
      simp only [g, mem_insert, mem_union, mem_image] at hS
      obtain rfl | ⟨j, hj, rfl⟩ | h := hS
      · simp at hi
      · exact mem_singleton.1 hi ▸ hj
      · exact (mem hx h).1 hi
  rw [range_tables_upTo, hr, Set.encard_coe_eq_coe_finsetCard, card_insert_of_notMem, card_image_of_injOn hg,
    card_sigma, add_comm]
  · simp only [card_powerset, card_powersetCard]
    rw [← powerset_univ, sum_powerset_apply_card (fun j => 2 ^ j.choose 2)]
    simp
  · simp [g]

theorem encard_tables_four_two :
    (Set.range fun G : Finset (Finset (Fin 4)) =>
      {S ∈ (univ : Finset (Finset (Fin 4))) | S.card ≤ 2 ∧ survives G S}).encard = 114 := by
  rw [encard_tables_upTo_two]
  norm_num [sum_range_succ, Nat.choose]

end Cascade.Withdrawal.Grounds
