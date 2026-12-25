import CascadeMemory.Form.Splits.ThreeCases

/-!
# Holes that AND passes and OR fails need three values in every block

At a hole of type I every AND completion passes and every OR completion fails: it lies in the hull of the admitted
successes along the AND cut and in that of the admitted failures along the OR cut.  A rival on two cuts has such a hole
only if each of the four blocks takes at least three values (`three_values`), and when every coordinate has at least
two values this suffices for some rival (`exists_typeI_iff`).  For bits every block then has at least two coordinates,
so there are at least four coordinates, and with four both cuts are two against two (`typeI_bits`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots

open Cascade.DutyAssignment.Contribution (Equipped)
open ProductHull (relSplits_iff_hull)

variable {ι : Type} {X : ι → Type}

/-- A type I hole of a rival family. -/
def TypeI (P Q : ι → Bool) (Γ C : Set (∀ i, X i)) (x : ∀ i, X i) : Prop :=
  x ∉ Γ ∧ x ∈ ProductHull.hull P (C ∩ Γ) ∧ x ∈ ProductHull.hull Q (Cᶜ ∩ Γ)

theorem three_values {P : ι → Bool} {Γ C : Set (∀ i, X i)} (hA : RelSplits P Γ C)
    (hf : ∀ i, Equipped Γ C i) {x : ∀ i, X i} (hx : x ∉ Γ) (hh : x ∈ ProductHull.hull P (C ∩ Γ)) (b : Bool) :
    Nonempty (Fin 3 ↪ ∀ i : {i // P i = b}, X i) := by
  rw [relSplits_iff_hull] at hA
  obtain ⟨z, hz, hxz⟩ := hh b
  obtain ⟨w, hw, hxw⟩ := hh !b
  have both {u v : ∀ i, X i} (h : Agree P b u v) (h' : Agree P (!b) u v) : u = v := funext fun i => by
    by_cases hi : P i = b
    exacts [h i hi, h' i (Bool.eq_not.2 hi)]
  have hne : ¬ Agree P b x w := fun h => hx (both h hxw ▸ hw.2)
  obtain ⟨i, hi⟩ : ∃ i, P i = b := by
    by_contra! h
    exact hne fun i hi => absurd hi (h i)
  obtain ⟨y, hy, hyC, n, hn, hyn, hnC⟩ := hf i
  have hn' (v) (hv : v ∈ C ∩ Γ) (h : Agree P b n v) : False := hnC <| hA n hn fun k => by
    by_cases hk : k = b
    · exact ⟨v, hv, hk ▸ h⟩
    · exact ⟨y, ⟨hyC, hy⟩, fun j hj => (hyn j fun e => hk (by rw [← hj, e, hi])).symm⟩
  have hxn : ¬ Agree P b x n := fun h => hn' z hz fun j hj => (h j hj).symm.trans (hxz j hj)
  have hwn : ¬ Agree P b w n := fun h => hn' w hw fun j hj => (h j hj).symm
  rw [Blocks.agree_iff] at hne hxn hwn
  refine ⟨![Blocks.res P b x, Blocks.res P b w, Blocks.res P b n], fun i j h => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-! ### Rivals with a type I hole

A family on the four cells of the crossing, with three values each, is pulled back to configurations.  The value of a
cell is 0 at a base point, 1 after a designated change of one coordinate, and 2 otherwise. -/

section Code

variable [DecidableEq ι]

open Classical in
private noncomputable def code (cell : ι → Bool × Bool) (β γ : ∀ i, X i) (x : ∀ i, X i) (k : Bool × Bool) : Fin 3 :=
  if ∀ i, cell i = k → x i = β i then 0
  else if ∃ i, cell i = k ∧ ∀ j, cell j = k → x j = Function.update β i (γ i) j then 1 else 2

variable {cell : ι → Bool × Bool} {β γ : ∀ i, X i} {k : Bool × Bool}

private theorem code_congr {x y : ∀ i, X i} (h : ∀ i, cell i = k → x i = y i) :
    code cell β γ x k = code cell β γ y k := by
  have h1 : (∀ i, cell i = k → x i = β i) ↔ ∀ i, cell i = k → y i = β i :=
    forall₂_congr fun i hi => by rw [h i hi]
  have h2 : (∃ i, cell i = k ∧ ∀ j, cell j = k → x j = Function.update β i (γ i) j) ↔
      ∃ i, cell i = k ∧ ∀ j, cell j = k → y j = Function.update β i (γ i) j :=
    exists_congr fun i => and_congr_right fun _ => forall₂_congr fun j hj => by rw [h j hj]
  classical exact if_congr h1 rfl (if_congr h2 rfl rfl)

private theorem code_base : code cell β γ β k = 0 := by simp [code]

private theorem code_step (hγ : ∀ i, γ i ≠ β i) {i : ι} (hi : cell i = k) :
    code cell β γ (Function.update β i (γ i)) k = 1 := by
  unfold code
  rw [if_neg fun h => hγ i (by simpa using h i hi), if_pos ⟨i, hi, fun _ _ => rfl⟩]

private theorem exists_code_two (hγ : ∀ i, γ i ≠ β i) {R : ι → Bool} {b : Bool} (hR : ∀ i, R i = b → cell i = k)
    (e : Fin 3 ↪ ∀ i : {i // R i = b}, X i) : ∃ x, code cell β γ x k = 2 := by
  classical
  by_contra! h
  let ext (a : Fin 3) : ∀ i, X i := fun i => if hi : R i = b then e a ⟨i, hi⟩ else β i
  have inj : Function.Injective fun a => code cell β γ (ext a) k := fun a a' haa => by
    suffices ∀ i, cell i = k → ext a i = ext a' i from e.injective <| funext fun ⟨i, hi⟩ => by
      simpa [ext, hi] using this i (hR i hi)
    have h1 := h (ext a)
    have h2 := h (ext a')
    simp only [code] at haa h1 h2
    split_ifs at haa h1 h2 with c1 c2 c3 c4 <;> try contradiction
    · exact fun i hi => (c1 i hi).trans (c2 i hi).symm
    · rename_i _ c5
      obtain ⟨i, hi, c⟩ := c4
      obtain ⟨j, hj, c'⟩ := c5
      obtain rfl : i = j := by
        by_contra hij
        refine h (Function.update (Function.update β i (γ i)) j (γ j)) ?_
        unfold code
        rw [if_neg fun h => hγ j (by simpa using h j hj), if_neg]
        rintro ⟨l, hl, h⟩
        by_cases hli : l = i
        · subst hli
          exact hγ j (by simpa [Ne.symm hij] using h j hj)
        · exact hγ i (by simpa [hij, Ne.symm hli] using h i hi)
      exact fun l hl => (c l hl).trans (c' l hl).symm
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 inj) 2
  exact h _ ha

/-- Tables of successes and failures on the cells, with a hole. -/
private def Good (E : Bool × Bool → Bool) (Y N : List (Bool × Bool → Fin 3)) (h : Bool × Bool → Fin 3) : Prop :=
  (∀ n ∈ N, ∃ b, ∀ y ∈ Y, ∃ k, k.1 = b ∧ n k ≠ y k) ∧ (∀ y ∈ Y, ∃ b, ∀ n ∈ N, ∃ k, k.2 = b ∧ y k ≠ n k) ∧
  h ∉ Y ++ N ∧ (∀ b, ∃ y ∈ Y, ∀ k, k.1 = b → h k = y k) ∧ (∀ b, ∃ n ∈ N, ∀ k, k.2 = b → h k = n k) ∧
  ∀ k, E k → ∃ y ∈ Y, ∃ n ∈ N, y k = 0 ∧ n k = 1 ∧ ∀ l, l ≠ k → y l = n l

set_option synthInstance.maxSize 2000 in
private instance (E Y N h) : Decidable (Good E Y N h) := by unfold Good; infer_instance

private theorem pull_back (P Q : ι → Bool) (hγ : ∀ i, γ i ≠ β i) {E : Bool × Bool → Bool}
    (hE : ∀ i, E (P i, Q i)) {Y N : List (Bool × Bool → Fin 3)} {h : Bool × Bool → Fin 3} (hg : Good E Y N h)
    (hr : ∀ t ∈ h :: (Y ++ N), ∀ k, ∃ x, code (fun i => (P i, Q i)) β γ x k = t k) :
    ∃ Γ C : Set (∀ i, X i), ∃ x, Rival P Q Γ C ∧ TypeI P Q Γ C x := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  let φ := code (fun i => (P i, Q i)) β γ
  -- lifts, equal on the cells where the tables are
  have hl : ∀ k v, ∃ x, (∃ x', φ x' k = v) → φ x k = v := fun k v => by
    by_cases h : ∃ x', φ x' k = v
    exacts [⟨h.choose, fun _ => h.choose_spec⟩, ⟨β, fun h' => absurd h' h⟩]
  choose lift hl using hl
  let L (t : Bool × Bool → Fin 3) : ∀ i, X i := fun i => lift (P i, Q i) (t (P i, Q i)) i
  have hL (t) (ht : t ∈ h :: (Y ++ N)) : φ (L t) = t := funext fun k =>
    (code_congr fun i hi => by simp only [L]; rw [hi]).trans (hl k (t k) (hr t ht k))
  have hYN (t) (ht : t ∈ Y) : t ∉ N := fun hn => let ⟨b, hb⟩ := h1 t hn; let ⟨k, _, hk⟩ := hb t ht; hk rfl
  have hC (t) (ht : t ∈ N) : L t ∈ {x | φ x ∈ Y}ᶜ ∩ {x | φ x ∈ Y ++ N} := by
    have := hL t (by simp [ht])
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, this]
    exact ⟨fun h => hYN t h ht, by simp [ht]⟩
  have hY (t) (ht : t ∈ Y) : L t ∈ {x | φ x ∈ Y} ∩ {x | φ x ∈ Y ++ N} := by
    have := hL t (by simp [ht])
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, this]
    exact ⟨ht, by simp [ht]⟩
  refine ⟨{x | φ x ∈ Y ++ N}, {x | φ x ∈ Y}, L h, ⟨?_, ?_, fun i => ?_⟩, ?_, fun b => ?_, fun b => ?_⟩
  · refine (relSplits_iff_hull ..).2 fun x hx hh => (List.mem_append.1 hx).resolve_right fun hn => ?_
    obtain ⟨b, hb⟩ := h1 _ hn
    obtain ⟨z, hz, e⟩ := hh b
    obtain ⟨k, rfl, hk⟩ := hb _ hz.1
    exact hk (code_congr fun i hi => e i (congrArg Prod.fst hi))
  · refine (relSplits_iff_hull ..).2 fun x hx hh hy => ?_
    obtain ⟨b, hb⟩ := h2 _ hy
    obtain ⟨z, hz, e⟩ := hh b
    obtain ⟨k, rfl, hk⟩ := hb _ ((List.mem_append.1 hz.2).resolve_left hz.1)
    exact hk (code_congr fun i hi => e i (congrArg Prod.snd hi))
  · obtain ⟨y, hy, n, hn, hy0, hn1, e⟩ := h6 _ (hE i)
    let x : ∀ j, X j := fun j => if (P j, Q j) = (P i, Q i) then β j else L y j
    have hx : φ x = y := funext fun k => by
      by_cases hk : k = (P i, Q i)
      · subst hk
        exact ((code_congr fun j hj => if_pos hj).trans code_base).trans hy0.symm
      · rw [← congrFun (hL y (by simp [hy])) k]
        exact code_congr fun j hj => if_neg (hj ▸ hk)
    have hx' : φ (Function.update x i (γ i)) = n := funext fun k => by
      by_cases hk : k = (P i, Q i)
      · subst hk
        refine (code_congr fun j hj => ?_).trans ((code_step hγ rfl).trans hn1.symm)
        by_cases hji : j = i
        · subst hji; simp
        · exact (Function.update_of_ne hji _ _).trans ((if_pos hj).trans (Function.update_of_ne hji _ _).symm)
      · rw [← e k hk, ← hx]
        exact code_congr fun j hj => Function.update_of_ne (fun h => hk (by rw [← hj, h])) _ _
    refine ⟨x, ?_, ?_, Function.update x i (γ i), ?_, fun j hj => (Function.update_of_ne hj _ _).symm, ?_⟩ <;>
      simp only [Set.mem_setOf_eq, hx, hx']
    exacts [by simp [hy], hy, by simp [hn], fun h => hYN n h hn]
  · simpa only [Set.mem_setOf_eq, hL h (by simp)] using h3
  · obtain ⟨y, hy, e⟩ := h4 b
    exact ⟨_, hY y hy, fun i hi => by simp only [L]; rw [e (P i, Q i) hi]⟩
  · obtain ⟨n, hn, e⟩ := h5 b
    exact ⟨_, hC n hn, fun i hi => by simp only [L]; rw [e (P i, Q i) hi]⟩

/-- The table with value `a` at the cell `k₀`, `b` beside it in its row, `c` in its column and `d` opposite. -/
private def tab (k₀ : Bool × Bool) (a b c d : Fin 3) (k : Bool × Bool) : Fin 3 :=
  if k.1 = k₀.1 then if k.2 = k₀.2 then a else b else if k.2 = k₀.2 then c else d

private theorem good_four : let t := tab (true, true)
    Good (fun _ => true) [t 0 1 0 1, t 1 0 1 0] [t 1 1 0 1, t 1 1 1 0, t 0 1 1 1, t 1 0 1 1] (t 0 1 1 0) ∧
      ∀ t' ∈ t 0 1 1 0 :: ([t 0 1 0 1, t 1 0 1 0] ++ [t 1 1 0 1, t 1 1 1 0, t 0 1 1 1, t 1 0 1 1]), ∀ k,
        t' k = 0 ∨ t' k = 1 := by
  intro t; decide +kernel

private theorem good_three : ∀ p q, let t := tab (p, q) 0
    Good (· != (p, q)) [t 0 2 1, t 2 0 1, t 2 1 0] [t 2 1 1, t 1 2 1] (t 2 2 1) ∧
      ∀ t' ∈ t 2 2 1 :: ([t 0 2 1, t 2 0 1, t 2 1 0] ++ [t 2 1 1, t 1 2 1]), t' (p, q) = 0 ∧
        (t' (!p, !q) = 0 ∨ t' (!p, !q) = 1) := by
  dsimp only; decide +kernel

private theorem good_two : ∀ p q, let t := fun b c => tab (p, q) 0 b c 0
    Good (fun k => k != (p, q) && k != (!p, !q)) [t 2 0, t 0 2] [t 2 1, t 1 2] (t 2 2) ∧
      ∀ t' ∈ t 2 2 :: ([t 2 0, t 0 2] ++ [t 2 1, t 1 2]), t' (p, q) = 0 ∧ t' (!p, !q) = 0 := by
  dsimp only; decide +kernel

end Code

theorem exists_typeI_iff [∀ i, Nontrivial (X i)] (P Q : ι → Bool) :
    (∃ Γ C : Set (∀ i, X i), ∃ x, Rival P Q Γ C ∧ TypeI P Q Γ C x) ↔
      ∀ b, Nonempty (Fin 3 ↪ ∀ i : {i // P i = b}, X i) ∧ Nonempty (Fin 3 ↪ ∀ i : {i // Q i = b}, X i) := by
  constructor
  · rintro ⟨Γ, C, x, ⟨hA, hO, hf⟩, hx, h1, h2⟩ b
    exact ⟨three_values hA hf hx h1 b,
      three_values hO (fun i => Closure.equipped_compl (hf i)) hx h2 b⟩
  classical
  intro H
  let β : ∀ i, X i := fun i => (exists_pair_ne (X i)).choose
  have hγ : ∀ i, ∃ c, c ≠ β i := fun i => exists_ne _
  choose γ hγ using hγ
  have zero (k) : ∃ x, code (fun i => (P i, Q i)) β γ x k = 0 := ⟨β, code_base⟩
  have one {k} (h : ∃ i, (P i, Q i) = k) : ∃ x, code (fun i => (P i, Q i)) β γ x k = 1 :=
    let ⟨_, hi⟩ := h; ⟨_, code_step hγ hi⟩
  have ne {R : ι → Bool} {b} (h : Nonempty (Fin 3 ↪ ∀ i : {i // R i = b}, X i)) : ∃ i, R i = b := by
    by_contra! h'
    obtain ⟨e⟩ := h
    exact absurd (e.injective (funext fun ⟨i, hi⟩ => absurd hi (h' i) : e 0 = e 1)) (by decide)
  by_cases h0 : ∃ k₀ : Bool × Bool, ∀ i, (P i, Q i) ≠ k₀
  swap
  · push Not at h0
    refine pull_back P Q hγ (fun _ => rfl) good_four.1 fun t ht k => ?_
    rcases good_four.2 t ht k with e | e <;> rw [e]
    exacts [zero k, one (h0 k)]
  obtain ⟨⟨p, q⟩, h0⟩ := h0
  have hp (i) (hi : P i = p) : (P i, Q i) = (p, !q) :=
    Prod.ext hi (Bool.eq_not.2 fun h => h0 i (Prod.ext hi h))
  have hq (i) (hi : Q i = q) : (P i, Q i) = (!p, q) :=
    Prod.ext (Bool.eq_not.2 fun h => h0 i (Prod.ext h hi)) hi
  have b1 := one (let ⟨i, hi⟩ := ne (H p).1; ⟨i, hp i hi⟩)
  have c1 := one (let ⟨i, hi⟩ := ne (H q).2; ⟨i, hq i hi⟩)
  have b2 := (H p).1.elim (exists_code_two (cell := fun i => (P i, Q i)) hγ hp)
  have c2 := (H q).2.elim (exists_code_two (cell := fun i => (P i, Q i)) hγ hq)
  have real (t : Bool × Bool → Fin 3) (h1 : t (p, q) = 0)
      (h2 : t (!p, !q) = 0 ∨ t (!p, !q) = 1 ∧ ∃ i, (P i, Q i) = (!p, !q)) (k) :
      ∃ x, code (fun i => (P i, Q i)) β γ x k = t k := by
    have hk : k = (p, q) ∨ k = (p, !q) ∨ k = (!p, q) ∨ k = (!p, !q) := by
      clear * -; revert k p q; decide
    have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases hk with rfl | rfl | rfl | rfl
    · exact h1 ▸ zero _
    · rcases hv (t (p, !q)) with e | e | e <;> rw [e]
      exacts [zero _, b1, b2]
    · rcases hv (t (!p, q)) with e | e | e <;> rw [e]
      exacts [zero _, c1, c2]
    · rcases h2 with e | ⟨e, h⟩ <;> rw [e]
      exacts [zero _, one h]
  by_cases hd : ∃ i, (P i, Q i) = (!p, !q)
  · obtain ⟨hg, h⟩ := good_three p q
    exact pull_back P Q hγ (fun i => by simpa using h0 i) hg fun t ht => real t (h t ht).1
      ((h t ht).2.imp_right (⟨·, hd⟩))
  · push Not at hd
    obtain ⟨hg, h⟩ := good_two p q
    exact pull_back P Q hγ (fun i => by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨h0 i, hd i⟩) hg
      fun t ht => real t (h t ht).1 (.inl (h t ht).2)

theorem typeI_bits [Finite ι] {P Q : ι → Bool} {Γ C : Set (ι → Bool)} {x : ι → Bool} (h : Rival P Q Γ C)
    (hx : TypeI P Q Γ C x) : (∀ b, 2 ≤ Nat.card {i // P i = b} ∧ 2 ≤ Nat.card {i // Q i = b}) ∧ 4 ≤ Nat.card ι ∧
      (Nat.card ι = 4 → ∀ b, Nat.card {i // P i = b} = 2 ∧ Nat.card {i // Q i = b} = 2) := by
  have := Fintype.ofFinite ι
  have two {R : ι → Bool} {b} : Nonempty (Fin 3 ↪ ({i // R i = b} → Bool)) → 2 ≤ Nat.card {i // R i = b} := by
    rintro ⟨e⟩
    have := Nat.card_le_card_of_injective e e.injective
    by_contra! h
    have : Nat.card ({i // R i = b} → Bool) ≤ 2 ^ 1 := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simp at *; omega
  have sum (R : ι → Bool) : Nat.card {i // R i = true} + Nat.card {i // R i = false} = Nat.card ι := by
    rw [← Nat.card_congr (Equiv.sumCompl fun i => R i = true), Nat.card_sum]
    simp only [Bool.not_eq_true]
  have H := fun b => ((exists_typeI_iff P Q).1 ⟨Γ, C, x, h, hx⟩ b).imp two two
  have := sum P; have := sum Q; have := H true; have := H false
  refine ⟨H, by omega, fun _ b => ?_⟩
  cases b <;> omega

end Cascade.Form.Splits.RivalRoots
