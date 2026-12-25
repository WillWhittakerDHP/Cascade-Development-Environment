import CascadeMemory.Withdrawal.LayeredPaths.SharpBound

/-!
# Transitions with several blocker sets

Let each possible transition be opened by any one of `w` blocker sets.  Under the separate opening of the two ends and
internal layers of at most `k` values, a minimal withdrawal is fixed by a crossing and by one of the `w` sets on each of
its `r + 1` transitions off the two free paths, so there are at most `∑ r < n, (n - r) * (k - 2) ^ r * w ^ (r + 1)`
(`minimal_availAmong_encard_le`).  For `k ≥ 2` and `w ≥ 1` this is attained by `sharp n k` with `w` reports of its own
for each blocked transition (`choice_bound_attained`).  Alternatives at the values instead of the transitions give
`((k - 2) * w) ^ r` in place of `(k - 2) ^ r * w ^ (r + 1)` (`minimal_availWith_encard_le`).

With one value at each layer the path is a chain of links, each with `w` parallel transitions, and a withdrawal opens it
when it contains a blocker set of every link (`availAmong_iff_of_subsingleton`).  If the blocker sets are single
reports, the minimal withdrawals are therefore the minimal sets that meet the set of reports of every link.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {n w : ℕ} {ρ ρ' : Type*}

/-- The values and possible transitions of `S`, the blocker of each transition being the alternative `c` chooses among
its `w` blocker sets `C`.  The blockers of `S` itself are not used. -/
def Layered.choose (S : Layered n ρ) (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w → Finset ρ')
    (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) : Layered n ρ' where
  V := S.V
  poss := S.poss
  B i x y := C i x y (c i x y)
  lo := S.lo
  ro := S.ro

/-- Some path from `lo` to `ro` has each of its transitions possible and opened by one of its blocker sets in `W`. -/
def Layered.AvailAmong (S : Layered n ρ) (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w → Finset ρ')
    (W : Finset ρ') : Prop :=
  ∃ c, (S.choose C c).Avail W

theorem Layered.availAmong_iff_of_subsingleton (S : Layered n ρ) [∀ l, Subsingleton (S.V l)] (p : S.Path)
    (hp : ∀ i : Fin n, S.poss i (p i.castSucc) (p i.succ))
    (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w → Finset ρ') (W : Finset ρ') :
    S.AvailAmong C W ↔ ∀ i : Fin n, ∃ z, C i (p i.castSucc) (p i.succ) z ⊆ W := by
  constructor
  · rintro ⟨c, q, hq, -⟩ i
    obtain rfl : q = p := funext fun l => Subsingleton.elim (α := S.V l) _ _
    exact ⟨_, (hq i).2⟩
  · intro h
    choose z hz using h
    exact ⟨fun i _ _ => z i, p, fun i => ⟨hp i, hz i⟩, Subsingleton.elim (α := S.V 0) _ _,
      Subsingleton.elim (α := S.V (Fin.last n)) _ _⟩

/-- Crossings from `P1` to `P2` together with a choice on each link that a crossing leaving at `i` and joining at `j`
takes off the two paths, and `z` on the other links. -/
def Layered.choiceDom (S : Layered n ρ) (P1 P2 : S.Path) (z : Fin w) : Finset (S.Path × (Fin n → Fin w)) :=
  (univ.filter fun ij : Fin (n + 1) × Fin (n + 1) => ij.1 < ij.2).biUnion fun ij =>
    Fintype.piFinset (S.T P1 P2 ij.1 ij.2) ×ˢ
      Fintype.piFinset fun m => if ij.1 ≤ m.castSucc ∧ m.succ ≤ ij.2 then univ else {z}

lemma card_piFinset_links (z : Fin w) (i j : Fin (n + 1)) :
    (Fintype.piFinset fun m : Fin n => if i ≤ m.castSucc ∧ m.succ ≤ j then univ else {z}).card = w ^ ((j : ℕ) - i) := by
  classical
  rw [Fintype.card_piFinset, prod_congr rfl fun m _ => show (if i ≤ m.castSucc ∧ m.succ ≤ j then univ else {z}).card =
      if i ≤ m.castSucc ∧ m.succ ≤ j then w else 1 by split_ifs <;> simp,
    prod_ite, prod_const, prod_const_one, mul_one, ← Fin.card_Ioc]
  congr 1
  refine card_bij (fun m _ => m.succ) (fun m hm => ?_) (fun _ _ _ _ h => Fin.succ_inj.1 h) fun l hl => ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hm).2
    exact mem_Ioc.2 ⟨Fin.le_castSucc_iff.1 h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_Ioc.1 hl
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) h1))
    exact ⟨m, mem_filter.2 ⟨mem_univ _, Fin.le_castSucc_iff.2 h1, h2⟩, rfl⟩

lemma sum_pairs_choice (n c w : ℕ) :
    ∑ ij ∈ univ.filter (fun ij : Fin (n + 1) × Fin (n + 1) => ij.1 < ij.2),
        c ^ ((ij.2 : ℕ) - ij.1 - 1) * w ^ ((ij.2 : ℕ) - ij.1) = ∑ r ∈ range n, (n - r) * c ^ r * w ^ (r + 1) := by
  have h := pairSum_eq_M n (c * w + 2)
  simp only [M, Nat.add_sub_cancel] at h
  rw [sum_congr rfl fun ij hij => show c ^ ((ij.2 : ℕ) - ij.1 - 1) * w ^ ((ij.2 : ℕ) - ij.1) =
      w * (c * w) ^ ((ij.2 : ℕ) - ij.1 - 1) by
    have : (ij.1 : ℕ) < ij.2 := (mem_filter.1 hij).2
    rw [show (ij.2 : ℕ) - ij.1 = (ij.2 - ij.1 - 1) + 1 by omega, Nat.add_sub_cancel]; ring,
    ← mul_sum, h, mul_sum]
  exact sum_congr rfl fun r _ => by ring

namespace Layered

variable (S : Layered n ρ)

lemma eq_of_mem_T {P1 P2 R : S.Path} {i j : Fin (n + 1)} (hij : i < j) (h : R ∈ Fintype.piFinset (S.T P1 P2 i j)) :
    (∀ l, l ≤ i → R l = P1 l) ∧ ∀ l, j ≤ l → R l = P2 l := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> have := Fintype.mem_piFinset.1 h l <;> unfold T at this
  · simpa [hl] using this
  · simpa [hl, not_le.2 (lt_of_lt_of_le hij hl)] using this

theorem card_choiceDom_le {k : ℕ} (hk : S.InternalCardLe k) {P1 P2 : S.Path} (hd : ∀ l, P1 l ≠ P2 l) (z : Fin w) :
    (S.choiceDom P1 P2 z).card ≤ ∑ r ∈ range n, (n - r) * (k - 2) ^ r * w ^ (r + 1) := by
  rw [← sum_pairs_choice]
  refine card_biUnion_le.trans (sum_le_sum fun ij _ => ?_)
  rw [card_product, card_piFinset_links, Fintype.card_piFinset]
  refine Nat.mul_le_mul_right _ ((prod_le_prod' fun l _ => S.card_T_le hk hd ij.1 ij.2 l).trans ?_)
  rw [prod_ite_mem, univ_inter, prod_const, Fin.card_Ioo]

theorem minimal_availAmong_encard_le (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w → Finset ρ') {k : ℕ}
    (h1 : ∃ c, (S.choose C c).H1) (h2 : ∃ c, (S.choose C c).H2) (h3 : ¬ S.AvailAmong C ∅) (hk : S.InternalCardLe k) :
    {W | Minimal (S.AvailAmong C) W}.encard ≤ ∑ r ∈ range n, (n - r) * (k - 2) ^ r * w ^ (r + 1) := by
  classical
  obtain ⟨c1, P1, hP1, hlo⟩ := h1
  obtain ⟨c2, P2, hP2, hro⟩ := h2
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · refine (Set.encard_le_encard (t := ∅) fun W hW => ?_).trans (by simp)
    obtain ⟨c, p, -, h0, hn⟩ := hW.1
    cases n with
    | zero => exact h3 ⟨c, p, fun i => i.elim0, h0, hn⟩
    | succ n => exact (c 0 (p _) (p _)).elim0
  -- the choices of `c1` on `P1` and of `c2` on `P2` keep them open under `∅`
  let fix (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) i x y :=
    if x = P1 i.castSucc ∧ y = P1 i.succ then c1 i x y else if x = P2 i.castSucc ∧ y = P2 i.succ then c2 i x y
    else c i x y
  have free (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) (i : Fin n) (x : S.V i.castSucc) (y : S.V i.succ)
      (h : (x = P1 i.castSucc ∧ y = P1 i.succ) ∨ (x = P2 i.castSucc ∧ y = P2 i.succ)) :
      C i x y (fix c i x y) = ∅ := by
    simp only [fix]
    split_ifs with ha hb
    · obtain ⟨rfl, rfl⟩ := ha; exact subset_empty.1 (hP1 i).2
    · obtain ⟨rfl, rfl⟩ := hb; exact subset_empty.1 (hP2 i).2
    · tauto
  have other (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) (i : Fin n) (x : S.V i.castSucc) (y : S.V i.succ)
      (h : ¬ ((x = P1 i.castSucc ∧ y = P1 i.succ) ∨ (x = P2 i.castSucc ∧ y = P2 i.succ))) :
      fix c i x y = c i x y := by
    simp only [fix]; split_ifs <;> tauto
  let Φ (Rg : S.Path × (Fin n → Fin w)) := (S.choose C (fix fun i _ _ => Rg.2 i)).blk Rg.1
  have hP1' (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) : (S.choose C (fix c)).Avl ∅ P1 :=
    fun i => ⟨(hP1 i).1, (free c i _ _ (.inl ⟨rfl, rfl⟩)).le⟩
  have hP2' (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w) : (S.choose C (fix c)).Avl ∅ P2 :=
    fun i => ⟨(hP2 i).1, (free c i _ _ (.inr ⟨rfl, rfl⟩)).le⟩
  have hsub : {W | Minimal (S.AvailAmong C) W} ⊆ ↑((S.choiceDom P1 P2 ⟨0, hw⟩).image Φ) := by
    intro W hW
    obtain ⟨c, p, hp, h0, hn⟩ := hW.1
    have hav : (S.choose C (fix c)).Avail W := by
      refine ⟨p, fun i => ⟨(hp i).1, ?_⟩, h0, hn⟩
      by_cases hq : (p i.castSucc = P1 i.castSucc ∧ p i.succ = P1 i.succ) ∨
        (p i.castSucc = P2 i.castSucc ∧ p i.succ = P2 i.succ)
      · exact (free c i _ _ hq).le.trans (empty_subset _)
      · simpa only [choose, other c i _ _ hq] using (hp i).2
    obtain ⟨R, hR, rfl⟩ := (S.choose C (fix c)).minimal_eq_blk (fun h => h3 ⟨_, h⟩) (hP1' c) hlo (hP2' c) hro
      ⟨hav, fun W' h' hle => hW.2 ⟨_, h'⟩ hle⟩
    obtain ⟨⟨i, j⟩, hij, hRT⟩ := mem_biUnion.1 hR
    have hij' : i < j := (mem_filter.1 hij).2
    obtain ⟨ha, hb⟩ := S.eq_of_mem_T hij' hRT
    let g m := if i ≤ m.castSucc ∧ m.succ ≤ j then fix c m (R m.castSucc) (R m.succ) else ⟨0, hw⟩
    refine mem_coe.2 (mem_image.2 ⟨(R, g), mem_biUnion.2 ⟨(i, j), hij, mem_product.2 ⟨hRT, ?_⟩⟩, ?_⟩)
    · exact Fintype.mem_piFinset.2 fun m => by simp only [g]; split_ifs <;> simp
    refine biUnion_congr rfl fun m _ => ?_
    by_cases hq : (R m.castSucc = P1 m.castSucc ∧ R m.succ = P1 m.succ) ∨
      (R m.castSucc = P2 m.castSucc ∧ R m.succ = P2 m.succ)
    · simp only [choose, free _ m _ _ hq]
    · have hr : i ≤ m.castSucc ∧ m.succ ≤ j := by
        by_contra hr
        rw [not_and_or, not_le, not_le] at hr
        refine hq (hr.imp (fun h => ?_) fun h => ?_)
        · have h' := Fin.castSucc_lt_iff_succ_le.1 h
          exact ⟨ha _ (Fin.castSucc_lt_succ.le.trans h'), ha _ h'⟩
        · have h' := Fin.le_castSucc_iff.2 h
          exact ⟨hb _ h', hb _ (h'.trans Fin.castSucc_lt_succ.le)⟩
      simp only [choose, other _ m _ _ hq, g, if_pos hr]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact card_image_le.trans (S.card_choiceDom_le hk
    ((S.choose C (fix c1)).disj (fun h => h3 ⟨_, h⟩) (hP1' c1) hlo (hP2' c1) hro) _)

end Layered

namespace SharpBound

variable {k : ℕ}

/-- `sharp n k` with `w` reports of its own, `(t, a)` for `a : Fin w`, for each transition blocked by `t`. -/
abbrev ownChoices (n k w : ℕ) (i : Fin n) (x : Val n k i.castSucc) (y : Val n k i.succ) (a : Fin w) :
    Finset (Rep n k × Fin w) :=
  (sharp n k).B i x y ×ˢ {a}

lemma avail_image_fst {c} {W : Finset (Rep n k × Fin w)} (h : ((sharp n k).choose (ownChoices n k w) c).Avail W) :
    (sharp n k).Avail (W.image Prod.fst) := by
  obtain ⟨p, hp, h0, hn⟩ := h
  exact ⟨p, fun i => ⟨trivial, fun t ht => mem_image.2 ⟨(t, c i _ _),
    (hp i).2 (mem_product.2 ⟨ht, mem_singleton_self _⟩), rfl⟩⟩, h0, hn⟩

lemma snd_eq {R : (sharp n k).Path} {g : Fin n → Fin w} {t : Rep n k × Fin w}
    (ht : t ∈ ((sharp n k).choose (ownChoices n k w) fun i _ _ => g i).blk R) : t.2 = g t.1.1 := by
  obtain ⟨m, -, hm⟩ := mem_biUnion.1 ht
  obtain ⟨h1, h2⟩ := mem_product.1 hm
  rw [mem_singleton.1 h2]
  rw [B_eq] at h1
  split_ifs at h1
  · simp at h1
  · rw [mem_singleton.1 h1]

lemma image_fst_blk (R : (sharp n k).Path) (g : Fin n → Fin w) :
    (((sharp n k).choose (ownChoices n k w) fun i _ _ => g i).blk R).image Prod.fst = (sharp n k).blk R := by
  ext e
  simp only [mem_image, Layered.blk, Layered.choose, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton]
  constructor
  · rintro ⟨⟨e', a⟩, ⟨m, h1, -⟩, rfl⟩
    exact ⟨m, h1⟩
  · rintro ⟨m, h⟩
    exact ⟨(e, g m), ⟨m, h, rfl⟩, rfl⟩

lemma pair_eq {x y : Fin (n + 1) × Fin (n + 1)} (hx : x.1 < x.2) (hy : y.1 < y.2) {R : (sharp n k).Path}
    (h1 : R ∈ Fintype.piFinset ((sharp n k).T va vb x.1 x.2))
    (h2 : R ∈ Fintype.piFinset ((sharp n k).T va vb y.1 y.2)) :
    x = y := by
  obtain ⟨a1, b1⟩ := shape hx h1
  obtain ⟨a2, b2⟩ := shape hy h2
  exact Prod.ext (le_antisymm ((a2 x.1).1 ((a1 x.1).2 le_rfl)) ((a1 y.1).1 ((a2 y.1).2 le_rfl)))
    (le_antisymm ((b1 y.2).1 ((b2 y.2).2 le_rfl)) ((b2 x.2).1 ((b1 x.2).2 le_rfl)))

lemma card_choiceDom (z : Fin w) :
    ((sharp n k).choiceDom va vb z).card = ∑ r ∈ range n, (n - r) * (k - 2) ^ r * w ^ (r + 1) := by
  rw [← sum_pairs_choice, Layered.choiceDom, card_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [card_product, card_piFinset_links, Fintype.card_piFinset, prod_congr rfl fun l _ => card_T ij.1 ij.2 l,
      prod_ite_mem, univ_inter, prod_const, Fin.card_Ioo]
  · intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro Rg h1 h2
    exact hxy (pair_eq (mem_filter.1 hx).2 (mem_filter.1 hy).2 (mem_product.1 h1).1 (mem_product.1 h2).1)

theorem choice_bound_attained (n k : ℕ) {w : ℕ} (hk : 2 ≤ k) (hw : 1 ≤ w) :
    let S := sharp n k
    let C := ownChoices n k w
    (∃ c, (S.choose C c).H1) ∧ (∃ c, (S.choose C c).H2) ∧ ¬ S.AvailAmong C ∅ ∧ S.InternalCardLe k ∧
      {W | Minimal (S.AvailAmong C) W}.encard = ∑ r ∈ range n, (n - r) * (k - 2) ^ r * w ^ (r + 1) := by
  classical
  intro S C
  let z : Fin w := ⟨0, hw⟩
  have free {i : Fin n} {x : Val n k i.castSucc} {y : Val n k i.succ} (h : x = vb _ ∨ y = va _) (a : Fin w) :
      C i x y a ⊆ ∅ := by
    show (sharp n k).B i x y ×ˢ {a} ⊆ ∅
    rw [show (sharp n k).B i x y = ∅ from subset_empty.1 (B_sub_empty.2 h)]; simp
  have h1 : ∃ c, (S.choose C c).H1 := ⟨fun _ _ _ => z, va, fun _ => ⟨trivial, free (.inr rfl) _⟩, rfl⟩
  have h2 : ∃ c, (S.choose C c).H2 := ⟨fun _ _ _ => z, vb, fun _ => ⟨trivial, free (.inl rfl) _⟩, rfl⟩
  have h3 : ¬ S.AvailAmong C ∅ := fun ⟨_, h⟩ => H3 (by simpa using avail_image_fst h)
  refine ⟨h1, h2, h3, internalCard hk, le_antisymm (S.minimal_availAmong_encard_le C h1 h2 h3 (internalCard hk)) ?_⟩
  let Ψ (Rg : S.Path × (Fin n → Fin w)) := (S.choose C fun i _ _ => Rg.2 i).blk Rg.1
  have dom {R g} (h : (R, g) ∈ S.choiceDom va vb z) : ∃ i j : Fin (n + 1), i < j ∧
      R ∈ Fintype.piFinset (S.T va vb i j) ∧ ∀ m, ¬ (i ≤ m.castSucc ∧ m.succ ≤ j) → g m = z := by
    obtain ⟨⟨i, j⟩, hij, hm⟩ := mem_biUnion.1 h
    refine ⟨i, j, (mem_filter.1 hij).2, (mem_product.1 hm).1, fun m hr => ?_⟩
    simpa [hr] using Fintype.mem_piFinset.1 (mem_product.1 hm).2 m
  have cross {R i j} (hij : i < j) (h : R ∈ Fintype.piFinset (S.T va vb i j)) : R ∈ S.cross va vb :=
    mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hij⟩, h⟩
  have key : ∀ Rg ∈ S.choiceDom va vb z, Minimal (S.AvailAmong C) (Ψ Rg) := by
    rintro ⟨R, g⟩ h
    obtain ⟨i, j, hij, hR, -⟩ := dom h
    obtain ⟨ha, hb⟩ := shape hij hR
    refine ⟨⟨fun i _ _ => g i, R, fun m => ⟨trivial, ?_⟩, (ha 0).2 (Fin.zero_le _), (hb _).2 (Fin.le_last _)⟩,
      fun W ⟨_, hW⟩ hle t ht => ?_⟩
    · exact subset_biUnion_of_mem (fun m : Fin n => C m (R m.castSucc) (R m.succ) (g m)) (mem_univ m)
    have hsub := (minimal_iff.2 ⟨R, cross hij hR, rfl⟩).2 (avail_image_fst hW)
      (image_fst_blk R g ▸ image_subset_image hle)
    obtain ⟨t', ht', he⟩ := mem_image.1 (hsub (image_fst_blk R g ▸ mem_image_of_mem _ ht))
    exact Prod.ext he (by rw [snd_eq (hle ht'), snd_eq ht, he]) ▸ ht'
  have inj : Set.InjOn Ψ (S.choiceDom va vb z) := by
    rintro ⟨R, g⟩ h ⟨R', g'⟩ h' e
    obtain ⟨i, j, hij, hR, hg⟩ := dom h
    obtain ⟨i', j', hij', hR', hg'⟩ := dom h'
    obtain rfl : R = R' := (eq_of_blk_subset (cross hij hR) (cross hij' hR')
      (by rw [← image_fst_blk R g, ← image_fst_blk R' g']; exact (congrArg _ e).ge)).symm
    obtain ⟨⟩ := pair_eq (x := (i, j)) (y := (i', j')) hij hij' hR hR'
    obtain ⟨ha, hb⟩ := shape hij hR
    refine Prod.ext rfl (funext fun m => show g m = g' m from ?_)
    by_cases hr : i ≤ m.castSucc ∧ m.succ ≤ j
    · have hm : ((⟨m, (R m.castSucc, R m.succ)⟩ : Rep n k), g m) ∈ Ψ (R, g) := by
        refine mem_biUnion.2 ⟨m, mem_univ _, mem_product.2 ⟨?_, mem_singleton_self _⟩⟩
        rw [B_eq, if_neg]
        · exact mem_singleton_self _
        show ¬(R m.castSucc = vb m.castSucc ∨ R m.succ = va m.succ)
        rw [hb, ha, not_or, not_le, not_le]
        exact ⟨Fin.castSucc_lt_iff_succ_le.2 hr.2, Fin.le_castSucc_iff.1 hr.1⟩
      exact snd_eq (show _ ∈ Ψ (R, g') from e ▸ hm)
    · rw [hg m hr, hg' m hr]
  rw [← card_choiceDom z, ← card_image_of_injOn inj, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun W hW => by obtain ⟨Rg, h, rfl⟩ := mem_image.1 hW; exact key Rg h

end SharpBound

end Cascade.Withdrawal.LayeredPaths
