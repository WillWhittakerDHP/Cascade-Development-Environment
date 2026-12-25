import CascadeMemory.Balance.RecordedDifferences.DifferenceConstraints

/-!
# Records of disjoint zones and of nested boundaries

If nothing passes unrecorded between two disjoint zones, `h + h'` is the omitted outflow of both together and their
records add (`IsHistory.add`). When each has a history, the least omission out of both together is the sum of the two
window bounds (`isLeast_omitted_add`).

For nested boundaries the inner record is `s, r, h` and the outer one `s', r', h'`; the rest of the outer zone holds
`s' - s` and has recorded net inflow `r' - r`. An omission forced at the inner boundary alone forces none at the outer
one and does not exclude one (`nested_omission_open`).

Over a window, what the rest of the outer zone can take up is its room less its recorded net inflow. The surplus of the
inner record beyond that is omitted at the outer boundary, and the surplus of the outer record beyond what the rest can
supply is omitted at the inner one (`nested_surplus_le`). These bounds need not give the least omission of the two
records together: in `nested_surplus_not_least` the least omission at the outer boundary is 5, while the bound of
`nested_surplus_le` and the window of the outer record are both `-5`.

The exact test (`nested_omitted_le_iff_walk`): two nested records, with bounds `l` and `u` on the storage in the rest,
have a joint history that omits at most `y` at a given one of the boundaries between cuts `a ≤ b` iff the graph of
their difference constraints on both sets of cuts and one base vertex, with an edge of weight `y` from `b` to `a` at
that boundary, has no closed walk of negative weight. There `false` is the inner boundary and `true` the outer one; the
other edges run from the base to each cut and back, one interval forward and one back at each boundary, and from each
inner cut to the outer one and back.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}
variable {L U r cap s h L' U' r' cap' s' h' : ℕ → F}

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem R_add_fun (f g : ℕ → F) (a b : ℕ) : R (f + g) a b = R f a b + R g a b := sum_add_distrib

theorem IsHistory.add (H : IsHistory m L U r cap s h) (H' : IsHistory m L' U' r' cap' s' h') :
    IsHistory m (L + L') (U + U') (r + r') (cap + cap') (s + s') (h + h') := by
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩
  · exact ⟨add_le_add (H.band i hi).1 (H'.band i hi).1, add_le_add (H.band i hi).2 (H'.band i hi).2⟩
  · obtain ⟨p, q, e⟩ := H.step i h1 h2
    obtain ⟨p', q', e'⟩ := H'.step i h1 h2
    exact ⟨add_nonneg p p', add_le_add q q', by simp only [Pi.add_apply]; linarith⟩

theorem isLeast_omitted_add (H : ∃ s h : ℕ → F, IsHistory m L U r cap s h)
    (H' : ∃ s h : ℕ → F, IsHistory m L' U' r' cap' s h) :
    IsLeast {x | ∃ s h s' h' : ℕ → F, IsHistory m L U r cap s h ∧ IsHistory m L' U' r' cap' s' h' ∧
      x = R (h + h') 0 m} (omittedBound m L U r + omittedBound m L' U' r') := by
  obtain ⟨⟨s, h, H, e⟩, low⟩ := isLeast_omitted H
  obtain ⟨⟨s', h', H', e'⟩, low'⟩ := isLeast_omitted H'
  refine ⟨⟨s, h, s', h', H, H', by rw [e, e', R_add_fun]⟩, ?_⟩
  rintro x ⟨s, h, s', h', H, H', rfl⟩
  rw [R_add_fun]
  exact add_le_add (low ⟨s, h, H, rfl⟩) (low' ⟨s', h', H', rfl⟩)

theorem nested_surplus_le {l u : ℕ → F} (H : IsHistory m L U r cap s h) (H' : IsHistory m L' U' r' cap' s' h')
    (hw : ∀ i, i ≤ m → l i ≤ s' i - s i ∧ s' i - s i ≤ u i) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    (R r a b + L a - U b) - (u b - l a - (R r' a b - R r a b)) ≤ R h' a b ∧
      (R r' a b + L' a - U' b) - (u a - l b + (R r' a b - R r a b)) ≤ R h a b := by
  have := H.diff hab hb
  have := H'.diff hab hb
  have := H.band a (hab.trans hb)
  have := H.band b hb
  have := H'.band a (hab.trans hb)
  have := H'.band b hb
  have := hw a (hab.trans hb)
  have := hw b hb
  constructor <;> linarith

theorem nested_omitted_le_iff_walk {L U r cap : Bool → ℕ → F} {l u : ℕ → F} {y : F} (o : Bool) {a b : Fin (m + 1)}
    (hab : a ≤ b) :
    let C := Bool × Fin (m + 1)
    let I := Bool × Fin m
    let src : ((C ⊕ C) ⊕ (I ⊕ I)) ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Unit) → Option C :=
      Sum.elim (Sum.elim (Sum.elim (fun _ => none) some)
          (Sum.elim (fun e => some (e.1, e.2.castSucc)) fun e => some (e.1, e.2.succ)))
        (Sum.elim (Sum.elim (fun i => some (false, i)) fun i => some (true, i)) fun _ => some (o, b))
    let tgt : ((C ⊕ C) ⊕ (I ⊕ I)) ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Unit) → Option C :=
      Sum.elim (Sum.elim (Sum.elim some fun _ => none)
          (Sum.elim (fun e => some (e.1, e.2.succ)) fun e => some (e.1, e.2.castSucc)))
        (Sum.elim (Sum.elim (fun i => some (true, i)) fun i => some (false, i)) fun _ => some (o, a))
    let w : ((C ⊕ C) ⊕ (I ⊕ I)) ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Unit) → F :=
      Sum.elim (Sum.elim (Sum.elim (fun e => U e.1 e.2 - R (r e.1) 0 e.2) fun e => R (r e.1) 0 e.2 - L e.1 e.2)
          (Sum.elim (fun _ => 0) fun e => cap e.1 (e.2 + 1)))
        (Sum.elim (Sum.elim (fun i => u i - (R (r true) 0 i - R (r false) 0 i))
          fun i => R (r true) 0 i - R (r false) 0 i - l i) fun _ => y)
    (∃ s h : Bool → ℕ → F, (∀ o, IsHistory m (L o) (U o) (r o) (cap o) (s o) (h o)) ∧
        (∀ i ≤ m, l i ≤ s true i - s false i ∧ s true i - s false i ≤ u i) ∧ R (h o) a b ≤ y) ↔
      ∀ v x, Walk src tgt w v v x → 0 ≤ x := by
  intro C I src tgt w
  have hb : (b : ℕ) ≤ m := by omega
  have hab' : (a : ℕ) ≤ b := hab
  rw [← exists_potential_iff]
  simp only [Sum.forall, src, tgt, w, C, I, Sum.elim_inl, Sum.elim_inr, Prod.forall, forall_const]
  constructor
  · rintro ⟨s, h, H, hw, hy⟩
    refine ⟨fun v => v.elim 0 fun c => s c.1 c.2 - R (r c.1) 0 c.2,
      ⟨⟨fun c i => ?_, fun c i => ?_⟩, fun c i => ?_, fun c i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have := ((H c).band i (by omega)).2
      simp only [Option.elim]; linarith
    · have := ((H c).band i (by omega)).1
      simp only [Option.elim]; linarith
    iterate 2
      have := (H c).step (i + 1) (by omega) (by omega)
      have := R_succ (r := r c) (Nat.zero_le i)
      simp only [Option.elim, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel] at *
      linarith
    iterate 2
      have := hw i (by omega)
      simp only [Option.elim]; linarith
    · have := (H o).diff hab' hb
      have := R_add (r := r o) (Nat.zero_le _) hab'
      simp only [Option.elim]; linarith
  · rintro ⟨t, ⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩
    let p : Bool → ℕ → F := fun c i => if hi : i < m + 1 then t (some (c, ⟨i, hi⟩)) - t none else 0
    have H (c : Bool) : IsHistory m (L c) (U c) (r c) (cap c) (fun i => p c i + R (r c) 0 i)
        fun i => p c (i - 1) - p c i := by
      refine ⟨fun i hi => ?_, fun i hi hm => ?_⟩
      · have a1 := h1 c ⟨i, by omega⟩
        have a2 := h2 c ⟨i, by omega⟩
        simp only [p, show i < m + 1 by omega, dif_pos]
        constructor <;> linarith
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have a1 := h3 c ⟨k, by omega⟩
        have a2 := h4 c ⟨k, by omega⟩
        have := R_succ (r := r c) (Nat.zero_le k)
        simp only [Fin.succ_mk, Fin.castSucc_mk] at a1 a2
        simp only [p, Nat.add_sub_cancel, show k < m + 1 by omega, show k + 1 < m + 1 by omega, dif_pos]
        refine ⟨by linarith, by linarith, by linarith⟩
    refine ⟨_, _, H, fun i hi => ?_, ?_⟩
    · have a1 := h5 ⟨i, by omega⟩
      have a2 := h6 ⟨i, by omega⟩
      simp only [p, show i < m + 1 by omega, dif_pos]
      constructor <;> linarith
    · have := (H o).diff hab' hb
      have := R_add (r := r o) (Nat.zero_le _) hab'
      simp only [p, a.isLt, b.isLt, dif_pos, Fin.eta] at *
      linarith

theorem nested_omission_open :
    (∀ cap s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) cap s h → h 1 = 1) ∧
      ∀ x : ℚ, (∃ s h s' h' : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) h s h ∧
        IsHistory 1 (fun _ => 0) (fun i => if i = 0 then 0 else 1) (fun _ => 1) h' s' h' ∧
          (∀ i ≤ 1, s i ≤ s' i) ∧ h' 1 = x) ↔ 0 ≤ x ∧ x ≤ 1 := by
  refine ⟨fun cap s h H => ?_, fun x => ⟨?_, fun ⟨h0, h1⟩ => ?_⟩⟩
  · have := H.band 0 (by norm_num); have := H.band 1 le_rfl; have := (H.step 1 le_rfl le_rfl).2.2
    norm_num at *; linarith
  · rintro ⟨-, -, s, h, -, H, -, rfl⟩
    have := H.band 0 (by norm_num); have := H.band 1 le_rfl; have := H.step 1 le_rfl le_rfl
    norm_num at *; constructor <;> linarith
  · refine ⟨fun _ => 0, fun _ => 1, fun i => if i = 0 then 0 else 1 - x, fun _ => x,
      ⟨fun _ _ => by simp, fun _ _ _ => by norm_num⟩, ⟨fun i _ => ?_, fun i h1 h2 => ?_⟩, fun i _ => ?_, rfl⟩
    · split_ifs <;> constructor <;> linarith
    · obtain rfl : i = 1 := by omega
      norm_num [h0]
    · dsimp only; split_ifs <;> linarith

theorem nested_surplus_not_least :
    IsLeast {x : ℚ | ∃ cap s h cap' s' h' : ℕ → ℚ,
      IsHistory 1 (fun i => if i = 0 then 0 else 5) (fun _ => 10) (fun _ => 0) cap s h ∧
        IsHistory 1 (fun _ => 0) (fun i => if i = 0 then 15 else 5) (fun _ => 0) cap' s' h' ∧
          (∀ i ≤ 1, s' i - s i = if i = 0 then 5 else 0) ∧ h' 1 = x} 5 := by
  constructor
  · refine ⟨fun _ => 0, fun _ => 5, fun _ => 0, fun _ => 5, fun i => if i = 0 then 10 else 5, fun _ => 5,
      ⟨fun i _ => ?_, fun _ _ _ => by norm_num⟩, ⟨fun i _ => ?_, fun i h1 h2 => ?_⟩, fun i _ => ?_, rfl⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · obtain rfl : i = 1 := by omega
      norm_num
    · dsimp only; split_ifs <;> norm_num
  · rintro x ⟨cap, s, h, cap', s', h', H, H', hw, rfl⟩
    have := H.band 1 le_rfl; have := H.step 1 le_rfl le_rfl; have := H'.band 1 le_rfl
    have := H'.step 1 le_rfl le_rfl; have := hw 0 (by norm_num); have := hw 1 le_rfl
    norm_num at *; linarith

end Cascade.Balance.RecordedDifferences
