import CascadeMemory.Form.Splits.RootSpectrum
import CascadeMemory.Inquiry.Wanted

/-!
# Which flips and which holes two gates allow

Let a criterion have an AND root along one two-block cut and an OR root along another on an admitted family.
The coordinates that an admitted change of one value can make decisive may be any set, on four or more coordinates of
any sizes (`flipPatterns`).  The one exception is that when the two cuts are one and flips occur in both blocks, each
block needs at least three states.

With a flip at every coordinate some configurations are missing.  If a block of the AND cut and a block of the OR cut
are disjoint, there is a state of the first that fails and a state of the second that passes, and no admitted
configuration has both (`holes_of_disjoint`).  When there are no disjoint blocks, all four cells of the crossing
are occupied; the wanted statement `opposedHoles` is that two missing configurations then differ in every cell.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots

open Cascade.DutyAssignment.Contribution (Equipped OnlyAt)

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {r s : Setoid ι} {J : Set ι}

theorem local_and {i : ι} {x x' : ∀ i, X i} (h : (r, true) ∈ spectrum Γ C) (hx : x ∈ Γ ∩ C)
    (hx' : x' ∈ Γ \ C) (e : OnlyAt i x x') :
    ∃ P : (∀ i, X i) → Prop, Local (Quotient.mk r) (Quotient.mk r i) P ∧ (∀ z ∈ Γ ∩ C, P z) ∧ ¬ P x' ∧
      ∀ z, ¬ P z → z ∈ Γ → z ∉ C := by
  obtain ⟨-, P, hl, h⟩ := h
  simp only [if_true] at h
  refine ⟨P (Quotient.mk r i), hl _, fun z hz => (h z hz.1).1 hz.2 _, fun hP => hx'.2 ((h x' hx'.1).2 fun k => ?_),
    fun z hz hΓ hC => hz ((h z hΓ).1 hC _)⟩
  by_cases hk : k = Quotient.mk r i
  · exact hk ▸ hP
  · exact (hl k x x' fun j hj => e j fun hji => hk (hj ▸ hji ▸ rfl)).1 ((h x hx.1).1 hx.2 k)

theorem local_or {i : ι} {x x' : ∀ i, X i} (h : (s, false) ∈ spectrum Γ C) (hx : x ∈ Γ ∩ C)
    (hx' : x' ∈ Γ \ C) (e : OnlyAt i x x') :
    ∃ P : (∀ i, X i) → Prop, Local (Quotient.mk s) (Quotient.mk s i) P ∧ (∀ z ∈ Γ \ C, P z) ∧ ¬ P x ∧
      ∀ z, ¬ P z → z ∈ Γ → z ∈ C := by
  obtain ⟨P, h1, h2, h3, h4⟩ := local_and (Γ := Γ) (C := Cᶜ) (r := s) (i := i) (x := x') (x' := x)
    (by simpa [spectrum] using h) hx' ⟨hx.1, not_not.2 hx.2⟩ fun j hj => (e j hj).symm
  exact ⟨P, h1, h2, h3, fun z hz hΓ => not_not.1 (h4 z hz hΓ)⟩

theorem holes_of_disjoint (hr : (r, true) ∈ spectrum Γ C) (hs : (s, false) ∈ spectrum Γ C)
    (hf : ∀ i, Equipped Γ C i) {k : Quotient r} {l : Quotient s}
    (h : ∀ i, Quotient.mk r i = k → Quotient.mk s i ≠ l) :
    ∃ x : ∀ i, X i, ∀ z : ∀ i, X i, (∀ i, Quotient.mk r i = k ∨ Quotient.mk s i = l → z i = x i) → z ∉ Γ := by
  classical
  obtain ⟨i, rfl⟩ := Quotient.exists_rep k
  obtain ⟨j, rfl⟩ := Quotient.exists_rep l
  obtain ⟨x, hx, hxC, x', hx', e, hxC'⟩ := hf i
  obtain ⟨y, hy, hyC, y', hy', e', hyC'⟩ := hf j
  obtain ⟨P, hP, -, hP1, hP2⟩ := local_and hr ⟨hx, hxC⟩ ⟨hx', hxC'⟩ e
  obtain ⟨Q, hQ, -, hQ1, hQ2⟩ := local_or hs ⟨hy, hyC⟩ ⟨hy', hyC'⟩ e'
  refine ⟨fun m => if Quotient.mk r m = Quotient.mk r i then x' m else y m, fun z hz hΓ =>
    hP2 z (fun hz' => hP1 ((hP _ _ fun m hm => ?_).1 hz')) hΓ
      (hQ2 z (fun hz' => hQ1 ((hQ _ _ fun m hm => ?_).1 hz')) hΓ)⟩
  all_goals change Quotient.mk _ m = _ at hm
  · simpa [hm] using hz m (.inl hm)
  · simpa [show Quotient.mk r m ≠ Quotient.mk r i from fun h' => h m h' hm] using hz m (.inr hm)

theorem eq_or_eq {Q : Type*} (h : Nat.card Q = 2) {a b : Q} (hab : a ≠ b) (c : Q) : c = a ∨ c = b := by
  have : ({a, b} : Set Q) = Set.univ := by
    have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, h, Set.ncard_pair hab])
  simpa using this.ge (Set.mem_univ c)

theorem three_states [Finite ι] [∀ i, Finite (X i)] (hr : (r, true) ∈ spectrum Γ C)
    (hs : (r, false) ∈ spectrum Γ C) {i j : ι} (hi : Equipped Γ C i) (hj : Equipped Γ C j)
    (hij : Quotient.mk r j ≠ Quotient.mk r i) :
    3 ≤ Nat.card (∀ k : {k // Quotient.mk r k = Quotient.mk r i}, X k) := by
  obtain ⟨x, hx, hxC, x', hx', e, hxC'⟩ := hi
  obtain ⟨y, hy, hyC, y', hy', e', hyC'⟩ := hj
  obtain ⟨P, hP, hP0, hP1, -⟩ := local_and hr ⟨hx, hxC⟩ ⟨hx', hxC'⟩ e
  obtain ⟨Q, hQ, hQ0, hQ1, -⟩ := local_or hs ⟨hx, hxC⟩ ⟨hx', hxC'⟩ e
  have hyQ : Q y := (hQ y y' fun m hm => e' m fun h => hij (h ▸ hm)).2 (hQ0 _ ⟨hy', hyC'⟩)
  let ρ (z : ∀ i, X i) (k : {k // Quotient.mk r k = Quotient.mk r i}) : X k := z k
  have key {R : (∀ i, X i) → Prop} (hR : Local (Quotient.mk r) (Quotient.mk r i) R) {z w} (hz : R z) (hw : ¬ R w) :
      ρ z ≠ ρ w := fun h => hw ((hR z w fun m hm => congrFun h ⟨m, hm⟩).1 hz)
  have : Function.Injective ![ρ x, ρ x', ρ y] := by
    have h1 := key hP (hP0 _ ⟨hx, hxC⟩) hP1
    have h2 := key hP (hP0 _ ⟨hy, hyC⟩) hP1
    have h3 := key hQ hyQ hQ1
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  simpa using Nat.card_le_card_of_injective _ this

theorem spectrum_of_pairs (h2 : Nat.card (Quotient r) = 2) (h2' : Nat.card (Quotient s) = 2) (y n : ι → ∀ i, X i)
    (h0 : ∀ i ∈ J, OnlyAt i (y i) (n i))
    (h : ∀ i ∈ J, ∀ j ∈ J, (∃ k, Quotient.mk r k = Quotient.mk r i ∧ n i k ≠ y j k) ∧
      (∃ k, Quotient.mk s k = Quotient.mk s j ∧ n i k ≠ y j k) ∧ ∀ k ∉ J, ¬ OnlyAt k (y j) (n i)) :
    ∃ Γ C : Set (∀ i, X i), (r, true) ∈ spectrum Γ C ∧ (s, false) ∈ spectrum Γ C ∧ ∀ i, Equipped Γ C i ↔ i ∈ J := by
  have hn {i} (hi : i ∈ J) : n i ∉ y '' J := fun ⟨j, hj, e⟩ => let ⟨k, _, hk⟩ := (h i hi j hj).1; hk (e ▸ rfl)
  refine ⟨y '' J ∪ n '' J, y '' J, ⟨h2, ?_⟩, ⟨h2', ?_⟩, fun i => ⟨?_, fun hi => ?_⟩⟩
  · simp only [if_true]
    refine (ProductHull.relSplits_iff_hull _ _ _).2 ?_
    rintro x (hx | ⟨i, hi, rfl⟩) hh
    · exact hx
    · obtain ⟨_, ⟨⟨j, hj, rfl⟩, -⟩, e⟩ := hh (Quotient.mk r i)
      obtain ⟨k, hk, hne⟩ := (h i hi j hj).1
      exact absurd (e k hk) hne
  · simp only [Bool.false_eq_true, if_false]
    refine (ProductHull.relSplits_iff_hull _ _ _).2 ?_
    rintro x (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) hh
    · obtain ⟨_, ⟨hz, hz' | ⟨i, hi, rfl⟩⟩, e⟩ := hh (Quotient.mk s j)
      · exact absurd hz' hz
      · obtain ⟨k, hk, hne⟩ := (h i hi j hj).2.1
        exact absurd (e k hk).symm hne
    · exact hn hi
  · rintro ⟨_, -, ⟨j, hj, rfl⟩, x', hx' | ⟨i', hi', rfl⟩, e, hC⟩
    · exact absurd hx' hC
    · exact by_contra fun hi => (h i' hi' j hj).2.2 i hi e
  · exact ⟨y i, .inl ⟨i, hi, rfl⟩, ⟨i, hi, rfl⟩, n i, .inr ⟨i, hi, rfl⟩, h0 i hi, hn hi⟩

theorem spectrum_of_star (h2 : Nat.card (Quotient r) = 2) (h2' : Nat.card (Quotient s) = 2)
    (z : Quotient s → ∀ i, X i) (a : ∀ i, X i) (ha : ∀ i ∈ J, a i ≠ z (Quotient.mk s i) i)
    (h : ∀ i ∈ J, ∀ l ≠ Quotient.mk s i, (∃ j ∈ J, Quotient.mk s j = l) →
      (∃ k, Quotient.mk s k = l ∧ z (Quotient.mk s i) k ≠ z l k) ∧
      (a i ≠ z l i ∨ ∃ k ≠ i, Quotient.mk r k = Quotient.mk r i ∧ z (Quotient.mk s i) k ≠ z l k) ∧
      ∀ k ∉ J, ∃ m, m ≠ k ∧ m ≠ i ∧ z (Quotient.mk s i) m ≠ z l m) :
    ∃ Γ C : Set (∀ i, X i), (r, true) ∈ spectrum Γ C ∧ (s, false) ∈ spectrum Γ C ∧ ∀ i, Equipped Γ C i ↔ i ∈ J := by
  classical
  refine spectrum_of_pairs h2 h2' (fun i => z (Quotient.mk s i))
    (fun i => Function.update (z (Quotient.mk s i)) i (a i)) (fun i _ j hj => by simp [hj]) fun i hi j hj => ?_
  by_cases e : Quotient.mk s j = Quotient.mk s i
  · rw [e]
    refine ⟨⟨i, rfl, by simpa using ha i hi⟩, ⟨i, rfl, by simpa using ha i hi⟩, fun k hk hO => ?_⟩
    exact ha i hi (by simpa using (hO i fun h => hk (h ▸ hi)).symm)
  · obtain ⟨⟨k, hk, hne⟩, h1, h3⟩ := h i hi _ e ⟨j, hj, rfl⟩
    refine ⟨?_, ⟨k, hk, ?_⟩, fun k hk hO => ?_⟩
    · obtain h1 | ⟨k, hki, hk, hne⟩ := h1
      · exact ⟨i, rfl, by simpa using h1⟩
      · exact ⟨k, hk, by simpa [hki] using hne⟩
    · have : k ≠ i := fun h => e (hk ▸ h ▸ rfl)
      simpa [this] using hne
    · obtain ⟨m, hmk, hmi, hne⟩ := h3 k hk
      exact hne (by simpa [hmi] using (hO m hmk).symm)

theorem flipPatterns [Finite ι] [∀ i, Finite (X i)] [∀ i, Nontrivial (X i)] (h2 : Nat.card (Quotient r) = 2)
    (h2' : Nat.card (Quotient s) = 2) (hJ : J = Set.univ ∨ 4 ≤ Nat.card ι) :
    (∃ Γ C : Set (∀ i, X i), (r, true) ∈ spectrum Γ C ∧ (s, false) ∈ spectrum Γ C ∧ ∀ i, Equipped Γ C i ↔ i ∈ J) ↔
      (r = s → (∀ b : Quotient r, ∃ i ∈ J, Quotient.mk r i = b) →
        ∀ b : Quotient r, 3 ≤ Nat.card (∀ i : {i // Quotient.mk r i = b}, X i)) := by
  classical
  constructor
  · rintro ⟨Γ, C, hr, hs, hE⟩ rfl hJ b
    obtain ⟨i, hi, rfl⟩ := hJ b
    obtain ⟨b', hb'⟩ : ∃ b', b' ≠ Quotient.mk r i :=
      have : Nontrivial (Quotient r) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exists_ne _
    obtain ⟨j, hj, rfl⟩ := hJ b'
    exact three_states hr hs ((hE i).2 hi) ((hE j).2 hj) hb'
  intro H
  -- two states of each coordinate, one for each block of `s`
  have hz (k : ι) : ∃ e : Quotient s → X k, Function.Injective e := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (X k)
    obtain ⟨u, v, huv, -⟩ := Nat.card_eq_two_iff.1 h2'
    have hu := eq_or_eq h2' huv
    refine ⟨fun l => if l = u then a else b, fun l l' => ?_⟩
    rcases hu l with rfl | rfl <;> rcases hu l' with rfl | rfl <;> simp [huv, huv.symm, hab, hab.symm]
  choose e he using hz
  -- away from two or three given coordinates there is another one
  have hm (i j c : ι) (hj : j ∉ J) : ∃ m, m ≠ j ∧ m ≠ i ∧ m ≠ c := by
    have h4 := hJ.resolve_left fun h => hj (h ▸ trivial)
    have := Fintype.ofFinite ι
    obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {j, i, c}) (t := Finset.univ)
      (Finset.card_le_three.trans_lt (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega))
    exact ⟨m, by simpa using hm⟩
  by_cases hc : r ≠ s ∧ ∃ c, ∀ k, Quotient.mk r k = Quotient.mk r c → k = c
  · obtain ⟨hrs, c, hc⟩ := hc
    have hr (i j) (hi : i ≠ c) (hj : j ≠ c) : Quotient.mk r i = Quotient.mk r j :=
      (eq_or_eq h2 (mt (hc j) hj) _).resolve_right (mt (hc i) hi)
    -- the block of `c` in `s` has another member, else the cuts are one
    obtain ⟨c', hc', hcc⟩ : ∃ c', c' ≠ c ∧ Quotient.mk s c' = Quotient.mk s c := by
      by_contra hno
      push Not at hno
      refine hrs (Setoid.ext fun i j => ?_)
      rw [← Quotient.eq (r := r), ← Quotient.eq (r := s)]
      by_cases hi : i = c <;> by_cases hj : j = c
      · simp [hi, hj]
      · subst hi
        exact iff_of_false (fun h => hj (hc j h.symm)) fun h => hno j hj h.symm
      · subst hj
        exact iff_of_false (fun h => hi (hc i h)) fun h => hno i hi h
      · exact iff_of_true (hr i j hi hj)
          ((eq_or_eq h2' (hno j hj) _).resolve_right (hno i hi))
    obtain ⟨o⟩ : Nonempty (∀ i, X i) := inferInstance
    choose a ha using fun i => exists_ne (if i = c then o i else e i (Quotient.mk s i))
    refine spectrum_of_star h2 h2' (fun l k => if k = c then o k else e k l) a (fun i _ => ha i) fun i hi l hl _ =>
      ⟨?_, ?_, fun k hk => ?_⟩
    · obtain ⟨k, rfl⟩ := Quotient.exists_rep l
      by_cases hk : k = c
      · subst hk
        exact ⟨c', hcc, by simpa [hc'] using (he c').ne hl.symm⟩
      · exact ⟨k, rfl, by simpa [hk] using (he k).ne hl.symm⟩
    · by_cases hic : i = c
      · left
        have := ha i
        simp only [hic, if_true] at this ⊢
        subst hic
        simpa using ha i
      · right
        obtain ⟨k, hki, hkc⟩ : ∃ k, k ≠ i ∧ k ≠ c := by
          by_cases h : c' = i
          · obtain ⟨g, hg⟩ := Quotient.exists_rep l
            exact ⟨g, fun h' => hl (by rw [← hg, ← h']), fun h' => hl (by rw [← h, hcc, ← hg, ← h'])⟩
          · exact ⟨c', h, hc'⟩
        exact ⟨k, hki, hr k i hkc hic, by simpa [hkc] using (he k).ne hl.symm⟩
    · obtain ⟨m, h1, h2, h3⟩ := hm i k c hk
      exact ⟨m, h1, h2, by simpa [h3] using (he m).ne hl.symm⟩
  by_cases hb : r = s ∧ ¬ ∀ b : Quotient r, ∃ i ∈ J, Quotient.mk r i = b
  · obtain ⟨rfl, hb⟩ := hb
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    obtain ⟨o⟩ : Nonempty (∀ i, X i) := inferInstance
    choose a ha using fun i => exists_ne (o i)
    refine spectrum_of_star h2 h2' (fun _ => o) a (fun i _ => ha i) fun i hi l hl ⟨j, hj, hl'⟩ => ?_
    exact absurd ((eq_or_eq h2 (hb i hi) _).resolve_right (hb j hj)) (hl' ▸ hl)
  · have (i : ι) : ∃ a : X i, a ≠ e i (Quotient.mk s i) ∧ (i ∈ J → ∀ l, a ≠ e i l ∨
        ∃ k ≠ i, Quotient.mk r k = Quotient.mk r i) := by
      by_cases hk : ∃ k ≠ i, Quotient.mk r k = Quotient.mk r i
      · exact (exists_ne _).imp fun a ha => ⟨ha, fun _ _ => .inr hk⟩
      push Not at hk
      have hrs : r = s := by_contra fun h => hc ⟨h, i, fun k h' => by_contra fun h => hk k h h'⟩
      have h3 : 3 ≤ Nat.card (X i) := (H hrs (by simpa [hrs] using hb) (Quotient.mk r i)).trans
        (Nat.card_le_card_of_injective (fun f => f ⟨i, rfl⟩) fun f g h => funext fun ⟨k, hk'⟩ => by
        obtain rfl : k = i := by_contra fun h => hk k h hk'
        exact h)
      have := Fintype.ofFinite (X i)
      obtain ⟨l, hl⟩ : ∃ l, l ≠ Quotient.mk s i :=
        have : Nontrivial (Quotient s) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
        exists_ne _
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {e i (Quotient.mk s i), e i l})
        (t := Finset.univ) (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, fun _ l' => .inl ((eq_or_eq h2' hl l').elim (· ▸ ha.2) (· ▸ ha.1))⟩
    choose a ha ha' using this
    refine spectrum_of_star h2 h2' (fun l k => e k l) a (fun i _ => ha i) fun i hi l hl _ => ⟨?_, ?_, fun k hk => ?_⟩
    · obtain ⟨k, rfl⟩ := Quotient.exists_rep l
      exact ⟨k, rfl, (he k).ne hl.symm⟩
    · exact (ha' i hi l).imp_right fun ⟨k, h, h'⟩ => ⟨k, h, h', (he k).ne hl.symm⟩
    · obtain ⟨m, h1, h2, -⟩ := hm i k i hk
      exact ⟨m, h1, h2, (he m).ne hl.symm⟩

def opposedHoles : Cascade.Wanted := ⟨∀ (ι : Type) (X : ι → Type) (Γ C : Set (∀ i, X i)) (r s : Setoid ι),
    (r, true) ∈ spectrum Γ C → (s, false) ∈ spectrum Γ C → (∀ i, Equipped Γ C i) →
    (∀ k l, ∃ i, Quotient.mk r i = k ∧ Quotient.mk s i = l) →
    ∃ x ∉ Γ, ∃ y ∉ Γ, ∀ k l, ∃ i, Quotient.mk r i = k ∧ Quotient.mk s i = l ∧ x i ≠ y i⟩

end Cascade.Form.Splits.RivalRoots
