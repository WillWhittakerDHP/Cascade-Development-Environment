import CascadeMemory.Form.Glue.Examples.BooleanTriangle

/-!
# Gluing under agreement on overlaps

An attainable join-consistent family of readings agrees on overlaps, so a set of points that glues every attainable
family agreeing on overlaps also glues every attainable join-consistent one.  For a set of Boolean triples with the
readings `xy`, `yz`, `xz` the first holds iff for some window the set is the join of its other two readings and one
coordinate of the window determines the window's reading.  This holds for 67 of the 256 sets, and 131 glue every
join-consistent family (`BooleanTriangle.ncard_eliminable`), so 64 glue through the join interface only.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.OverlapAgreement

open JoinInterface Windows.Examples Glue.Examples.BooleanTriangle

theorem overlapAgree_of_joinConsistent {ι : Type*} {P V S : Type} {U : ι → Set P} (pt : S → P → V)
    {e : ∀ i, Set (U i → V)} (hA : Attainable (wr U pt) Set.univ e) (hJ : JoinConsistent (wr U pt) Set.univ e) :
    OverlapAgree U e := by
  intro i j a ha
  by_cases hij : i = j
  · subst hij
    exact ⟨a, ha, fun _ _ _ => rfl⟩
  obtain ⟨s, rfl⟩ := hA i trivial ha
  obtain ⟨t, ht, hst⟩ := (jimg_eq_iff.1 (hJ i trivial j trivial hij)).1 s ha
  let r : Setoid S := Setoid.ker fun s (p : ↥(U i ∩ U j)) => pt s p
  have h : joinSetoid (wr U pt) i j ≤ r := sup_le
    (fun _ _ h => funext fun p => (wr_eq_iff pt i _ _).1 h p p.2.1)
    fun _ _ h => funext fun p => (wr_eq_iff pt j _ _).1 h p p.2.2
  exact ⟨_, ht, fun p hi hj => congrFun (h hst) ⟨p, hi, hj⟩⟩

/-- For some window `k`, the points of `b` are all those whose other two readings occur in `b`, and on them the
coordinate `p` of the window determines its reading. -/
def JoinOfTwo (b : Fin 8 → Bool) : Prop :=
  ∃ k p, p ≠ ![2, 0, 1] k ∧ (∀ g, (∀ l, l ≠ k → ∃ s, b s ∧ Same l s g) → b g) ∧
    ∀ s t, b s → b t → ptFull s p = ptFull t p → Same k s t
deriving Decidable

set_option synthInstance.maxSize 1000 in
theorem struck_out_overlap : ∀ b : Fin 8 → Bool, ¬ JoinOfTwo b →
    ∃ k₀ p, (∃ k s, b s ∧ Kept k₀ p k s ∧ ∀ u, b u → Same k u s → ∃ l, ¬ Kept k₀ p l u) ∧
      ∀ k l s, b s → Kept k₀ p k s → ∃ t, b t ∧ Kept k₀ p l t ∧
        ∀ q, q ≠ ![2, 0, 1] k → q ≠ ![2, 0, 1] l → ptFull s q = ptFull t q := by
  decide +kernel

theorem glues_iff_joinOfTwo (b : Fin 8 → Bool) :
    let v := wr Utri fun s : {s // b s} => ptFull s
    (∀ e, Attainable v Set.univ e → OverlapAgree Utri e → RealizedOn v Set.univ e) ↔ JoinOfTwo b := by
  intro v
  have hv : ∀ k (s t : {s // b s}), v k s = v k t ↔ Same k s t := fun k s t => wr_eq_iff _ k s t
  constructor
  · intro h
    by_contra hn
    obtain ⟨k₀, p, ⟨k, s, hs, hks, hu⟩, hO⟩ := struck_out_overlap b hn
    let G : Fin 3 → Set {s // b s} := fun k => {s | Kept k₀ p k s}
    have he : ∀ k (s : {s // b s}), v k s ∈ v k '' G k → Kept k₀ p k s := fun k s ⟨t, ht, hts⟩ => by
      have hts := (hv k t s).1 hts
      exact ⟨fun h => ht.1 ⟨h.1, fun q hq => (hts q hq).trans (h.2 q hq)⟩,
        fun h => ht.2 ⟨h.1, fun q hq => (hts q hq).trans (h.2 q hq)⟩⟩
    obtain ⟨u, hu', hus⟩ := (h (fun k => v k '' G k) (fun k _ => Set.image_subset_range _ _)
      ((overlapAgree_image_iff _ G).2 fun k l s hs =>
        let ⟨t, ht, hlt, h⟩ := hO k l s s.2 hs
        ⟨⟨t, ht⟩, hlt, h⟩) k trivial).superset ⟨⟨s, hs⟩, hks, rfl⟩
    obtain ⟨l, hl⟩ := hu u u.2 ((hv k u ⟨s, hs⟩).1 hus)
    exact hl (he l u (hu' l trivial))
  · rintro ⟨k, p, hp, hJ, hdet⟩ e hA hO
    have link : ∀ i j (s : {s // b s}), v i s ∈ e i → ∃ t, v j t ∈ e j ∧
        ∀ q, q ∈ Utri i → q ∈ Utri j → ptFull s q = ptFull t q := fun i j s hs => by
      obtain ⟨_, h, hq⟩ := hO i j _ hs
      obtain ⟨t, rfl⟩ := hA j trivial h
      exact ⟨t, h, hq⟩
    -- a window other than `k` that contains `p`
    obtain ⟨a, hak, hpa⟩ : ∃ a, a ≠ k ∧ p ∈ Utri a := by
      change ∃ a, a ≠ k ∧ p ≠ ![2, 0, 1] a
      clear hJ hdet hp
      revert k p; decide
    have whole : ∀ l ≠ k, ∀ s, v l s ∈ e l → ∃ u, (∀ m, v m u ∈ e m) ∧ Same l u s := fun l hl s hs => by
      obtain ⟨m, hmk, hml, hm⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ ∀ i, i = k ∨ i = l ∨ i = m := by
        clear * - hl; revert k l; decide
      obtain ⟨t, ht, hst⟩ := link l m s hs
      obtain ⟨g, hgs, hgt⟩ : ∃ g, Same l g s ∧ Same m g t := by
        have : ∀ l m, m ≠ l → ∀ s t, (∀ q, q ≠ ![2, 0, 1] l → q ≠ ![2, 0, 1] m → ptFull s q = ptFull t q) →
          ∃ g, Same l g s ∧ Same m g t := by decide +kernel
        exact this l m hml s t hst
      let u : {s // b s} := ⟨g, hJ g fun i hi => by
        obtain h | rfl | rfl := hm i
        exacts [(hi h).elim, ⟨s, s.2, fun q hq => (hgs q hq).symm⟩, ⟨t, t.2, fun q hq => (hgt q hq).symm⟩]⟩
      have hul : v l u ∈ e l := (hv l u s).2 hgs ▸ hs
      have hum : v m u ∈ e m := (hv m u t).2 hgt ▸ ht
      have hua : v a u ∈ e a := by
        obtain h | rfl | rfl := hm a
        exacts [(hak h).elim, hul, hum]
      obtain ⟨w, hw, huw⟩ := link a k u hua
      refine ⟨u, fun i => ?_, hgs⟩
      obtain rfl | rfl | rfl := hm i
      exacts [(hv _ u w).2 (hdet u w u.2 w.2 (huw p hpa hp)) ▸ hw, hul, hum]
    refine (realizedOn_iff hA).2 fun l _ s hs => ?_
    by_cases hl : l = k
    · subst hl
      obtain ⟨t, ht, hst⟩ := link l a s hs
      obtain ⟨u, hu, hut⟩ := whole a hak t ht
      exact ⟨u, fun m _ => hu m, (hv l u s).2 (hdet u s u.2 s.2 ((hut p hpa).trans (hst p hp hpa).symm))⟩
    · obtain ⟨u, hu, hus⟩ := whole l hl s hs
      exact ⟨u, fun m _ => hu m, (hv l u s).2 hus⟩

theorem card_joinOfTwo : Fintype.card {b // JoinOfTwo b} = 67 := by decide +kernel

end Cascade.Form.Glue.Windows.OverlapAgreement
