import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import CascadeMemory.Language.Identifications.CoherentAssignment

/-!
# Realization around a cycle

When the windows are the edges of a connected network without loops and each local set is the graph of a bijection,
every local reading extends to a whole iff the bijections compose to the identity along each closed walk
(`exactlyRealized_iff_holonomy`); on a cycle the single turn from any one constituent decides
(`Form.Glue.Windows.CyclicHolonomy.exactlyRealized_iff_turn`).
On a cycle of at least three constituents, free realization holds for a carrier iff in every two-way infinite walk
through its window readings each step closes up around the cycle through steps of the same walk
(`free_iff_walks_close`, and `free_iff_walks_close_sigma` for values in a type that varies with the constituent).
On the Boolean triangle a compatible family that some whole satisfies can still have a reading that belongs to no
whole (`triangle_reading_in_no_whole`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.CyclicWindows
open Form.Glue.Windows JoinDependency ExactRealization Factorization
open Language.Identifications.CoherentAssignment Walk

theorem exactlyRealized_iff_holonomy {P E : Type} {X : P → Type} {src tgt : E → P} (hne : ∀ e, src e ≠ tgt e)
    (hconn : ∀ p q, Nonempty (Walk src tgt p q)) (σ : ∀ e, X (src e) ≃ X (tgt e)) :
    ExactlyRealized (V := X) (fun e => {src e, tgt e})
        (fun e => {x | x ⟨tgt e, Or.inr rfl⟩ = σ e (x ⟨src e, Or.inl rfl⟩)}) ↔
      ∀ (p : P) (w : Walk src tgt p p), transport σ w = Equiv.refl (X p) := by
  classical
  constructor
  · intro h
    -- each pair of a bijection lies on a whole, and walks carry a whole to itself
    have start : ∀ e (a : X (src e)), ∃ g : ∀ p, X p, (∀ e, g (tgt e) = σ e (g (src e))) ∧ g (src e) = a := by
      intro e a
      have r := fun p => Classical.choice (hconn (src e) p)
      obtain ⟨g, hg, hgz⟩ := h e
        (res _ (Function.update (Function.update (fun p => transport σ (r p) a) (src e) a) (tgt e) (σ e a)))
        (by simp [res, hne e])
      exact ⟨g, hg, (congrFun hgz ⟨src e, Or.inl rfl⟩).trans (by simp [res, hne e])⟩
    have carry : ∀ g : ∀ p, X p, (∀ e, g (tgt e) = σ e (g (src e))) →
        ∀ {p q} (w : Walk src tgt p q), transport σ w (g p) = g q := by
      intro g hg p q w
      induction w with
      | nil => rfl
      | fwd e w ih => simpa [transport, ← hg] using ih
      | bwd e w ih => simpa [transport, hg] using ih
    intro p w
    ext a
    cases w with
    | nil => rfl
    | fwd e w =>
      obtain ⟨g, hg, rfl⟩ := start e a
      exact carry g hg (.fwd e w)
    | bwd e w =>
      obtain ⟨g, hg, hga⟩ := start e ((σ e).symm a)
      obtain rfl : g (tgt e) = a := by rw [hg, hga, Equiv.apply_symm_apply]
      exact carry g hg (.bwd e w)
  · intro h e z hz
    have same : ∀ {p q} (w w' : Walk src tgt p q) (x : X p), transport σ w x = transport σ w' x := fun w w' x => by
      have := congrArg (transport σ w') (Equiv.congr_fun (h _ (w.append w'.reverse)) x)
      simpa [transport_append, transport_reverse] using this
    have r := fun p => Classical.choice (hconn (src e) p)
    refine ⟨fun p => transport σ (r p) (z ⟨src e, Or.inl rfl⟩), fun e' => ?_, ?_⟩
    · exact (same _ ((r (src e')).append (.fwd e' (.nil _))) _).trans (transport_append ..)
    · funext ⟨p, hp⟩
      obtain rfl | rfl := hp
      · exact Equiv.congr_fun (h _ _) _
      · exact (same _ (.fwd e (.nil _)) _).trans (Eq.symm hz)

variable {n : ℕ} {V : Type}

/-- The windows `{k, k + 1}` around a cycle of `n` constituents. -/
def window (k : ZMod n) : Set (ZMod n) := {k, k + 1}

lemma exists_int_chain {T : Type} {ρ : T → T → Prop} (hf : ∀ t, ∃ u, ρ t u) (hg : ∀ t, ∃ u, ρ u t) (t : T) :
    ∃ w : ℤ → T, w 0 = t ∧ ∀ j, ρ (w j) (w (j + 1)) := by
  choose f hf using hf
  choose g hg using hg
  let w : ℤ → T := fun | .ofNat n => f^[n] t | .negSucc n => g^[n + 1] t
  refine ⟨w, rfl, ?_⟩
  rintro (n | _ | n)
  · rw [show w (.ofNat n + 1) = f (w (.ofNat n)) from Function.iterate_succ_apply' f n t]
    exact hf _
  · exact hg t
  · rw [show w (.negSucc (n + 1)) = g (w (.negSucc (n + 1) + 1)) from Function.iterate_succ_apply' g (n + 1) t]
    exact hg _

theorem free_iff_walks_close (hn : 3 ≤ n) (S : Set (ZMod n → V)) :
    FreeRealization S (window (n := n)) ↔
      ∀ w : ℤ → V, (∀ j : ℤ, ∃ s ∈ S, s j = w j ∧ s (j + 1) = w (j + 1)) →
        ∀ i : ℤ, ∃ g : ZMod n → V, g i = w i ∧ g (i + 1) = w (i + 1) ∧
          ∀ k, ∃ j : ℤ, (j : ZMod n) = k ∧ g k = w j ∧ g (k + 1) = w (j + 1) := by
  classical
  have h1 : (1 : ZMod n) ≠ 0 := fun h => by
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)); omega
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 (by simpa using h)); omega
  constructor
  · intro hF w hw i
    let e : ∀ k : ZMod n, Set (window k → V) := fun k =>
      {x | ∃ j : ℤ, (j : ZMod n) = k ∧ x ⟨k, .inl rfl⟩ = w j ∧ x ⟨k + 1, .inr rfl⟩ = w (j + 1)}
    let rd : ∀ k : ZMod n, ℤ → window k → V := fun k j p => if p.1 = k then w j else w (j + 1)
    have hrd : ∀ (k : ZMod n) (j : ℤ), (j : ZMod n) = k → rd k j ∈ e k :=
      fun k j hj => ⟨j, hj, by simp [rd], by simp [rd, h1]⟩
    have hA : LocallyAttainable S window e := by
      rintro _ x ⟨j, rfl, h, h'⟩
      obtain ⟨s, hs, hj, hj'⟩ := hw j
      refine ⟨s, hs, funext ?_⟩
      rintro ⟨p, rfl | rfl⟩
      exacts [hj.trans h.symm, hj'.trans h'.symm]
    have hc : PairwiseCompatible (V := fun _ => V) window e := by
      refine pairwiseCompatible_of_agree ?_
      rintro _ k x ⟨j, rfl, h, h'⟩
      by_cases hk : k = j
      · subst hk
        exact ⟨x, ⟨j, rfl, h, h'⟩, fun _ _ _ => rfl⟩
      -- consecutive edges are read off consecutive steps, and other edges do not meet
      by_cases hs : k = j + 1
      · refine ⟨rd k (j + 1), hrd _ _ (by simp [hs]), fun p hi hj => ?_⟩
        obtain rfl | rfl := hi <;> obtain (hj : _ = _) | (hj : _ = _) := hj
        · exact (hk hj.symm).elim
        · exact (h2 (by linear_combination -hj - hs)).elim
        · exact (if_pos hj).trans h'.symm
        · exact (hk (by linear_combination -hj)).elim
      by_cases hp : (j : ZMod n) = k + 1
      · refine ⟨rd k (j - 1), hrd _ _ (by simp [hp]), fun p hi hj => ?_⟩
        obtain rfl | rfl := hi <;> obtain (hj : _ = _) | (hj : _ = _) := hj
        · exact (hk hj.symm).elim
        · exact (if_neg fun e => hk e.symm).trans (by rw [sub_add_cancel, h])
        · exact (hs hj.symm).elim
        · exact (hk (by linear_combination -hj)).elim
      obtain ⟨j', hj'⟩ := ZMod.intCast_surjective k
      refine ⟨rd k j', hrd _ _ hj', fun p hi hj => ?_⟩
      obtain rfl | rfl := hi <;> obtain (hj : _ = _) | (hj : _ = _) := hj
      exacts [(hk hj.symm).elim, (hp hj).elim, (hs hj.symm).elim, (hk (by linear_combination -hj)).elim]
    obtain ⟨g, hg, hgi⟩ := realized_univ_iff_exactlyRealized.1 (hF e hA hc) i (rd i i) (hrd i i rfl)
    exact ⟨g, (congrFun hgi ⟨i, .inl rfl⟩).trans (by simp [rd]),
      (congrFun hgi ⟨i + 1, .inr rfl⟩).trans (by simp [rd, h1]), hg⟩
  · intro h e hA hc
    refine realized_univ_iff_exactlyRealized.2 fun k z hz => ?_
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
    let T := {t : ZMod n × V × V // ∃ x ∈ e t.1, x ⟨t.1, .inl rfl⟩ = t.2.1 ∧ x ⟨t.1 + 1, .inr rfl⟩ = t.2.2}
    obtain ⟨c, hc0, hc⟩ := exists_int_chain (T := T) (ρ := fun t u => u.1.1 = t.1.1 + 1 ∧ t.1.2.2 = u.1.2.1)
      (by
        rintro ⟨⟨k, a, b⟩, x, hx, ha, hb⟩
        obtain ⟨y, hy, hxy⟩ := FiniteLocalSets.exists_agree hc (k + 1) k hx
        exact ⟨⟨⟨k + 1, y ⟨k + 1, .inl rfl⟩, y ⟨k + 1 + 1, .inr rfl⟩⟩, y, hy, rfl, rfl⟩, rfl,
          hb.symm.trans (hxy _ (.inl rfl) (.inr rfl)).symm⟩)
      (by
        rintro ⟨⟨k, a, b⟩, x, hx, ha, hb⟩
        obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by ring⟩
        obtain ⟨y, hy, hxy⟩ := FiniteLocalSets.exists_agree hc k (k + 1) hx
        exact ⟨⟨⟨k, y ⟨k, .inl rfl⟩, y ⟨k + 1, .inr rfl⟩⟩, y, hy, rfl, rfl⟩, rfl,
          (hxy _ (.inr rfl) (.inl rfl)).trans ha⟩)
      ⟨⟨i, z ⟨i, .inl rfl⟩, z ⟨i + 1, .inr rfl⟩⟩, z, hz, rfl, rfl⟩
    have hpos : ∀ j, (c j).1.1 = i + j := fun j => by
      induction j with
      | zero => simp [hc0]
      | succ j ih => rw [(hc j).1, ih]; push_cast; ring
      | pred j ih => 
        have := (hc (-j - 1)).1
        rw [sub_add_cancel, ih] at this
        rw [← sub_eq_iff_eq_add.2 this]; push_cast; ring
    have step : ∀ j : ℤ, ∃ x ∈ e j, x ⟨j, .inl rfl⟩ = (c (j - i)).1.2.1 ∧
        x ⟨j + 1, .inr rfl⟩ = (c (j + 1 - i)).1.2.1 := fun j => by
      have h := (c (j - i)).2
      rw [show j + 1 - i = j - i + 1 by ring, ← (hc (j - i)).2]
      have : (c (j - i)).1.1 = j := by rw [hpos]; push_cast; ring
      generalize (c (j - i)).1 = t at *
      obtain ⟨t, a, b⟩ := t
      subst this
      exact h
    obtain ⟨g, hg0, hg1, hg⟩ := h (fun j => (c (j - i)).1.2.1) (fun j => by
      obtain ⟨x, hx, h, h'⟩ := step j
      obtain ⟨s, hs, rfl⟩ := hA _ hx
      exact ⟨s, hs, h, h'⟩) i
    refine ⟨g, fun k => ?_, funext ?_⟩
    · obtain ⟨j, rfl, h, h'⟩ := hg k
      obtain ⟨x, hx, hj, hj'⟩ := step j
      suffices res (window (j : ZMod n)) g = x from this ▸ hx
      funext ⟨p, hp⟩
      obtain rfl | rfl := hp
      exacts [h.trans hj.symm, h'.trans hj'.symm]
    · have h1 := (hc 0).2
      rintro ⟨p, rfl | rfl⟩
      · exact hg0.trans (by simp [hc0])
      · exact hg1.trans (by rw [show i + 1 - i = 0 + 1 by ring, ← h1, hc0])

theorem freeRealization_sigma_iff {P ι : Type} {X : P → Type} (U : ι → Set P) (S : Set (∀ p, X p)) :
    FreeRealization (V := fun _ => Σ p, X p) ((fun s p => ⟨p, s p⟩) '' S) U ↔ FreeRealization S U := by
  constructor <;> intro h e hA hc <;> refine realized_univ_iff_exactlyRealized.2 fun i z hz => ?_
  · obtain ⟨g, hg, hgz⟩ := realized_univ_iff_exactlyRealized.1
      (h (fun i => (fun x p => ⟨p.1, x p⟩) '' e i)
        (by
          rintro i _ ⟨x, hx, rfl⟩
          obtain ⟨s, hs, rfl⟩ := hA i hx
          exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
        (pairwiseCompatible_of_agree (by
          rintro i j _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hxy⟩ := FiniteLocalSets.exists_agree hc j i hx
          exact ⟨_, ⟨y, hy, rfl⟩, fun p hi hj => congrArg (Sigma.mk p) (hxy p hj hi)⟩))) i _ ⟨z, hz, rfl⟩
    -- a point in no window takes its value from `s`
    have hU : ∀ p, (∃ j, p ∈ U j) → (g p).1 = p := by
      rintro p ⟨j, hj⟩
      obtain ⟨x, -, hx⟩ := hg j
      exact congrArg Sigma.fst (congrFun hx ⟨p, hj⟩).symm
    obtain ⟨s, -, -⟩ := hA i hz
    classical
    let g' : ∀ p, X p := fun p => if hp : ∃ j, p ∈ U j then hU p hp ▸ (g p).2 else s p
    have hg' : ∀ p, (∃ j, p ∈ U j) → (⟨p, g' p⟩ : Σ p, X p) = g p := fun p hp => by
      simp only [g', dif_pos hp]
      have := hU p hp
      generalize hU p hp = q at *
      generalize g p = t at *
      obtain ⟨a, b⟩ := t
      cases q; rfl
    refine ⟨g', fun j => ?_, funext fun p => ?_⟩
    · obtain ⟨x, hx, hxg⟩ := hg j
      suffices res (U j) g' = x from this ▸ hx
      exact funext fun p => eq_of_heq (Sigma.mk.inj ((hg' p ⟨j, p.2⟩).trans (congrFun hxg p).symm)).2
    · exact eq_of_heq (Sigma.mk.inj ((hg' p ⟨i, p.2⟩).trans (congrFun hgz p))).2
  · have tagged : ∀ j, ∀ y ∈ e j, ∃ x : ∀ p : U j, X p, (fun p => ⟨p.1, x p⟩) = y := fun j y hy => by
      obtain ⟨_, ⟨s, -, rfl⟩, rfl⟩ := hA j hy
      exact ⟨fun p => s p, rfl⟩
    obtain ⟨x, rfl⟩ := tagged i z hz
    obtain ⟨g, hg, rfl⟩ := realized_univ_iff_exactlyRealized.1
      (h (fun i => {x | (fun p => ⟨p.1, x p⟩) ∈ e i})
        (by
          rintro i x hx
          obtain ⟨_, ⟨s, hs, rfl⟩, hsx⟩ := hA i hx
          exact ⟨s, hs, funext fun p => eq_of_heq (Sigma.mk.inj (congrFun hsx p)).2⟩)
        (pairwiseCompatible_of_agree (by
          rintro i j x hx
          obtain ⟨y, hy, hxy⟩ := FiniteLocalSets.exists_agree hc j i hx
          obtain ⟨y, rfl⟩ := tagged j y hy
          exact ⟨y, hy, fun p hi hj => eq_of_heq (Sigma.mk.inj (hxy p hj hi)).2⟩))) i x hz
    exact ⟨fun p => ⟨p, g p⟩, hg, rfl⟩

theorem free_iff_walks_close_sigma (hn : 3 ≤ n) {X : ZMod n → Type} (S : Set (∀ k, X k)) :
    FreeRealization S (window (n := n)) ↔
      ∀ w : ℤ → Σ k, X k, (∀ j : ℤ, ∃ s ∈ S, ⟨_, s j⟩ = w j ∧ ⟨_, s (j + 1)⟩ = w (j + 1)) →
        ∀ i : ℤ, ∃ g : ∀ k, X k, ⟨_, g i⟩ = w i ∧ ⟨_, g (i + 1)⟩ = w (i + 1) ∧
          ∀ k, ∃ j : ℤ, (j : ZMod n) = k ∧ ⟨_, g k⟩ = w j ∧ ⟨_, g (k + 1)⟩ = w (j + 1) := by
  rw [← freeRealization_sigma_iff, free_iff_walks_close hn]
  refine forall_congr' fun w => ?_
  simp only [Set.exists_mem_image]
  refine forall_congr' fun hw => forall_congr' fun i => ⟨?_, fun ⟨g, h⟩ => ⟨fun k => ⟨k, g k⟩, h⟩⟩
  rintro ⟨g, h0, h1, hg⟩
  have : ∀ k, ∃ x : X k, ⟨k, x⟩ = g k := fun k => by
    obtain ⟨j, rfl, h, -⟩ := hg k
    obtain ⟨s, -, hs, -⟩ := hw j
    exact ⟨s j, hs.trans h.symm⟩
  choose g' hg' using this
  obtain rfl : (fun k => ⟨k, g' k⟩) = g := funext hg'
  exact ⟨g', h0, h1, hg⟩

/-- The two values agree on each edge of the triangle, except that `false`, `true` is also allowed on the last. -/
def oneWay (k : ZMod 3) : Set (window k → Bool) :=
  {x | x ⟨k, .inl rfl⟩ = x ⟨k + 1, .inr rfl⟩ ∨ k = 2 ∧ x ⟨k, .inl rfl⟩ = false}

theorem triangle_reading_in_no_whole :
    PairwiseCompatible (V := fun _ => Bool) window oneWay ∧
      (canon (V := fun _ => Bool) Set.univ window oneWay).Nonempty ∧
        ¬ ExactlyRealized (V := fun _ => Bool) window oneWay := by
  refine ⟨pairwiseCompatible_of_agree fun i j x hx => ?_, ⟨fun _ => true, trivial, fun _ => .inl rfl⟩, fun h => ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact ⟨x, hx, fun _ _ _ => rfl⟩
    -- distinct windows share one constituent, and each constant reading is allowed
    have : ∀ i j p q : ZMod 3, i ≠ j → (p = i ∨ p = i + 1) → (p = j ∨ p = j + 1) → (q = i ∨ q = i + 1) →
        (q = j ∨ q = j + 1) → p = q := by decide
    by_cases hp : ∃ p, p ∈ window i ∧ p ∈ window j
    · obtain ⟨p, hi, hj⟩ := hp
      exact ⟨fun _ => x ⟨p, hi⟩, .inl rfl, fun q hi' hj' => by
        obtain rfl := this i j p q hij hi hj hi' hj'
        rfl⟩
    · exact ⟨fun _ => true, .inl rfl, fun p hi hj => (hp ⟨p, hi, hj⟩).elim⟩
  · obtain ⟨g, hg, hz⟩ := h 2 (fun p => decide (p.1 = 0)) (.inr ⟨rfl, rfl⟩)
    have h0 : g 0 = g 1 := (hg 0).resolve_right fun h => absurd h.1 (by decide)
    have h1 : g 1 = g 2 := (hg 1).resolve_right fun h => absurd h.1 (by decide)
    have h2 : g 2 = false := congrFun hz ⟨2, .inl rfl⟩
    have h3 : g 0 = true := congrFun hz ⟨0, .inr rfl⟩
    simp_all

end Cascade.Agreement.Rejoining.CyclicWindows
