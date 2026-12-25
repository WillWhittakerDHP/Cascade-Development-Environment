import CascadeMemory.Agreement.Rejoining.CyclicWindows

/-!
# Wholes around a cycle of bijections

When the windows are the edges `{k, k + 1}` of a cycle and each local set is the graph of a bijection, a whole is
determined by its value at any one constituent `p`, and the values taken there are exactly the fixed points of one turn
around the cycle from `p`: wholes correspond one to one to these fixed points.  So a local reading lies in a whole iff
it starts at a fixed point, there is no whole iff the turn has none, and with at least two constituents every reading
lies in a whole iff the turn is the identity (`exactlyRealized_iff_turn`).

With at least three constituents the local sets are always pairwise compatible, so when the value types are nonempty
and the turn has no fixed point they are a compatible family of nonempty local sets without a whole.  The Boolean
triangle `JoinDependency.Examples.NoRunningIntersection.differ` is the case of three constituents where every
bijection is `not`.  The PR box, read as which pairs of outcomes are possible, is the case of four constituents with
three identities and one `not`: its turn is `not`, so it has no whole (`Examples.pr_box_no_whole`).  Between no whole
and exact realization, two identities and one transposition on three values leave exactly one whole
(`Examples.one_whole`).  With two constituents both windows are the whole cycle, and the two graphs need not agree.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.CyclicHolonomy

open JoinDependency ExactRealization Agreement.Rejoining Agreement.Rejoining.CyclicWindows

variable {n : ℕ} {X : ZMod n → Type} (σ : ∀ k, X k ≃ X (k + 1))

theorem compatible_of_bijections (hn : 3 ≤ n) :
    PairwiseCompatible (V := X) window fun k => {x | x ⟨k + 1, .inr rfl⟩ = σ k (x ⟨k, .inl rfl⟩)} := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h2 : (1 + 1 : ZMod n) ≠ 0 := fun h => by
    have : ((2 : ℕ) : ZMod n) = 0 := by rw [← h]; push_cast; norm_num
    exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 this)) (by omega)
  refine Factorization.pairwiseCompatible_of_agree fun i j x hx => ?_
  by_cases hij : i = j
  · subst hij
    exact ⟨x, hx, fun _ _ _ => rfl⟩
  have hne : ∀ q, Nonempty (X q) := fun q => by
    have h : ∀ m : ℕ, Nonempty (X (i + m)) := fun m => by
      induction m with
      | zero => exact ⟨cast (by simp) (x ⟨i, .inl rfl⟩)⟩
      | succ m ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.map (σ _)
    simpa using h (q - i).val
  let g₀ : ∀ q, X q := fun q => if h : q ∈ window i then x ⟨q, h⟩ else Classical.choice (hne q)
  -- two windows share at most one constituent, whose value determines the reading of the second
  let y : X j → ∀ q, X q := fun a => Function.update (Function.update g₀ j a) (j + 1) (σ j a)
  have hy : ∀ a, res (window j) (y a) ∈ {x : ∀ p : window j, X p | x ⟨j + 1, .inr rfl⟩ = σ j (x ⟨j, .inl rfl⟩)} :=
    fun a => by simp [res, y]
  by_cases h : j + 1 = i
  · refine ⟨_, hy ((σ j).symm (g₀ (j + 1))), fun p hi hj => ?_⟩
    obtain rfl | rfl := hj
    · obtain h' | h' := hi
      exacts [(hij h'.symm).elim, (h2 (by rw [← h, add_assoc] at h'; exact left_eq_add.1 h')).elim]
    · simp [res, y, g₀, hi]
  · refine ⟨_, hy (g₀ j), fun p hi hj => ?_⟩
    obtain rfl | rfl := hj
    · simp [res, y, g₀, hi]
    · obtain h' | h' := hi
      exacts [(h h').elim, (hij (add_right_cancel h').symm).elim]

theorem bijOn_wholes_turn [NeZero n] (p : ZMod n) :
    Set.BijOn (fun g : ∀ k, X k => g p)
      (canon (V := X) Set.univ window fun k => {x | x ⟨k + 1, .inr rfl⟩ = σ k (x ⟨k, .inl rfl⟩)})
      {x | (Sigma.map (· + 1) fun k => σ k)^[n] (⟨p, x⟩ : Σ k, X k) = ⟨p, x⟩} := by
  let T : (Σ k, X k) → Σ k, X k := Sigma.map (· + 1) fun k => σ k
  have hm : ∀ g : ∀ k, X k, (∀ q, g (q + 1) = σ q (g q)) → ∀ m : ℕ, T^[m] ⟨p, g p⟩ = ⟨p + m, g (p + m)⟩ :=
    fun g hg m => by
      let G : ZMod n → Σ k, X k := fun q => ⟨q, g q⟩
      have hG : ∀ q, T (G q) = G (q + 1) := fun q => congrArg (Sigma.mk _) (hg q).symm
      change T^[m] (G p) = G (p + m)
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, hG, Nat.cast_succ, add_assoc]
  refine ⟨fun g hg => ?_, fun g hg g' hg' h => funext fun q => ?_, fun x h => ?_⟩
  · let G : ZMod n → Σ k, X k := fun q => ⟨q, g q⟩
    exact (hm g hg.2 n).trans (show G (p + n) = G p by simp)
  · have e := (hm g hg.2 (q - p).val).symm.trans ((congrArg (fun a => T^[(q - p).val] ⟨p, a⟩) h).trans
      (hm g' hg'.2 (q - p).val))
    have e := sigma_mk_injective e
    rwa [show p + ((q - p).val : ZMod n) = q by simp] at e
  · change T^[n] ⟨p, x⟩ = ⟨p, x⟩ at h
    have hT : ∀ m : ℕ, (T^[m] ⟨p, x⟩).1 = p + m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, ← ih]; rfl
    have fibre : ∀ q (t : Σ k, X k), t.1 = q → ∃ x : X q, ⟨q, x⟩ = t := by
      rintro _ ⟨q, x⟩ rfl
      exact ⟨x, rfl⟩
    choose g hg using fun q => fibre q (T^[(q - p).val] ⟨p, x⟩) (by simp [hT])
    refine ⟨g, ⟨trivial, fun q => sigma_mk_injective ((hg (q + 1)).trans (.trans ?_ (congrArg T (hg q)).symm))⟩,
      sigma_mk_injective ((hg p).trans (by simp))⟩
    rw [← Function.iterate_succ_apply' T, ← Function.IsPeriodicPt.iterate_mod_apply (f := T) h (Nat.succ _),
      ← ZMod.val_natCast]
    congr 2
    simp
    ring

theorem exactlyRealized_iff_turn (hn : 2 ≤ n) (σ : ∀ k, X k ≃ X (k + 1)) (p : ZMod n) :
    ExactlyRealized (V := X) window (fun k => {x | x ⟨k + 1, .inr rfl⟩ = σ k (x ⟨k, .inl rfl⟩)}) ↔
      ∀ x : X p, (Sigma.map (· + 1) fun k => σ k)^[n] ⟨p, x⟩ = ⟨p, x⟩ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ k : ZMod n, k + 1 ≠ k := fun k h => by
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)); omega
  constructor
  · intro h x
    obtain ⟨g, hg, hx⟩ := h p (fun q => if hq : q.1 = p then cast (congrArg X hq.symm) x else
      cast (congrArg X (q.2.resolve_left hq).symm) (σ p x)) (by simp [h1])
    obtain rfl : g p = x := (congrFun hx ⟨p, .inl rfl⟩).trans (by simp)
    exact (bijOn_wholes_turn σ p).mapsTo ⟨trivial, hg⟩
  · intro h k z hz
    let T : (Σ k, X k) → Σ k, X k := Sigma.map (· + 1) fun k => σ k
    have hT : ∀ (m : ℕ) (t : Σ k, X k), (T^[m] t).1 = t.1 + m := fun m t => by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, ← ih]; rfl
    have hs : Function.Surjective T := (add_right_surjective 1).sigma_map fun k => (σ k).surjective
    -- the turns from two constituents are conjugate
    have turn : ∀ t, T^[n] t = t := fun t => by
      obtain ⟨⟨q, x⟩, hu⟩ := hs.iterate (t.1 - p).val t
      obtain rfl : q = p := by
        have := hT (t.1 - p).val ⟨q, x⟩
        rw [hu, ZMod.natCast_zmod_val] at this
        linear_combination -this
      rw [← hu, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h]
    obtain ⟨g, ⟨-, hg⟩, h0⟩ := (bijOn_wholes_turn σ k).surjOn (turn ⟨k, z ⟨k, .inl rfl⟩⟩)
    refine ⟨g, hg, funext ?_⟩
    rintro ⟨q, rfl | rfl⟩
    · exact h0
    · exact (hg _).trans ((congrArg _ h0).trans (Eq.symm hz))

namespace Examples

theorem pr_box_no_whole : ¬ ∃ g : ZMod 4 → Bool, ∀ k, g (k + 1) = if k = 3 then !(g k) else g k := by
  decide +kernel

/-- Two identities and one transposition around three constituents with three values. -/
def swapOnce : ∀ _ : ZMod 3, Fin 3 ≃ Fin 3 := fun k => if k = 2 then Equiv.swap 0 1 else Equiv.refl _

theorem one_whole :
    (canon (V := fun _ : ZMod 3 => Fin 3) Set.univ window
      fun k => {x | x ⟨k + 1, .inr rfl⟩ = swapOnce k (x ⟨k, .inl rfl⟩)}) = {fun _ => 2} ∧
    ¬ ExactlyRealized (V := fun _ : ZMod 3 => Fin 3) window
      fun k => {x | x ⟨k + 1, .inr rfl⟩ = swapOnce k (x ⟨k, .inl rfl⟩)} := by
  constructor
  · ext g
    have h : g ∈ canon (V := fun _ : ZMod 3 => Fin 3) Set.univ window
        (fun k => {x | x ⟨k + 1, .inr rfl⟩ = swapOnce k (x ⟨k, .inl rfl⟩)}) ↔ ∀ k, g (k + 1) = swapOnce k (g k) :=
      ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [h, Set.mem_singleton_iff]
    clear h
    revert g
    unfold swapOnce
    decide +kernel
  · rw [exactlyRealized_iff_turn (by norm_num) (X := fun _ => Fin 3) swapOnce 0]
    unfold swapOnce
    decide +kernel

end Examples

end Cascade.Form.Glue.Windows.CyclicHolonomy
