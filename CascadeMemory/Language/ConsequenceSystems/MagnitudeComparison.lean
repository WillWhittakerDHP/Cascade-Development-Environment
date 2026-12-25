import CascadeMemory.Language.ConsequenceSystems.PairFacts

/-!
# Consequence among comparisons of magnitudes

A fact about magnitudes `x : ι → α` follows from others when every assignment of magnitudes satisfying them satisfies
it: this is Mathlib's `extentClosure` of satisfaction.  With at least two values, comparisons of two magnitudes are
reflexive reachability (`extentClosure_le`), so with at least three magnitudes they have neither exchange nor
anti-exchange (`ReachR.not_exchange`, `ReachR.not_antiExchange`).  Thresholds `c ≤ x i` have anti-exchange
(`antiExchange_atLeast`) and, with a magnitude and at least three values, not exchange (`not_exchange_atLeast`);
thresholds in both directions then have neither (`not_exchange_not_antiExchange_bound`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation

namespace Magnitude

variable {ι α : Type*} [LinearOrder α]

/-- The comparison `x i ≤ x j`. -/
def le (p : ι × ι) (x : ι → α) : Prop := x p.1 ≤ x p.2

/-- The threshold `c ≤ x i`. -/
def atLeast (p : ι × α) (x : ι → α) : Prop := p.2 ≤ x p.1

/-- Thresholds in both directions: `c ≤ x i` and `x i ≤ c`. -/
def bound : (ι × α) ⊕ (ι × α) → (ι → α) → Prop
  | .inl p, x => p.2 ≤ x p.1
  | .inr p, x => x p.1 ≤ p.2

theorem extentClosure_le [Nontrivial α] : ⇑(extentClosure (le (ι := ι) (α := α))) = ReachR.cl := by
  classical
  ext S ⟨i, j⟩
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_lt α
    have := h (b := fun k => if (i, k) ∈ ReachR.cl S then b else a) (by
      rintro ⟨k, l⟩ hkl
      change (if _ then b else a) ≤ (if _ then b else a)
      by_cases hk : (i, k) ∈ ReachR.cl S
      · have hl : (i, l) ∈ ReachR.cl S := ReflTransGen.tail hk hkl
        simp [hk, hl]
      · rw [if_neg hk]; split_ifs <;> order)
    change (if _ then b else a) ≤ (if _ then b else a) at this
    rw [if_pos (ReachR.loop_mem S i)] at this
    by_contra hn
    rw [if_neg hn] at this
    exact absurd this hab.not_ge
  · intro h x hx
    change ReflTransGen (pairRel S) i j at h
    change x i ≤ x j
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hx h)

theorem antiExchange_atLeast : AntiExchange (extentClosure (atLeast (ι := ι) (α := α))) := by
  classical
  have key : ∀ (S : Set (ι × α)) (e f : ι × α), (e.1 = f.1 → e.2 < f.2) → f ∉ extentClosure atLeast S →
      f ∉ extentClosure atLeast (insert e S) := by
    rintro S ⟨i, c⟩ ⟨j, d⟩ hlt hfS hf
    refine hfS fun x hx => ?_
    have := hf (b := update x i (max (x i) c)) (by
      have hle : ∀ k, x k ≤ update x i (max (x i) c) k := fun k => by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rintro p (rfl | hp)
      · simp [atLeast]
      · exact (hx hp).trans (hle _))
    change d ≤ update x i (max (x i) c) j at this
    change d ≤ x j
    by_cases hij : j = i
    · subst hij
      rw [update_self] at this
      exact (le_max_iff.1 this).resolve_right (hlt rfl).not_ge
    · rwa [update_of_ne hij] at this
  intro S e f hne he hf hfe hef
  by_cases h : e.1 = f.1
  · rcases lt_trichotomy e.2 f.2 with h2 | h2 | h2
    · exact key S e f (fun _ => h2) hf hfe
    · exact hne (Prod.ext h h2)
    · exact key S f e (fun _ => h2) he hef
  · exact key S e f (fun h' => (h h').elim) hf hfe

theorem not_exchange_atLeast (i : ι) {a b c : α} (hab : a < b) (hbc : b < c) :
    ¬ Exchange (extentClosure (atLeast (ι := ι) (α := α))) := by
  intro h
  have := h ∅ (i, c) (i, b) (fun x hx => hbc.le.trans (hx (mem_insert _ _)))
    (fun h' => absurd (h' (b := fun _ => a) (by simp [upperPolar])) hab.not_ge)
  exact absurd (this (b := fun _ => b) (by simp [upperPolar, atLeast])) hbc.not_ge

theorem not_exchange_not_antiExchange_bound (i : ι) {a b c : α} (hab : a < b) (hbc : b < c) :
    ¬ Exchange (extentClosure (bound (ι := ι) (α := α))) ∧
      ¬ AntiExchange (extentClosure (bound (ι := ι) (α := α))) := by
  constructor
  · intro h
    have := h ∅ (.inl (i, c)) (.inl (i, b)) (fun x hx => hbc.le.trans (hx (mem_insert _ _)))
      (fun h' => absurd (h' (b := fun _ => a) (by simp [upperPolar])) hab.not_ge)
    exact absurd (this (b := fun _ => b) (by simp [upperPolar, bound])) hbc.not_ge
  · intro h
    have clash : ∀ {d}, d < c → ∀ q, q ∈ extentClosure (bound (ι := ι) (α := α)) (insert (.inr (i, d))
        {.inl (i, c)}) := by
      intro d hd q x hx
      have h1 : x i ≤ d := hx (mem_insert _ _)
      have h2 : c ≤ x i := hx (mem_insert_of_mem _ rfl)
      exact absurd (h2.trans h1) hd.not_ge
    have out : ∀ {d}, d < c → (.inr (i, d)) ∉ extentClosure (bound (ι := ι) (α := α)) {.inl (i, c)} := fun hd h' =>
      absurd (h' (b := fun _ => c) (by simp [upperPolar, bound])) hd.not_ge
    exact h {.inl (i, c)} (.inr (i, a)) (.inr (i, b)) (by simp [hab.ne]) (out (hab.trans hbc)) (out hbc)
      (clash (hab.trans hbc) _) (clash hbc _)

end Magnitude

end Cascade.Language.ConsequenceSystems
