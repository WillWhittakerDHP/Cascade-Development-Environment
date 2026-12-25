import CascadeMemory.RankedRuns.PenalizedField.FinitePenalty
import CascadeMemory.RankedRuns.PenalizedField.JointMinMarginal

/-!
# How large a penalty must be

What finite penalties at most `K` separate, for each `K`.  The exact record is `SameRecordUpTo K`
(`field_fin_le_iff_sameRecordUpTo`).  It is decided by the penalties that are `0` at one value, at most `K` at another
and `K` elsewhere (`field_fin_le_iff_twoValue`).  A bound one above the spread of least costs recovers `SameRecordFin`
(`field_fin_spread_iff_sameRecordFin`); the spread itself need not (`finite_bound_must_exceed_cost`, whose tables have
spreads `K` and `0`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.PenalizedField

open Set FinitePenalty JointMinMarginal

variable {Q B : Type*} {c c' : Q → B → ℕ∞}

/-! ## Finite penalties at most `K` -/

section Live

variable (K : ℕ) (μ : B → ℕ∞) (T : Set B)

/-- For least costs `μ` and the set `T` of values offering a given answer: the values in `T` that, once every other
value is charged `K > 0`, are cheapest at finite cost, and strictly cheapest within `T`. -/
def liveIn : Set B := {t | t ∈ T ∧ (∀ b ∈ T, μ t < μ b + K) ∧ ∀ b ∉ T, μ t ≤ μ b + K}

/-- The values outside `T` that, once every other value is charged `K > 0`, are strictly cheapest. -/
def liveOut : Set B := {s | s ∉ T ∧ ∀ b, μ s < μ b + K}

end Live

/-- The record for finite penalties at most `K`, answer by answer: whether the answer is in the unpenalized field,
and, if some value offering it and some value not offering it are both live, the two live sets and the least-cost
differences between them. -/
def SameRecordUpTo (K : ℕ) (c c' : Q → B → ℕ∞) : Prop := ∀ q : Q,
  let I := liveIn K (m c) {b | q ∈ S c b}; let O := liveOut K (m c) {b | q ∈ S c b}
  let I' := liveIn K (m c') {b | q ∈ S c' b}; let O' := liveOut K (m c') {b | q ∈ S c' b}
  (q ∈ field c 0 ↔ q ∈ field c' 0) ∧
    (I.Nonempty ∧ O.Nonempty ∨ I'.Nonempty ∧ O'.Nonempty →
      I = I' ∧ O = O' ∧ ∀ t ∈ I, ∀ s ∈ O, m c t + m c' s = m c' t + m c s)

section Wins

variable [DecidableEq B] {K : ℕ} {μ μ' : B → ℕ∞} {T T' : Set B} {ρ ρ' : B → ℕ} {s t : B}

/-- Linear arithmetic in `ℕ∞` over the listed atoms. -/
local macro "eomega" "[" ts:term,* "]" : tactic => do
  let gs ← ts.getElems.mapM fun t => `(tactic| try generalize $t = x at *)
  `(tactic| (($[$gs];*); enat_to_nat <;> first | omega | simp))

private def Wins (μ : B → ℕ∞) (T : Set B) (ρ : B → ℕ) : Prop :=
  ∃ b ∈ T, μ b + ρ b < ⊤ ∧ ∀ b', μ b + ρ b ≤ μ b' + ρ b'

omit [DecidableEq B] in
private lemma exists_least (f : B → ℕ∞) {P : Set B} (h : P.Nonempty) : ∃ b ∈ P, ∀ b' ∈ P, f b ≤ f b' :=
  ⟨Function.argminOn f P h, Function.argminOn_mem .., fun _ hb => Function.argminOn_le f P hb⟩

omit [DecidableEq B] in
private lemma exists_undercut (hw : ¬ Wins μ T ρ) (ht : t ∈ T) (hf : μ t < ⊤) :
    ∃ b ∉ T, μ b + ρ b < μ t + ρ t ∧ ∀ b', μ b + ρ b ≤ μ b' + ρ b' := by
  obtain ⟨b, -, hb⟩ := exists_least (fun b => μ b + ρ b) ⟨t, mem_univ t⟩
  have h : ∀ x ∈ T, μ x + ρ x < ⊤ → ¬ μ x + ρ x ≤ μ b + ρ b := fun x hx hx' hle =>
    hw ⟨x, hx, hx', fun b' => hle.trans (hb b' trivial)⟩
  have htop : μ t + ρ t < ⊤ := by simpa using hf
  exact ⟨b, fun hbT => h b hbT ((hb t trivial).trans_lt htop) le_rfl, not_le.1 (h t ht htop),
    fun b' => hb b' trivial⟩

private lemma liveIn_of_drop (hρ : ∀ b, ρ b ≤ K) (ht : ρ t < K) (hw : Wins μ T ρ)
    (hn : ¬ Wins μ T (Function.update ρ t (ρ t + 1))) :
    t ∈ liveIn K μ T ∧ ∀ b, μ t + ρ t ≤ μ b + ρ b := by
  have key : ∀ b ∈ T, μ b + ρ b < ⊤ → (∀ b', μ b + ρ b ≤ μ b' + ρ b') → b = t := by
    intro b hb hf hm
    by_contra hne
    refine hn ⟨b, hb, by simpa [hne] using hf, fun b' => (Eq.le ?_).trans ((hm b').trans ?_)⟩
    · simp [hne]
    · rcases eq_or_ne b' t with rfl | h
      · simp; gcongr; simp
      · simp [h]
  obtain ⟨b, hb, hf, hm⟩ := hw
  obtain rfl := key b hb hf hm
  refine ⟨⟨hb, fun b' hb' => ?_, fun b' _ => ?_⟩, hm⟩
  · by_contra! h
    have hb2 := hρ b'
    obtain rfl := key b' hb' (by eomega [μ b, μ b']) fun x => by
      have := hm x; eomega [μ b, μ b', μ x]
    eomega [μ b']
  · have := hm b'; have := hρ b'
    eomega [μ b, μ b']

private lemma liveOut_of_gain (hρ : ∀ b, ρ b ≤ K) (hs : ρ s < K) (hn : ¬ Wins μ T ρ)
    (hw : Wins μ T (Function.update ρ s (ρ s + 1))) : s ∈ liveOut K μ T := by
  obtain ⟨t, ht, hf, hm⟩ := hw
  obtain ⟨b, hb, hlt, hmin⟩ := exists_undercut hn ht (lt_of_le_of_lt le_self_add hf)
  have hbt : b ≠ t := fun h => hb (h ▸ ht)
  have hts : t ≠ s := by
    rintro rfl
    have := hm b
    simp only [Function.update_self, Function.update_of_ne hbt] at this hf
    eomega [μ b, μ t]
  have hbs : b = s := by
    by_contra h
    have := hm b
    simp only [Function.update_of_ne h, Function.update_of_ne hts] at this
    exact absurd this (not_le.2 hlt)
  subst hbs
  refine ⟨hb, fun b' => ?_⟩
  have := hmin b'; have := hρ b'; have h3 := hm b'
  rcases eq_or_ne b' b with rfl | h
  · eomega [μ b', μ t]
  · simp only [Function.update_of_ne h, Function.update_of_ne hts] at h3
    eomega [μ b', μ b, μ t]

private lemma exists_critical (ht : t ∈ liveIn K μ T) (hs : s ∈ liveOut K μ T) :
    (∃ ρ : B → ℕ, (∀ b, ρ b ≤ K) ∧ ρ t < K ∧ Wins μ T ρ ∧
      ¬ Wins μ T (Function.update ρ t (ρ t + 1)) ∧ μ t + ρ t = μ s + ρ s) ∧
    ∃ ρ : B → ℕ, (∀ b, ρ b ≤ K) ∧ ρ s < K ∧ ¬ Wins μ T ρ ∧
      Wins μ T (Function.update ρ s (ρ s + 1)) := by
  have hst : s ≠ t := fun h => hs.1 (h ▸ ht.1)
  have h1 := ht.2.1 t ht.1
  have h2 := hs.2 s
  have h3 := hs.2 t
  have h4 := ht.2.2 s hs.1
  obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.1 (h1.trans_le le_top).ne
  obtain ⟨y, hy⟩ := ENat.ne_top_iff_exists.1 (h2.trans_le le_top).ne
  let σ (u v : ℕ) : B → ℕ := fun b => if b = t then u else if b = s then v else K
  have σt (u v) : σ u v t = u := by simp [σ]
  have σs (u v) : σ u v s = v := by simp [σ, hst]
  have σo (u v b) (h : b ≠ t) (h' : b ≠ s) : σ u v b = K := by simp [σ, h, h']
  have σT (u v) : Function.update (σ u v) t (σ u v t + 1) = σ (u + 1) v := by
    ext b; by_cases h : b = t <;> simp [σ, h]
  have σS (u v) : Function.update (σ u v) s (σ u v s + 1) = σ u (v + 1) := by
    ext b; by_cases h : b = s <;> simp [σ, h, hst]
  have hle (u v) (hu : u ≤ K) (hv : v ≤ K) : ∀ b, σ u v b ≤ K := by
    intro b; simp only [σ]; split_ifs <;> omega
  rw [← hx] at h1 h3 h4
  rw [← hy] at h2 h3 h4
  have win (u v) (h : x + u ≤ y + v) (h' : ∀ b, b ≠ t → b ≠ s → ((x + u : ℕ) : ℕ∞) ≤ μ b + K) :
      Wins μ T (σ u v) := by
    refine ⟨t, ht.1, by rw [← hx, σt]; exact_mod_cast ENat.natCast_lt_top _, fun b => ?_⟩
    rw [← hx, σt]
    by_cases hb : b = t
    · subst hb; rw [← hx, σt]
    by_cases hb' : b = s
    · subst hb'; rw [← hy, σs]; exact_mod_cast h
    · rw [σo _ _ _ hb hb']; exact_mod_cast h' b hb hb'
  have lose (u v) (h : y + v < x + u) (h' : ∀ b ∈ T, ((y + v : ℕ) : ℕ∞) < μ b + K) :
      ¬ Wins μ T (σ u v) := by
    rintro ⟨b, hb, -, hm⟩
    have := hm s
    have hbs : b ≠ s := fun e => hs.1 (e ▸ hb)
    rw [← hy, σs] at this
    by_cases hbt : b = t
    · subst hbt; rw [← hx, σt] at this; norm_cast at this; omega
    · rw [σo _ _ _ hbt hbs] at this
      exact absurd (h' b hb) (not_lt.2 (by exact_mod_cast this))
  norm_cast at h1 h2 h3 h4
  have a1 : ∀ b, ((y : ℕ) : ℕ∞) < μ b + K := fun b => by rw [hy]; exact hs.2 b
  have a2 : ∀ b ∈ T, ((x : ℕ) : ℕ∞) < μ b + K := fun b hb => by rw [hx]; exact ht.2.1 b hb
  have a3 : ∀ b, ((x : ℕ) : ℕ∞) ≤ μ b + K := fun b => by
    by_cases hb : b ∈ T
    · exact (a2 b hb).le
    · rw [hx]; exact ht.2.2 b hb
  have a4 : ∀ b, ((max x y : ℕ) : ℕ∞) ≤ μ b + K := fun b => by
    rcases max_choice x y with h | h <;> rw [h]
    exacts [a3 b, (a1 b).le]
  have a5 : ∀ b ∈ T, ((max x y : ℕ) : ℕ∞) < μ b + K := fun b hb => by
    rcases max_choice x y with h | h <;> rw [h]
    exacts [a2 b hb, a1 b]
  constructor
  · refine ⟨σ (max x y - x) (max x y - y), hle _ _ (by omega) (by omega), by rw [σt]; omega,
      win _ _ (by omega) fun b _ _ => ?_, ?_, ?_⟩
    · rw [show x + (max x y - x) = max x y by omega]; exact a4 b
    · rw [σT]; refine lose _ _ (by omega) fun b hb => ?_
      rw [show y + (max x y - y) = max x y by omega]; exact a5 b hb
    · rw [σt, σs, ← hx, ← hy]; norm_cast; omega
  · rcases lt_or_ge y x with h | h
    · refine ⟨σ 0 (x - y - 1), hle _ _ (by omega) (by omega), by rw [σs]; omega,
        lose _ _ (by omega) fun b hb => ?_, ?_⟩
      · exact lt_of_le_of_lt (by norm_cast; omega) (a2 b hb)
      · rw [σS]; exact win _ _ (by omega) fun b _ _ => a3 b
    · refine ⟨σ (y - x + 1) 0, hle _ _ (by omega) (by omega), by rw [σs]; omega,
        lose _ _ (by omega) fun b _ => a1 b, ?_⟩
      rw [σS]; refine win _ _ (by omega) fun b _ _ => ?_
      rw [show x + (y - x + 1) = y + 1 by omega]
      exact_mod_cast Order.add_one_le_of_lt (a1 b)

private lemma live_transfer (H : ∀ ρ : B → ℕ, (∀ b, ρ b ≤ K) → (Wins μ T ρ ↔ Wins μ' T' ρ))
    (ht : t ∈ liveIn K μ T) (hs : s ∈ liveOut K μ T) :
    t ∈ liveIn K μ' T' ∧ s ∈ liveOut K μ' T' ∧ μ' t + μ s ≤ μ t + μ' s := by
  obtain ⟨⟨ρ, h1, h2, h3, h4, h5⟩, ρ', k1, k2, k3, k4⟩ := exists_critical ht hs
  have up : ∀ {ρ : B → ℕ} {b}, (∀ b, ρ b ≤ K) → ρ b < K → ∀ b', Function.update ρ b (ρ b + 1) b' ≤ K := by
    intro ρ b h h' b'
    rw [Function.update_apply]; split_ifs <;> [omega; exact h b']
  obtain ⟨a, a'⟩ := liveIn_of_drop h1 h2 ((H _ h1).1 h3) (mt (H _ (up h1 h2)).2 h4)
  refine ⟨a, liveOut_of_gain k1 k2 (mt (H _ k1).2 k3) ((H _ (up k1 k2)).1 k4), ?_⟩
  have := a' s; have := ht.2.1 t ht.1; have := hs.2 s; have := a.2.1 t a.1
  eomega [μ t, μ s, μ' t, μ' s]

omit [DecidableEq B] in
private lemma live_nonempty (hρ : ∀ b, ρ b ≤ K) (hρ' : ∀ b, ρ' b ≤ K) (h : Wins μ T ρ) (h' : ¬ Wins μ T ρ') :
    (liveIn K μ T).Nonempty ∧ (liveOut K μ T).Nonempty := by
  have hK : 0 < K := by
    by_contra hK
    exact h' ((funext fun b => by have := hρ b; have := hρ' b; omega : ρ = ρ') ▸ h)
  obtain ⟨b, hb, hf, hm⟩ := h
  obtain ⟨t, ht, htm⟩ := exists_least μ ⟨b, hb⟩
  have hbt := htm b hb
  have htf : μ t < ⊤ := by eomega [μ t, μ b]
  obtain ⟨u, hu, hut, -⟩ := exists_undercut h' ht htf
  obtain ⟨s, hs, hsm⟩ := exists_least μ (P := Tᶜ) ⟨u, hu⟩
  have hsu := hsm u hu
  have ht' := hρ' t
  refine ⟨⟨t, ht, fun x hx => ?_, fun x _ => ?_⟩, ⟨s, hs, fun x => ?_⟩⟩
  · have := htm x hx; eomega [μ t, μ x]
  · have := hm x; have := hρ x; eomega [μ t, μ x, μ b]
  · by_cases hx : x ∈ T
    · have := htm x hx; eomega [μ t, μ x, μ s, μ u]
    · have := hsm x hx; eomega [μ t, μ x, μ s, μ u]

omit [DecidableEq B] in
private lemma wins_of_live (hρ : ∀ b, ρ b ≤ K) (hI : (liveIn K μ T).Nonempty)
    (h1 : liveIn K μ T = liveIn K μ' T') (h2 : liveOut K μ T = liveOut K μ' T')
    (h3 : ∀ t ∈ liveIn K μ T, ∀ s ∈ liveOut K μ T, μ t + μ' s = μ' t + μ s) (h : Wins μ T ρ) :
    Wins μ' T' ρ := by
  have hK : 0 < K := by
    obtain ⟨t, ht⟩ := hI
    have := ht.2.1 t ht.1; eomega [μ t]
  obtain ⟨b, hb, hf, hm⟩ := h
  obtain ⟨t, ht, htm⟩ : ∃ t ∈ liveIn K μ T, ∀ b', μ t + ρ t ≤ μ b' + ρ b' := by
    by_cases hbl : ∀ x ∈ T, μ b < μ x + K
    · refine ⟨b, ⟨hb, hbl, fun x _ => ?_⟩, hm⟩
      have := hm x; have := hρ x; eomega [μ b, μ x]
    · push Not at hbl
      obtain ⟨x, hx, hxb⟩ := hbl
      obtain ⟨t, ht, htm⟩ := exists_least μ ⟨b, hb⟩
      have h1 := htm x hx
      have h2 := hρ t
      refine ⟨t, ⟨ht, fun y hy => ?_, fun y _ => ?_⟩, fun y => ?_⟩
      · have := htm y hy; eomega [μ t, μ y, μ b, μ x]
      · have := hm y; have := hρ y; eomega [μ t, μ y, μ b, μ x]
      · have := hm y; eomega [μ t, μ y, μ b, μ x]
  have ht' := h1 ▸ ht
  by_contra hn
  have htf := (ht'.2.1 t ht'.1).trans_le le_top
  obtain ⟨u, hu, hut, hum⟩ := exists_undercut hn ht'.1 htf
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ liveOut K μ' T', μ' s + ρ s < μ' t + ρ t := by
    by_cases hul : ∀ x, μ' u < μ' x + K
    · exact ⟨u, ⟨hu, hul⟩, hut⟩
    · push Not at hul
      obtain ⟨x, hx⟩ := hul
      obtain ⟨s, -, hsm⟩ := exists_least μ' ⟨x, mem_univ x⟩
      have h1 := hsm x trivial
      have h2 := hρ s
      refine ⟨s, ⟨fun hsT => hn ⟨s, hsT, ?_, fun y => ?_⟩, fun y => ?_⟩, ?_⟩
      · eomega [μ' s, μ' x, μ' u, μ' t]
      · have := hum y; eomega [μ' s, μ' x, μ' u, μ' t, μ' y]
      · have := hsm y trivial; eomega [μ' s, μ' x, μ' u, μ' t, μ' y]
      · eomega [μ' s, μ' x, μ' u, μ' t]
  have hs' := h2 ▸ hs
  have e1 := h3 t ht s hs'
  have e2 := htm s
  have e3 := hs'.2 t
  have e4 := ht.2.1 t ht.1
  eomega [μ t, μ s, μ' t, μ' s]

end Wins

private lemma mem_field_iff_wins {q : Q} (ρ : B → ℕ) :
    q ∈ field c (finPen ρ) ↔ Wins (m c) {b | q ∈ S c b} ρ := by
  rw [mem_field_iff]
  exact ⟨fun ⟨b, h, hq⟩ => ⟨b, hq, h⟩, fun ⟨b, hq, h⟩ => ⟨b, h, hq⟩⟩

theorem field_fin_le_iff_sameRecordUpTo (K : ℕ) (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ, (∀ b, ρ b ≤ K) → field c (finPen ρ) = field c' (finPen ρ)) ↔ SameRecordUpTo K c c' := by
  classical
  have h0 : (0 : B → ℕ∞) = finPen 0 := by ext; simp [finPen]
  simp only [SameRecordUpTo, h0, mem_field_iff_wins]
  constructor
  · intro H q
    have H' : ∀ ρ : B → ℕ, (∀ b, ρ b ≤ K) → (Wins (m c) {b | q ∈ S c b} ρ ↔ Wins (m c') {b | q ∈ S c' b} ρ) :=
      fun ρ hρ => by simp only [← mem_field_iff_wins, H ρ hρ]
    refine ⟨H' 0 (by simp), fun hne => ?_⟩
    have hn : (liveIn K (m c) {b | q ∈ S c b}).Nonempty ∧ (liveOut K (m c) {b | q ∈ S c b}).Nonempty := by
      rcases hne with h | ⟨⟨t, ht⟩, s, hs⟩
      · exact h
      · obtain ⟨a, b, -⟩ := live_transfer (fun ρ hρ => (H' ρ hρ).symm) ht hs
        exact ⟨⟨t, a⟩, s, b⟩
    obtain ⟨⟨t, ht⟩, s, hs⟩ := hn
    obtain ⟨ht', hs', -⟩ := live_transfer H' ht hs
    refine ⟨Subset.antisymm (fun x hx => (live_transfer H' hx hs).1)
      fun x hx => (live_transfer (fun ρ hρ => (H' ρ hρ).symm) hx hs').1,
      Subset.antisymm (fun x hx => (live_transfer H' ht hx).2.1)
      fun x hx => (live_transfer (fun ρ hρ => (H' ρ hρ).symm) ht' hx).2.1, fun x hx y hy => ?_⟩
    obtain ⟨a, b, e⟩ := live_transfer H' hx hy
    exact le_antisymm (live_transfer (fun ρ hρ => (H' ρ hρ).symm) a b).2.2 e
  · intro H ρ hρ
    ext q
    rw [mem_field_iff_wins, mem_field_iff_wins]
    obtain ⟨h0, h⟩ := H q
    by_cases hne : (liveIn K (m c) {b | q ∈ S c b}).Nonempty ∧ (liveOut K (m c) {b | q ∈ S c b}).Nonempty ∨
      (liveIn K (m c') {b | q ∈ S c' b}).Nonempty ∧ (liveOut K (m c') {b | q ∈ S c' b}).Nonempty
    · obtain ⟨h1, h2, h3⟩ := h hne
      have hI : (liveIn K (m c) {b | q ∈ S c b}).Nonempty := hne.elim And.left fun h => h1 ▸ h.1
      exact ⟨wins_of_live hρ hI h1 h2 h3, wins_of_live hρ (h1 ▸ hI) h1.symm h2.symm
        fun t ht s hs => (h3 t (h1 ▸ ht) s (h2 ▸ hs)).symm⟩
    · rw [not_or] at hne
      have const {μ : B → ℕ∞} {T : Set B} (hn : ¬ ((liveIn K μ T).Nonempty ∧ (liveOut K μ T).Nonempty)) :
          Wins μ T ρ ↔ Wins μ T 0 :=
        ⟨fun h => by_contra fun h' => hn (live_nonempty hρ (by simp) h h'),
          fun h => by_contra fun h' => hn (live_nonempty (by simp) hρ h h')⟩
      rw [const hne.1, const hne.2, h0]

theorem separates_of_raise {ρ σ : B → ℕ∞} {q : Q} {b₁ b₂ : B} (h : ∀ b, ρ b ≤ σ b) (h₁ : σ b₁ = ρ b₁)
    (h₂ : σ b₂ = ρ b₂) (hb₁ : b₁ ∈ RankedRuns.Field.Best (m c + ρ)) (hq : q ∈ S c b₁)
    (hb₂ : ∀ b, m c' b₂ + ρ b₂ ≤ m c' b + ρ b) (hq' : q ∉ field c' ρ) : q ∈ field c σ ∧ q ∉ field c' σ := by
  refine ⟨S_subset_field (by rw [h₁]; exact hb₁.1) (fun b => ?_) hq, fun hσ => hq' ?_⟩
  · rw [h₁]; exact (hb₁.2 b).trans (add_le_add le_rfl (h b))
  · obtain ⟨b, ⟨hf, hm⟩, hqb⟩ := mem_field_iff.1 hσ
    have hle : m c' b + ρ b ≤ m c' b + σ b := add_le_add le_rfl (h b)
    refine mem_field_iff.2 ⟨b, ⟨hle.trans_lt hf, fun x => hle.trans ((hm b₂).trans ?_)⟩, hqb⟩
    change m c' b₂ + σ b₂ ≤ _
    rw [h₂]; exact hb₂ x

theorem field_fin_le_iff_twoValue (K : ℕ) (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ, (∀ b, ρ b ≤ K) → field c (finPen ρ) = field c' (finPen ρ)) ↔
      ∀ b₁ b₂, ∀ x ≤ K, field c (finPen (prF b₁ b₂ 0 x K)) = field c' (finPen (prF b₁ b₂ 0 x K)) := by
  refine ⟨fun h b₁ b₂ x hx => h _ (prF_le (Nat.zero_le K) hx le_rfl), fun h ρ hρ => ?_⟩
  -- subtract the smaller of the two penalties and charge every other value `K`
  have low : ∀ b₁ b₂, ρ b₁ ≤ ρ b₂ → ∃ σ : B → ℕ∞, (∀ b, finPen ρ b ≤ σ b) ∧ σ b₁ = finPen ρ b₁ ∧
      σ b₂ = finPen ρ b₂ ∧ field c σ = field c' σ := by
    intro b₁ b₂ hle
    refine ⟨fun b => finPen (prF b₁ b₂ 0 (ρ b₂ - ρ b₁) K) b + (ρ b₁ : ℕ), fun b => ?_, ?_, ?_, ?_⟩
    · have := hρ b
      simp only [finPen, prF]; norm_cast; split_ifs with h h' <;> [subst h; subst h'; skip] <;> omega
    · simp [finPen, prF]
    · simp only [finPen, prF]; norm_cast; split_ifs <;> simp_all
    · rw [field_shift _ fun _ => rfl, field_shift _ fun _ => rfl]
      exact h _ _ _ ((Nat.sub_le _ _).trans (hρ _))
  have pair : ∀ b₁ b₂, ∃ σ : B → ℕ∞, (∀ b, finPen ρ b ≤ σ b) ∧ σ b₁ = finPen ρ b₁ ∧ σ b₂ = finPen ρ b₂ ∧
      field c σ = field c' σ := fun b₁ b₂ => (le_total (ρ b₁) (ρ b₂)).elim (low b₁ b₂) fun hle =>
    let ⟨σ, h0, h1, h2, h3⟩ := low b₂ b₁ hle; ⟨σ, h0, h2, h1, h3⟩
  have key : ∀ d d' : Q → B → ℕ∞, (∀ b₁ b₂, ∃ σ : B → ℕ∞, (∀ b, finPen ρ b ≤ σ b) ∧ σ b₁ = finPen ρ b₁ ∧
      σ b₂ = finPen ρ b₂ ∧ field d σ = field d' σ) → field d (finPen ρ) ⊆ field d' (finPen ρ) := by
    intro d d' h q hq
    by_contra hq'
    obtain ⟨b₁, hb₁, hS⟩ := mem_field_iff.1 hq
    obtain ⟨b₂, -, hb₂⟩ := exists_least (m d' + finPen ρ) ⟨b₁, mem_univ b₁⟩
    obtain ⟨σ, h0, h1, h2, h3⟩ := h b₁ b₂
    obtain ⟨k1, k2⟩ := separates_of_raise h0 h1 h2 hb₁ hS (fun b => hb₂ b trivial) hq'
    exact k2 (h3 ▸ k1)
  exact (key c c' pair).antisymm (key c' c fun b₁ b₂ =>
    let ⟨σ, h0, h1, h2, h3⟩ := pair b₁ b₂; ⟨σ, h0, h1, h2, h3.symm⟩)

private lemma exists_normal {D : ℕ} (hc : SpreadLe D c) :
    ∃ d : Q → B → ℕ∞, (∀ ρ, field d ρ = field c ρ) ∧ ∀ b, (m d b).toNat ≤ D := by
  by_cases hex : ∃ b, Feas c b
  · obtain ⟨t, ht, hmin⟩ := exists_least (m c) (P := {b | Feas c b}) hex
    replace ht : Feas c t := ht
    have hn := m_eq_toNat ht
    set n := (m c t).toNat
    have hd : ∀ q b, c q b = c q b - n + n := fun q b => by
      refine (tsub_add_cancel_of_le ?_).symm
      by_cases hb : Feas c b
      · exact hn ▸ (hmin b hb).trans (m_le c q b)
      · rw [not_lt_top_iff.1 fun h => hb ⟨q, h⟩]; exact le_top
    refine ⟨fun q b => c q b - n, fun ρ => ?_, fun b => ?_⟩
    · conv_rhs => rw [show c = fun q b => c q b - n + n from funext₂ hd]
      simp only [field, add_right_comm _ (n : ℕ∞), ENat.add_lt_top, ENat.natCast_lt_top, and_true,
        ENat.add_le_add_iff_right (ENat.natCast_ne_top n)]
    · by_cases hb : Feas c b
      · obtain ⟨q, hq⟩ := exists_eq_m hb
        have h1 := m_le (fun q b => c q b - n) q b
        have h2 := hc b t hb ht
        simp only [hq] at h1
        rw [m_eq_toNat hb, ← ENat.natCast_sub] at h1
        have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
        rw [ENat.toNat_natCast] at this
        omega
      · have : m (fun q b => c q b - (n : ℕ∞)) b = ⊤ := iInf_eq_top.2 fun q => by
          simp [not_lt_top_iff.1 fun h => hb ⟨q, h⟩]
        simp [this]
  · refine ⟨c, fun _ => rfl, fun b => ?_⟩
    rw [not_lt_top_iff.1 fun h => hex ⟨b, feas_iff.2 h⟩]; simp

theorem field_fin_spread_iff_sameRecordFin (D : ℕ) (hc : SpreadLe D c) (hc' : SpreadLe D c') :
    (∀ ρ : B → ℕ, (∀ b, ρ b ≤ D + 1) → field c (finPen ρ) = field c' (finPen ρ)) ↔ SameRecordFin c c' := by
  refine ⟨fun h => ?_, fun h ρ _ => field_eq_of_sameRecordFin h ρ⟩
  obtain ⟨d, hd, hD⟩ := exists_normal hc
  obtain ⟨d', hd', hD'⟩ := exists_normal hc'
  have : SameRecordFin d d' := sameRecordFin_of_localAgree fun b₁ b₂ =>
    ⟨D, hD b₁, hD b₂, hD' b₁, hD' b₂, fun ρ hρ => by rw [hd, hd', h ρ hρ]⟩
  exact (field_fin_eq_iff c c').1 fun ρ => by rw [← hd, ← hd', field_eq_of_sameRecordFin this]

end Cascade.RankedRuns.PenalizedField
