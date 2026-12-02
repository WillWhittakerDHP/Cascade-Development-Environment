import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ASIDyn.Dynamics16.Math.Duration — how much of a time window a set of times occupies

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics16 construction.  Real time (Mathlib `ℝ`, pinned).  No measure theory is imported.

## The object

`Dur S s e d` says: **the set of times `S` occupies total time `d` of the window `[s, e]`**, certified by
finitely many consecutive pieces of the window, on the open interior of each of which `S` holds throughout
(`Dur.full`, contributing the piece's length) or nowhere (`Dur.empty`, contributing `0`); consecutive pieces
share an endpoint (`Dur.cat`).  It is the interval-sum (elementary, Jordan) formulation of the length of `S` in
`[s, e]`.

**The class it applies to** (`dur_iff_ivUnion`, proved).  `S` has a certificate on `[s, e]` with value `d` if
and only if, inside the open window and off finitely many instants, `S` is a union of closed intervals laid in
order inside `[s, e]` (`IvChain`) whose lengths sum to `d` (`ivLen`).  Nothing in this file assumes that an arbitrary
set, or the time set of an arbitrary predicate, is of that kind: every result that produces a `Dur` takes the
pieces, or a law that yields them, as an argument.  A set that switches infinitely often in the window has no
certificate here.

**Not proved: the bridge to Lebesgue measure.**  No measure theory is imported, so this file does not prove that
`d` is `volume (S ∩ [s, e])`.  On the class above that equality is the elementary length of a finite union of
intervals; it is not checked here.

**Correspondence with the set.**  `Dur` is a property of the set, not of a chosen decomposition:

* `Dur.unique`: two certificates for the same set and window give the same number.
* `Dur.congr`: only the membership of the open window `(s, e)` is read; the values at `s` and `e`, and outside
  the window, do not matter.
* `Dur.modify_list`: changing the set at finitely many instants does not change its duration.  A condition that
  holds only at instants (`Dur.of_finite`) occupies time `0`.
* `Dur.Icc`: an interval `[u, v]` inside the window occupies `v − u`; `dur_ivUnion`: a chain of intervals occupies
  the sum of their lengths; `Dur.exists_ivUnion`: every certificate is such a chain up to finitely many
  instants.

## The laws

* `Dur.nonneg`, `Dur.le_span`: `0 ≤ d ≤ e − s`.  `Dur.le`: a certificate needs `s ≤ e`.  `Dur.point`,
  `Dur.eq_zero_of_point`: a window of zero span has duration `0`, whatever the set.
* `Dur.cat` (additivity on concatenation of windows) and `Dur.split` (invariance under an internal cut: any cut
  point splits a certificate into two whose values add up).  `Dur.split_eq`: with uniqueness, the duration of the
  whole is the sum of the durations of the parts at every cut.
* `Dur.mono`: a subset occupies at most as much time.
* `Dur.eq_span_of_full`, `Dur.eq_zero_of_empty`: held throughout the open window gives the whole span; held
  nowhere gives `0`.  `Dur.exists_mem_of_pos`: positive duration needs an interior instant of `S`.
* `Dur.compl`: the complement occupies the rest of the span.
* `AtLeast S s e τ`: some certified part of `S` occupies at least `τ` (inner Jordan content, defined for every
  set); `Dur.atLeast_iff`: for a certified set it is `τ ≤ d`.  On a set with no certificate it can answer below
  the Lebesgue length: `irr_not_atLeast` (the irrationals of `(0, 1)`, every `τ > 0`).
* `dur`: the number itself, `0` when there is no certificate (`dur_eq`).  A `dur` of `0` does not distinguish
  "certified `0`" from "no certificate"; read it only with a certificate.

**A total is not a longest run.**  `Dur` adds the lengths of all the pieces; it says nothing about the longest
uninterrupted piece.  `Interp/Furnace.lean` has two separated firings whose total exceeds every interval inside
the firing set.
-/

set_option autoImplicit false

namespace ASIMath.Duration

open Set

/-- **`S` occupies total time `d` of the window `[s, e]`.**  A finite chain of pieces sharing endpoints; on the
open interior of each piece `S` holds throughout (contributing its length) or nowhere (contributing `0`). -/
inductive Dur (S : Set ℝ) : ℝ → ℝ → ℝ → Prop
  | full {s e : ℝ} (hse : s ≤ e) (h : ∀ t, s < t → t < e → t ∈ S) : Dur S s e (e - s)
  | empty {s e : ℝ} (hse : s ≤ e) (h : ∀ t, s < t → t < e → t ∉ S) : Dur S s e 0
  | cat {s m e d₁ d₂ : ℝ} : Dur S s m d₁ → Dur S m e d₂ → Dur S s e (d₁ + d₂)

namespace Dur

variable {S S' : Set ℝ} {s e d d' : ℝ}

/-- Rewriting the value of a certificate. -/
theorem of_eq (h : Dur S s e d) (hd : d = d') : Dur S s e d' := hd ▸ h

/-- A certificate is for a window with `s ≤ e`. -/
theorem le (h : Dur S s e d) : s ≤ e := by
  induction h with
  | full hse _ => exact hse
  | empty hse _ => exact hse
  | cat _ _ ih₁ ih₂ => exact le_trans ih₁ ih₂

/-- **Nonnegative.** -/
theorem nonneg (h : Dur S s e d) : 0 ≤ d := by
  induction h with
  | full hse _ => linarith
  | empty _ _ => exact le_refl 0
  | cat _ _ ih₁ ih₂ => linarith

/-- **Bounded by the elapsed span.** -/
theorem le_span (h : Dur S s e d) : d ≤ e - s := by
  induction h with
  | full _ _ => exact le_refl _
  | empty hse _ => linarith
  | cat _ _ ih₁ ih₂ => linarith

/-- A window of zero span has a certificate, of value `0`. -/
theorem point (S : Set ℝ) (s : ℝ) : Dur S s s 0 :=
  empty (le_refl s) fun _ h₁ h₂ => absurd (lt_trans h₁ h₂) (lt_irrefl s)

/-- **A window of zero span occupies `0`**, whatever the set. -/
theorem eq_zero_of_point (h : Dur S s s d) : d = 0 :=
  le_antisymm (by linarith [h.le_span]) h.nonneg

/-- An interior instant of a window of positive span. -/
theorem exists_between {s e : ℝ} (h : s < e) : ∃ t, s < t ∧ t < e :=
  ⟨(s + e) / 2, by linarith, by linarith⟩

/-- **Held nowhere in the open window gives `0`.** -/
theorem eq_zero_of_empty (h : Dur S s e d) : (∀ t, s < t → t < e → t ∉ S) → d = 0 := by
  induction h with
  | @full s e hse hS =>
    intro hn
    rcases lt_or_eq_of_le hse with hlt | heq
    · obtain ⟨t, h1, h2⟩ := exists_between hlt
      exact absurd (hS t h1 h2) (hn t h1 h2)
    · rw [heq]; ring
  | empty _ _ => intro _; rfl
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro hn
    have hsm := h₁.le
    have hme := h₂.le
    rw [ih₁ fun t a b => hn t a (lt_of_lt_of_le b hme), ih₂ fun t a b => hn t (lt_of_le_of_lt hsm a) b]
    ring

/-- **Held throughout the open window gives the whole span.** -/
theorem eq_span_of_full (h : Dur S s e d) : (∀ t, s < t → t < e → t ∈ S) → d = e - s := by
  induction h with
  | full _ _ => intro _; rfl
  | @empty s e hse hS =>
    intro hf
    rcases lt_or_eq_of_le hse with hlt | heq
    · obtain ⟨t, h1, h2⟩ := exists_between hlt
      exact absurd (hf t h1 h2) (hS t h1 h2)
    · rw [heq]; ring
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro hf
    have hsm := h₁.le
    have hme := h₂.le
    rw [ih₁ fun t a b => hf t a (lt_of_lt_of_le b hme), ih₂ fun t a b => hf t (lt_of_le_of_lt hsm a) b]
    ring

/-- **Invariance under an internal cut.**  A certificate for `[s, e]` splits at every `m ∈ [s, e]` into
certificates for `[s, m]` and `[m, e]` whose values add up to the whole. -/
theorem split (h : Dur S s e d) :
    ∀ m, s ≤ m → m ≤ e → ∃ d₁ d₂, Dur S s m d₁ ∧ Dur S m e d₂ ∧ d = d₁ + d₂ := by
  induction h with
  | @full s e hse hS =>
    intro m h1 h2
    refine ⟨m - s, e - m, full h1 fun t a b => hS t a (lt_of_lt_of_le b h2),
      full h2 fun t a b => hS t (lt_of_le_of_lt h1 a) b, by ring⟩
  | @empty s e hse hS =>
    intro m h1 h2
    exact ⟨0, 0, empty h1 fun t a b => hS t a (lt_of_lt_of_le b h2),
      empty h2 fun t a b => hS t (lt_of_le_of_lt h1 a) b, by ring⟩
  | @cat s m' e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro m h1 h2
    rcases le_total m m' with hm | hm
    · obtain ⟨a, b, ha, hb, hab⟩ := ih₁ m h1 hm
      exact ⟨a, b + d₂, ha, cat hb h₂, by rw [hab]; ring⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := ih₂ m hm h2
      exact ⟨d₁ + a, b, cat h₁ ha, hb, by rw [hab]; ring⟩

/-- **Monotone.**  If inside the open window every instant of `S'` is an instant of `S`, then `S'` occupies at
most as much time as `S`. -/
theorem mono (h : Dur S s e d) :
    ∀ {d' : ℝ}, Dur S' s e d' → (∀ t, s < t → t < e → t ∈ S' → t ∈ S) → d' ≤ d := by
  induction h with
  | full _ _ => intro d' h' _; exact h'.le_span
  | @empty s e _ hS =>
    intro d' h' hsub
    rw [h'.eq_zero_of_empty fun t a b ht => hS t a b (hsub t a b ht)]
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro d' h' hsub
    have hsm := h₁.le
    have hme := h₂.le
    obtain ⟨a, b, ha, hb, hab⟩ := h'.split m hsm hme
    have i₁ := ih₁ ha fun t x y ht => hsub t x (lt_of_lt_of_le y hme) ht
    have i₂ := ih₂ hb fun t x y ht => hsub t (lt_of_le_of_lt hsm x) y ht
    rw [hab]
    linarith

/-- **The duration of a set in a window is unique.** -/
theorem unique (h : Dur S s e d) (h' : Dur S s e d') : d = d' :=
  le_antisymm (h'.mono h fun _ _ _ ht => ht) (h.mono h' fun _ _ _ ht => ht)

/-- With uniqueness: at every cut the duration of the whole is the sum of the durations of the parts. -/
theorem split_eq {m d₁ d₂ : ℝ} (h : Dur S s e d) (h₁ : Dur S s m d₁) (h₂ : Dur S m e d₂) : d = d₁ + d₂ :=
  h.unique (cat h₁ h₂)

/-- **Only the open window is read.** -/
theorem congr (h : Dur S s e d) : (∀ t, s < t → t < e → (t ∈ S ↔ t ∈ S')) → Dur S' s e d := by
  induction h with
  | full hse hS => intro hc; exact full hse fun t a b => (hc t a b).1 (hS t a b)
  | empty hse hS => intro hc; exact empty hse fun t a b ht => hS t a b ((hc t a b).2 ht)
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro hc
    have hsm := h₁.le
    have hme := h₂.le
    exact cat (ih₁ fun t a b => hc t a (lt_of_lt_of_le b hme)) (ih₂ fun t a b => hc t (lt_of_le_of_lt hsm a) b)

/-- Changing the set at one instant does not change its duration. -/
theorem modify_point (p : ℝ) (h : Dur S s e d) :
    (∀ t, s < t → t < e → t ≠ p → (t ∈ S ↔ t ∈ S')) → Dur S' s e d := by
  induction h with
  | @full s e hse hS =>
    intro hc
    by_cases hp : s < p ∧ p < e
    · have h₁ : Dur S' s p (p - s) := full (le_of_lt hp.1) fun t a b => (hc t a (lt_trans b hp.2) (ne_of_lt b)).1
          (hS t a (lt_trans b hp.2))
      have h₂ : Dur S' p e (e - p) := full (le_of_lt hp.2) fun t a b =>
        (hc t (lt_trans hp.1 a) b (ne_of_gt a)).1 (hS t (lt_trans hp.1 a) b)
      exact (cat h₁ h₂).of_eq (by ring)
    · exact full hse fun t a b => (hc t a b fun e' => hp ⟨e' ▸ a, e' ▸ b⟩).1 (hS t a b)
  | @empty s e hse hS =>
    intro hc
    by_cases hp : s < p ∧ p < e
    · have h₁ : Dur S' s p 0 := empty (le_of_lt hp.1) fun t a b ht =>
        hS t a (lt_trans b hp.2) ((hc t a (lt_trans b hp.2) (ne_of_lt b)).2 ht)
      have h₂ : Dur S' p e 0 := empty (le_of_lt hp.2) fun t a b ht =>
        hS t (lt_trans hp.1 a) b ((hc t (lt_trans hp.1 a) b (ne_of_gt a)).2 ht)
      exact (cat h₁ h₂).of_eq (by ring)
    · exact empty hse fun t a b ht => hS t a b ((hc t a b fun e' => hp ⟨e' ▸ a, e' ▸ b⟩).2 ht)
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro hc
    have hsm := h₁.le
    have hme := h₂.le
    exact cat (ih₁ fun t a b => hc t a (lt_of_lt_of_le b hme))
      (ih₂ fun t a b => hc t (lt_of_le_of_lt hsm a) b)

/-- **Changing the set at finitely many instants does not change its duration.** -/
theorem modify_list (l : List ℝ) :
    ∀ {S S' : Set ℝ} {d : ℝ}, Dur S s e d → (∀ t, s < t → t < e → t ∉ l → (t ∈ S ↔ t ∈ S')) → Dur S' s e d := by
  induction l with
  | nil => intro S S' d h hc; exact h.congr fun t a b => hc t a b List.not_mem_nil
  | cons p l ih =>
    intro S S' d h hc
    let S₁ : Set ℝ := {t | (t = p ∧ t ∈ S') ∨ (t ≠ p ∧ t ∈ S)}
    have h₁ : Dur S₁ s e d := h.modify_point p fun t _ _ hne =>
      ⟨fun ht => Or.inr ⟨hne, ht⟩, fun ht => ht.elim (fun h' => absurd h'.1 hne) And.right⟩
    refine ih h₁ fun t a b hl => ?_
    by_cases hp : t = p
    · exact ⟨fun ht => ht.elim And.right fun h' => absurd hp h'.1, fun ht => Or.inl ⟨hp, ht⟩⟩
    · have hnl : t ∉ p :: l := fun hm => (List.mem_cons.1 hm).elim hp hl
      exact ⟨fun ht => ht.elim (fun h' => absurd h'.1 hp) fun h' => (hc t a b hnl).1 h'.2,
        fun ht => Or.inr ⟨hp, (hc t a b hnl).2 ht⟩⟩

/-- **A condition that holds only at finitely many instants occupies `0`.** -/
theorem of_finite (l : List ℝ) (hse : s ≤ e) (hS : ∀ t, s < t → t < e → t ∈ S → t ∈ l) : Dur S s e 0 :=
  (empty (S := (∅ : Set ℝ)) hse fun _ _ _ h => h).modify_list l fun t a b hl =>
    ⟨fun h => h.elim, fun h => absurd (hS t a b h) hl⟩

/-- Finitely many instants occupy `0` in every certificate. -/
theorem eq_zero_of_finite (l : List ℝ) (h : Dur S s e d) (hS : ∀ t, s < t → t < e → t ∈ S → t ∈ l) : d = 0 :=
  h.unique (of_finite l h.le hS)

/-- **Positive duration needs an interior instant of the set.** -/
theorem exists_mem_of_pos (h : Dur S s e d) (hd : 0 < d) : ∃ t, s < t ∧ t < e ∧ t ∈ S := by
  by_contra hn
  have := h.eq_zero_of_empty fun t a b ht => hn ⟨t, a, b, ht⟩
  linarith

/-- **An interval inside the window occupies its length.** -/
theorem Icc {u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) (hve : v ≤ e) : Dur (Set.Icc u v) s e (v - u) :=
  (cat (empty (S := Set.Icc u v) hsu fun _ _ b h => absurd h.1 (not_le.2 b))
    (cat (full (S := Set.Icc u v) huv fun _ a b => ⟨le_of_lt a, le_of_lt b⟩)
      (empty (S := Set.Icc u v) hve fun _ a _ h => absurd h.2 (not_le.2 a)))).of_eq
    (by ring)

/-- **The complement occupies the rest of the span.** -/
theorem compl (h : Dur S s e d) : Dur Sᶜ s e (e - s - d) := by
  induction h with
  | full hse hS => exact (empty (S := Sᶜ) hse fun t a b ht => ht (hS t a b)).of_eq (by ring)
  | empty hse hS => exact (full (S := Sᶜ) hse fun t a b => hS t a b).of_eq (by ring)
  | cat h₁ h₂ ih₁ ih₂ => exact (cat ih₁ ih₂).of_eq (by ring)

end Dur

/-- **At least `τ` of the window is in `S`**: some part of `S` with a certificate occupies at least `τ`.  Defined
for every set, with or without a certificate of its own; for a set with one it is the inequality on its duration
(`Dur.atLeast_iff`).  On a set with no certificate a "no" means only that no certified part reaches `τ`; it can be
below the Lebesgue length (`irr_not_atLeast`). -/
def AtLeast (S : Set ℝ) (s e τ : ℝ) : Prop :=
  ∃ S' d, (∀ t, s < t → t < e → t ∈ S' → t ∈ S) ∧ Dur S' s e d ∧ τ ≤ d

theorem Dur.atLeast_iff {S : Set ℝ} {s e d τ : ℝ} (h : Dur S s e d) : AtLeast S s e τ ↔ τ ≤ d :=
  ⟨fun ⟨_, _, hsub, h', hτ⟩ => le_trans hτ (h.mono h' hsub), fun hτ => ⟨S, d, fun _ _ _ ht => ht, h, hτ⟩⟩

/-- A lower bound from a certified part. -/
theorem AtLeast.of_sub {S S' : Set ℝ} {s e d τ : ℝ} (h' : Dur S' s e d) (hsub : ∀ t, s < t → t < e → t ∈ S' → t ∈ S)
    (hτ : τ ≤ d) : AtLeast S s e τ :=
  ⟨S', d, hsub, h', hτ⟩

/-! ## The class: finite unions of intervals, up to finitely many instants -/

/-- **Closed intervals laid in order inside `[s, e]`**: `s ≤ u₁ ≤ v₁ ≤ u₂ ≤ … ≤ vₙ ≤ e`.  Adjacent intervals may
touch. -/
def IvChain : ℝ → List (ℝ × ℝ) → ℝ → Prop
  | s, [], e => s ≤ e
  | s, (u, v) :: L, e => s ≤ u ∧ u ≤ v ∧ IvChain v L e

/-- The union of a list of closed intervals. -/
def ivUnion (L : List (ℝ × ℝ)) : Set ℝ := {t | ∃ p ∈ L, p.1 ≤ t ∧ t ≤ p.2}

/-- The sum of the lengths of a list of intervals. -/
def ivLen (L : List (ℝ × ℝ)) : ℝ := (L.map fun p => p.2 - p.1).sum

theorem IvChain.le : ∀ {s e : ℝ} {L : List (ℝ × ℝ)}, IvChain s L e → s ≤ e
  | _, _, [], h => h
  | _, _, (_, _) :: _, h => le_trans h.1 (le_trans h.2.1 (IvChain.le h.2.2))

/-- Every interval of a chain lies inside its window. -/
theorem IvChain.bounds : ∀ {s e : ℝ} {L : List (ℝ × ℝ)}, IvChain s L e → ∀ p ∈ L, s ≤ p.1 ∧ p.2 ≤ e
  | _, _, [], _, _, hp => absurd hp List.not_mem_nil
  | _, _, (u, v) :: L, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨h.1, le_trans (le_refl v) (IvChain.le h.2.2)⟩
    · have := IvChain.bounds h.2.2 p hp
      exact ⟨le_trans h.1 (le_trans h.2.1 this.1), this.2⟩

theorem IvChain.mono_left {s m e : ℝ} {L : List (ℝ × ℝ)} (hsm : s ≤ m) (h : IvChain m L e) : IvChain s L e := by
  cases L with
  | nil => exact le_trans hsm h
  | cons p L => obtain ⟨u, v⟩ := p; exact ⟨le_trans hsm h.1, h.2.1, h.2.2⟩

theorem IvChain.append : ∀ {s m e : ℝ} {L₁ L₂ : List (ℝ × ℝ)}, IvChain s L₁ m → IvChain m L₂ e → IvChain s (L₁ ++ L₂) e
  | _, _, _, [], _, h₁, h₂ => IvChain.mono_left h₁ h₂
  | _, _, _, (_, _) :: _, _, h₁, h₂ => ⟨h₁.1, h₁.2.1, IvChain.append h₁.2.2 h₂⟩

theorem ivLen_append (L₁ L₂ : List (ℝ × ℝ)) : ivLen (L₁ ++ L₂) = ivLen L₁ + ivLen L₂ := by
  simp [ivLen, List.map_append, List.sum_append]

theorem mem_ivUnion_append {L₁ L₂ : List (ℝ × ℝ)} {t : ℝ} : t ∈ ivUnion (L₁ ++ L₂) ↔ t ∈ ivUnion L₁ ∨ t ∈ ivUnion L₂ := by
  constructor
  · rintro ⟨p, hp, h⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, List.mem_append.2 (Or.inl hp), h⟩
    · exact ⟨p, List.mem_append.2 (Or.inr hp), h⟩

/-- **A chain of intervals occupies the sum of their lengths.** -/
theorem dur_ivUnion : ∀ {s e : ℝ} {L : List (ℝ × ℝ)}, IvChain s L e → Dur (ivUnion L) s e (ivLen L)
  | s, e, [], h => (Dur.empty (S := ivUnion []) h fun _ _ _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil).of_eq (by simp [ivLen])
  | s, e, (u, v) :: L, h => by
    have ih := dur_ivUnion h.2.2
    have hb := IvChain.bounds h.2.2
    have p₁ : Dur (ivUnion ((u, v) :: L)) s u 0 := Dur.empty h.1 fun t _ htu ⟨p, hp, h1, _⟩ => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd h1 (not_le.2 htu)
      · linarith [(hb p hp).1, h.2.1]
    have p₂ : Dur (ivUnion ((u, v) :: L)) u v (v - u) := Dur.full h.2.1 fun t h1 h2 =>
      ⟨(u, v), List.mem_cons_self, le_of_lt h1, le_of_lt h2⟩
    have p₃ : Dur (ivUnion ((u, v) :: L)) v e (ivLen L) := ih.congr fun t hvt _ => by
      constructor
      · rintro ⟨p, hp, hpt⟩; exact ⟨p, List.mem_cons_of_mem _ hp, hpt⟩
      · rintro ⟨p, hp, hpt⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact absurd hpt.2 (not_le.2 hvt)
        · exact ⟨p, hp, hpt⟩
    exact (Dur.cat p₁ (Dur.cat p₂ p₃)).of_eq (by simp [ivLen])

/-- **Every certificate is a chain of intervals up to finitely many instants**, with the value its total
length. -/
theorem Dur.exists_ivUnion {S : Set ℝ} {s e d : ℝ} (h : Dur S s e d) :
    ∃ (L : List (ℝ × ℝ)) (F : List ℝ), IvChain s L e ∧
      (∀ t, s < t → t < e → t ∉ F → (t ∈ S ↔ t ∈ ivUnion L)) ∧ d = ivLen L := by
  induction h with
  | @full s e hse hS =>
    refine ⟨[(s, e)], [], ⟨le_refl s, hse, le_refl e⟩, fun t h1 h2 _ =>
      ⟨fun _ => ⟨(s, e), List.mem_cons_self, le_of_lt h1, le_of_lt h2⟩, fun _ => hS t h1 h2⟩, by simp [ivLen]⟩
  | @empty s e hse hS =>
    exact ⟨[], [], hse, fun t h1 h2 _ => ⟨fun ht => absurd ht (hS t h1 h2), fun ⟨_, hp, _⟩ => absurd hp
      List.not_mem_nil⟩, by simp [ivLen]⟩
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨L₁, F₁, c₁, a₁, v₁⟩ := ih₁
    obtain ⟨L₂, F₂, c₂, a₂, v₂⟩ := ih₂
    refine ⟨L₁ ++ L₂, m :: (F₁ ++ F₂), IvChain.append c₁ c₂, fun t h1 h2 hF => ?_, by rw [ivLen_append, v₁, v₂]⟩
    have hm : t ≠ m := fun e' => hF (e' ▸ List.mem_cons_self)
    have hF₁ : t ∉ F₁ := fun hh => hF (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl hh)))
    have hF₂ : t ∉ F₂ := fun hh => hF (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hh)))
    rw [mem_ivUnion_append]
    rcases lt_or_gt_of_ne hm with htm | hmt
    · rw [a₁ t h1 htm hF₁]
      exact ⟨Or.inl, fun hh => hh.elim id fun ⟨p, hp, hpt⟩ =>
        absurd (le_trans (IvChain.bounds c₂ p hp).1 hpt.1) (not_le.2 htm)⟩
    · rw [a₂ t hmt h2 hF₂]
      exact ⟨Or.inr, fun hh => hh.elim (fun ⟨p, hp, hpt⟩ =>
        absurd (le_trans hpt.2 (IvChain.bounds c₁ p hp).2) (not_le.2 hmt)) id⟩

/-- **The class, exactly.**  A set has a certificate on `[s, e]` with value `d` if and only if, inside the open
window and off finitely many instants, it is a chain of closed intervals whose lengths sum to `d`. -/
theorem dur_iff_ivUnion {S : Set ℝ} {s e d : ℝ} :
    Dur S s e d ↔ ∃ (L : List (ℝ × ℝ)) (F : List ℝ), IvChain s L e ∧
      (∀ t, s < t → t < e → t ∉ F → (t ∈ S ↔ t ∈ ivUnion L)) ∧ d = ivLen L :=
  ⟨Dur.exists_ivUnion, fun ⟨_, F, c, a, v⟩ =>
    ((dur_ivUnion c).modify_list F fun t h1 h2 hF => (a t h1 h2 hF).symm).of_eq v.symm⟩

/-- Positive duration contains an open interval of the window.  (Adopted from the separated review,
`REVIEW_DYN16_A`, probe `P01`.) -/
theorem Dur.exists_Ioo {S : Set ℝ} {s e d : ℝ} (h : Dur S s e d) (hd : 0 < d) :
    ∃ u w, s ≤ u ∧ u < w ∧ w ≤ e ∧ ∀ t, u < t → t < w → t ∈ S := by
  induction h with
  | @full s e hse hS => exact ⟨s, e, le_refl _, by linarith, le_refl _, hS⟩
  | empty _ _ => exact absurd hd (lt_irrefl 0)
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    rcases lt_or_ge 0 d₁ with h1 | h1
    · obtain ⟨u, w, a, b, c, hh⟩ := ih₁ h1
      exact ⟨u, w, a, b, le_trans c h₂.le, hh⟩
    · obtain ⟨u, w, a, b, c, hh⟩ := ih₂ (by linarith)
      exact ⟨u, w, le_trans h₁.le a, b, c, hh⟩

/-- The irrational reals. -/
def Irr : Set ℝ := {t | ∀ q : ℚ, (q : ℝ) ≠ t}

/-- **`AtLeast` is an inner bound, not a length.**  The irrationals fill `(0, 1)` up to a countable set, yet no
certified part of them occupies any positive time, so "at least `τ`" is false for every `τ > 0`.  On a set with no certificate
`AtLeast` can therefore answer below the Lebesgue length.  (Adopted from the separated review, `REVIEW_DYN16_A`,
probe `P01`.) -/
theorem irr_not_atLeast {τ : ℝ} (hτ0 : 0 < τ) : ¬ AtLeast Irr 0 1 τ := by
  rintro ⟨S', d, hsub, h', hτ⟩
  obtain ⟨u, w, hu, huw, hw, hh⟩ := Dur.exists_Ioo h' (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huw
  exact hsub q (by linarith) (by linarith) (hh q hq1 hq2) q rfl

/-- **The duration as a number**: the unique value of a certificate, and `0` when the set has none in the
window.  Read it only together with a certificate (`dur_eq`). -/
noncomputable def dur (S : Set ℝ) (s e : ℝ) : ℝ :=
  @dite _ (∃ d, Dur S s e d) (Classical.propDecidable _) (fun h => h.choose) (fun _ => 0)

theorem dur_eq {S : Set ℝ} {s e d : ℝ} (h : Dur S s e d) : dur S s e = d := by
  have hx : ∃ d, Dur S s e d := ⟨d, h⟩
  unfold dur
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact hx.choose_spec.unique h

end ASIMath.Duration
