import Reduce.Walk
import Reduce.Context
import Mathlib.Data.Fintype.Card

/-!
# Combined.Semantics — the combined-distance cone `T` and its operation laws

The module imports the `Reduce` library and changes nothing in it.

The route cone `Reduce.cone` (written `C` below) keeps an edge `u → v` when `u` is within `ℓ-1`
conservative steps of a source **and** `v` is within `ℓ-1` conservative steps of a target, the
two budgets checked separately.  `C` is not idempotent as a representation (the four-vertex chain
of `Combined.Op`, `cone_not_idem_chain4`).  This file defines the stronger filter `T` (`tcone`), which
charges the two budgets jointly:

    keep `u → v`  iff  `dS(u)` and `dT(v)` are finite and  `dS(u) + 1 + dT(v) ≤ ℓ`,

where `dS`/`dT` are shortest conservative (gate-ignoring) distances from a source / to a target.

Proved here, at fixed `n`, `S`, `T`, `ℓ` (no `sorry`, standard axioms only):

* distance semantics: `dFwd_eq_some_iff`, `dFwd_eq_none_iff` (and the backward analogues);
  the reference distance search is capped at `n` by a proved stabilisation lemma `fwd_cap`;
* the safe comparison `a < ℓ && b ≤ (ℓ-1)-a` is equivalent to `a + 1 + b ≤ ℓ` (`okDist_iff`);
* **edge-support characterisation**: `e ∈ tcone es ↔ e ∈ es ∧ Supported es e`, where `Supported`
  means that `e`'s endpoints split a conservative source-to-target walk of `i + 1 + j ≤ ℓ` edges
  (`mem_tcone`; `supported_iff_occurs` shows this is occurrence on a walk of positive length
  `≤ ℓ`, vertices and edges may repeat);
* **witness retention**: every edge of such a witness walk is itself retained (`uwalk_retain`);
* contractive (`tcone_sublist`), monotone under edge-set inclusion (`tcone_mono`), idempotent as a
  list (`tcone_idem`), absorbing `C` on either side as lists (`tcone_cone`, `cone_tcone`),
  contained in every iterate of `C` (`tcone_sublist_iterate`);
* interaction with any **endpoint-preserving per-edge partial map** `d` (deletion/ungating, in
  particular the context settlement `ctxEdges K` of `Reduce`): `tcone (D es) = tcone (D (tcone es))`
  (`tcone_filterMap_absorb`, `tcone_settle_absorb`).

The order on edge lists used for "inclusion" is membership inclusion (`∀ e ∈ X, e ∈ Y`) unless a
`List.Sublist` is stated; list equalities are stated as equalities.  Gates are never inspected by
`T` and are kept unchanged on every retained edge.  Exactness here is **ungated** walk support;
it is not simple-path membership and not joint gated feasibility (see `Combined.Op`).
-/

namespace Combined
open Cascade Prep Reduce

deriving instance DecidableEq for Prep.GEdge

/-! ## Walk utilities -/

theorem UWalk.append {n : Nat} {es : List GEdge} :
    ∀ {k k' : Nat} {a b c : Fin n}, UWalk n es k a b → UWalk n es k' b c → UWalk n es (k + k') a c := by
  intro k k' a b c h1 h2
  induction h1 with
  | nil a => simpa using h2
  | @cons k a m z e he hs hd _ ih =>
    have := UWalk.cons e he hs hd (ih h2)
    rwa [show k + 1 + k' = k + k' + 1 by omega]

theorem UWalk.mono {n : Nat} {es es' : List GEdge} (hsub : ∀ e ∈ es, e ∈ es') :
    ∀ {k : Nat} {a b : Fin n}, UWalk n es k a b → UWalk n es' k a b := by
  intro k a b h
  induction h with
  | nil a => exact UWalk.nil a
  | cons e he hs hd _ ih => exact UWalk.cons e (hsub e he) hs hd ih

theorem mem_fwdSet_mono {n : Nat} {es : List GEdge} {S : List (Fin n)} {k k' : Nat} (hk : k ≤ k')
    {a : Fin n} (h : a ∈ fwdSet n es S k) : a ∈ fwdSet n es S k' := by
  obtain ⟨s, hs, j, hj, hw⟩ := (mem_fwdSet n es S k a).mp h
  exact (mem_fwdSet n es S k' a).mpr ⟨s, hs, j, by omega, hw⟩

theorem mem_backSet_mono {n : Nat} {es : List GEdge} {T : List (Fin n)} {k k' : Nat} (hk : k ≤ k')
    {a : Fin n} (h : a ∈ backSet n es T k) : a ∈ backSet n es T k' := by
  obtain ⟨z, hz, j, hj, hw⟩ := (mem_backSet n es T k a).mp h
  exact (mem_backSet n es T k' a).mpr ⟨z, hz, j, by omega, hw⟩

/-! ## Stabilisation of layered reachability (a counting argument)

A generic inflationary layer sequence over `Fin n` whose next layer depends only on the members
of the current one stabilises after at most `n` steps.  Applied to `fwdSet` and `backSet`, every
conservatively reachable blob is reached within `n` steps. -/

section Stab
variable {n : Nat}

theorem stab_generic (F : Nat → List (Fin n)) (N : List (Fin n) → List (Fin n))
    (hstep : ∀ k, F (k + 1) = N (F k))
    (hcongr : ∀ A B : List (Fin n), (∀ a, a ∈ A ↔ a ∈ B) → ∀ a, a ∈ N A ↔ a ∈ N B)
    (hmono : ∀ k a, a ∈ F k → a ∈ F (k + 1)) :
    ∀ k a, a ∈ F k → a ∈ F n := by
  classical
  -- monotone in the index
  have hmono' : ∀ k j a, a ∈ F k → a ∈ F (k + j) := by
    intro k j a h
    induction j with
    | zero => simpa using h
    | succ j ih => exact hmono _ _ ih
  -- once stable, stable forever
  have hstable : ∀ k, (∀ a, a ∈ F (k + 1) → a ∈ F k) → ∀ j a, a ∈ F (k + j) → a ∈ F k := by
    intro k hk j
    induction j with
    | zero => intro a h; simpa using h
    | succ j ih =>
      intro a h
      -- F (k+j+1) agrees with F (k+j) ... reduce to the step at k
      have key : ∀ i, ∀ a, a ∈ F (k + i + 1) ↔ a ∈ F (k + i) := by
        intro i
        induction i with
        | zero => intro a; exact ⟨hk a, hmono k a⟩
        | succ i ihi =>
          intro a
          have e1 : F (k + (i + 1) + 1) = N (F (k + i + 1)) := by
            rw [show k + (i + 1) + 1 = (k + i + 1) + 1 by omega]; exact hstep _
          have e2 : F (k + (i + 1)) = N (F (k + i)) := by
            rw [show k + (i + 1) = (k + i) + 1 by omega]; exact hstep _
          rw [e1, e2]
          exact hcongr _ _ (fun b => ihi b) a
      exact ih a ((key j a).mp (by simpa [Nat.add_assoc] using h))
  let R : Nat → Finset (Fin n) := fun k => Finset.univ.filter (fun a => a ∈ F k)
  have hcard : ∀ k, (∀ j, j < k → ¬ (∀ a, a ∈ F (j + 1) → a ∈ F j)) → k ≤ (R k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hns
      have h1 := ih (fun j hj => hns j (by omega))
      have hns' := hns k (by omega)
      have hsub : R k ⊂ R (k + 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro a ha
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact hmono k a ha
        · intro heq
          apply hns'
          intro a ha
          have : a ∈ R (k + 1) := by simp [R, ha]
          rw [← heq] at this
          simpa [R] using this
      have := Finset.card_lt_card hsub
      omega
  have hle : ∀ k, (R k).card ≤ n := fun k => by
    calc (R k).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  -- some index `j ≤ n` is stable
  have hex : ∃ j, j ≤ n ∧ (∀ a, a ∈ F (j + 1) → a ∈ F j) := by
    by_contra hno
    push Not at hno
    have := hcard (n + 1) (fun j hj hst => by
      obtain ⟨a, ha1, ha2⟩ := hno j (by omega)
      exact ha2 (hst a ha1))
    have := hle (n + 1)
    omega
  obtain ⟨j, hjn, hj⟩ := hex
  intro k a h
  by_cases hkn : k ≤ n
  · have := hmono' k (n - k) a h
    rwa [show k + (n - k) = n by omega] at this
  · by_cases hkj : j ≤ k
    · have h' : a ∈ F (j + (k - j)) := by rwa [show j + (k - j) = k by omega]
      have := hstable j hj (k - j) a h'
      have := hmono' j (n - j) a this
      rwa [show j + (n - j) = n by omega] at this
    · omega

/-- The one-step successor that `fwdSet` applies. -/
def nextF (n : Nat) (es : List GEdge) (F : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun a =>
    decide (a ∈ F) || es.any (fun e => e.dst == a.val && F.any (fun m => e.src == m.val)))

/-- The one-step successor that `backSet` applies. -/
def nextB (n : Nat) (es : List GEdge) (B : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun a =>
    decide (a ∈ B) || es.any (fun e => e.src == a.val && B.any (fun m => e.dst == m.val)))

theorem fwdSet_succ (es : List GEdge) (S : List (Fin n)) (k : Nat) :
    fwdSet n es S (k + 1) = nextF n es (fwdSet n es S k) := rfl

theorem backSet_succ (es : List GEdge) (T : List (Fin n)) (k : Nat) :
    backSet n es T (k + 1) = nextB n es (backSet n es T k) := rfl

theorem any_congr_mem {A B : List (Fin n)} (h : ∀ a, a ∈ A ↔ a ∈ B) (f : Fin n → Bool) :
    A.any f = B.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hf⟩; exact ⟨x, (h x).mp hx, hf⟩
  · rintro ⟨x, hx, hf⟩; exact ⟨x, (h x).mpr hx, hf⟩

theorem nextF_congr (es : List GEdge) (A B : List (Fin n)) (h : ∀ a, a ∈ A ↔ a ∈ B) (a : Fin n) :
    a ∈ nextF n es A ↔ a ∈ nextF n es B := by
  unfold nextF
  simp only [List.mem_filter, List.mem_finRange, true_and]
  rw [show decide (a ∈ A) = decide (a ∈ B) by simp [h a]]
  have : ∀ e : GEdge, A.any (fun m => e.src == m.val) = B.any (fun m => e.src == m.val) :=
    fun e => any_congr_mem h _
  simp only [this]

theorem nextB_congr (es : List GEdge) (A B : List (Fin n)) (h : ∀ a, a ∈ A ↔ a ∈ B) (a : Fin n) :
    a ∈ nextB n es A ↔ a ∈ nextB n es B := by
  unfold nextB
  simp only [List.mem_filter, List.mem_finRange, true_and]
  rw [show decide (a ∈ A) = decide (a ∈ B) by simp [h a]]
  have : ∀ e : GEdge, A.any (fun m => e.dst == m.val) = B.any (fun m => e.dst == m.val) :=
    fun e => any_congr_mem h _
  simp only [this]

/-- **Forward cap**: whatever is conservatively reachable is reached within `n` steps. -/
theorem fwd_cap (es : List GEdge) (S : List (Fin n)) (k : Nat) (a : Fin n)
    (h : a ∈ fwdSet n es S k) : a ∈ fwdSet n es S n :=
  stab_generic (fwdSet n es S) (nextF n es) (fwdSet_succ es S) (nextF_congr es)
    (fun k a h => mem_fwdSet_mono (Nat.le_succ k) h) k a h

/-- **Backward cap.** -/
theorem back_cap (es : List GEdge) (T : List (Fin n)) (k : Nat) (a : Fin n)
    (h : a ∈ backSet n es T k) : a ∈ backSet n es T n :=
  stab_generic (backSet n es T) (nextB n es) (backSet_succ es T) (nextB_congr es)
    (fun k a h => mem_backSet_mono (Nat.le_succ k) h) k a h

end Stab

/-! ## First index and the reference distances -/

/-- The least `k < N` with `p k`, if any. -/
def firstIdx (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | N + 1 =>
    match firstIdx p N with
    | some k => some k
    | none => if p N then some N else none

theorem firstIdx_sound (p : Nat → Bool) :
    ∀ N k, firstIdx p N = some k → k < N ∧ p k = true
  | 0, k, h => by simp [firstIdx] at h
  | N + 1, k, h => by
    cases hf : firstIdx p N with
    | some k' =>
      have h' : firstIdx p (N + 1) = some k' := by simp [firstIdx, hf]
      rw [h'] at h
      obtain rfl : k' = k := Option.some.inj h
      have := firstIdx_sound p N k' hf; exact ⟨by omega, this.2⟩
    | none =>
      have h' : firstIdx p (N + 1) = if p N then some N else none := by simp [firstIdx, hf]
      rw [h'] at h
      by_cases hp : p N = true
      · simp [hp] at h; subst h; exact ⟨by omega, hp⟩
      · simp [hp] at h

theorem firstIdx_none (p : Nat → Bool) :
    ∀ N, firstIdx p N = none ↔ ∀ k, k < N → p k = false
  | 0 => by simp [firstIdx]
  | N + 1 => by
    have ih := firstIdx_none p N
    cases hf : firstIdx p N with
    | some k' =>
      have h' : firstIdx p (N + 1) = some k' := by simp [firstIdx, hf]
      rw [h']
      obtain ⟨hk, hpk⟩ := firstIdx_sound p N k' hf
      simp only [reduceCtorEq, false_iff]
      intro hall; have := hall k' (by omega); simp_all
    | none =>
      have h' : firstIdx p (N + 1) = if p N then some N else none := by simp [firstIdx, hf]
      rw [h']
      have hbelow := ih.mp hf
      by_cases hp : p N = true
      · simp only [hp, ite_true, reduceCtorEq, false_iff]
        intro hall; have := hall N (by omega); simp_all
      · simp only [hp, Bool.false_eq_true, ite_false, true_iff]
        intro k hk
        by_cases hkN : k < N
        · exact hbelow k hkN
        · have : k = N := by omega
          subst this; simpa using hp

theorem firstIdx_spec (p : Nat → Bool) :
    ∀ N k, firstIdx p N = some k ↔ k < N ∧ p k = true ∧ ∀ j, j < k → p j = false
  | 0, k => by simp [firstIdx]
  | N + 1, k => by
    have ih := firstIdx_spec p N
    cases hf : firstIdx p N with
    | some k' =>
      have h' : firstIdx p (N + 1) = some k' := by simp [firstIdx, hf]
      rw [h']
      obtain ⟨h1, h2, h3⟩ := (ih k').mp hf
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, h2, h3⟩
      · rintro ⟨_, hk2, hk3⟩
        rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
        · have := h3 k hlt; simp_all
        · exact heq.symm
        · have := hk3 k' hgt; simp_all
    | none =>
      have h' : firstIdx p (N + 1) = if p N then some N else none := by simp [firstIdx, hf]
      rw [h']
      have hbelow := (firstIdx_none p N).mp hf
      by_cases hp : p N = true
      · simp only [hp, ite_true, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, hp, hbelow⟩
        · rintro ⟨hk1, hk2, _⟩
          by_contra hne
          have := hbelow k (by omega); simp_all
      · simp only [hp, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
        rintro ⟨hk1, hk2, _⟩
        by_cases hkN : k < N
        · have := hbelow k hkN; simp_all
        · have : k = N := by omega
          subst this; simp_all

/-- Reference shortest conservative distance from `S`, searched over `0 … n`. -/
def dFwd (n : Nat) (es : List GEdge) (S : List (Fin n)) (a : Fin n) : Option Nat :=
  firstIdx (fun k => decide (a ∈ fwdSet n es S k)) (n + 1)

/-- Reference shortest conservative distance to `T`, searched over `0 … n`. -/
def dBack (n : Nat) (es : List GEdge) (T : List (Fin n)) (a : Fin n) : Option Nat :=
  firstIdx (fun k => decide (a ∈ backSet n es T k)) (n + 1)

/-- Walk-reachability from `S` in exactly `k` steps. -/
def ReachF (n : Nat) (es : List GEdge) (S : List (Fin n)) (k : Nat) (a : Fin n) : Prop :=
  ∃ s ∈ S, UWalk n es k s a

/-- Walk-reachability to `T` in exactly `k` steps. -/
def ReachB (n : Nat) (es : List GEdge) (T : List (Fin n)) (k : Nat) (a : Fin n) : Prop :=
  ∃ z ∈ T, UWalk n es k a z

/-- **Distance semantics (forward).** `dFwd a = some k` iff `k` is the length of a shortest
conservative walk from a source to `a`. -/
theorem dFwd_eq_some_iff {n : Nat} (es : List GEdge) (S : List (Fin n)) (a : Fin n) (k : Nat) :
    dFwd n es S a = some k ↔ ReachF n es S k a ∧ ∀ j, j < k → ¬ ReachF n es S j a := by
  unfold dFwd
  rw [firstIdx_spec]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hk, hin, hmin⟩
    obtain ⟨s, hs, j, hj, hw⟩ := (mem_fwdSet n es S k a).mp hin
    have hjk : j = k := by
      by_contra hne
      exact hmin j (by omega) ((mem_fwdSet n es S j a).mpr ⟨s, hs, j, le_refl _, hw⟩)
    subst hjk
    refine ⟨⟨s, hs, hw⟩, ?_⟩
    rintro i hi ⟨s', hs', hw'⟩
    exact hmin i hi ((mem_fwdSet n es S i a).mpr ⟨s', hs', i, le_refl _, hw'⟩)
  · rintro ⟨⟨s, hs, hw⟩, hmin⟩
    have hin : a ∈ fwdSet n es S k := (mem_fwdSet n es S k a).mpr ⟨s, hs, k, le_refl _, hw⟩
    refine ⟨?_, hin, ?_⟩
    · -- k ≤ n: otherwise the capped layer would give a shorter walk
      by_contra hkn
      obtain ⟨s', hs', j, hj, hw'⟩ := (mem_fwdSet n es S n a).mp (fwd_cap es S k a hin)
      exact hmin j (by omega) ⟨s', hs', hw'⟩
    · intro j hj hin'
      obtain ⟨s', hs', i, hi, hw'⟩ := (mem_fwdSet n es S j a).mp hin'
      exact hmin i (by omega) ⟨s', hs', hw'⟩

theorem dFwd_eq_none_iff {n : Nat} (es : List GEdge) (S : List (Fin n)) (a : Fin n) :
    dFwd n es S a = none ↔ ∀ k, ¬ ReachF n es S k a := by
  unfold dFwd
  rw [firstIdx_none]
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro h k ⟨s, hs, hw⟩
    have hin : a ∈ fwdSet n es S k := (mem_fwdSet n es S k a).mpr ⟨s, hs, k, le_refl _, hw⟩
    exact h n (by omega) (fwd_cap es S k a hin)
  · intro h k _ hin
    obtain ⟨s, hs, j, _, hw⟩ := (mem_fwdSet n es S k a).mp hin
    exact h j ⟨s, hs, hw⟩

theorem dBack_eq_some_iff {n : Nat} (es : List GEdge) (T : List (Fin n)) (a : Fin n) (k : Nat) :
    dBack n es T a = some k ↔ ReachB n es T k a ∧ ∀ j, j < k → ¬ ReachB n es T j a := by
  unfold dBack
  rw [firstIdx_spec]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hk, hin, hmin⟩
    obtain ⟨z, hz, j, hj, hw⟩ := (mem_backSet n es T k a).mp hin
    have hjk : j = k := by
      by_contra hne
      exact hmin j (by omega) ((mem_backSet n es T j a).mpr ⟨z, hz, j, le_refl _, hw⟩)
    subst hjk
    refine ⟨⟨z, hz, hw⟩, ?_⟩
    rintro i hi ⟨z', hz', hw'⟩
    exact hmin i hi ((mem_backSet n es T i a).mpr ⟨z', hz', i, le_refl _, hw'⟩)
  · rintro ⟨⟨z, hz, hw⟩, hmin⟩
    have hin : a ∈ backSet n es T k := (mem_backSet n es T k a).mpr ⟨z, hz, k, le_refl _, hw⟩
    refine ⟨?_, hin, ?_⟩
    · by_contra hkn
      obtain ⟨z', hz', j, hj, hw'⟩ := (mem_backSet n es T n a).mp (back_cap es T k a hin)
      exact hmin j (by omega) ⟨z', hz', hw'⟩
    · intro j hj hin'
      obtain ⟨z', hz', i, hi, hw'⟩ := (mem_backSet n es T j a).mp hin'
      exact hmin i (by omega) ⟨z', hz', hw'⟩

theorem dBack_eq_none_iff {n : Nat} (es : List GEdge) (T : List (Fin n)) (a : Fin n) :
    dBack n es T a = none ↔ ∀ k, ¬ ReachB n es T k a := by
  unfold dBack
  rw [firstIdx_none]
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro h k ⟨z, hz, hw⟩
    have hin : a ∈ backSet n es T k := (mem_backSet n es T k a).mpr ⟨z, hz, k, le_refl _, hw⟩
    exact h n (by omega) (back_cap es T k a hin)
  · intro h k _ hin
    obtain ⟨z, hz, j, _, hw⟩ := (mem_backSet n es T k a).mp hin
    exact h j ⟨z, hz, hw⟩

/-- A reachable vertex has a distance no larger than any walk witnessing it. -/
theorem dFwd_le {n : Nat} {es : List GEdge} {S : List (Fin n)} {a : Fin n} {i : Nat}
    (h : ReachF n es S i a) : ∃ d, dFwd n es S a = some d ∧ d ≤ i := by
  cases hd : dFwd n es S a with
  | none => exact absurd h ((dFwd_eq_none_iff es S a).mp hd i)
  | some d =>
    refine ⟨d, rfl, ?_⟩
    by_contra hlt
    exact ((dFwd_eq_some_iff es S a d).mp hd).2 i (by omega) h

theorem dBack_le {n : Nat} {es : List GEdge} {T : List (Fin n)} {a : Fin n} {i : Nat}
    (h : ReachB n es T i a) : ∃ d, dBack n es T a = some d ∧ d ≤ i := by
  cases hd : dBack n es T a with
  | none => exact absurd h ((dBack_eq_none_iff es T a).mp hd i)
  | some d =>
    refine ⟨d, rfl, ?_⟩
    by_contra hlt
    exact ((dBack_eq_some_iff es T a d).mp hd).2 i (by omega) h

/-- Distances never exceed `n` (they are searched over `0 … n`). -/
theorem dFwd_le_n {n : Nat} {es : List GEdge} {S : List (Fin n)} {a : Fin n} {d : Nat}
    (h : dFwd n es S a = some d) : d ≤ n := by
  have := ((firstIdx_spec _ _ d).mp h).1; omega

theorem dBack_le_n {n : Nat} {es : List GEdge} {T : List (Fin n)} {a : Fin n} {d : Nat}
    (h : dBack n es T a = some d) : d ≤ n := by
  have := ((firstIdx_spec _ _ d).mp h).1; omega

/-! ## The safe comparison -/

/-- The combined test on two optional distances, without forming `a + 1 + b`: the guard `a < ℓ`
precedes the truncated subtraction. -/
def okDist (ℓ : Nat) : Option Nat → Option Nat → Bool
  | some a, some b => decide (a < ℓ) && decide (b ≤ ℓ - 1 - a)
  | _, _ => false

theorem okDist_iff (ℓ a b : Nat) : okDist ℓ (some a) (some b) = true ↔ a + 1 + b ≤ ℓ := by
  simp only [okDist, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem okDist_none_left (ℓ : Nat) (y : Option Nat) : okDist ℓ none y = false := by
  cases y <;> rfl

theorem okDist_none_right (ℓ : Nat) (x : Option Nat) : okDist ℓ x none = false := by
  cases x <;> rfl

/-! ## The filter -/

/-- The combined-distance predicate.  Edges whose endpoints are not blob indices `< n` are never
retained (they cannot occur on a walk); detecting them as malformed is an admission duty on the
**original** input, not a job for this filter. -/
def tPred (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) (e : GEdge) : Bool :=
  match toFin? n e.src, toFin? n e.dst with
  | some u, some v => okDist ℓ (dFwd n es S u) (dBack n es T v)
  | _, _ => false

/-- **The combined-distance cone `T`.** -/
def tcone (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) : List GEdge :=
  es.filter (tPred n es S T ℓ)

/-- Support: `e`'s endpoints split a conservative source-to-target walk of at most `ℓ` edges
(prefix of `i` edges, the edge itself, suffix of `j` edges). -/
def Supported (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) (e : GEdge) : Prop :=
  ∃ u v : Fin n, e.src = u.val ∧ e.dst = v.val ∧ ∃ i j, i + 1 + j ≤ ℓ ∧
    ReachF n es S i u ∧ ReachB n es T j v

theorem tPred_iff {n : Nat} (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) (e : GEdge) :
    tPred n es S T ℓ e = true ↔ Supported n es S T ℓ e := by
  unfold tPred
  constructor
  · intro h
    split at h
    · rename_i u v hu hv
      cases hdf : dFwd n es S u with
      | none => rw [hdf, okDist_none_left] at h; cases h
      | some a =>
        cases hdb : dBack n es T v with
        | none => rw [hdb, okDist_none_right] at h; cases h
        | some b =>
          rw [hdf, hdb, okDist_iff] at h
          exact ⟨u, v, toFin?_eq_some.mp hu, toFin?_eq_some.mp hv, a, b, h,
            ((dFwd_eq_some_iff es S u a).mp hdf).1, ((dBack_eq_some_iff es T v b).mp hdb).1⟩
    · cases h
  · rintro ⟨u, v, hu, hv, i, j, hij, hi, hj⟩
    have hu' : toFin? n e.src = some u := toFin?_eq_some.mpr hu
    have hv' : toFin? n e.dst = some v := toFin?_eq_some.mpr hv
    rw [hu', hv']
    dsimp only
    obtain ⟨a, ha, hai⟩ := dFwd_le hi
    obtain ⟨b, hb, hbj⟩ := dBack_le hj
    rw [ha, hb, okDist_iff]
    omega

theorem mem_tcone {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} {e : GEdge} :
    e ∈ tcone n es S T ℓ ↔ e ∈ es ∧ Supported n es S T ℓ e := by
  unfold tcone
  rw [List.mem_filter, tPred_iff]

/-- `Supported` is occurrence on a conservative source-to-target walk of positive length at most
`ℓ`: the walk is the prefix, then `e`, then the suffix. -/
theorem supported_iff_occurs {n : Nat} (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat)
    {e : GEdge} (he : e ∈ es) :
    Supported n es S T ℓ e ↔
      ∃ s ∈ S, ∃ z ∈ T, ∃ u v : Fin n, e.src = u.val ∧ e.dst = v.val ∧ ∃ i j, 1 ≤ i + 1 + j ∧
        i + 1 + j ≤ ℓ ∧ UWalk n es i s u ∧ UWalk n es j v z ∧ UWalk n es (i + 1 + j) s z := by
  constructor
  · rintro ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩
    refine ⟨s, hs, z, hz, u, v, hu, hv, i, j, by omega, hij, hp, hq, ?_⟩
    have := UWalk.append hp (UWalk.cons e he hu hv hq)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this
  · rintro ⟨s, hs, z, hz, u, v, hu, hv, i, j, _, hij, hp, hq, _⟩
    exact ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩

theorem supported_mono {n : Nat} {es es' : List GEdge} {S T : List (Fin n)} {ℓ : Nat}
    (hsub : ∀ e ∈ es, e ∈ es') {e : GEdge} (h : Supported n es S T ℓ e) :
    Supported n es' S T ℓ e := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  exact ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, UWalk.mono hsub hp⟩, ⟨z, hz, UWalk.mono hsub hq⟩⟩

/-- Support depends on the edge only through its endpoints. -/
theorem supported_of_endpoints {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat}
    {e f : GEdge} (hs : f.src = e.src) (hd : f.dst = e.dst) (h : Supported n es S T ℓ e) :
    Supported n es S T ℓ f := by
  obtain ⟨u, v, hu, hv, rest⟩ := h
  exact ⟨u, v, hs ▸ hu, hd ▸ hv, rest⟩

/-! ## Witness retention -/

/-- **Witness retention.** Every edge of a conservative walk that can be extended backwards to a
source by `t` edges and forwards to a target by `r` edges, within the joint budget, is retained. -/
theorem uwalk_retain {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} :
    ∀ {k : Nat} {m z : Fin n}, UWalk n es k m z → ∀ t r : Nat, ReachF n es S t m →
      ReachB n es T r z → t + k + r ≤ ℓ → UWalk n (tcone n es S T ℓ) k m z := by
  intro k m z w
  induction w with
  | nil a => intro _ _ _ _ _; exact UWalk.nil a
  | @cons k a m1 z e he hs hd w' ih =>
    intro t r hpre hsuf hb
    have hsupp : Supported n es S T ℓ e := by
      obtain ⟨z', hz', hq⟩ := hsuf
      exact ⟨a, m1, hs, hd, t, k + r, by omega, hpre, ⟨z', hz', UWalk.append w' hq⟩⟩
    have hin : e ∈ tcone n es S T ℓ := mem_tcone.mpr ⟨he, hsupp⟩
    have hpre' : ReachF n es S (t + 1) m1 := by
      obtain ⟨s, hs', hp⟩ := hpre
      exact ⟨s, hs', UWalk.snoc he hd hp hs⟩
    exact UWalk.cons e hin hs hd (ih (t + 1) r hpre' hsuf (by omega))

/-- A supported edge of `es` remains supported in `tcone es`. -/
theorem supported_tcone {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (he : e ∈ es) (h : Supported n es S T ℓ e) : Supported n (tcone n es S T ℓ) S T ℓ e := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  refine ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, ?_⟩, ⟨z, hz, ?_⟩⟩
  · exact uwalk_retain hp 0 (1 + j) ⟨s, hs, UWalk.nil s⟩
      ⟨z, hz, by have := UWalk.cons e he hu hv hq; rwa [show j + 1 = 1 + j by omega] at this⟩
      (by omega)
  · exact uwalk_retain hq (i + 1) 0
      ⟨s, hs, UWalk.snoc he hv hp hu⟩ ⟨z, hz, UWalk.nil z⟩ (by omega)

/-! ## Operation laws -/

section Laws
variable {n : Nat} (S T : List (Fin n)) (ℓ : Nat)

/-- Contractive (as a sublist, hence as a set). -/
theorem tcone_sublist (es : List GEdge) : (tcone n es S T ℓ).Sublist es := List.filter_sublist

theorem tcone_sub (es : List GEdge) : ∀ e ∈ tcone n es S T ℓ, e ∈ es :=
  fun _ he => (mem_tcone.mp he).1

/-- Monotone under edge-set inclusion at fixed context. -/
theorem tcone_mono {es es' : List GEdge} (hsub : ∀ e ∈ es, e ∈ es') :
    ∀ e ∈ tcone n es S T ℓ, e ∈ tcone n es' S T ℓ := by
  intro e he
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  exact mem_tcone.mpr ⟨hsub e he1, supported_mono hsub he2⟩

/-- **Idempotent, as a list.** -/
theorem tcone_idem (es : List GEdge) : tcone n (tcone n es S T ℓ) S T ℓ = tcone n es S T ℓ := by
  show (tcone n es S T ℓ).filter (tPred n (tcone n es S T ℓ) S T ℓ) = tcone n es S T ℓ
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  exact (tPred_iff _ S T ℓ e).mpr (supported_tcone he1 he2)

/-- Support implies the split-budget test of `C`. -/
theorem supported_inCone {es : List GEdge} {e : GEdge} (h : Supported n es S T ℓ e) :
    inCone n (fwdSet n es S (ℓ - 1)) (backSet n es T (ℓ - 1)) e = true := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  simp only [inCone, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨⟨u, (mem_fwdSet n es S (ℓ - 1) u).mpr ⟨s, hs, i, by omega, hp⟩, hu⟩,
    ⟨v, (mem_backSet n es T (ℓ - 1) v).mpr ⟨z, hz, j, by omega, hq⟩, hv⟩⟩

theorem tcone_sub_cone (es : List GEdge) : ∀ e ∈ tcone n es S T ℓ, e ∈ cone n es S T ℓ := by
  intro e he
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  simp only [cone, List.mem_filter]
  exact ⟨he1, supported_inCone S T ℓ he2⟩

/-- **Absorption on the right of `C`**: `C (T es) = T es`, as lists. -/
theorem cone_tcone (es : List GEdge) : cone n (tcone n es S T ℓ) S T ℓ = tcone n es S T ℓ := by
  show (tcone n es S T ℓ).filter (inCone n (fwdSet n (tcone n es S T ℓ) S (ℓ - 1))
    (backSet n (tcone n es S T ℓ) T (ℓ - 1))) = tcone n es S T ℓ
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  exact supported_inCone S T ℓ (supported_tcone he1 he2)

/-- **Absorption on the left of `C`**: `T (C es) = T es`, as lists. -/
theorem tcone_cone (es : List GEdge) : tcone n (cone n es S T ℓ) S T ℓ = tcone n es S T ℓ := by
  unfold tcone
  conv_lhs => rw [show cone n es S T ℓ = es.filter (inCone n (fwdSet n es S (ℓ - 1))
    (backSet n es T (ℓ - 1))) from rfl]
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, tPred_iff, tPred_iff]
  constructor
  · rintro ⟨h, _⟩
    exact supported_mono (cone_sub n es S T ℓ) h
  · intro h
    exact ⟨supported_mono (tcone_sub_cone S T ℓ es) (supported_tcone he h),
      supported_inCone S T ℓ h⟩

/-- `T` is unchanged by any number of prior applications of `C`. -/
theorem tcone_iterate_cone (es : List GEdge) :
    ∀ k, tcone n ((fun X => cone n X S T ℓ)^[k] es) S T ℓ = tcone n es S T ℓ
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', tcone_cone]
    exact tcone_iterate_cone es k

/-- **`T es` is contained in every iterate of `C`** (as a sublist). -/
theorem tcone_sublist_iterate (es : List GEdge) (k : Nat) :
    (tcone n es S T ℓ).Sublist ((fun X => cone n X S T ℓ)^[k] es) := by
  rw [← tcone_iterate_cone S T ℓ es k]
  exact tcone_sublist S T ℓ _

end Laws

/-! ## Endpoint-preserving per-edge maps (deletion / ungating) -/

/-- A per-edge partial map that may delete an edge or change its gate, never its endpoints. -/
def EndpointPreserving (d : GEdge → Option GEdge) : Prop :=
  ∀ e e', d e = some e' → e'.src = e.src ∧ e'.dst = e.dst

theorem uwalk_filterMap_back {n : Nat} {d : GEdge → Option GEdge} (hd : EndpointPreserving d)
    {es : List GEdge} : ∀ {k : Nat} {a b : Fin n}, UWalk n (es.filterMap d) k a b → UWalk n es k a b := by
  intro k a b h
  induction h with
  | nil a => exact UWalk.nil a
  | cons e he hs hdst _ ih =>
    obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp he
    obtain ⟨h1, h2⟩ := hd f e hfe
    exact UWalk.cons f hf (h1 ▸ hs) (h2 ▸ hdst) ih

theorem supported_filterMap_back {n : Nat} {d : GEdge → Option GEdge} (hd : EndpointPreserving d)
    {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (h : Supported n (es.filterMap d) S T ℓ e) : Supported n es S T ℓ e := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  exact ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, uwalk_filterMap_back hd hp⟩,
    ⟨z, hz, uwalk_filterMap_back hd hq⟩⟩

theorem filterMap_mono' {d : GEdge → Option GEdge} {X Y : List GEdge} (h : ∀ e ∈ X, e ∈ Y) :
    ∀ e ∈ X.filterMap d, e ∈ Y.filterMap d := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp he
  exact List.mem_filterMap.mpr ⟨f, h f hf, hfe⟩

theorem filter_filterMap' {α β : Type} (q : β → Bool) (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).filter q = l.filterMap (fun x => (f x).filter q)
  | [] => rfl
  | x :: l => by
    have ih := filter_filterMap' q f l
    cases hf : f x with
    | none => simp [List.filterMap_cons, hf, ih]
    | some y =>
      by_cases hq : q y = true
      · simp [List.filterMap_cons, hf, ih, hq, Option.filter]
      · simp [List.filterMap_cons, hf, ih, hq, Option.filter]

theorem filterMap_filter' {α β : Type} (p : α → Bool) (f : α → Option β) :
    ∀ l : List α, (l.filter p).filterMap f = l.filterMap (fun x => if p x then f x else none)
  | [] => rfl
  | x :: l => by
    have ih := filterMap_filter' p f l
    by_cases hp : p x = true
    · simp [List.filter_cons, hp, List.filterMap_cons, ih]
    · simp [List.filter_cons, hp, List.filterMap_cons, ih]

/-- `T (D es) ⊆ D (T es)` for an endpoint-preserving `d`. -/
theorem tcone_filterMap_sub {n : Nat} {d : GEdge → Option GEdge} (hd : EndpointPreserving d)
    (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    ∀ e' ∈ tcone n (es.filterMap d) S T ℓ, e' ∈ (tcone n es S T ℓ).filterMap d := by
  intro e' he'
  obtain ⟨h1, h2⟩ := mem_tcone.mp he'
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp h1
  obtain ⟨hs, hdst⟩ := hd f e' hfe
  have hsf : Supported n es S T ℓ f :=
    supported_of_endpoints hs.symm hdst.symm (supported_filterMap_back hd h2)
  exact List.mem_filterMap.mpr ⟨f, mem_tcone.mpr ⟨hf, hsf⟩, hfe⟩

/-- **`T ∘ D ∘ T = T ∘ D`** for every endpoint-preserving per-edge partial map `d`, as lists. -/
theorem tcone_filterMap_absorb {n : Nat} {d : GEdge → Option GEdge} (hd : EndpointPreserving d)
    (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    tcone n ((tcone n es S T ℓ).filterMap d) S T ℓ = tcone n (es.filterMap d) S T ℓ := by
  have hX : (tcone n es S T ℓ).filterMap d =
      es.filterMap (fun x => if tPred n es S T ℓ x then d x else none) :=
    filterMap_filter' _ _ _
  show ((tcone n es S T ℓ).filterMap d).filter (tPred n ((tcone n es S T ℓ).filterMap d) S T ℓ) =
    (es.filterMap d).filter (tPred n (es.filterMap d) S T ℓ)
  conv_lhs => arg 2; rw [hX]
  rw [filter_filterMap', filter_filterMap']
  apply List.filterMap_congr
  intro e he
  cases hde : d e with
  | none => by_cases hp : tPred n es S T ℓ e = true <;> simp [hp]
  | some e' =>
    have he' : e' ∈ es.filterMap d := List.mem_filterMap.mpr ⟨e, he, hde⟩
    obtain ⟨hs, hdst⟩ := hd e e' hde
    have key : tPred n (es.filterMap d) S T ℓ e' = true ↔
        (tPred n es S T ℓ e = true ∧
          tPred n ((tcone n es S T ℓ).filterMap d) S T ℓ e' = true) := by
      rw [tPred_iff, tPred_iff, tPred_iff]
      constructor
      · intro h
        refine ⟨supported_of_endpoints hs.symm hdst.symm (supported_filterMap_back hd h), ?_⟩
        exact supported_mono (tcone_filterMap_sub hd es S T ℓ) (supported_tcone he' h)
      · rintro ⟨_, h⟩
        exact supported_mono (filterMap_mono' (tcone_sub S T ℓ es)) h
    by_cases hp : tPred n es S T ℓ e = true
    · by_cases hq : tPred n ((tcone n es S T ℓ).filterMap d) S T ℓ e' = true
      · have : tPred n (es.filterMap d) S T ℓ e' = true := key.mpr ⟨hp, hq⟩
        simp [hp, hq, this, Option.filter]
      · have : tPred n (es.filterMap d) S T ℓ e' = false := by
          cases h : tPred n (es.filterMap d) S T ℓ e'
          · rfl
          · exact absurd (key.mp h).2 hq
        simp [hp, hq, this, Option.filter]
    · have : tPred n (es.filterMap d) S T ℓ e' = false := by
        cases h : tPred n (es.filterMap d) S T ℓ e'
        · rfl
        · exact absurd (key.mp h).1 hp
      simp [hp, this, Option.filter]

/-- Context settlement (`ctxEdge`) resolves gates only; it never moves endpoints. -/
theorem ctxEdge_endpointPreserving (K : List Lit) : EndpointPreserving (ctxEdge K) := by
  intro e e' h
  unfold ctxEdge at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · injection h with h; subst h; exact ⟨rfl, rfl⟩

/-- **Settlement law**: recomputing `T` after settlement makes a `T` applied before settlement
redundant. -/
theorem tcone_settle_absorb {n : Nat} (K : List Lit) (es : List GEdge) (S T : List (Fin n))
    (ℓ : Nat) :
    tcone n (ctxEdges K (tcone n es S T ℓ)) S T ℓ = tcone n (ctxEdges K es) S T ℓ :=
  tcone_filterMap_absorb (ctxEdge_endpointPreserving K) es S T ℓ

end Combined
