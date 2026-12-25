import CascadeMemory.Histories.Time.UnorderedRecords

/-!
# Durations from a log without dates

Occurrences act on a state by `g`, and nothing else moves it.  The operations `os` are known in their order, without
their dates in the window `[a, c]`.  The states between them are then known (`List.scanl`), and their durations are not:

* the time spent in a condition is any number from `0` to `c - a`, but it is `0` if no state satisfies the condition
  and `c - a` if all do (`exists_logScan_eq_iff` on logs, `exists_timeIn_iff` on histories);
* so the order of the operations fixes the time spent in the condition over a window of positive length exactly when
  the condition holds in all of the states or in none (`timeIn_fixed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {A O : Type*} (g : O → A → A) (Q : A → Prop) (β : A) {a c d : ℝ}

theorem exists_logScan_eq_iff (os : List O) (hac : a ≤ c) :
    (∃ l : List (ℝ × O), l.map Prod.snd = os ∧ l.Pairwise (·.1 ≤ ·.1) ∧ (∀ e ∈ l, a ≤ e.1 ∧ e.1 ≤ c) ∧
      logScan g Q β a c l = d) ↔
    0 ≤ d ∧ d ≤ c - a ∧ ((∀ x ∈ os.scanl (fun x o => g o x) β, ¬ Q x) → d = 0) ∧
      ((∀ x ∈ os.scanl (fun x o => g o x) β, Q x) → d = c - a) := by
  induction os generalizing β a d with
  | nil =>
    simp only [List.map_eq_nil_iff, exists_eq_left, List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true,
      true_and, logScan, List.scanl_nil, List.mem_singleton, forall_eq]
    have := sub_nonneg.2 hac
    split_ifs with h
    · exact ⟨fun e => ⟨by linarith, e.ge, fun h' => (h' h).elim, fun _ => e.symm⟩, fun H => (H.2.2.2 h).symm⟩
    · exact ⟨fun e => ⟨e.le, by linarith, fun _ => e.symm, fun h' => (h h').elim⟩, fun H => (H.2.2.1 h).symm⟩
  | cons o os ih =>
    simp only [List.scanl_cons, List.forall_mem_cons]
    have hne : g o β ∈ os.scanl (fun x o => g o x) (g o β) := by cases os <;> simp
    constructor
    · rintro ⟨l, hl, hs, hb, rfl⟩
      obtain ⟨⟨s, o'⟩, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hl)
      rw [List.map_cons, List.cons_eq_cons] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
      obtain ⟨h3, h4⟩ := hb _ List.mem_cons_self
      obtain ⟨k1, k2, k3, k4⟩ := (ih (g o' β) h4).1
        ⟨l, rfl, h2, fun e he => ⟨h1 e he, (hb e (List.mem_cons_of_mem _ he)).2⟩, rfl⟩
      simp only at h3 h4
      rw [logScan]
      split_ifs with h
      · exact ⟨by linarith, by linarith, fun H => (H.1 h).elim, fun H => by rw [k4 H.2]; ring⟩
      · exact ⟨by linarith, by linarith, fun H => by rw [k3 H.2, add_zero], fun H => (h H.1).elim⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have key (s d' : ℝ) (hs : a ≤ s) (hs' : s ≤ c) (hd : 0 ≤ d') (hd' : d' ≤ c - s)
          (k3 : (∀ x ∈ os.scanl (fun x o => g o x) (g o β), ¬ Q x) → d' = 0)
          (k4 : (∀ x ∈ os.scanl (fun x o => g o x) (g o β), Q x) → d' = c - s) :
          ∃ l : List (ℝ × O), l.map Prod.snd = o :: os ∧ l.Pairwise (·.1 ≤ ·.1) ∧ (∀ e ∈ l, a ≤ e.1 ∧ e.1 ≤ c) ∧
            logScan g Q β a c l = logScan g Q β a s [] + d' := by
        obtain ⟨l, rfl, m1, m2, rfl⟩ := (ih (g o β) hs').2 ⟨hd, hd', k3, k4⟩
        refine ⟨(s, o) :: l, rfl, List.pairwise_cons.2 ⟨fun e he => (m2 e he).1, m1⟩, ?_, rfl⟩
        exact List.forall_mem_cons.2 ⟨⟨hs, hs'⟩, fun e he => ⟨hs.trans (m2 e he).1, (m2 e he).2⟩⟩
      by_cases hQ : Q β
      · by_cases hn : ∀ x ∈ os.scanl (fun x o => g o x) (g o β), ¬ Q x
        · obtain ⟨l, m1, m2, m3, m4⟩ := key (a + d) 0 (by linarith) (by linarith) le_rfl (by linarith) (fun _ => rfl)
            fun h => (hn _ hne (h _ hne)).elim
          exact ⟨l, m1, m2, m3, m4.trans (by simp [logScan, hQ])⟩
        · obtain ⟨l, m1, m2, m3, m4⟩ := key a d le_rfl hac h1 h2 (fun h => (hn h).elim) fun h => h4 ⟨hQ, h⟩
          exact ⟨l, m1, m2, m3, m4.trans (by simp [logScan])⟩
      · by_cases hn : ∀ x ∈ os.scanl (fun x o => g o x) (g o β), Q x
        · obtain ⟨l, m1, m2, m3, m4⟩ := key (c - d) d (by linarith) (by linarith) h1 (by linarith)
            (fun h => (h _ hne (hn _ hne)).elim) fun _ => by ring
          exact ⟨l, m1, m2, m3, m4.trans (by simp [logScan, hQ])⟩
        · obtain ⟨l, m1, m2, m3, m4⟩ := key a d le_rfl hac h1 h2 (fun h => h3 ⟨hQ, h⟩) fun h => (hn h).elim
          exact ⟨l, m1, m2, m3, m4.trans (by simp [logScan])⟩

theorem exists_timeIn_iff (os : List O) (hac : a ≤ c) :
    (∃ (y : A) (h : Hist (steady A) (fun o u w => w = g o u) a c β y), h.ops.map Prod.snd = os ∧ h.TimeIn Q a c d) ↔
    0 ≤ d ∧ d ≤ c - a ∧ ((∀ x ∈ os.scanl (fun x o => g o x) β, ¬ Q x) → d = 0) ∧
      ((∀ x ∈ os.scanl (fun x o => g o x) β, Q x) → d = c - a) := by
  rw [← exists_logScan_eq_iff g Q β os hac]
  have scan {y} (h : Hist (steady A) (fun o u w => w = g o u) a c β y) :
      h.TimeIn Q a c (logScan g Q β a c h.ops) :=
    timeIn_logScan (q := id) (fun _ _ _ e => e) Q h (keptOnSegments_of_constant (fun hp => hp) id h)
  constructor
  · rintro ⟨y, h, rfl, hd⟩
    exact ⟨h.ops, rfl, h.ops_sorted, fun e he => h.ops_time he, (scan h).unique hd⟩
  · rintro ⟨l, rfl, h1, h2, rfl⟩
    obtain ⟨y, h, rfl⟩ := exists_hist_of_log g l β hac h1 h2
    exact ⟨y, h, rfl, scan h⟩

theorem timeIn_fixed_iff (os : List O) (hac : a < c) :
    {d | ∃ (y : A) (h : Hist (steady A) (fun o u w => w = g o u) a c β y),
      h.ops.map Prod.snd = os ∧ h.TimeIn Q a c d}.Subsingleton ↔
    (∀ x ∈ os.scanl (fun x o => g o x) β, ¬ Q x) ∨ ∀ x ∈ os.scanl (fun x o => g o x) β, Q x := by
  have h0 := sub_pos.2 hac
  constructor
  · intro H
    by_contra! hn
    refine h0.ne (H ((exists_timeIn_iff g Q β os hac.le).2 ⟨le_rfl, h0.le, fun _ => rfl, fun h => ?_⟩)
      ((exists_timeIn_iff g Q β os hac.le).2 ⟨h0.le, le_rfl, fun h => ?_, fun _ => rfl⟩))
    · obtain ⟨x, hx, hx'⟩ := hn.2
      exact (hx' (h x hx)).elim
    · obtain ⟨x, hx, hx'⟩ := hn.1
      exact (h x hx hx').elim
  · rintro H d hd d' hd'
    obtain ⟨-, -, h1, h2⟩ := (exists_timeIn_iff g Q β os hac.le).1 hd
    obtain ⟨-, -, h1', h2'⟩ := (exists_timeIn_iff g Q β os hac.le).1 hd'
    rcases H with H | H
    · rw [h1 H, h1' H]
    · rw [h2 H, h2' H]

end Cascade.Histories.Time
