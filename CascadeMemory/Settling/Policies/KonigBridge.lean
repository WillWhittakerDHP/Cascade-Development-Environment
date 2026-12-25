import CascadeMemory.Settling.Policies.Drawers

/-!
# Closed policies and uniform bounds on stopping times

A policy reads the record of outcomes so far and either asks a test `t : ι → X → O` or answers in `Y`.  It is closed on
`Γ` when each of its unstopped branches over `Γ` is the whole run of one case of `Γ` (`IsBranch`, `ClosedOn`).

* `closedOn_iff_uniform_bound`: if the tests have finitely many outcomes and every case of `Γ` eventually stops, `p` is
  closed on `Γ` iff there is a uniform stage `K` by which every case has stopped.  Only the forward direction, König's
  lemma, needs finitely many outcomes (`closedOn_of_uniform_bound`).
* `settleable_of_uniform_bound`: if `Y` is nonempty and `p` settles `Γ` eventually, a uniform bound `K` gives a
  well-founded strategy with at most `K` readings that settles `Γ`, whatever the outcomes.
* `settleable_of_closed`: hence, with finitely many outcomes and `Y` nonempty, a policy closed on `Γ` that settles
  `Γ` eventually makes `Γ` settleable within some `K`.
* `closedOn_of_closedLitOn`: the stage-by-stage form `ClosedLitOn` implies `ClosedOn`.
* For the drawers, `search` is not closed on `W` (`search_not_closed_W`), and so has no uniform bound there; it is
  closed on all the cases (`search_closed_univ`), which it does not settle eventually
  (`Drawers.no_policy_settles_unwarranted`).
-/

namespace Cascade.Settling.Policies.Closure

open Remedies
open Settling

variable {X Y ι O : Type}

/-- `p` has answered on `c` by stage `k`. -/
def Stopped (t : ι → X → O) (p : List O → ι ⊕ Y) (c : X) (k : ℕ) : Prop :=
  ∃ y, p (run t p c k) = .inr y

/-- `h` is an unstopped branch of `p` over `Γ`: at every stage `k` the policy has not answered at
`h k`, and the stretch `h 0, …, h k` is the run of some case of `Γ`. -/
def IsBranch (t : ι → X → O) (p : List O → ι ⊕ Y) (Γ : Set X) (h : ℕ → List O) : Prop :=
  ∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, ∀ j ≤ k, run t p c j = h j

/-- `p` is closed on `Γ`: every unstopped branch over `Γ` is the run of a single case of `Γ`. -/
def ClosedOn (t : ι → X → O) (p : List O → ι ⊕ Y) (Γ : Set X) : Prop :=
  ∀ h, IsBranch t p Γ h → ∃ c ∈ Γ, ∀ k, run t p c k = h k

/-- The stage-by-stage form: each `h k` separately is an unstopped record of some case
(no coherence between stages required). -/
def IsRunLit (t : ι → X → O) (p : List O → ι ⊕ Y) (Γ : Set X) (h : ℕ → List O) : Prop :=
  ∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, run t p c k = h k

def ClosedLitOn (t : ι → X → O) (p : List O → ι ⊕ Y) (Γ : Set X) : Prop :=
  ∀ h, IsRunLit t p Γ h → ∃ c ∈ Γ, ∀ k, run t p c k = h k

theorem closedOn_of_closedLitOn {t : ι → X → O} {p : List O → ι ⊕ Y} {Γ : Set X}
    (hl : ClosedLitOn t p Γ) : ClosedOn t p Γ := fun h hb =>
  hl h fun k => ⟨(hb k).1, let ⟨c, hc, hj⟩ := (hb k).2; ⟨c, hc, hj k le_rfl⟩⟩

/-! ## Runs -/

section Runs

variable {t : ι → X → O} {p : List O → ι ⊕ Y} {c : X}

theorem run_succ_inl {k : ℕ} {i : ι} (h : p (run t p c k) = .inl i) :
    run t p c (k + 1) = run t p c k ++ [t i c] := by
  simp only [run, h]

theorem run_succ_inr {k : ℕ} {y : Y} (h : p (run t p c k) = .inr y) :
    run t p c (k + 1) = run t p c k := by
  simp only [run, h]

theorem run_stable {k : ℕ} {y : Y} (h : p (run t p c k) = .inr y) :
    ∀ d, run t p c (k + d) = run t p c k
  | 0 => rfl
  | d + 1 => by
      rw [← Nat.add_assoc, run_succ_inr (y := y) (by rw [run_stable h d]; exact h), run_stable h d]

theorem stopped_mono {j k : ℕ} (hs : Stopped t p c j) (hjk : j ≤ k) : Stopped t p c k := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact ⟨y, by rw [run_stable hy d]; exact hy⟩

theorem run_prefix_succ (k : ℕ) : run t p c k <+: run t p c (k + 1) := by
  cases h : p (run t p c k) with
  | inl i => rw [run_succ_inl h]; exact List.prefix_append _ _
  | inr y => rw [run_succ_inr h]

theorem run_prefix {j : ℕ} : ∀ k, j ≤ k → run t p c j <+: run t p c k
  | 0, hj => by
      have : j = 0 := by omega
      subst this; exact List.prefix_refl _
  | k + 1, hj => by
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (run_prefix k (by omega)).trans (run_prefix_succ k)
      · have : j = k + 1 := by omega
        subst this; exact List.prefix_refl _

theorem exists_inl_of_not_stopped {k : ℕ} (h : ¬ Stopped t p c k) :
    ∃ i, p (run t p c k) = .inl i := by
  cases hp : p (run t p c k) with
  | inl i => exact ⟨i, rfl⟩
  | inr y => exact (h ⟨y, hp⟩).elim

theorem length_run_of_not_stopped : ∀ k, ¬ Stopped t p c k → (run t p c k).length = k
  | 0, _ => rfl
  | k + 1, h => by
      have hk : ¬ Stopped t p c k := fun hs => h (stopped_mono hs (Nat.le_succ k))
      obtain ⟨i, hi⟩ := exists_inl_of_not_stopped hk
      rw [run_succ_inl hi, List.length_append, length_run_of_not_stopped k hk]; rfl

theorem length_run_le (c : X) (k : ℕ) : (run t p c k).length ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [run]; split <;> grind

theorem settlesEventually_iff {R : X → Y → Prop} {Γ : Set X} :
    SettlesEventually R t p Γ ↔ ∀ c ∈ Γ, ∃ k y, p (run t p c k) = .inr y ∧ R c y := by
  refine ⟨fun h c hc => let ⟨k, y, hy, hR⟩ := h c hc; ⟨k, y, hy, hR c hc rfl⟩, fun h c hc => ?_⟩
  obtain ⟨k, y, hy, -⟩ := h c hc
  refine ⟨k, y, hy, fun c' hc' he => ?_⟩
  obtain ⟨k', y', hy', hR⟩ := h c' hc'
  have : y' = y := Sum.inr.inj
    (hy'.symm.trans (by rw [← run_stable hy' k, Nat.add_comm, run_stable (he ▸ hy) k', he, hy]))
  exact this ▸ hR

end Runs

variable {R : X → Y → Prop} {t : ι → X → O} {p : List O → ι ⊕ Y} {Γ : Set X} {A : Set ι}

/-! ## Closed policies and uniform bounds -/

theorem closedOn_of_uniform_bound {K : ℕ} (hK : ∀ c ∈ Γ, Stopped t p c K) : ClosedOn t p Γ := by
  intro h hb
  obtain ⟨hns, c, hc, hj⟩ := hb K
  obtain ⟨y, hy⟩ := hK c hc
  exact (hns y (by rw [← hj K le_rfl]; exact hy)).elim

theorem closedOn_iff_uniform_bound [Finite O] (hstop : ∀ c ∈ Γ, ∃ k, Stopped t p c k) :
    ClosedOn t p Γ ↔ ∃ K, ∀ c ∈ Γ, Stopped t p c K := by
  refine ⟨fun hcl => ?_, fun ⟨_, hK⟩ => closedOn_of_uniform_bound hK⟩
  by_contra! hno
  simp only [Stopped, not_exists] at hno
  let S (k : ℕ) : Set X := {c | c ∈ Γ ∧ ∀ y, p (run t p c k) ≠ .inr y}
  have hS : Antitone S := antitone_nat_of_succ_le fun k c ⟨hc, h⟩ =>
    ⟨hc, fun y hy => h y (by rw [run_stable hy 1]; exact hy)⟩
  have : (⨅ k, Filter.principal (S k)).NeBot := Filter.iInf_neBot_of_directed'
    (directed_of_isDirected_le fun _ _ h => Filter.principal_mono.2 (hS h)) fun k =>
      Filter.principal_neBot_iff.2 (hno k)
  let U := Ultrafilter.of (⨅ k, Filter.principal (S k))
  have hU k : ∀ᶠ c in U, c ∈ S k :=
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem k (Filter.mem_principal_self _))
  choose h _ hh using fun k => (Ultrafilter.eventually_exists_mem_iff (f := U)
    (P := fun r c => run t p c k = r) (List.finite_length_le O k)).1 (.of_forall fun c => ⟨_, length_run_le c k, rfl⟩)
  have hb k : ∃ c ∈ S k, ∀ j ≤ k, run t p c j = h j :=
    ((hU k).and ((Set.finite_Iic k).eventually_all.2 fun j _ => hh j)).exists
  obtain ⟨c, hc, hr⟩ := hcl h fun k =>
    let ⟨c, hc, hr⟩ := hb k; ⟨hr k le_rfl ▸ hc.2, c, hc.1, hr⟩
  obtain ⟨k, y, hy⟩ := hstop c hc
  obtain ⟨c', hc', hr'⟩ := hb k
  exact hc'.2 y (by rw [hr' k le_rfl, ← hr k, hy])

/-! ## From a uniform bound to a well-founded strategy -/

theorem settleable_of_run_eq [Nonempty Y] (hA : ∀ r i, p r = .inl i → i ∈ A) (n m : ℕ) (r : List O)
    (hr : ∀ c ∈ Γ, run t p c m = r) (h : ∀ c ∈ Γ, ∃ y, p (run t p c (m + n)) = .inr y ∧ R c y) :
    Settleable R t A n Γ := by
  induction n generalizing m r Γ with
  | zero =>
    rw [settleable_zero_iff]
    obtain rfl | ⟨c, hc⟩ := Γ.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary Y, by simp⟩
    obtain ⟨y, hy, -⟩ := h c hc
    refine ⟨y, fun c' hc' => ?_⟩
    obtain ⟨y', hy', hR⟩ := h c' hc'
    rw [Nat.add_zero, hr _ hc] at hy
    rw [Nat.add_zero, hr _ hc', hy] at hy'
    exact Sum.inr.inj hy' ▸ hR
  | succ n ih =>
    rw [settleable_succ_iff]
    cases hp : p r with
    | inr y =>
      refine .inl ⟨y, fun c hc => ?_⟩
      obtain ⟨y', hy', hR⟩ := h c hc
      rw [run_stable (y := y) (hr c hc ▸ hp), hr c hc, hp] at hy'
      exact Sum.inr.inj hy' ▸ hR
    | inl i =>
      refine .inr ⟨i, hA r i hp, fun o => ih (m + 1) (r ++ [o]) (fun c hc => ?_) fun c hc => ?_⟩
      · rw [run, hr c hc.1, hp, ← hc.2]
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using h c hc.1

theorem settleable_of_uniform_bound [Nonempty Y] (hA : ∀ r i, p r = .inl i → i ∈ A) (hset : SettlesEventually R t p Γ)
    {K : ℕ} (hK : ∀ c ∈ Γ, Stopped t p c K) : Settleable R t A K Γ :=
  settleable_of_run_eq hA K 0 [] (fun _ _ => rfl) fun c hc => by
    obtain ⟨y, hy⟩ := hK c hc
    obtain ⟨k, y', hy', hR⟩ := settlesEventually_iff.1 hset c hc
    have : y' = y := Sum.inr.inj (hy'.symm.trans (by rw [← run_stable hy' K, Nat.add_comm, run_stable hy k, hy]))
    exact ⟨y, by rwa [Nat.zero_add], this ▸ hR⟩

theorem settleable_of_closed [Finite O] [Nonempty Y] (hA : ∀ r i, p r = .inl i → i ∈ A)
    (hset : SettlesEventually R t p Γ) (hcl : ClosedOn t p Γ) :
    ∃ K, (∀ c ∈ Γ, Stopped t p c K) ∧ Settleable R t A K Γ := by
  obtain ⟨K, hK⟩ := (closedOn_iff_uniform_bound
    (fun c hc => let ⟨k, y, hk, _⟩ := hset c hc; ⟨k, y, hk⟩)).1 hcl
  exact ⟨K, hK, settleable_of_uniform_bound hA hset hK⟩

/-! ## The drawers -/

namespace Examples.Drawers

open Settling.Policies.Drawers (Case W search)

/-- The record of `k` misses. -/
def allMiss (k : ℕ) : List Bool := List.replicate k false

theorem isBranch_allMiss_W : IsBranch Drawers.t search W allMiss := by
  intro k
  refine ⟨fun y => by simp [allMiss, search], some k, ⟨k, rfl⟩, fun j hj => ?_⟩
  exact Drawers.run_search_before k j hj

theorem allMiss_not_realized_W : ¬ ∃ c ∈ W, ∀ k, run Drawers.t search c k = allMiss k := by
  rintro ⟨_, ⟨m, rfl⟩, hall⟩
  have h := hall (m + 1)
  rw [Drawers.run_search_hit] at h
  have : true ∈ allMiss (m + 1) := by rw [← h]; simp
  simp [allMiss] at this

theorem search_not_closed_W : ¬ ClosedOn Drawers.t search W := fun hcl =>
  allMiss_not_realized_W (hcl _ isBranch_allMiss_W)

theorem run_search_none : ∀ k, run Drawers.t search none k = List.replicate k false
  | 0 => rfl
  | k + 1 => by
      have hs : search (run Drawers.t search none k) = .inl k := by
        rw [run_search_none k]; simp [search]
      simp only [run, hs]
      rw [run_search_none k, List.replicate_succ']
      simp [Drawers.t]

theorem run_search_of_no_hit (c : Case) :
    ∀ k, true ∉ run Drawers.t search c k → run Drawers.t search c k = List.replicate k false
  | 0, _ => rfl
  | k + 1, h => by
      by_cases hq : true ∈ run Drawers.t search c k
      · exfalso; apply h
        have hs : search (run Drawers.t search c k) =
            .inr (decide (Even ((run Drawers.t search c k).length - 1))) := by simp [search, hq]
        simp only [run, hs]; exact hq
      · have e := run_search_of_no_hit c k hq
        have hs : search (run Drawers.t search c k) = .inl k := by rw [e]; simp [search]
        simp only [run, hs] at h ⊢
        rw [e] at h ⊢
        have htk : Drawers.t k c = «false» := by
          cases htk : Drawers.t k c
          · rfl
          · exfalso; apply h; simp [htk]
        rw [htk, List.replicate_succ']

theorem search_closed_univ : ClosedOn Drawers.t search Set.univ := by
  intro h hb
  refine ⟨none, trivial, fun k => ?_⟩
  obtain ⟨hns, c, -, hc⟩ := hb k
  have hck := hc k le_rfl
  rw [run_search_none, ← hck]
  symm
  apply run_search_of_no_hit
  intro htrue
  apply hns (decide (Even ((h k).length - 1)))
  rw [← hck]; simp [search, htrue]

end Examples.Drawers

end Cascade.Settling.Policies.Closure
