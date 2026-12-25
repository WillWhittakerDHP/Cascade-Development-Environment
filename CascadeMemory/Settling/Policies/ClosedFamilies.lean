import CascadeMemory.Choice.Transversal.FiniteSubchoices
import CascadeMemory.Settling.Policies.BranchClosure
import CascadeMemory.Settling.Policies.EventualSettling

/-!
# Closed families of cases and unended branches

The tests are two-valued, and a family is closed when its outcome profiles form a closed set in the product over all
tests.  On a closed family every policy is closed (`closedOn_of_isClosed`).  For countably many tests, if some policy
settles the family eventually, the family is closed exactly when no such policy has an unended branch over it
(`isClosed_iff_no_branch`).  Both hypotheses are needed: `Examples.no_acceptable_response` has no settling policy, and
`Examples.countable_support` uncountably many tests.  Where every case stops, the two forms of closure of a policy,
along one coherent branch and stage by stage, agree (`closedOn_iff_closedLitOn`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Policies.Closure

open _root_.Inquiry.Resolution Choice.Transversal.Compactness

variable {X Y ι : Type} {R : X → Y → Prop} {t : ι → X → Bool} {Γ : Set X} {p : Closure.Policy ι Y}

theorem closedOn_iff_closedLitOn (hstop : ∀ c ∈ Γ, ∃ k, Stopped t p c k) : ClosedOn t p Γ ↔ ClosedLitOn t p Γ := by
  refine ⟨fun h g hg => ?_, closedOn_of_closedLitOn⟩
  obtain ⟨K, hK⟩ := (closedOn_iff_uniform_bound hstop).1 h
  obtain ⟨hn, c, hc, hr⟩ := hg K
  obtain ⟨y, hy⟩ := hK c hc
  exact (hn y (hr ▸ hy)).elim

theorem run_profile (c : X) (k : ℕ) : run (fun i (z : ι → Bool) => z i) p (fun i => t i c) k = run t p c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih]

theorem closedOn_of_isClosed (hΓ : IsClosed ((fun c i => t i c) '' Γ)) (p : Closure.Policy ι Y) : ClosedOn t p Γ := by
  intro h hb
  choose hn c hc hr using hb
  obtain ⟨_, ⟨x, hx, rfl⟩, hz⟩ := hΓ.isCompact.ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map fun k i => t i (c k))
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun k => ⟨_, hc k, rfl⟩)))
  refine ⟨x, hx, fun k => ?_⟩
  obtain ⟨F, -, hF⟩ := exists_finset_run_eq (t := t) (p := p) (A := Set.univ) (by simp) x k
  have h1 : ∀ᶠ m in (Filter.hyperfilter ℕ : Filter ℕ), ∀ i ∈ F, t i (c m) = t i x :=
    F.eventually_all.2 fun i _ => (tendsto_pi_nhds.1 hz i).eventually (p := (· = t i x)) (by simp)
  obtain ⟨m, hm, hk⟩ := (h1.and
    (Filter.hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop k))).exists
  rw [← hF _ hm, hr m k hk]

theorem isClosed_iff_no_branch [Countable ι] (hp : ∃ p : Closure.Policy ι Y, SettlesEventually R t p Γ) :
    IsClosed ((fun c i => t i c) '' Γ) ↔
      ∀ p : Closure.Policy ι Y, SettlesEventually R t p Γ → ¬ ∃ h, IsBranch t p Γ h := by
  refine ⟨fun h p hs => (BranchClosure.closedOn_iff_no_branch fun c hc =>
    let ⟨k, y, hy, _⟩ := hs c hc; ⟨k, y, hy⟩).1 (closedOn_of_isClosed h p), fun H => ?_⟩
  classical
  refine isClosed_of_closure_subset fun z hz => by_contra fun hzΓ => ?_
  rw [mem_closure_profile_iff] at hz
  have hne c (hc : c ∈ Γ) : ∃ i, t i c ≠ z i := by
    by_contra! h
    exact hzΓ ⟨c, hc, funext h⟩
  obtain ⟨p₀, hp₀⟩ := hp
  obtain ⟨c₀, hc₀, -⟩ := hz ∅
  obtain ⟨i₀, -⟩ := hne c₀ hc₀
  obtain ⟨-, y₀, -⟩ := hp₀ c₀ hc₀
  have : Nonempty Y := ⟨y₀⟩
  have : Nonempty ι := ⟨i₀⟩
  -- ask also for a test on which the case differs from `z`
  obtain ⟨q, -, hq⟩ := (exists_settlesEventually_iff (R := fun c (y : ι × Y) => R c y.2 ∧ t y.1 c ≠ z y.1)
    (t := t) (Γ := Γ) Set.countable_univ).2 fun c hc => by
      obtain ⟨F, -, y, hy⟩ := (exists_settlesEventually_iff (t := t) Set.countable_univ).1 ⟨p₀, by simp, hp₀⟩ c hc
      obtain ⟨i, hi⟩ := hne c hc
      exact ⟨insert i F, by simp, (i, y), fun c' hc' => ⟨hy c' ⟨hc'.1, fun j hj => hc'.2 j (by simp_all)⟩,
        by rw [hc'.2 i (by simp)]; exact hi⟩⟩
  have hr {X' : Type} (s : ι → X' → Bool) (c : X') (k : ℕ) :
      run s (fun r => (q r).map id Prod.snd) c k = run s q c k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [run, ih]; cases q (run s q c k) <;> rfl
  let e (i : ι) (z : ι → Bool) := z i
  refine H (fun r => (q r).map id Prod.snd) (fun c hc => ?_) ⟨run e q z, fun k => ⟨fun y hy => ?_, ?_⟩⟩
  · obtain ⟨k, y, hy, h⟩ := hq c hc
    exact ⟨k, y.2, by simp [hr, hy], fun c' hc' he => (h c' hc' (by simpa only [hr] using he)).1⟩
  · obtain ⟨F, -, hF⟩ := exists_finset_run_eq (t := e) (p := q) (A := Set.univ) (by simp) z k
    cases hq' : q (run e q z k) with
    | inl i => simp [hq'] at hy
    | inr y' =>
      obtain ⟨c, hc, h⟩ := hz (insert y'.1 F)
      have h1 := (run_profile c k).symm.trans (hF (fun i => t i c) fun i hi => h i (by simp [hi]))
      obtain ⟨k', y'', hy'', h2⟩ := hq c hc
      have h3 : y'' = y' := by
        have a := run_stable (h1 ▸ hq' : q (run t q c k) = _) k'
        have b := run_stable hy'' k
        rw [Nat.add_comm, a] at b
        rw [← b, h1, hq'] at hy''
        exact (Sum.inr.inj hy'').symm
      exact (h2 c hc rfl).2 (h3 ▸ h y'.1 (by simp))
  · choose F _ hF using exists_finset_run_eq (t := e) (p := q) (A := Set.univ) (by simp) z
    obtain ⟨c, hc, h⟩ := hz ((Finset.range (k + 1)).biUnion F)
    refine ⟨c, hc, fun j hj => ?_⟩
    rw [hr, ← run_profile]
    exact hF j _ fun i hi => h i (Finset.mem_biUnion.2 ⟨j, by simp; omega, hi⟩)

namespace Examples

theorem no_acceptable_response :
    (∀ p : Closure.Policy ℕ Bool, ¬ SettlesEventually (fun _ _ => False) Drawers.t p Drawers.W) ∧
      ¬ IsClosed ((fun c i => Drawers.t i c) '' Drawers.W) :=
  ⟨fun _ h => let ⟨_, _, _, h⟩ := h (some 0) ⟨0, rfl⟩; h (some 0) ⟨0, rfl⟩ rfl,
    fun h => Drawers.search_not_closed_W (closedOn_of_isClosed h _)⟩

theorem countable_support [Uncountable ι] :
    (∀ p : Closure.Policy ι Y, ClosedOn (fun i (x : ι → Bool) => x i) p {x | {i | x i = true}.Countable}) ∧
      ¬ IsClosed ((fun x i => x i) '' {x : ι → Bool | {i | x i = true}.Countable}) := by
  classical
  refine ⟨fun p h hb => ?_, fun h => ?_⟩
  · have hs {k i} (hi : p (h k) = .inl i) {m} (hm : k < m) {c : ι → Bool}
        (hc : ∀ j ≤ m, run (fun i x => x i) p c j = h j) : h (k + 1) = h k ++ [c i] := by
      rw [← hc _ hm, ← hc k hm.le]; exact run_succ_inl (hc k hm.le ▸ hi)
    let x (i : ι) : Bool := decide (∃ k, p (h k) = .inl i ∧ h (k + 1) = h k ++ [true])
    refine ⟨x, ?_, fun k => ?_⟩
    · refine (Set.countable_range fun k => (p (h k)).elim some fun _ => Option.none).preimage
        (Option.some_injective ι) |>.mono ?_
      intro i hi
      obtain ⟨k, hk, -⟩ := of_decide_eq_true hi
      exact ⟨k, by simp [hk]⟩
    · induction k with
      | zero => obtain ⟨-, c, -, hc⟩ := hb 0; exact hc 0 le_rfl
      | succ k ih =>
        cases hi : p (h k) with
        | inr y => exact ((hb k).1 y hi).elim
        | inl i =>
          rw [run_succ_inl (ih ▸ hi), ih]
          obtain ⟨-, c, -, hc⟩ := hb (k + 1)
          rw [hs hi (Nat.lt_succ_self k) hc]
          congr 2
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          refine ⟨fun ⟨k', hk', he⟩ => ?_, fun hci => ⟨k, hi, by rw [hs hi (Nat.lt_succ_self k) hc, hci]⟩⟩
          obtain ⟨-, d, -, hd⟩ := hb (max k k' + 1)
          have h1 := (hs hi (by omega) hd).symm.trans (hs hi (Nat.lt_succ_self k) hc)
          have h2 := (hs hk' (by omega) hd).symm.trans he
          simp_all
  · have : (fun _ => true) ∈ closure ((fun x i => x i) '' {x : ι → Bool | {i | x i = true}.Countable}) :=
      (mem_closure_profile_iff (t := fun i (x : ι → Bool) => x i)).2 fun F =>
        ⟨fun i => decide (i ∈ F), by simpa using F.countable_toSet, by simp⟩
    rw [h.closure_eq] at this
    simp [Set.countable_univ_iff] at this

end Examples

end Cascade.Settling.Policies.Closure
