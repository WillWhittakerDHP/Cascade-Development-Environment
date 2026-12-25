import CascadeMemory.Settling.Policies.KonigBridge
import CascadeMemory.Choice.Transversal.Compactness

/-!
# When some policy settles eventually

With countably many accessible two-valued tests and a nonempty response type, some policy settles every case of the
family eventually exactly when every case has a finite local certificate (`exists_settlesEventually_iff`): finitely many
of the tests whose outcomes at the case leave a set of cases with a common acceptable response.  Countability is needed:
on an uncountable set the tests "is it `i`?" certify every case, and no policy settles them all eventually
(`not_settlesEventually_of_uncountable`).

A policy that settles stops.  Guesses that are right from some reading on, with nothing to show when, are characterized
by `Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.exists_limit_guess_iff`.
-/

set_option autoImplicit false

namespace Cascade.Settling.Policies.Closure

open _root_.Inquiry.Resolution Choice.Transversal.Compactness

variable {X Y ι : Type} {R : X → Y → Prop} {t : ι → X → Bool} {A : Set ι} {Γ : Set X}

theorem exists_finset_run_eq {p : Closure.Policy ι Y} (hp : ∀ h i, p h = .inl i → i ∈ A) (c : X) (k : ℕ) :
    ∃ F : Finset ι, ↑F ⊆ A ∧ ∀ c', (∀ i ∈ F, t i c' = t i c) → run t p c' k = run t p c k := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨F, hF, h⟩ := ih
    cases hk : p (run t p c k) with
    | inl i =>
      refine ⟨insert i F, by simpa [Set.insert_subset_iff] using ⟨hp _ _ hk, hF⟩, fun c' hc' => ?_⟩
      have hr := h c' fun j hj => hc' j (Finset.mem_insert_of_mem hj)
      rw [run_succ_inl hk, run_succ_inl (hr ▸ hk), hr, hc' i (Finset.mem_insert_self ..)]
    | inr y => exact ⟨F, hF, fun c' hc' => by rw [run_succ_inr hk, run_succ_inr (h c' hc' ▸ hk), h c' hc']⟩

theorem exists_settlesEventually_iff [Nonempty Y] (hA : A.Countable) :
    (∃ p : Closure.Policy ι Y, (∀ h i, p h = .inl i → i ∈ A) ∧ SettlesEventually R t p Γ) ↔
      LocallyCertified (mentionSome R) t A Γ := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ c hc
    obtain ⟨k, y, -, hy⟩ := h c hc
    obtain ⟨F, hF, hr⟩ := exists_finset_run_eq (t := t) hp c k
    exact ⟨F, hF, y, fun c' hc' => hy c' hc'.1 (hr c' hc'.2)⟩
  · intro h
    obtain rfl | hne := A.eq_empty_or_nonempty
    · obtain rfl | ⟨c, hc⟩ := Γ.eq_empty_or_nonempty
      · exact ⟨fun _ => .inr (Classical.arbitrary Y), by simp, fun _ h => h.elim⟩
      · obtain ⟨F, hF, y, hy⟩ := h c hc
        exact ⟨fun _ => .inr y, by simp, fun _ _ => ⟨0, y, rfl, fun c' hc' _ =>
          hy c' ⟨hc', fun i hi => (hF hi).elim⟩⟩⟩
    obtain ⟨a, rfl⟩ := hA.exists_eq_range hne
    let rec' (n : ℕ) (c : X) : List Bool := (List.range n).map fun k => t (a k) c
    let p : Closure.Policy ι Y := fun h =>
      if H : ∃ y, ∀ c ∈ Γ, rec' h.length c = h → R c y then .inr H.choose else .inl (a h.length)
    have hrun (c : X) (k : ℕ) : rec' (run t p c k).length c = run t p c k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        by_cases H : ∃ y, ∀ c' ∈ Γ, rec' (run t p c k).length c' = run t p c k → R c' y
        · rwa [run_succ_inr (dif_pos H)]
        · rw [run_succ_inl (dif_neg H)]
          simpa [rec', List.range_succ] using ih
    refine ⟨p, fun h i hi => ?_, fun c hc => ?_⟩
    · simp only [p] at hi
      split at hi
      · cases hi
      · exact ⟨_, Sum.inl.inj hi⟩
    · have hstop : ∃ k, Stopped t p c k := by
        by_contra! hn
        obtain ⟨F, hF, y, hy⟩ := h c hc
        choose! n hn' using fun i (hi : i ∈ F) => hF hi
        let N := F.sup n + 1
        have hl := length_run_of_not_stopped N (hn N)
        refine hn N ⟨_, dif_pos ⟨y, fun c' hc' he => hy c' ⟨hc', fun i hi => ?_⟩⟩⟩
        rw [hl, ← hrun c N, hl] at he
        have := List.map_eq_map_iff.1 he (n i) (List.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi)))
        simpa [hn' i hi] using this
      obtain ⟨k, y, hy⟩ := hstop
      refine ⟨k, y, hy, fun c' hc' he => ?_⟩
      simp only [p] at hy
      split at hy
      · next H =>
        cases hy
        exact H.choose_spec c' hc' (he ▸ hrun c' k)
      · cases hy

theorem not_settlesEventually_of_uncountable [DecidableEq X] [Uncountable X] :
    LocallyCertified (mentionSome fun x y : X => x = y) (fun i x => decide (x = i)) Set.univ Set.univ ∧
      ∀ p : Closure.Policy X X, ¬ SettlesEventually (fun x y => x = y) (fun i x => decide (x = i)) p Set.univ := by
  refine ⟨fun x _ => ⟨{x}, by simp, x, fun y hy => by simpa using hy.2 x (by simp)⟩, fun p hp => ?_⟩
  let D : Set X := {i | ∃ k : ℕ, p (List.replicate k false) = .inl i}
  have hD : D.Countable := by
    refine (Set.countable_range fun k : ℕ => (p (List.replicate k false)).elim id id).mono ?_
    rintro i ⟨k, hk⟩
    exact ⟨k, by simp [hk]⟩
  have hne {S : Set X} (hS : S.Countable) : Sᶜ.Nonempty :=
    Set.nonempty_compl.2 fun e => not_countable (Set.countable_univ_iff.1 (e ▸ hS))
  obtain ⟨x, hx⟩ := hne hD
  obtain ⟨y, hy⟩ := hne (hD.insert x)
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hy
  have hrun (k : ℕ) : ∃ m, ∀ z ∈ ({x, y} : Set X), run (fun i x => decide (x = i)) p z k = List.replicate m false := by
    induction k with
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      cases h : p (List.replicate m false) with
      | inl i =>
        refine ⟨m + 1, fun z hz => ?_⟩
        have hzi : z ≠ i := by
          rintro rfl
          obtain rfl | rfl := hz
          exacts [hx ⟨m, h⟩, hy.2 ⟨m, h⟩]
        rw [run_succ_inl (hm z hz ▸ h), hm z hz, List.replicate_succ']
        simp [hzi]
      | inr a => exact ⟨m, fun z hz => by rw [run_succ_inr (hm z hz ▸ h), hm z hz]⟩
  obtain ⟨k, a, -, ha⟩ := hp x trivial
  obtain ⟨m, hm⟩ := hrun k
  exact hy.1 ((ha y trivial ((hm y (.inr rfl)).trans (hm x (.inl rfl)).symm)).trans (ha x trivial rfl).symm)

end Cascade.Settling.Policies.Closure
