import CascadeMemory.DutyAssignment.Services.Selection
import CascadeMemory.Form.Splits.Closure.ExclusiveOr

/-!
# A light that every switch reverses

Operating any one of finitely many switches reverses the light iff the light shows their parity or its complement
(`reverses_iff_parity`).  A window that omits a switch leaves open whether the light should be on
(`required_light_open`; `none` is the light, `some k` a switch).  So, when every history is admitted and every setting
of the switches is owed, an adequate division exists iff some part's window holds the light and every switch
(`exists_adequate_iff`); there is none when each window omits a switch (`no_adequate`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection.Switches

open Form.Splits.LocalHull Form.Splits.Closure

variable {K : Type} [DecidableEq K]

theorem reverses_iff_parity [Fintype K] (f : (K → Bool) → Bool) :
    (∀ s k, f (Function.update s k (!s k)) = !f s) ↔ ∃ b, ∀ s, f s = xor b (parity s) := by
  refine ⟨fun hf => ⟨xor (f fun _ => false) (parity fun _ : K => false), fun s => ?_⟩, ?_⟩
  · suffices ∀ (T : Finset K) (s : K → Bool), (∀ k ∉ T, s k = false) →
        xor (f s) (parity s) = xor (f fun _ => false) (parity fun _ : K => false) by
      rw [← this Finset.univ s (by simp)]; simp
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun s h => by rw [show s = fun _ => false from funext fun k => h k (by simp)]
    | insert k T _ ih =>
      intro s h
      cases hk : s k
      · refine ih s fun j hj => ?_
        by_cases e : j = k
        · exact e ▸ hk
        · exact h j (by simp [e, hj])
      · rw [← ih (Function.update s k (!s k)) fun j hj => ?_, hf, parity_update]
        · simp
        · by_cases e : j = k
          · subst e; simp [hk]
          · simpa [e] using h j (by simp [e, hj])
  · rintro ⟨b, hb⟩ s k
    rw [hb, hb, parity_update]; simp

variable {f : (K → Bool) → Bool} (hf : ∀ s k, f (Function.update s k (!s k)) = !f s)

include hf in
theorem required_light_open (k : K) (x : Option K → Bool) (b : Bool) :
    ∃ y : Option K → Bool, (∀ i ≠ some k, y i = x i) ∧ f (fun j => y (some j)) = b := by
  by_cases h : f (fun j => x (some j)) = b
  · exact ⟨x, fun _ _ => rfl, h⟩
  · refine ⟨Function.update x (some k) (!x (some k)), fun i hi => Function.update_of_ne hi _ _, ?_⟩
    have := hf (fun j => x (some j)) k
    rw [show (fun j => Function.update x (some k) (!x (some k)) (some j)) =
      Function.update (fun j => x (some j)) k (!x (some k)) from funext fun j => by
        by_cases e : j = k <;> simp [e], this]
    cases b <;> simp_all

variable {J : Type} {u : J → Set (Option K)}

include hf in
theorem hull_eq_univ (hu : ∀ j, u j ≠ Set.univ) {S : Set (Option K → Bool)}
    (hS : ∀ x ∈ S, x none = f fun k => x (some k)) (hC : ∀ s, ∃ x ∈ S, (fun k => x (some k)) = s) :
    H u S = Set.univ := by
  refine Set.eq_univ_of_forall fun x j => ?_
  obtain ⟨_ | k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hu j)
  · obtain ⟨z, hz, hzx⟩ := hC fun k => x (some k)
    exact ⟨z, hz, fun | none, hi => (hk hi).elim | some i, _ => (congrFun hzx i).symm⟩
  obtain ⟨y, hyx, hy⟩ := required_light_open hf k x (x none)
  obtain ⟨z, hz, hzy⟩ := hC fun k => y (some k)
  refine ⟨z, hz, fun i hi => ?_⟩
  rw [← hyx i fun e => hk (e ▸ hi)]
  cases i with
  | none => rw [hyx _ (by simp), hS z hz, hzy, hy]
  | some i => exact (congrFun hzy i).symm

include hf in
theorem exists_adequate_iff :
    (∃ D, Adequate u Set.univ {x : Option K → Bool | x none = f fun k => x (some k)} (fun x k => x (some k))
      Set.univ D) ↔ ∃ j, u j = Set.univ := by
  rw [selection]
  constructor
  · rintro ⟨S, hS, hC, hH⟩
    by_contra! hu
    rw [hull_eq_univ hf hu (fun x hx => (hS hx).2) fun s => hC s trivial] at hH
    have := @hH (fun i => i.elim (!f fun _ => false) fun _ => false) ⟨trivial, trivial⟩
    simp at this
  · rintro ⟨j, hj⟩
    refine ⟨_, subset_rfl, fun s _ => ⟨fun i => i.elim (f s) s, ⟨trivial, rfl⟩, rfl⟩, fun x hx => ?_⟩
    obtain ⟨d, hd, h⟩ := hx.2 j
    exact (funext fun i => h i (hj ▸ trivial) : x = d) ▸ hd.2

include hf in
theorem no_adequate (hu : ∀ j, ∃ k, some k ∉ u j) :
    ¬ ∃ D, Adequate u Set.univ {x : Option K → Bool | x none = f fun k => x (some k)} (fun x k => x (some k))
      Set.univ D := fun h =>
  let ⟨j, hj⟩ := (exists_adequate_iff hf).1 h; let ⟨_, hk⟩ := hu j; hk (hj ▸ trivial)

end Cascade.DutyAssignment.Services.Selection.Switches
