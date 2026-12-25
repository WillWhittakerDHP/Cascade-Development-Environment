import CascadeMemory.ChoiceSystem.Predecessor.Computable
import CascadeMemory.ChoiceSystem.Viability.FormedPresents

/-!
# Histories read at their first state

The `n`-step formed set is the set of first states of admitted `n`-step histories, and the viability
kernel is the set of first states of infinite admitted runs.  Every finite history extends by a step
exactly when the kernel is all of admission.

A system in which every state only stays put and one in which every state only changes can have the same
kernel; counting only steps to another state leaves nothing of the first kernel and all of the second
(`persistence_or_change`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.FormedPresents

open Predecessor (P iter V HasRun)

variable {S X : Type} (T : Sys S X)

/-- `r 0, …, r n` are admitted and each steps to the next; later values of `r` do not matter. -/
def IsHistory (n : ℕ) (r : ℕ → S) : Prop :=
  (∀ k ≤ n, r k ∈ T.adm) ∧ ∀ k < n, ∃ x, T.step (r k) x (r (k + 1))

theorem mem_iter_iff_isHistory {n : ℕ} {s : S} :
    s ∈ iter (viabChoice T) n ↔ ∃ r, r 0 = s ∧ IsHistory T n r := by
  induction n generalizing s with
  | zero => exact ⟨fun h => ⟨fun _ => s, rfl, fun _ _ => h, by simp⟩, fun ⟨r, h0, h, _⟩ => h0 ▸ h 0 le_rfl⟩
  | succ n ih =>
    rw [mem_iter_viabChoice_succ_iff]
    constructor
    · rintro ⟨hs, x, t, hst, ht⟩
      obtain ⟨r, rfl, ha, hr⟩ := ih.1 ht
      refine ⟨fun k => k.casesOn s r, rfl, fun k hk => ?_, fun k hk => ?_⟩
      · cases k with
        | zero => exact hs
        | succ k => exact ha k (by omega)
      · cases k with
        | zero => exact ⟨x, hst⟩
        | succ k => exact hr k (by omega)
    · rintro ⟨r, rfl, ha, hr⟩
      obtain ⟨x, hx⟩ := hr 0 (by omega)
      exact ⟨ha 0 (by omega), x, r 1, hx, ih.2 ⟨fun k => r (k + 1), rfl,
        fun k hk => ha _ (by omega), fun k hk => hr _ (by omega)⟩⟩

theorem mem_V_iff_hasRun {s : S} : s ∈ V (viabChoice T) ↔ HasRun (viabChoice T) s := by
  constructor
  · intro hs
    choose x t hst ht using fun s : V (viabChoice T) => exists_step_of_mem_V T s.2
    let f : V (viabChoice T) → V (viabChoice T) := fun s => ⟨t s, ht s⟩
    have adm (s : V (viabChoice T)) : s.1 ∈ T.adm := Predecessor.V_sub_adm _ s.2
    refine ⟨fun n => (f^[n] ⟨s, hs⟩).1, rfl, fun n => ⟨adm _, (x _, t _), ⟨hst _, adm (f _)⟩,
      congrArg Subtype.val (Function.iterate_succ_apply' f n _)⟩⟩
  · refine fun h => (P _).le_gfp (a := {s | HasRun (viabChoice T) s}) ?_ h
    rintro _ ⟨r, rfl, hr⟩
    obtain ⟨ha, c, hc, h1⟩ := hr 0
    exact ⟨ha, c, hc, by rintro _ h; exact ⟨fun n => r (n + 1), h1.trans h.symm, fun n => hr (n + 1)⟩⟩

theorem forall_history_extends_iff :
    (∀ n r, IsHistory T n r → ∃ r', (∀ k ≤ n, r' k = r k) ∧ IsHistory T (n + 1) r') ↔
      V (viabChoice T) = T.adm := by
  refine Iff.trans ?_ (Predecessor.adm_sub_P_iff (viabChoice T))
  change _ ↔ T.adm ⊆ P (viabChoice T) T.adm
  rw [subset_P_viabChoice_iff]
  constructor
  · refine fun h => ⟨subset_rfl, fun s hs => ?_⟩
    obtain ⟨r, h0, ha, hr⟩ := h 0 (fun _ => s) ⟨fun _ _ => hs, by simp⟩
    obtain ⟨x, hx⟩ := hr 0 (by omega)
    exact ⟨x, r 1, h0 0 le_rfl ▸ hx, ha 1 le_rfl⟩
  · rintro ⟨-, h⟩ n r ⟨ha, hr⟩
    obtain ⟨x, t, hst, ht⟩ := h _ (ha n le_rfl)
    refine ⟨fun k => if k ≤ n then r k else t, fun k hk => if_pos hk, fun k _ => ?_, fun k hk => ?_⟩
    · dsimp only; split_ifs with hk
      exacts [ha k hk, ht]
    · obtain hk | rfl := (Nat.lt_succ_iff.1 hk).lt_or_eq
      · simpa [hk.le, Nat.succ_le_of_lt hk] using hr k hk
      · exact ⟨x, by simpa using hst⟩

open Examples.AdmittedConditions in
theorem persistence_or_change :
    V (viabChoice T₄) = Set.univ ∧ V (viabChoice T₅) = Set.univ ∧
      V (viabChoice ⟨T₄.adm, fun s x s' => T₄.step s x s' ∧ s' ≠ s⟩) = ∅ ∧
      V (viabChoice ⟨T₅.adm, fun s x s' => T₅.step s x s' ∧ s' ≠ s⟩) = Set.univ := by
  have h (step) (hs : ∀ s : Bool, step s () !s) :
      V (viabChoice (⟨Set.univ, step⟩ : Sys Bool Unit)) = Set.univ :=
    (Predecessor.adm_sub_P_iff (viabChoice ⟨Set.univ, step⟩)).1
      ((subset_P_viabChoice_iff _).2 ⟨subset_rfl, fun s _ => ⟨(), !s, hs s, trivial⟩⟩)
  exact ⟨passive_viable, h _ fun _ => rfl,
    Set.eq_empty_of_forall_notMem fun _ hs =>
      let ⟨_, _, h, _⟩ := exists_step_of_mem_V _ hs; h.2 h.1,
    h _ fun s => ⟨rfl, by simp⟩⟩

end Cascade.ChoiceSystem.Viability.FormedPresents
