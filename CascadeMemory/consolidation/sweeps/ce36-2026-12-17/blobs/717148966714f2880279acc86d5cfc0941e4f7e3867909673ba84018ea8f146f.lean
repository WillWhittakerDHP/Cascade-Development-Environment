import Cascade.DescriptionCount
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Group.Pointwise.Interval
open Cascade Cascade.Answer Cascade.FinHigraph
open scoped Pointwise
namespace Cascade.DescriptionCount
theorem reuse_exact_functional (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  cases x with
  | noAdmissible =>
    cases y with
    | noAdmissible => rfl
    | possible ks => exact absurd hy.1 hx
  | possible ks =>
    cases y with
    | noAdmissible => exact absurd hx.1 hy
    | possible ks' =>
      congr 1
      exact List.Pairwise.eq_of_mem_iff hx.2.2.1 hy.2.2.1
        (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))
#print axioms reuse_exact_functional
theorem reuse_choice_count_interval {β : Type} [Inhabited β] (C : Nat → List β) (p : β → Bool) :
    ∀ n, (∀ x < n, C x ≠ []) → ∀ k,
      (∃ ρ : Nat → β, (∀ x < n, ρ x ∈ C x) ∧ cntR (fun x => p (ρ x)) n = k) ↔
        cntR (fun x => (C x).all p) n ≤ k ∧ k ≤ cntR (fun x => (C x).any p) n
  | 0, _, k => by
    simp only [cntR_zero]
    constructor
    · rintro ⟨_, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨_, h2⟩
      exact ⟨fun _ => default, fun _ h => absurd h (Nat.not_lt_zero _), by omega⟩
  | n + 1, hne, k => by
    have hne' : ∀ x < n, C x ≠ [] := fun x hx => hne x (by omega)
    have ih := reuse_choice_count_interval C p n hne'
    obtain ⟨c0, cs0, e0⟩ := List.exists_cons_of_ne_nil (hne n (by omega))
    have hc0 : c0 ∈ C n := by rw [e0]; simp
    let bit (b : Bool) : Nat := if b then 1 else 0
    have localRange : ∀ t : Nat, (∃ c ∈ C n, bit (p c) = t) ↔
        t ∈ Set.Icc (bit ((C n).all p)) (bit ((C n).any p)) := by
      intro t
      constructor
      · rintro ⟨c, hc, rfl⟩
        constructor
        · change bit ((C n).all p) ≤ bit (p c)
          cases ha : (C n).all p
          · simp [bit, ha]
          · have hpc := List.all_eq_true.mp ha c hc
            simp [bit, ha, hpc]
        · change bit (p c) ≤ bit ((C n).any p)
          cases hp : p c
          · simp [bit, hp]
          · have hy := List.any_eq_true.mpr ⟨c, hc, hp⟩
            simp [bit, hp, hy]
      · intro ht
        have ht' : t ≤ 1 := le_trans ht.2 (by simp [bit]; split <;> omega)
        by_cases ht0 : t = 0
        · subst t
          have hall : (C n).all p = false := by
            cases ha : (C n).all p
            · rfl
            · have := ht.1
              simp [bit, ha] at this
          obtain ⟨c,hc,hpc⟩ : ∃ c ∈ C n, p c = false := by
            by_contra h
            push_neg at h
            have := List.all_eq_true.mpr (fun c hc => by simpa using h c hc)
            rw [hall] at this
            contradiction
          exact ⟨c,hc,by simp [bit,hpc]⟩
        · have ht1 : t = 1 := by omega
          subst t
          have hany : (C n).any p = true := by
            cases ha : (C n).any p
            · have := ht.2
              simp [bit,ha] at this
            · rfl
          obtain ⟨c,hc,hpc⟩ := List.any_eq_true.mp hany
          exact ⟨c,hc,by simp [bit,hpc]⟩
    have hlohi := cntR_mono (p := fun x => (C x).all p) (p' := fun x => (C x).any p) n
      (fun x hx hall => by
        obtain ⟨c, cs, e⟩ := List.exists_cons_of_ne_nil (hne' x hx)
        rw [e] at hall ⊢
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp [hall.1])
    have hlast : bit ((C n).all p) ≤ bit ((C n).any p) :=
      le_trans ((localRange _).mp ⟨c0,hc0,rfl⟩).1 ((localRange _).mp ⟨c0,hc0,rfl⟩).2
    simp only [cntR_succ]
    change (∃ ρ : Nat → β, (∀ x < n + 1, ρ x ∈ C x) ∧
      cntR (fun x => p (ρ x)) n + bit (p (ρ n)) = k) ↔
      k ∈ Set.Icc (cntR (fun x => (C x).all p) n + bit ((C n).all p))
        (cntR (fun x => (C x).any p) n + bit ((C n).any p))
    rw [← Set.Icc_add_Icc hlohi hlast]
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      exact Set.mem_add.mpr ⟨_, (ih _).mp ⟨ρ,fun x hx => hρ x (by omega),rfl⟩,
        _, (localRange _).mp ⟨ρ n,hρ n (by omega),rfl⟩,rfl⟩
    · intro hk
      obtain ⟨j,hj,t,ht,hjt⟩ := Set.mem_add.mp hk
      obtain ⟨ρ,hρ,hcnt⟩ := (ih j).mpr hj
      obtain ⟨c,hc,hbit⟩ := (localRange t).mpr ht
      let ρ' := Function.update ρ n c
      refine ⟨ρ', fun x hx => ?_, ?_⟩
      · by_cases hxn : x = n
        · subst x; simpa [ρ'] using hc
        · simpa [ρ', hxn] using hρ x (by omega)
      · have hcnt' : cntR (fun x => p (ρ' x)) n = cntR (fun x => p (ρ x)) n :=
          cntR_congr n (fun x hx => by simp [ρ', Nat.ne_of_lt hx])
        rw [hcnt', hcnt]
        simpa [ρ',hbit] using hjt
#print axioms reuse_choice_count_interval
end Cascade.DescriptionCount
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type Cascade.DescriptionCount.reuse_exact_functional Cascade.DescriptionCount.exact_functional
#same_type Cascade.DescriptionCount.reuse_choice_count_interval Cascade.DescriptionCount.choice_count_interval
