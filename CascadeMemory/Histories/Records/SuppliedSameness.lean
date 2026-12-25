import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import CascadeMemory.Histories.Records.Alignments

/-!
# What supplying sameness of occurrences adds to a record

An alignment supplies equalities.  It already forces those of its least difunctional extension, and adding them changes
nothing (`satAligned_closure`).  Where there are two occurrences it forces no others (`forced_iff_closure`).  This
concerns equalities only: if related names are merely possible counterparts, each name having some related one with its
value, a related pair can still differ (`counterparts_not_equal`).

Replacing two names by one adds exactly that they denote one occurrence (`sat_rename_iff`).  In
`shared_outsider_separates` a history satisfies two entries with a name each, and not the two with one name for both.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Cascade.Assembly.Surgery.DifunctionalReplacement (Closure closure_least)

variable {H N N' N₁ N₂ O : Type}

theorem forall_closure_iff {ρ : N₁ → N₂ → Prop} {w₁ : N₁ → O} {w₂ : N₂ → O} :
    (∀ n m, Closure ρ n m → w₁ n = w₂ m) ↔ ∀ n m, ρ n m → w₁ n = w₂ m :=
  ⟨fun h n m hρ => h n m (.base hρ),
    fun h _ _ => closure_least (D := fun n m => w₁ n = w₂ m) (fun _ _ _ _ a b c => a.trans (b.symm.trans c)) h⟩

theorem forced_iff_closure [Nontrivial O] {ρ : N₁ → N₂ → Prop} {n : N₁} {m : N₂} :
    (∀ (w₁ : N₁ → O) (w₂ : N₂ → O), (∀ a b, ρ a b → w₁ a = w₂ b) → w₁ n = w₂ m) ↔ Closure ρ n m := by
  classical
  refine ⟨fun h => ?_, fun h w₁ w₂ hw => forall_closure_iff.2 hw n m h⟩
  obtain ⟨o, o', ho⟩ := exists_pair_ne O
  by_contra hn
  have := h (fun a => if Closure ρ a m then o' else o)
    (fun b => if b = m ∨ ∃ a, Closure ρ a m ∧ Closure ρ a b then o' else o) fun a b hab => ?_
  · exact ho (by simpa [hn] using this)
  · by_cases ha : Closure ρ a m
    · exact (if_pos ha).trans (if_pos (.inr ⟨a, ha, .base hab⟩)).symm
    · refine (if_neg ha).trans (if_neg ?_).symm
      rintro (rfl | ⟨a', h₁, h₂⟩)
      exacts [ha (.base hab), ha (.step (.base hab) h₂ h₁)]

theorem satAligned_closure (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (h : H) :
    SatAligned (Closure ρ) R₁ R₂ h ↔ SatAligned ρ R₁ R₂ h := by
  simp only [SatAligned, forall_closure_iff]

theorem counterparts_not_equal :
    let ρ : Bool → Bool → Prop := fun n m => n = true → m = true
    ¬ ρ true false ∧ (∀ w₁ w₂ : Bool → O, (∀ n m, ρ n m → w₁ n = w₂ m) → w₁ true = w₂ false) ∧
      ∃ w₁ w₂ : Bool → Bool, (∀ n, ∃ m, ρ n m ∧ w₁ n = w₂ m) ∧ (∀ m, ∃ n, ρ n m ∧ w₁ n = w₂ m) ∧
        ∃ n m, ρ n m ∧ w₁ n ≠ w₂ m :=
  ⟨by decide, fun w₁ w₂ h => (h true true id).trans ((h false true (by decide)).symm.trans (h false false id)),
    id, id, by decide, by decide, by decide⟩

theorem sat_rename_iff [Nonempty O] (f : N → N') (cs : List (Clause H N O)) (h : H) :
    Sat (cs.map fun c h w => c h (w ∘ f)) h ↔ ∃ w, (∀ c ∈ cs, c h w) ∧ ∀ n m, f n = f m → w n = w m := by
  simp only [Sat, List.forall_mem_map]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w ∘ f, hw, fun n m e => congrArg w e⟩
  · rintro ⟨w, hw, hf⟩
    exact ⟨Function.extend f w fun _ => Classical.arbitrary O, by
      rwa [show Function.extend f w _ ∘ f = w from funext fun n => Function.FactorsThrough.extend_apply hf _ n]⟩

theorem shared_outsider_separates :
    let R : List (Clause (Fin 2 → Fin 3 → ℕ) (Fin 2) (Fin 3)) := [fun h w => 0 < h 0 (w 0), fun h w => 0 < h 1 (w 1)]
    let h := ![![1, 0, 0], ![0, 1, 1]]
    Sat R h ∧ ¬ Sat (R.map fun c h (w : Unit → Fin 3) => c h (w ∘ fun _ => ())) h := by
  refine ⟨⟨![0, 1], by simp⟩, ?_⟩
  rw [sat_rename_iff]
  rintro ⟨w, hw, e⟩
  have e := e 0 1 rfl
  simp only [List.forall_mem_cons, e] at hw
  revert hw
  generalize w 1 = j
  fin_cases j <;> simp

end Cascade.Histories.Records
