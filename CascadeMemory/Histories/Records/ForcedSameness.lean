import CascadeMemory.Histories.Records.Alignments
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# When records force two names to denote one occurrence

Each record constrains its own names only.  A name `n` of one and a name `m` of the other then denote the same
occurrence in every history that both allow exactly when, in each such history, each record alone leaves its name one
possible occurrence, the same for both (`names_forced_iff`).

* Count: if a kind occurs `k` times and the records name, in order, `i` and `j` of these occurrences, two names are
  forced together exactly when both records name all `k` and the names have the same place (`ordered_names_forced_iff`).
* Coverage: let `a` be reported in the window `W` by one source and `b` in the window `V` by the other, whose report
  also says that every occurrence in `C` has the time of `b`.  This forces `a = b` over all histories exactly when any
  two different occurrences, one with its time in `W` and one with its time in `V`, have different times, the first in
  `C` (`coverage_forces_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {H N₁ N₂ O T : Type}

theorem names_forced_iff (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (n : N₁) (m : N₂) :
    (∀ h w₁ w₂, (∀ c ∈ R₁, c h w₁) → (∀ c ∈ R₂, c h w₂) → w₁ n = w₂ m) ↔
      ∀ h, Sat R₁ h → Sat R₂ h →
        ∃ o, (∀ w, (∀ c ∈ R₁, c h w) → w n = o) ∧ ∀ w, (∀ c ∈ R₂, c h w) → w m = o := by
  constructor
  · rintro F h ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    exact ⟨w₁ n, fun w hw => (F h w w₂ hw h₂).trans (F h w₁ w₂ h₁ h₂).symm, fun w hw => (F h w₁ w h₁ hw).symm⟩
  · intro F h w₁ w₂ h₁ h₂
    obtain ⟨o, h, h'⟩ := F h ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    exact (h w₁ h₁).trans (h' w₂ h₂).symm

theorem ordered_names_forced_iff {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (p : Fin i) (q : Fin j) :
    (∀ (f : Fin i ↪o Fin k) (g : Fin j ↪o Fin k), f p = g q) ↔ i = k ∧ j = k ∧ p.1 = q.1 := by
  constructor
  · intro h
    -- the names can be the first occurrences or the last ones
    let first {i} (hi : i ≤ k) : Fin i ↪o Fin k := Fin.castLEOrderEmb hi
    let last {i} (hi : i ≤ k) : Fin i ↪o Fin k :=
      OrderEmbedding.ofStrictMono (fun x => ⟨x + (k - i), by omega⟩) fun x y h =>
        Nat.add_lt_add_right h _
    have h₁ : p.1 = q.1 := congrArg Fin.val (h (first hi) (first hj))
    have h₂ : p + (k - i) = q.1 := congrArg Fin.val (h (last hi) (first hj))
    have h₃ : p.1 = q + (k - j) := congrArg Fin.val (h (first hi) (last hj))
    omega
  · rintro ⟨rfl, hk, h⟩ f g
    subst hk
    obtain rfl := Fin.ext h
    exact DFunLike.congr_fun (Subsingleton.elim
      (RelIso.ofSurjective f (Finite.surjective_of_injective f.injective) : Fin _ ≃o Fin _)
      (RelIso.ofSurjective g (Finite.surjective_of_injective g.injective))) p

theorem coverage_forces_iff (time : O → T) (W V C : Set T) :
    (∀ (h : Set O), ∀ a ∈ h, ∀ b ∈ h, time a ∈ W → time b ∈ V → (∀ o ∈ h, time o ∈ C → time o = time b) → a = b) ↔
      ∀ a b, time a ∈ W → time b ∈ V → a ≠ b → time a ∈ C ∧ time a ≠ time b := by
  constructor
  · intro h a b ha hb hab
    by_contra hn
    refine hab (h {a, b} a (by simp) b (by simp) ha hb ?_)
    rintro o (rfl | rfl) ho
    · by_contra hne; exact hn ⟨ho, hne⟩
    · rfl
  · intro h H a ha b hb hW hV hC
    by_contra hab
    obtain ⟨h₁, h₂⟩ := h a b hW hV hab
    exact h₂ (hC a ha h₁)

end Cascade.Histories.Records
