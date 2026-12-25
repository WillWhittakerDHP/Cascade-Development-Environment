import Cascade.Extension
import CascadeMemory.DescriptionCount.Thresholds

/-!
# Thresholds as vocabulary items

An item of an extension vocabulary is translated for each input separately.  "At least `n` descriptions satisfy `φ`",
for a unary formula `φ`, is such an item (`atLeastVocab`, `xsem_atLeastVocab_iff`).  For `2 ≤ n` its translation has to
read the input: no single formula says "at least `n` descriptions denote" at every input
(`DescriptionCount.no_uniform_atLeast`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Supply.ThresholdVocabulary

open Cascade Cascade.Answer Cascade.DescriptionCount

theorem qf_atLeast (I : Input) {φ : Fml} (hφ : uf φ = true) (n : ℕ) : qf (atLeast I φ n) = true := by
  have hand (l : List Fml) (h : ∀ ψ ∈ l, qf ψ = true) : qf (l.foldr .and .tt) = true := by
    induction l <;> simp_all [qf]
  have hor (l : List Fml) (h : ∀ ψ ∈ l, qf ψ = true) : qf (l.foldr .or .ff) = true := by
    induction l <;> simp_all [qf]
  refine hor _ fun ψ hψ => ?_
  obtain ⟨S, -, rfl⟩ := List.mem_map.1 hψ
  refine hand _ fun ψ hψ => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hψ
  exact qf_inst d φ hφ

/-- "At least `n` descriptions satisfy `φ`" as a vocabulary item without arguments. -/
def atLeastVocab (φ : Fml) (hφ : uf φ = true) (n : ℕ) : Vocab where
  arity := 0
  Sem I W _ := n ≤ countOf I φ W
  translate I _ := atLeast I φ n
  correct I W L env _ := ((fsem_qsem I W L env _ (qf_atLeast I hφ n)).trans
    (fsem_qsem I W I.laws [] _ (qf_atLeast I hφ n)).symm).trans (fsem_atLeast I hφ n W)
  sizeBound s _ := (Finset.range (s + 1)).sup fun m =>
    (atLeast ⟨m, [], ⟨0, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => []⟩, [], [], [], []⟩ φ n).size
  size_le I _ := Finset.le_sup (f := fun m =>
    (atLeast ⟨m, [], ⟨0, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => []⟩, [], [], [], []⟩ φ n).size)
    (Finset.mem_range.2 (by unfold Input.size; omega : I.nDesc < I.size + 1))

theorem xsem_atLeastVocab_iff {φ : Fml} (hφ : uf φ = true) (n : ℕ) (I : Input) (W : World) (L : List Law)
    (env : List ℕ) : xsem [atLeastVocab φ hφ n] I W L env (.ext 0 []) ↔ n ≤ countOf I φ W := by
  simp [xsem, atLeastVocab]

end Cascade.Inquiry.Supply.ThresholdVocabulary
