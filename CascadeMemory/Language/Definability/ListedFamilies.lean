import Cascade.Language.Canonical

/-!
# Definability on a finite listed family is upward closure

On a finite list of visible supported tables, a sub-list is cut out by some positive existential sentence (relative to
the list) iff it is upward closed along homomorphisms within the list (`definable_iff_upClosed`).  Over an infinite
family it fails, as on the odd cycles together with the edge (`Cascade.Bracket.Converse.Limits.relative_not_definable`).

For any family, a visible supported table decides "everywhere" for every positive existential sentence iff it maps into
every member and satisfies every positive existential sentence true throughout the family (`bottom_posEx_iff_hull`).
-/

namespace Cascade.Language.Definability.ListedFamilies
open Cascade.Language

variable {σ : Signature}

theorem definable_iff_upClosed (ts : List (Table σ))
    (hts : ∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) (P : Table σ → Prop) :
    (∃ φ : Formula σ, φ.PosEx ∧ ∀ V ∈ ts, (sat V.toInterp Assign.empty φ ↔ P V)) ↔
      (∀ U ∈ ts, ∀ V ∈ ts, HomLE U.toInterp V.toInterp → P U → P V) := by
  classical
  constructor
  · rintro ⟨φ, hφ, hdef⟩ U hU V hV hUV hPU
    exact (hdef V hV).1 (posEx_mono hφ _ _ hUV ((hdef U hU).2 hPU))
  · intro hup
    obtain ⟨φ, hφ, hd⟩ := upset_defined (ts.filter fun U => decide (P U))
      fun U hU => hts U (List.mem_filter.1 hU).1
    refine ⟨φ, hφ, fun V hV => ?_⟩
    rw [hd ℕ V.toInterp]
    constructor
    · rintro ⟨U, hU, hUV⟩
      obtain ⟨hU, hPU⟩ := List.mem_filter.1 hU
      exact hup U hU V hV hUV (of_decide_eq_true hPU)
    · intro hPV
      exact ⟨V, List.mem_filter.2 ⟨hV, decide_eq_true hPV⟩, ⟨Hom.id _⟩⟩

theorem bottom_posEx_iff_hull {Γ : Set (Interp σ ℕ)} {B : Table σ} (S : B.Support)
    (hB : B.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      (∀ I ∈ Γ, HomLE B.toInterp I) ∧
        ∀ φ : Formula σ, φ.PosEx → (∀ I ∈ Γ, sat I Assign.empty φ) → sat B.toInterp Assign.empty φ := by
  constructor
  · intro h
    refine ⟨fun I hI => ?_, fun φ hφ => (h φ hφ).1⟩
    exact (Table.sat_canon_iff S hB I).1
      ((h _ (Table.canon_posEx S)).2 (Table.sat_canon_self S hB) I hI)
  · rintro ⟨hlow, hhull⟩ φ hφ
    exact ⟨hhull φ hφ, fun hs I hI => posEx_mono hφ _ _ (hlow I hI) hs⟩

end Cascade.Language.Definability.ListedFamilies
