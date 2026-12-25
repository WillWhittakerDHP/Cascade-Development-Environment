import CascadeMemory.Reference.BearerRenaming.AnonymousConverse
import CascadeMemory.Reference.Identity.ProfileLanguage

/-!
# Renaming when structural atoms are added

Take the reference language without bearer literals (`exists_`, `refIs`) but with every structural atom, and let the
supplier vary with the interpretation.  If finitely many bearers are referred to, two pairs of supplier and
interpretation agree on this language exactly when an injective renaming carries the referents of one to those of the
other and keeps the attribute values and structural facts of each (`renamed_iff_agree`).  Facts about bearers that are
not referred to do not matter.
-/

set_option autoImplicit false

namespace Cascade.Reference.BearerRenaming
open Identity.BearerAccounts

/-- Not a bearer literal. -/
def NoLiteral : Fml → Prop
  | .exists_ _ | .refIs _ _ => False
  | _ => True

theorem renamed_iff_agree {A A' : Atoms} {W W' : World} (n : ℕ) (hW : {b | ∃ d, W.ref d = some b}.Finite) :
    (∃ σ : ℕ → ℕ, Function.Injective σ ∧ (∀ d, W'.ref d = (W.ref d).map σ) ∧
      ∀ d b, W.ref d = some b → profile A' W' (σ b) = profile A W b) ↔
    ∀ φ, Atomwise NoLiteral φ → (fsemA A' n W' [] [] φ ↔ fsemA A n W [] [] φ) := by
  constructor
  · rintro ⟨σ, hσ, href, hp⟩ φ hφ
    refine fsemA_congr (P := NoLiteral) (fun d => ?_) (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ d e => ?_)
      [] [] φ (by simp) hφ
    · rw [href, Option.map_map]
      exact Option.map_congr fun b hb => hp d b hb
    · simp only [corefA, href]
      cases W.ref d <;> cases W.ref e <;> simp [hσ.eq_iff]
  · intro h
    obtain ⟨σ, hσ, href, hv⟩ := (biso_iff_atoms (W := W) (W' := W')
      ⟨0, [], ⟨0, ⟨fun x => x.elim0, fun x => x.elim0, []⟩, fun x => x.elim0⟩, [], [], [], []⟩ hW).2 (by
      rintro φ (⟨d, rfl⟩ | ⟨d, e, rfl⟩ | ⟨a, d, v, rfl⟩)
      · simpa only [fsem, fsemA] using h (.denotes (.d d)) trivial
      · simpa only [fsem, fsemA] using h (.coref (.d d) (.d e)) trivial
      · simpa only [fsem, fsemA] using h (.attrIs a (.d d) v) trivial)
    refine ⟨σ, hσ, href, fun d b hb => ?_⟩
    have hb' : W'.ref d = some (σ b) := by simp [href, hb]
    simp only [profile, Prod.mk.injEq]
    refine ⟨funext fun a => hv a d b hb, funext fun X => propext ?_, funext fun X => propext ?_,
      funext fun X => funext fun c => propext ?_, funext fun Y => funext fun l => propext ?_⟩
    · simpa [fsemA, Tm.eval, hb, hb'] using h (.constituent X (.d d)) trivial
    · simpa [fsemA, Tm.eval, hb, hb'] using h (.member X (.d d)) trivial
    · simpa [fsemA, Tm.eval, hb, hb'] using h (.inComponent X c (.d d)) trivial
    · simpa [fsemA, Tm.eval, hb, hb'] using h (.reaches (.d d) Y l) trivial

end Cascade.Reference.BearerRenaming
