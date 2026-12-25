import Cascade.Invariance
import Mathlib.Data.Set.Finite.Lattice

/-!
# What the anonymous language can tell apart

`Cascade.fsem_rename` says that formulas naming no bearer and not consulting the organization keep their truth values
under an injective renaming of bearers.  If finitely many bearers are referred to, as in every admissible
interpretation, the converse holds: interpretations that agree on `denotes`, `coref` and `attrIs` differ by such a
renaming (`biso_iff_atoms`), so agreement on these atoms is agreement on the whole anonymous language
(`biso_iff_anon`).  Finiteness is needed (`biso_needs_finite`).

An atom that tests the referent of a description by a fixed property of bearers, as `refIs` and the organizational
atoms under a fixed supplier do, keeps its truth value under every renaming exactly when all bearers or none have the
property (`test_neutral_iff`).  Agreement on `refIs` makes the reference equal (`ref_eq_of_refIs`).
-/

set_option autoImplicit false

namespace Cascade.Reference.BearerRenaming
open Cascade

variable {W W' : World}

theorem biso_iff_atoms (I : Input) (hW : {b | ∃ d, W.ref d = some b}.Finite) :
    BIso W W' ↔ ∀ φ, ((∃ d, φ = .denotes (.d d)) ∨ (∃ d e, φ = .coref (.d d) (.d e)) ∨
      ∃ a d v, φ = .attrIs a (.d d) v) → (fsem I W' [] [] φ ↔ fsem I W [] [] φ) := by
  constructor
  · rintro h φ (⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;> exact anon_neutral I [] (by simp [AnonL]) [] _ rfl _ _ h
  intro h
  have hd (d) : W'.ref d ≠ none ↔ W.ref d ≠ none := by simpa [fsem, Tm.eval] using h _ (.inl ⟨d, rfl⟩)
  have hc (d e) : (∃ b, W'.ref d = some b ∧ W'.ref e = some b) ↔ ∃ b, W.ref d = some b ∧ W.ref e = some b := by
    simpa only [fsem, Tm.eval] using h _ (.inr (.inl ⟨d, e, rfl⟩))
  have hv (a d v) : (∃ b, W'.ref d = some b ∧ W'.val a b = v) ↔ ∃ b, W.ref d = some b ∧ W.val a b = v := by
    simpa only [fsem, Tm.eval] using h _ (.inr (.inr ⟨a, d, v, rfl⟩))
  have key (b) : ∃ c, ∀ d, W.ref d = some b → W'.ref d = some c := by
    by_cases hb : ∃ d, W.ref d = some b
    · obtain ⟨d, hb⟩ := hb
      obtain ⟨c, hdc⟩ := Option.ne_none_iff_exists'.1 ((hd d).2 (by simp [hb]))
      refine ⟨c, fun e he => ?_⟩
      obtain ⟨c', h1, h2⟩ := (hc d e).2 ⟨b, hb, he⟩
      rwa [← Option.some.inj (hdc.symm.trans h1)] at h2
    · exact ⟨0, fun d h => (hb ⟨d, h⟩).elim⟩
  choose g hg using key
  obtain ⟨N, hN⟩ := (hW.image g).bddAbove
  have hN (d b) (h : W.ref d = some b) : g b ≤ N := hN ⟨b, ⟨d, h⟩, rfl⟩
  classical
  refine ⟨fun b => if ∃ d, W.ref d = some b then g b else N + 1 + b, fun b c hbc => ?_, fun d => ?_, fun a d b hb => ?_⟩
  · dsimp only at hbc
    split_ifs at hbc with h1 h2 h2
    · obtain ⟨d, h1⟩ := h1
      obtain ⟨e, h2⟩ := h2
      obtain ⟨x, hx, hy⟩ := (hc d e).1 ⟨_, hg b d h1, hbc ▸ hg c e h2⟩
      exact Option.some.inj (h1.symm.trans (hx.trans (hy.symm.trans h2)))
    · obtain ⟨d, h1⟩ := h1; have := hN d b h1; omega
    · obtain ⟨d, h2⟩ := h2; have := hN d c h2; omega
    · omega
  · cases hb : W.ref d with
    | none => simpa [hb] using hd d
    | some b => simpa [show ∃ d, W.ref d = some b from ⟨d, hb⟩] using hg b d hb
  · obtain ⟨c, h1, h2⟩ := (hv a d (W.val a b)).2 ⟨b, hb, rfl⟩
    dsimp only
    rw [if_pos ⟨d, hb⟩, Option.some.inj ((hg b d hb).symm.trans h1), h2]

theorem biso_iff_anon (I : Input) (hW : {b | ∃ d, W.ref d = some b}.Finite) :
    BIso W W' ↔ ∀ φ, Anon φ = true → (fsem I W' [] [] φ ↔ fsem I W [] [] φ) :=
  ⟨fun h φ hφ => anon_neutral I [] (by simp [AnonL]) [] φ hφ _ _ h, fun h => (biso_iff_atoms I hW).2 fun φ hφ => h φ (by
    rcases hφ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)⟩

theorem biso_needs_finite (I : Input) :
    let W : World := ⟨fun d => some (2 * d), fun _ => true, fun _ _ => false⟩
    let W' : World := ⟨some, fun _ => true, fun _ _ => false⟩
    (∀ φ, Anon φ = true → (fsem I W' [] [] φ ↔ fsem I W [] [] φ)) ∧ ¬ BIso W W' := by
  refine ⟨fun φ hφ => (fsem_rename I _ _ (2 * ·) (fun a b h => by simpa using h) (fun _ => rfl) (fun _ _ _ _ => rfl)
    [] [] (by simp [AnonL]) φ hφ).symm, ?_⟩
  rintro ⟨σ, hσ, href, -⟩
  have h : σ (2 * σ 1) = σ 1 := by simpa using (href (σ 1)).symm
  have := hσ h
  omega

theorem ref_eq_of_refIs (I : Input)
    (h : ∀ d b, fsem I W' [] [] (.refIs (.d d) b) ↔ fsem I W [] [] (.refIs (.d d) b)) : W'.ref = W.ref :=
  funext fun d => Option.ext fun b => by simpa [fsem, Tm.eval] using h d b

theorem test_neutral_iff (P : ℕ → Prop) (d : ℕ) :
    ANeutral (fun W => ∃ b, W.ref d = some b ∧ P b) ↔ ∀ b c, P b ↔ P c := by
  constructor
  · intro h b c
    have := h ⟨fun _ => some c, fun _ => true, fun _ _ => false⟩ ⟨fun _ => some b, fun _ => true, fun _ _ => false⟩
      ⟨Equiv.swap c b, (Equiv.swap c b).injective, by simp, fun _ _ _ _ => rfl⟩
    simpa using this
  · rintro h W W' ⟨σ, -, href, -⟩
    simp only [href, Option.map_eq_some_iff]
    exact ⟨fun ⟨_, ⟨b, hb, _⟩, hP⟩ => ⟨b, hb, (h _ _).1 hP⟩, fun ⟨b, hb, hP⟩ => ⟨σ b, ⟨b, hb, rfl⟩, (h _ _).1 hP⟩⟩

end Cascade.Reference.BearerRenaming
