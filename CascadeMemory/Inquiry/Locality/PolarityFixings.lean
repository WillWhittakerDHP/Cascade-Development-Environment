import CascadeMemory.Support.Separation.Gluing
import Cascade.Bracket
import Mathlib.Data.Set.Card

/-!
# Polarity certificates: extreme values, and minimal fixings

A fixing certified by `Inquiry.monoOK` moves Boolean variables to values, `0` or `1`, that falsify no certified
constraint. So among the assignments that differ from a given one only in the fixed bits, the one with all of them
moved is a top in the sense of `Cascade.Bracket`: some of them satisfies the constraints iff it does
(`exists_iff_over`).

Every part of a certified fixing is certified (`monoOK_part`), and fixing more keeps a separation (`separated_part`).
So a certified fixing that separates `P` has no smaller one that does as soon as no single variable of it can be freed
(`minimal_iff`), and a finite one contains such a minimal one (`exists_minimal`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Locality

open _root_.Inquiry G

/-- `τ` fixes some of the variables `σ` fixes, at the same values. -/
def Part (τ σ : Fixing) : Prop := ∀ u, ∀ k ∈ τ u, k ∈ σ u

variable {σ τ : Fixing} {cs : List G} {P : GV → Bool}

theorem monoOK_part (h : Part τ σ) : ∀ (p : Bool) (g : G), monoOK σ p g = true → monoOK τ p g = true
  | _, .tt, _ | _, .ff, _ => rfl
  | p, .not g, hg => monoOK_part h (!p) g hg
  | p, .and g k, hg | p, .or g k, hg => by
    simp only [monoOK, Bool.and_eq_true] at hg ⊢
    exact ⟨monoOK_part h p g hg.1, monoOK_part h p k hg.2⟩
  | p, .bit u, hg | p, .inSet u _, hg => by
    cases hu : τ u with
    | none => simp [monoOK, hu]
    | some k => simpa [monoOK, hu, show σ u = some k from h u k hu] using hg

/-! ## The certificate as possibility at a top -/

/-- `y` is `x` with some of the bits fixed by `σ` moved to their fixed values. -/
def Moves (σ : Fixing) (x y : GV → ℕ) : Prop :=
  ∃ τ, Part τ σ ∧ (∀ u, ∀ k ∈ τ u, x u = 0 ∨ x u = 1) ∧ y = over τ x

theorem mono_moves (hm : ∀ c ∈ cs, monoOK σ true c = true) :
    Bracket.Mono (Moves σ) fun w => ∀ c ∈ cs, c.eval w = true := by
  rintro x _ ⟨τ, hτ, hx, rfl⟩ h c hc
  exact (monoOK_spec τ x hx c true (monoOK_part hτ _ _ (hm c hc))).1 rfl (h c hc)

theorem exists_iff_over {w : GV → ℕ} (hσ : ∀ u, ∀ k ∈ σ u, k ≤ 1) (hm : ∀ c ∈ cs, monoOK σ true c = true) :
    (∃ x ∈ {x : GV → ℕ | (∀ u, σ u = none → x u = w u) ∧ ∀ u, ∀ k ∈ σ u, x u = 0 ∨ x u = 1},
      ∀ c ∈ cs, c.eval x = true) ↔ ∀ c ∈ cs, c.eval (over σ w) = true := by
  refine Bracket.exists_iff (Bracket.tops_of_mem ⟨fun u hu => over_none hu w, fun u k hu => ?_⟩
    fun x hx => ⟨σ, fun _ _ h => h, hx.2, funext fun u => ?_⟩) (mono_moves hm)
  · rw [over_some hu]; have := hσ u k hu; omega
  · cases hu : σ u with
    | none => rw [over_none hu, over_none hu, hx.1 u hu]
    | some k => rw [over_some hu, over_some hu]

/-! ## Minimal fixings -/

theorem fixG_part (h : Part τ σ) : ∀ g : G, fixG σ (fixG τ g) = fixG σ g := by
  have hn (a : G) : fixG σ (mkNot a) = mkNot (fixG σ a) := by cases a <;> rfl
  have ff_and (a : G) : .ff = mkAnd a .ff := by cases a <;> rfl
  have tt_and (a : G) : a = mkAnd .tt a := by cases a <;> rfl
  have and_tt (a : G) : a = mkAnd a .tt := by cases a <;> rfl
  have tt_or (a : G) : .tt = mkOr a .tt := by cases a <;> rfl
  have ff_or (a : G) : a = mkOr .ff a := by cases a <;> rfl
  have or_ff (a : G) : a = mkOr a .ff := by cases a <;> rfl
  have ha (a b : G) : fixG σ (mkAnd a b) = mkAnd (fixG σ a) (fixG σ b) := by
    cases a <;> cases b <;> first | rfl | exact tt_and _ | exact and_tt _ | exact ff_and _
  have ho (a b : G) : fixG σ (mkOr a b) = mkOr (fixG σ a) (fixG σ b) := by
    cases a <;> cases b <;> first | rfl | exact ff_or _ | exact or_ff _ | exact tt_or _
  intro g
  induction g with
  | tt | ff => rfl
  | not g ih => simp only [fixG, hn, ih]
  | and g k ig ik => simp only [fixG, ha, ig, ik]
  | or g k ig ik => simp only [fixG, ho, ig, ik]
  | bit u | inSet u ks =>
    cases hu : τ u with
    | none => simp only [fixG, hu]
    | some k => simp only [fixG, hu, show σ u = some k from h u k hu]; split <;> rfl

theorem separated_part (h : Part τ σ) (hs : Separated P (cs.map (fixG τ))) : Separated P (cs.map (fixG σ)) := by
  simp only [Separated, List.forall_mem_map] at hs ⊢
  intro c hc
  rw [← fixG_part h]
  exact (hs c hc).imp (fun H u hu => H u (vars_fixG σ _ u hu).1) fun H u hu => H u (vars_fixG σ _ u hu).1

theorem part_update (σ : Fixing) (u : GV) : Part (Function.update σ u none) σ := by
  intro v k hv
  by_cases e : v = u
  · subst e; simp at hv
  · simpa [e] using hv

theorem minimal_iff (hm : ∀ c ∈ cs, monoOK σ true c = true) :
    (∀ τ, Part τ σ → (∀ c ∈ cs, monoOK τ true c = true) → Separated P (cs.map (fixG τ)) → τ = σ) ↔
      ∀ u, σ u ≠ none → ¬ Separated P (cs.map (fixG (Function.update σ u none))) := by
  refine ⟨fun h u hu hs => hu ?_, fun h τ hτ _ hs => funext fun u => ?_⟩
  · have := h _ (part_update σ u) (fun c hc => monoOK_part (part_update σ u) _ _ (hm c hc)) hs
    rw [← this]; simp
  · cases ht : τ u with
    | some k => exact (hτ u k ht).symm
    | none =>
      by_contra hu
      refine h u (Ne.symm hu) (separated_part (fun v k hv => ?_) hs)
      have : v ≠ u := by rintro rfl; rw [ht] at hv; cases hv
      simpa [this] using hτ v k hv

theorem exists_minimal (hf : {u | σ u ≠ none}.Finite) (hs : Separated P (cs.map (fixG σ))) :
    ∃ τ, Part τ σ ∧ Separated P (cs.map (fixG τ)) ∧
      ∀ u, τ u ≠ none → ¬ Separated P (cs.map (fixG (Function.update τ u none))) := by
  obtain ⟨τ, ⟨hτ, hs'⟩, hmin⟩ := (measure fun τ : Fixing => {u | τ u ≠ none}.ncard).wf.has_min
    {τ | Part τ σ ∧ Separated P (cs.map (fixG τ))} ⟨σ, fun _ _ h => h, hs⟩
  refine ⟨τ, hτ, hs', fun u hu h => hmin _ ⟨fun v k hv => hτ v k (part_update τ u v k hv), h⟩ ?_⟩
  refine Set.ncard_lt_ncard ⟨fun v hv => ?_, fun H => H hu (by simp)⟩ (hf.subset fun v hv => ?_)
  · exact fun e => hv (by by_cases c : v = u <;> simp [c, e])
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hv
    exact fun e => by simpa [e] using hτ v k hk

end Cascade.Inquiry.Locality
