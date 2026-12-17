import Mathlib
import Cascade.Observation
import COMMISSIONS.«B3-A06».observability.Nonlinear
import COMMISSIONS.«B3-A09».inquiry.LinearRecovery

/-!
# When an imprecise reading settles a criterion (B038)

Nothing here is adopted.  Conditions `X`, readings `W`, values `V`; `P x w` says "condition `x`
can produce reading `w`"; `Γ` is the admitted family; `f : X → V`; `C : Set V` is a criterion.

* `compat Γ P w = {x ∈ Γ | P x w}`, `values Γ P f w = f '' compat Γ P w`.
* A verdict on a set of values: inconsistent / accept / reject / open.
* `SettledAt Γ P f C w`: the values at `w` lie inside `C` or inside `Cᶜ`.
-/

namespace B038.ReadingVerdicts

/-! ## 1. Compatible sets, values, verdicts -/

section General

variable {X W V : Type*}

/-- Admitted conditions that can produce the reading `w`. -/
def compat (Γ : Set X) (P : X → W → Prop) (w : W) : Set X := {x | x ∈ Γ ∧ P x w}

/-- Values of the admitted conditions compatible with `w`. -/
def values (Γ : Set X) (P : X → W → Prop) (f : X → V) (w : W) : Set V := f '' compat Γ P w

theorem mem_compat {Γ : Set X} {P : X → W → Prop} {w : W} {x : X} :
    x ∈ compat Γ P w ↔ x ∈ Γ ∧ P x w := Iff.rfl

/-- The four verdicts. -/
inductive Verdict
  | inconsistent
  | accept
  | reject
  | open
  deriving DecidableEq

/-- `S` is empty: no admitted condition can produce the reading. -/
def IsInconsistent (S : Set V) : Prop := S = ∅
/-- Nonempty and inside the criterion. -/
def IsAccept (S C : Set V) : Prop := S.Nonempty ∧ S ⊆ C
/-- Nonempty and disjoint from the criterion. -/
def IsReject (S C : Set V) : Prop := S.Nonempty ∧ Disjoint S C
/-- Meets the criterion and its complement. -/
def IsOpen (S C : Set V) : Prop := (S ∩ C).Nonempty ∧ (S \ C).Nonempty

open Classical in
/-- The verdict of a set of values on a criterion. -/
noncomputable def verdict (S C : Set V) : Verdict :=
  if S = ∅ then .inconsistent else if S ⊆ C then .accept else if Disjoint S C then .reject
  else .open

theorem verdict_eq_inconsistent_iff {S C : Set V} :
    verdict S C = .inconsistent ↔ IsInconsistent S := by
  unfold verdict IsInconsistent
  by_cases h1 : S = ∅
  · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [if_neg h1]
    refine ⟨fun h => ?_, fun h => absurd h h1⟩
    split_ifs at h

theorem verdict_eq_accept_iff {S C : Set V} : verdict S C = .accept ↔ IsAccept S C := by
  unfold verdict IsAccept
  by_cases h1 : S = ∅
  · rw [if_pos h1]
    refine ⟨(fun h => nomatch h), fun h => ?_⟩
    exact absurd h1 (Set.nonempty_iff_ne_empty.1 h.1)
  · rw [if_neg h1]
    have hne : S.Nonempty := Set.nonempty_iff_ne_empty.2 h1
    by_cases h2 : S ⊆ C
    · rw [if_pos h2]; exact ⟨fun _ => ⟨hne, h2⟩, fun _ => rfl⟩
    · rw [if_neg h2]
      refine ⟨fun h => ?_, fun h => absurd h.2 h2⟩
      split_ifs at h

theorem verdict_eq_reject_iff {S C : Set V} : verdict S C = .reject ↔ IsReject S C := by
  unfold verdict IsReject
  by_cases h1 : S = ∅
  · rw [if_pos h1]
    refine ⟨(fun h => nomatch h), fun h => ?_⟩
    exact absurd h1 (Set.nonempty_iff_ne_empty.1 h.1)
  · rw [if_neg h1]
    have hne : S.Nonempty := Set.nonempty_iff_ne_empty.2 h1
    by_cases h2 : S ⊆ C
    · rw [if_pos h2]
      refine ⟨(fun h => nomatch h), fun h => ?_⟩
      obtain ⟨x, hx⟩ := hne
      exact absurd (h2 hx) (Set.disjoint_left.1 h.2 hx)
    · rw [if_neg h2]
      by_cases h3 : Disjoint S C
      · rw [if_pos h3]; exact ⟨fun _ => ⟨hne, h3⟩, fun _ => rfl⟩
      · rw [if_neg h3]; exact ⟨(fun h => nomatch h), fun h => absurd h.2 h3⟩

theorem verdict_eq_open_iff {S C : Set V} : verdict S C = .open ↔ IsOpen S C := by
  unfold verdict IsOpen
  by_cases h1 : S = ∅
  · rw [if_pos h1]
    refine ⟨(fun h => nomatch h), fun h => ?_⟩
    obtain ⟨x, hx, _⟩ := h.1
    rw [h1] at hx; exact absurd hx (Set.notMem_empty x)
  · rw [if_neg h1]
    by_cases h2 : S ⊆ C
    · rw [if_pos h2]
      refine ⟨(fun h => nomatch h), fun h => ?_⟩
      obtain ⟨x, hx, hxC⟩ := h.2
      exact absurd (h2 hx) hxC
    · rw [if_neg h2]
      by_cases h3 : Disjoint S C
      · rw [if_pos h3]
        refine ⟨(fun h => nomatch h), fun h => ?_⟩
        obtain ⟨x, hx, hxC⟩ := h.1
        exact absurd hxC (Set.disjoint_left.1 h3 hx)
      · rw [if_neg h3]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => rfl⟩
        · rw [Set.not_disjoint_iff] at h3
          obtain ⟨x, hx, hxC⟩ := h3
          exact ⟨x, hx, hxC⟩
        · obtain ⟨x, hx, hxC⟩ := Set.not_subset.1 h2
          exact ⟨x, hx, hxC⟩

/-- **The four verdicts are exhaustive.** -/
theorem verdict_exhaustive (S C : Set V) :
    IsInconsistent S ∨ IsAccept S C ∨ IsReject S C ∨ IsOpen S C := by
  cases h : verdict S C
  · exact Or.inl (verdict_eq_inconsistent_iff.1 h)
  · exact Or.inr (Or.inl (verdict_eq_accept_iff.1 h))
  · exact Or.inr (Or.inr (Or.inl (verdict_eq_reject_iff.1 h)))
  · exact Or.inr (Or.inr (Or.inr (verdict_eq_open_iff.1 h)))

/-- **The four verdicts are exclusive** (pairwise). -/
theorem verdict_exclusive (S C : Set V) :
    ¬ (IsInconsistent S ∧ IsAccept S C) ∧ ¬ (IsInconsistent S ∧ IsReject S C) ∧
    ¬ (IsInconsistent S ∧ IsOpen S C) ∧ ¬ (IsAccept S C ∧ IsReject S C) ∧
    ¬ (IsAccept S C ∧ IsOpen S C) ∧ ¬ (IsReject S C ∧ IsOpen S C) := by
  rw [← verdict_eq_inconsistent_iff (C := C), ← verdict_eq_accept_iff, ← verdict_eq_reject_iff,
    ← verdict_eq_open_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)

/-- The reading settles the criterion: its values are all inside or all outside `C`. -/
def SettledAt (Γ : Set X) (P : X → W → Prop) (f : X → V) (C : Set V) (w : W) : Prop :=
  values Γ P f w ⊆ C ∨ values Γ P f w ⊆ Cᶜ

/-- Settled is "not open" (an inconsistent reading counts as settled). -/
theorem settledAt_iff_not_open {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V} {w : W} :
    SettledAt Γ P f C w ↔ ¬ IsOpen (values Γ P f w) C := by
  unfold SettledAt IsOpen
  constructor
  · rintro (h | h) ⟨⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩
    · exact hyC (h hy)
    · exact h hx hxC
  · intro h
    by_contra hc
    obtain ⟨h1, h2⟩ := not_or.1 hc
    obtain ⟨y, hy, hyC⟩ := Set.not_subset.1 h1
    obtain ⟨x, hx, hxC⟩ := Set.not_subset.1 h2
    exact h ⟨⟨x, hx, not_not.1 hxC⟩, ⟨y, hy, hyC⟩⟩

/-! ### Target 1: monotonicity in the family and in the relation -/

theorem compat_mono {Γ Γ' : Set X} {P P' : X → W → Prop} (hΓ : Γ' ⊆ Γ)
    (hP : ∀ x w, P' x w → P x w) (w : W) : compat Γ' P' w ⊆ compat Γ P w :=
  fun x hx => ⟨hΓ hx.1, hP x w hx.2⟩

theorem values_mono {Γ Γ' : Set X} {P P' : X → W → Prop} (f : X → V) (hΓ : Γ' ⊆ Γ)
    (hP : ∀ x w, P' x w → P x w) (w : W) : values Γ' P' f w ⊆ values Γ P f w :=
  Set.image_mono (compat_mono hΓ hP w)

/-- **Accept survives shrinking the family or the relation**, provided something stays
compatible. -/
theorem accept_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : IsAccept (values Γ P f w) C)
    (hne : (compat Γ' P' w).Nonempty) : IsAccept (values Γ' P' f w) C :=
  ⟨hne.image f, (values_mono f hΓ hP w).trans h.2⟩

/-- **Reject survives shrinking the family or the relation**, provided something stays
compatible. -/
theorem reject_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : IsReject (values Γ P f w) C)
    (hne : (compat Γ' P' w).Nonempty) : IsReject (values Γ' P' f w) C :=
  ⟨hne.image f, h.2.mono_left (values_mono f hΓ hP w)⟩

/-- Settledness needs no nonemptiness side condition. -/
theorem settledAt_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : SettledAt Γ P f C w) :
    SettledAt Γ' P' f C w :=
  h.imp (values_mono f hΓ hP w).trans (values_mono f hΓ hP w).trans

/-- The values at any reading lie among the prior values `f '' Γ`. -/
theorem values_subset_prior (Γ : Set X) (P : X → W → Prop) (f : X → V) (w : W) :
    values Γ P f w ⊆ f '' Γ := Set.image_mono fun _ hx => hx.1

/-- **A settled prior settles every reading.** -/
theorem settledAt_of_prior {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V}
    (h : f '' Γ ⊆ C ∨ f '' Γ ⊆ Cᶜ) (w : W) : SettledAt Γ P f C w :=
  h.imp (values_subset_prior Γ P f w).trans (values_subset_prior Γ P f w).trans

/-- The prior is the verdict of the uninformative reading (`W = Unit`, `P = ⊤`). -/
theorem prior_eq_values_trivial (Γ : Set X) (f : X → V) :
    values Γ (fun _ _ => True) f () = f '' Γ := by
  simp [values, compat]

/-- **Not conversely.**  An exact reading of a Boolean condition settles `x = true` at every
reading, though the prior `{true, false}` does not settle it. -/
theorem settled_everywhere_not_prior :
    (∀ w : Bool, SettledAt Set.univ (fun x w : Bool => x = w) id {true} w) ∧
      ¬ (id '' (Set.univ : Set Bool) ⊆ {true} ∨ id '' (Set.univ : Set Bool) ⊆ {true}ᶜ) := by
  refine ⟨fun w => ?_, ?_⟩
  · cases w
    · right; rintro _ ⟨x, ⟨_, rfl⟩, rfl⟩; simp
    · left; rintro _ ⟨x, ⟨_, rfl⟩, rfl⟩; simp
  · rintro (h | h)
    · have := h ⟨false, trivial, rfl⟩; simp at this
    · have := h ⟨true, trivial, rfl⟩; simp at this

/-! ### Target 2: resolution at every reading iff no confused opposite-answer pair -/

/-- **Resolution at every reading ⇔ no admitted pair with opposite answers shares a reading.** -/
theorem settled_all_iff_no_confusion {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V} :
    (∀ w, SettledAt Γ P f C w) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, f x ∈ C → f y ∉ C → ¬ ∃ w, P x w ∧ P y w := by
  constructor
  · rintro h x hx y hy hxC hyC ⟨w, hxw, hyw⟩
    rcases h w with h' | h'
    · exact hyC (h' ⟨y, ⟨hy, hyw⟩, rfl⟩)
    · exact h' ⟨x, ⟨hx, hxw⟩, rfl⟩ hxC
  · intro h w
    rw [settledAt_iff_not_open]
    rintro ⟨⟨_, ⟨x, ⟨hx, hxw⟩, rfl⟩, hxC⟩, ⟨_, ⟨y, ⟨hy, hyw⟩, rfl⟩, hyC⟩⟩
    exact h x hx y hy hxC hyC ⟨w, hxw, hyw⟩

end General

/-! ### Bridge to `Cascade.Observation.Resolves` (universe-0 types, as in the release) -/

section Bridge

variable {X W V : Type}

/-- Exact readings: settled at every reading of `O` is `Resolves` (A06's notion) of the
Prop-valued answer `f x ∈ C`. -/
theorem settled_exact_iff_resolves {Γ : Set X} {O : X → W} {f : X → V} {C : Set V} :
    (∀ w, SettledAt Γ (fun x w => O x = w) f C w) ↔
      Cascade.Observation.Resolves Γ O (fun x => f x ∈ C) := by
  rw [settled_all_iff_no_confusion]
  constructor
  · intro h x hx y hy hxy
    by_contra hne
    by_cases hxC : f x ∈ C
    · have hyC : f y ∉ C := fun hyC => hne (propext ⟨fun _ => hyC, fun _ => hxC⟩)
      exact h x hx y hy hxC hyC ⟨O x, rfl, hxy.symm⟩
    · have hyC : f y ∈ C := by
        by_contra hyC; exact hne (propext ⟨fun h' => absurd h' hxC, fun h' => absurd h' hyC⟩)
      exact h y hy x hx hyC hxC ⟨O x, hxy.symm, rfl⟩
  · rintro h x hx y hy hxC hyC ⟨w, rfl, hyw⟩
    have := h x hx y hy hyw.symm
    simp only at this
    exact hyC (this ▸ hxC)

/-- Bool-valued form, as in `B3A06.Nonlinear.tolerance_resolved`. -/
theorem settled_exact_iff_resolves_decide {Γ : Set X} {O : X → W} {f : X → V} {C : Set V}
    [DecidablePred (· ∈ C)] :
    (∀ w, SettledAt Γ (fun x w => O x = w) f C w) ↔
      Cascade.Observation.Resolves Γ O (fun x => decide (f x ∈ C)) := by
  rw [settled_exact_iff_resolves]
  constructor
  · intro h x hx y hy hxy
    have := h x hx y hy hxy
    simp only at this ⊢
    exact decide_eq_decide.2 (Iff.of_eq this)
  · intro h x hx y hy hxy
    have := h x hx y hy hxy
    simp only at this ⊢
    exact propext (decide_eq_decide.1 this)

/-- If the value factors through an exact reading, every reading settles every criterion. -/
theorem settled_exact_of_factor {Γ : Set X} {O : X → W} {f : X → V} {C : Set V} (g : W → V)
    (hg : ∀ x ∈ Γ, f x = g (O x)) (w : W) : SettledAt Γ (fun x w => O x = w) f C w := by
  by_cases hw : g w ∈ C
  · left; rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩; rw [hg x hx]; exact hw
  · right; rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩; rw [hg x hx]; exact hw

end Bridge

section General2

variable {X W V : Type*}

/-! ### Target 6: outer bounds and enlargements -/

/-- An outer bound inside `C` puts the inner set inside `C`. -/
theorem outer_accept {S T C : Set V} (hST : S ⊆ T) (hT : IsAccept T C) (hS : S.Nonempty) :
    IsAccept S C := ⟨hS, hST.trans hT.2⟩

theorem outer_reject {S T C : Set V} (hST : S ⊆ T) (hT : IsReject T C) (hS : S.Nonempty) :
    IsReject S C := ⟨hS, hT.2.mono_left hST⟩

/-- A nonempty outer bound does not make the inner set nonempty. -/
theorem outer_nonempty_not_inner :
    ∃ S T : Set ℕ, S ⊆ T ∧ T.Nonempty ∧ ¬ S.Nonempty :=
  ⟨∅, Set.univ, Set.empty_subset _, Set.univ_nonempty, Set.not_nonempty_empty⟩

/-- The answer field of `S` for `C`: which answers to "in `C`?" occur on `S`. -/
def answerField (S C : Set V) : Set Prop := (fun v => v ∈ C) '' S

/-- **An enlargement keeps the answer field iff it keeps each one-sided containment.** -/
theorem answerField_eq_iff_of_subset {S T C : Set V} (hST : S ⊆ T) (hS : S.Nonempty) :
    answerField T C = answerField S C ↔ (S ⊆ C → T ⊆ C) ∧ (S ⊆ Cᶜ → T ⊆ Cᶜ) := by
  constructor
  · intro h
    refine ⟨fun hSC t ht => ?_, fun hSC t ht => ?_⟩
    · have : (t ∈ C) ∈ answerField S C := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hst⟩ := this
      exact (Iff.of_eq hst).1 (hSC hs)
    · have : (t ∈ C) ∈ answerField S C := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hst⟩ := this
      exact fun htC => hSC hs ((Iff.of_eq hst).2 htC)
  · rintro ⟨h1, h2⟩
    apply Set.Subset.antisymm _ (Set.image_mono hST)
    rintro _ ⟨t, ht, rfl⟩
    by_cases hSC : S ⊆ C
    · obtain ⟨s, hs⟩ := hS
      exact ⟨s, hs, propext ⟨fun _ => h1 hSC ht, fun _ => hSC hs⟩⟩
    by_cases hSC' : S ⊆ Cᶜ
    · obtain ⟨s, hs⟩ := hS
      exact ⟨s, hs, propext ⟨fun h => absurd h (hSC' hs), fun h => absurd h (h2 hSC' ht)⟩⟩
    obtain ⟨s₁, hs₁, hs₁C⟩ := Set.not_subset.1 hSC
    obtain ⟨s₂, hs₂, hs₂C⟩ := Set.not_subset.1 hSC'
    have hs₂C' : s₂ ∈ C := not_not.1 hs₂C
    by_cases htC : t ∈ C
    · exact ⟨s₂, hs₂, propext ⟨fun _ => htC, fun _ => hs₂C'⟩⟩
    · exact ⟨s₁, hs₁, propext ⟨fun h => absurd h hs₁C, fun h => absurd h htC⟩⟩

/-- **Criteria whose answer field an enlargement `E` preserves** on every nonempty set are
exactly those for which `E` keeps `S ⊆ C` and keeps `S ⊆ Cᶜ`. -/
theorem enlargement_preserves_iff (E : Set V → Set V) (hE : ∀ S, S ⊆ E S) (C : Set V) :
    (∀ S : Set V, S.Nonempty → answerField (E S) C = answerField S C) ↔
      ∀ S : Set V, S.Nonempty → (S ⊆ C → E S ⊆ C) ∧ (S ⊆ Cᶜ → E S ⊆ Cᶜ) :=
  forall_congr' fun S => forall_congr' fun hS => answerField_eq_iff_of_subset (hE S) hS

/-- `compat` on a family is the family intersected with the unrestricted compatible set. -/
theorem compat_eq_inter (Γ : Set X) (P : X → W → Prop) (w : W) :
    compat Γ P w = Γ ∩ compat Set.univ P w := by
  ext x; simp [compat]

/-- **The guard.**  If every compatible condition has value at most `R w + κ ε`, a margin
`R w + κ ε ≤ c` certifies `values ⊆ Iic c`.  (The direct test is `values ⊆ Iic c` itself.) -/
theorem guard_accepts {Γ : Set X} {P : X → W → Prop} {f : X → ℝ} {R : W → ℝ} {w : W}
    {κ ε c : ℝ} (hb : ∀ x ∈ compat Γ P w, f x ≤ R w + κ * ε) (hm : R w + κ * ε ≤ c) :
    values Γ P f w ⊆ Set.Iic c := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hb x hx).trans hm

end General2

/-! ## Target 3: additive error -/

section Additive

open scoped Pointwise

variable {X V G : Type*}

/-- **Additive error in a set `E` of an additive group**: two conditions can share a reading iff
the difference of their outputs lies in `E - E`. -/
theorem confusable_sub_iff [AddCommGroup G] (E : Set G) (a b : G) :
    (∃ w, w - a ∈ E ∧ w - b ∈ E) ↔ a - b ∈ E - E := by
  constructor
  · rintro ⟨w, ha, hb⟩
    exact Set.mem_sub.2 ⟨w - b, hb, w - a, ha, by abel⟩
  · intro h
    obtain ⟨e₁, he₁, e₂, he₂, h⟩ := Set.mem_sub.1 h
    refine ⟨b + e₁, ?_, ?_⟩
    · have e : e₂ = e₁ - (a - b) := by rw [← h]; abel
      have : b + e₁ - a = e₂ := by rw [e]; abel
      rw [this]; exact he₂
    · have : b + e₁ - b = e₁ := by abel
      rw [this]; exact he₁

theorem settled_all_iff_sub [AddCommGroup G] {Γ : Set X} {O : X → G} {E : Set G} {f : X → V}
    {C : Set V} :
    (∀ w, SettledAt Γ (fun x w => w - O x ∈ E) f C w) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, f x ∈ C → f y ∉ C → O x - O y ∉ E - E := by
  rw [settled_all_iff_no_confusion]
  constructor
  · intro h x hx y hy hxC hyC hd
    exact h x hx y hy hxC hyC ((confusable_sub_iff E _ _).2 hd)
  · intro h x hx y hy hxC hyC hc
    exact h x hx y hy hxC hyC ((confusable_sub_iff E _ _).1 hc)

/-- **Closed-ball error in a real normed space**: confusable iff `‖a - b‖ ≤ 2ε`. -/
theorem confusable_norm_iff [NormedAddCommGroup G] [NormedSpace ℝ G] {ε : ℝ} (a b : G) :
    (∃ w, ‖w - a‖ ≤ ε ∧ ‖w - b‖ ≤ ε) ↔ ‖a - b‖ ≤ 2 * ε := by
  constructor
  · rintro ⟨w, ha, hb⟩
    calc ‖a - b‖ = ‖(w - b) - (w - a)‖ := by congr 1; abel
      _ ≤ ‖w - b‖ + ‖w - a‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  · intro h
    have hh : ‖(1/2 : ℝ)‖ = 1/2 := by rw [Real.norm_eq_abs]; norm_num
    refine ⟨a + (1/2 : ℝ) • (b - a), ?_, ?_⟩
    · have e : a + (1/2 : ℝ) • (b - a) - a = (1/2 : ℝ) • (b - a) := by abel
      rw [e, norm_smul, hh, norm_sub_rev]; linarith
    · have e : a + (1/2 : ℝ) • (b - a) - b = (1/2 : ℝ) • (a - b) := by module
      rw [e, norm_smul, hh]; linarith

/-- **The interval case** `|w - O x| ≤ ε` on `ℝ` (corollary of `confusable_norm_iff`). -/
theorem confusable_abs_iff {ε : ℝ} (a b : ℝ) :
    (∃ w, |w - a| ≤ ε ∧ |w - b| ≤ ε) ↔ |a - b| ≤ 2 * ε := by
  simpa only [Real.norm_eq_abs] using confusable_norm_iff (G := ℝ) (ε := ε) a b

/-- The two descriptions agree: `Icc (-ε) ε - Icc (-ε) ε` is the set `|d| ≤ 2ε`. -/
theorem mem_Icc_sub_Icc_iff {ε d : ℝ} : d ∈ Set.Icc (-ε) ε - Set.Icc (-ε) ε ↔ |d| ≤ 2 * ε := by
  have h1 := confusable_sub_iff (Set.Icc (-ε) ε) d 0
  have h2 := confusable_abs_iff (ε := ε) d 0
  simp only [sub_zero] at h1 h2
  rw [← h1, ← h2]
  exact exists_congr fun w => by simp only [Set.mem_Icc, abs_le]

/-- **Resolution at every reading under additive interval error** ⇔ every opposite-answer pair
is more than `2ε` apart in output. -/
theorem settled_all_iff_abs {Γ : Set X} {O : X → ℝ} {ε : ℝ} {f : X → V} {C : Set V} :
    (∀ w, SettledAt Γ (fun x w => |w - O x| ≤ ε) f C w) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, f x ∈ C → f y ∉ C → 2 * ε < |O x - O y| := by
  rw [settled_all_iff_no_confusion]
  constructor
  · intro h x hx y hy hxC hyC
    exact not_le.1 fun hd => h x hx y hy hxC hyC ((confusable_abs_iff _ _).2 hd)
  · intro h x hx y hy hxC hyC hc
    exact not_le.2 (h x hx y hy hxC hyC) ((confusable_abs_iff _ _).1 hc)

end Additive

/-! ## Target 4: the exponential example -/

section Exp

open Set

/-- Reading `w` of `exp x` with additive error at most `1/2`. -/
def PExp (x w : ℝ) : Prop := |w - Real.exp x| ≤ 1/2

theorem exp_le_one_iff' {x : ℝ} : Real.exp x ≤ 1 ↔ x ≤ 0 := by
  rw [← Real.exp_zero, Real.exp_le_exp]

/-- (a) At `w = 1/2` the compatible set is exactly `x ≤ 0`. -/
theorem compat_exp_half : compat univ PExp (1/2) = Iic 0 := by
  ext x
  simp only [mem_compat, mem_univ, true_and, PExp, mem_Iic, abs_le]
  have hpos := Real.exp_pos x
  constructor
  · rintro ⟨_, h2⟩
    exact exp_le_one_iff'.1 (by linarith)
  · intro hx
    have := exp_le_one_iff'.2 hx
    constructor <;> linarith

theorem values_exp_half : values univ PExp id (1/2) = Iic 0 := by
  rw [values, compat_exp_half, image_id]

/-- (b) `x ≤ 0` is accepted at `1/2`. -/
theorem accept_exp_half : IsAccept (values univ PExp id (1/2)) (Iic 0) := by
  rw [values_exp_half]; exact ⟨nonempty_Iic, subset_rfl⟩

/-- (b) `x < 0` is open at `1/2`. -/
theorem open_strict_exp_half : IsOpen (values univ PExp id (1/2)) (Iio 0) := by
  rw [values_exp_half]
  exact ⟨⟨-1, by norm_num, by norm_num⟩, ⟨0, by simp, by simp⟩⟩

/-- Readings just below `1/2` (down to `-1/2`, exclusive) accept `x ≤ 0`. -/
theorem accept_exp_below {w : ℝ} (hw : -1/2 < w) (hw' : w ≤ 1/2) :
    IsAccept (values univ PExp id w) (Iic 0) := by
  refine ⟨⟨Real.log (w + 1/2), Real.log (w + 1/2), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; rw [abs_le]; constructor <;> linarith
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    simp only [PExp, abs_le] at hx
    show x ≤ 0
    exact exp_le_one_iff'.1 (by linarith)

/-- (c) **Instability above `1/2`**: for `0 < δ ≤ 1`, `x ≤ 0` is open at `1/2 + δ`. -/
theorem open_exp_above {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsOpen (values univ PExp id (1/2 + δ)) (Iic 0) := by
  refine ⟨⟨0, ⟨0, ⟨trivial, ?_⟩, rfl⟩, show (0 : ℝ) ≤ 0 from le_refl 0⟩,
    ⟨Real.log (1 + δ), ⟨Real.log (1 + δ), ⟨trivial, ?_⟩, rfl⟩, ?_⟩⟩
  · simp only [PExp, Real.exp_zero]; rw [abs_le]; constructor <;> linarith
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; rw [abs_le]; constructor <;> linarith
  · simp only [mem_Iic, not_le]; exact Real.log_pos (by linarith)

/-- (c) The literal "every `δ > 0`" is false: for `δ > 1` the reading `1/2 + δ` rejects. -/
theorem reject_exp_far {δ : ℝ} (hδ : 1 < δ) :
    IsReject (values univ PExp id (1/2 + δ)) (Iic 0) := by
  refine ⟨⟨Real.log (1/2 + δ), Real.log (1/2 + δ), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; simp
  · rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩ hxC
    simp only [PExp, abs_le] at hx
    have := exp_le_one_iff'.2 (show x ≤ 0 from hxC)
    linarith

/-- (c) Instability: arbitrarily close above `1/2` there are open readings. -/
theorem exp_unstable_at_half :
    ∀ η > 0, ∃ w, 1/2 < w ∧ w < 1/2 + η ∧ IsOpen (values univ PExp id w) (Iic 0) := by
  intro η hη
  refine ⟨1/2 + min (η/2) 1, by have : 0 < min (η/2) 1 := lt_min (by linarith) one_pos; linarith,
    by have := min_le_left (η/2) 1; linarith,
    open_exp_above (lt_min (by linarith) one_pos) (min_le_right _ _)⟩

/-- The gapped family. -/
def Γgap : Set ℝ := Iic (-1) ∪ Ici 1

theorem exp_gap {x y : ℝ} (hx : x ≤ -1) (hy : 1 ≤ y) : 1 < |Real.exp x - Real.exp y| := by
  have h1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h0 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-1)
  have h2 : Real.exp (-1) ≤ 1/2 := by nlinarith
  have h3 : Real.exp x ≤ Real.exp (-1) := Real.exp_le_exp.2 hx
  have h4 : Real.exp 1 ≤ Real.exp y := Real.exp_le_exp.2 hy
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- (d) On the gapped family every reading settles `x ≤ 0`. -/
theorem gap_settled_nonpos : ∀ w, SettledAt Γgap PExp id (Iic 0) w := by
  refine settled_all_iff_abs.2 fun x hx y hy hxC hyC => ?_
  simp only [id, mem_Iic, not_le] at hxC hyC
  have hx' : x ≤ -1 := by
    rcases hx with hx | hx
    · exact hx
    · simp only [mem_Ici] at hx; linarith
  have hy' : 1 ≤ y := by
    rcases hy with hy | hy
    · simp only [mem_Iic] at hy; linarith
    · exact hy
  have := exp_gap hx' hy'
  linarith

/-- (d) …and the sign criterion `x < 0` as well. -/
theorem gap_settled_neg : ∀ w, SettledAt Γgap PExp id (Iio 0) w := by
  refine settled_all_iff_abs.2 fun x hx y hy hxC hyC => ?_
  simp only [id, mem_Iio, not_lt] at hxC hyC
  have hx' : x ≤ -1 := by
    rcases hx with hx | hx
    · exact hx
    · simp only [mem_Ici] at hx; linarith
  have hy' : 1 ≤ y := by
    rcases hy with hy | hy
    · simp only [mem_Iic] at hy; linarith
    · exact hy
  have := exp_gap hx' hy'
  linarith

/-- (e) On the gapped family, the reading `1/2` has compatible set `Iic (-1)`. -/
theorem compat_gap_half : compat Γgap PExp (1/2) = Iic (-1) := by
  rw [compat_eq_inter, compat_exp_half]
  ext x
  simp only [Γgap, mem_inter_iff, mem_union, mem_Iic, mem_Ici]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · linarith
  · intro h; exact ⟨Or.inl h, by linarith⟩

theorem compat_gap_half_not_bddBelow : ¬ BddBelow (compat Γgap PExp (1/2)) := by
  rw [compat_gap_half]; exact not_bddBelow_Iic (a := (-1 : ℝ))

/-- (e) **No finite guaranteed error for any estimate**: whatever estimate `e` and error `r`,
some compatible condition lies more than `r` from `e`. -/
theorem gap_no_finite_error : ∀ e r : ℝ, ∃ x ∈ compat Γgap PExp (1/2), r < |x - e| := by
  intro e r
  refine ⟨min (-1) (e - |r| - 1), ?_, ?_⟩
  · rw [compat_gap_half]; exact min_le_left (-1 : ℝ) _
  · have h1 := min_le_right (-1) (e - |r| - 1)
    have h2 := le_abs_self r
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Exp

/-! ## Target 5: convex hulls and Boolean criteria -/

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- (i) ⇔ (ii, unpacked): `C` and `Cᶜ` are convex iff hulls keep every one-sided containment. -/
theorem convex_both_iff_hull {C : Set E} :
    Convex ℝ C ∧ Convex ℝ Cᶜ ↔
      ∀ S : Set E, S.Nonempty →
        (S ⊆ C → convexHull ℝ S ⊆ C) ∧ (S ⊆ Cᶜ → convexHull ℝ S ⊆ Cᶜ) := by
  constructor
  · rintro ⟨h1, h2⟩ S _
    exact ⟨fun h => convexHull_min h h1, fun h => convexHull_min h h2⟩
  · intro h
    have key : ∀ D : Set E,
        (∀ x ∈ D, ∀ y ∈ D, convexHull ℝ ({x, y} : Set E) ⊆ D) → Convex ℝ D := by
      intro D hD
      refine convex_iff_segment_subset.2 fun x hx y hy => ?_
      rw [← convexHull_pair]; exact hD x hx y hy
    have pair : ∀ (D : Set E) (x y : E), x ∈ D → y ∈ D → ({x, y} : Set E) ⊆ D :=
      fun D x y hx hy => Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩
    exact ⟨key C fun x hx y hy => (h {x, y} (Set.insert_nonempty _ _)).1 (pair C x y hx hy),
      key Cᶜ fun x hx y hy => (h {x, y} (Set.insert_nonempty _ _)).2 (pair Cᶜ x y hx hy)⟩

/-- (i) ⇔ (ii): `C` and `Cᶜ` convex iff the hull never changes the answer field of a nonempty
set.  (Instance of `enlargement_preserves_iff`.) -/
theorem convex_both_iff_answerField {C : Set E} :
    Convex ℝ C ∧ Convex ℝ Cᶜ ↔
      ∀ S : Set E, S.Nonempty → answerField (convexHull ℝ S) C = answerField S C := by
  rw [convex_both_iff_hull]
  exact (enlargement_preserves_iff (convexHull ℝ) (subset_convexHull ℝ) C).symm

/-- (i) ⇔ (iii): both sides closed under finite convex combinations. -/
theorem convex_both_iff_sum {C : Set E} :
    Convex ℝ C ∧ Convex ℝ Cᶜ ↔
      (∀ (t : Finset E) (w : E → ℝ), (∀ i ∈ t, 0 ≤ w i) → ∑ i ∈ t, w i = 1 →
          (∀ x ∈ t, x ∈ C) → (∑ x ∈ t, w x • x) ∈ C) ∧
        (∀ (t : Finset E) (w : E → ℝ), (∀ i ∈ t, 0 ≤ w i) → ∑ i ∈ t, w i = 1 →
          (∀ x ∈ t, x ∈ Cᶜ) → (∑ x ∈ t, w x • x) ∈ Cᶜ) :=
  and_congr convex_iff_sum_mem convex_iff_sum_mem

/-- **Two-point witness.**  If `C` is not convex, two points of `C` have a hull point outside `C`,
so the pair `{x, y}` has answer field `{True}` and its hull does not. -/
theorem two_point_witness {C : Set E} (h : ¬ Convex ℝ C) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ convexHull ℝ ({x, y} : Set E), z ∉ C := by
  rw [convex_iff_segment_subset] at h
  simp only [not_forall] at h
  obtain ⟨x, hx, y, hy, hs⟩ := h
  obtain ⟨z, hz, hzC⟩ := Set.not_subset.1 hs
  exact ⟨x, hx, y, hy, z, by rw [convexHull_pair]; exact hz, hzC⟩

theorem two_point_witness_answerField {C : Set E} (h : ¬ Convex ℝ C) :
    ∃ x y : E, answerField (convexHull ℝ ({x, y} : Set E)) C ≠ answerField {x, y} C := by
  obtain ⟨x, hx, y, hy, z, hz, hzC⟩ := two_point_witness h
  refine ⟨x, y, fun heq => hzC ?_⟩
  have := (answerField_eq_iff_of_subset (subset_convexHull ℝ _) (Set.insert_nonempty x {y})).1 heq
  exact this.1 (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩) hz

end Convex

section ConvexReal

open Set

theorem hull_zero_two : convexHull ℝ ({0, 2} : Set ℝ) = Icc 0 2 := by
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]

theorem field_hull_zero_two {C : Set ℝ} (h1 : Convex ℝ C) (h2 : Convex ℝ Cᶜ) :
    answerField (Icc (0 : ℝ) 2) C = answerField {0, 2} C := by
  rw [← hull_zero_two]
  exact convex_both_iff_answerField.1 ⟨h1, h2⟩ _ (insert_nonempty _ _)

/-- **Rays cannot tell `{0, 2}` from `[0, 2]`.** -/
theorem same_field_rays (c : ℝ) :
    answerField (Icc (0 : ℝ) 2) (Iic c) = answerField ({0, 2} : Set ℝ) (Iic c) ∧
    answerField (Icc (0 : ℝ) 2) (Ici c) = answerField ({0, 2} : Set ℝ) (Ici c) ∧
    answerField (Icc (0 : ℝ) 2) (Iio c) = answerField ({0, 2} : Set ℝ) (Iio c) ∧
    answerField (Icc (0 : ℝ) 2) (Ioi c) = answerField ({0, 2} : Set ℝ) (Ioi c) :=
  ⟨field_hull_zero_two (convex_Iic c) (by rw [compl_Iic]; exact convex_Ioi c),
   field_hull_zero_two (convex_Ici c) (by rw [compl_Ici]; exact convex_Iio c),
   field_hull_zero_two (convex_Iio c) (by rw [compl_Iio]; exact convex_Ici c),
   field_hull_zero_two (convex_Ioi c) (by rw [compl_Ioi]; exact convex_Iic c)⟩

/-- **A band separates them**: `{0, 2}` misses `[1/2, 3/2]`, `[0, 2]` meets it. -/
theorem band_separates :
    ({0, 2} : Set ℝ) ⊆ (Icc (1/2 : ℝ) (3/2))ᶜ ∧ (Icc (0 : ℝ) 2 ∩ Icc (1/2) (3/2)).Nonempty ∧
      answerField (Icc (0 : ℝ) 2) (Icc (1/2 : ℝ) (3/2)) ≠
        answerField ({0, 2} : Set ℝ) (Icc (1/2 : ℝ) (3/2)) := by
  have hS : ({0, 2} : Set ℝ) ⊆ (Icc (1/2 : ℝ) (3/2))ᶜ := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  refine ⟨hS, ⟨1, by norm_num, by norm_num⟩, fun heq => ?_⟩
  have hsub : ({0, 2} : Set ℝ) ⊆ Icc (0 : ℝ) 2 := by
    rw [← hull_zero_two]; exact subset_convexHull ℝ _
  have := (answerField_eq_iff_of_subset hsub (insert_nonempty _ _)).1 heq
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  exact this.2 hS h1 (by norm_num)

end ConvexReal

/-! ## Target 7: two readings with joint additive error -/

section TwoReadings

open Set

/-- `w = T + b` with `b ∈ B`. -/
def P2 (B : Set (ℝ × ℝ)) (T w : ℝ × ℝ) : Prop := w - T ∈ B

/-- The rise `T₂ - T₁`. -/
def rise (T : ℝ × ℝ) : ℝ := T.2 - T.1

/-- **Compatible rises are the observed rise minus the error rises.** -/
theorem rise_values (B : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    values univ (P2 B) rise w = (fun b : ℝ × ℝ => (w.2 - w.1) - (b.2 - b.1)) '' B := by
  ext r
  constructor
  · rintro ⟨T, ⟨_, hT⟩, rfl⟩
    exact ⟨w - T, hT, by simp only [rise, Prod.fst_sub, Prod.snd_sub]; ring⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨w - b, ⟨trivial, ?_⟩, ?_⟩
    · simp only [P2, sub_sub_cancel]; exact hb
    · simp only [rise, Prod.fst_sub, Prod.snd_sub]; ring

/-- Equal offsets, each at most 2. -/
def B₀ : Set (ℝ × ℝ) := {b | |b.1| ≤ 2 ∧ |b.2| ≤ 2 ∧ b.1 = b.2}
/-- Offsets at most 2 that differ by at most 1. -/
def B₁ : Set (ℝ × ℝ) := {b | |b.1| ≤ 2 ∧ |b.2| ≤ 2 ∧ |b.2 - b.1| ≤ 1}
/-- The free box. -/
def B₂ : Set (ℝ × ℝ) := {b | |b.1| ≤ 2 ∧ |b.2| ≤ 2}

theorem B₀_subset_B₁ : B₀ ⊆ B₁ := fun b ⟨h1, h2, h⟩ =>
  ⟨h1, h2, by rw [h, sub_self, abs_zero]; norm_num⟩
theorem B₁_subset_B₂ : B₁ ⊆ B₂ := fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

theorem rise_B₀ : values univ (P2 B₀) rise ((19 : ℝ), (21 : ℝ)) = {2} := by
  rw [rise_values]
  ext r
  simp only [mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨b, ⟨_, _, hb⟩, rfl⟩
    rw [hb]; norm_num
  · rintro rfl
    exact ⟨(0, 0), ⟨by norm_num, by norm_num, rfl⟩, by norm_num⟩

theorem rise_B₁ : values univ (P2 B₁) rise ((19 : ℝ), (21 : ℝ)) = Icc 1 3 := by
  rw [rise_values]
  ext r
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨b, ⟨_, _, hb⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hb
    constructor <;> linarith
  · rintro ⟨h1, h3⟩
    refine ⟨(0, 2 - r), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · ring

theorem rise_B₂ : values univ (P2 B₂) rise ((19 : ℝ), (21 : ℝ)) = Icc (-2) 6 := by
  rw [rise_values]
  ext r
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hb1
    obtain ⟨h3, h4⟩ := abs_le.1 hb2
    constructor <;> linarith
  · rintro ⟨h1, h3⟩
    refine ⟨((r - 2) / 2, (2 - r) / 2), ⟨?_, ?_⟩, ?_⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · ring

/-- Under `B₁` the rise is certainly positive; under `B₂` cooling is compatible. -/
theorem rise_B₁_pos : values univ (P2 B₁) rise ((19 : ℝ), (21 : ℝ)) ⊆ Ioi 0 := by
  rw [rise_B₁]; intro r hr; exact lt_of_lt_of_le one_pos hr.1

theorem rise_B₂_open : IsOpen (values univ (P2 B₂) rise ((19 : ℝ), (21 : ℝ))) (Ioi 0) := by
  rw [rise_B₂]
  exact ⟨⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩⟩

/-- Marginal of the first temperature, for any error set between `B₀` and `B₂`. -/
theorem marginal_fst {B : Set (ℝ × ℝ)} (h0 : B₀ ⊆ B) (h2 : B ⊆ B₂) (w₁ w₂ : ℝ) :
    Prod.fst '' compat univ (P2 B) (w₁, w₂) = Icc (w₁ - 2) (w₁ + 2) := by
  ext t
  constructor
  · rintro ⟨T, ⟨_, hT⟩, rfl⟩
    obtain ⟨h1, _⟩ := h2 hT
    obtain ⟨a, b⟩ := abs_le.1 h1
    have e : ((w₁, w₂) - T).1 = w₁ - T.1 := rfl
    rw [e] at a b
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    refine ⟨(t, t + (w₂ - w₁)), ⟨trivial, h0 ?_⟩, rfl⟩
    show |w₁ - t| ≤ 2 ∧ |w₂ - (t + (w₂ - w₁))| ≤ 2 ∧ w₁ - t = w₂ - (t + (w₂ - w₁))
    have e : w₂ - (t + (w₂ - w₁)) = w₁ - t := by ring
    rw [e]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩

/-- Marginal of the second temperature, for any error set between `B₀` and `B₂`. -/
theorem marginal_snd {B : Set (ℝ × ℝ)} (h0 : B₀ ⊆ B) (h2 : B ⊆ B₂) (w₁ w₂ : ℝ) :
    Prod.snd '' compat univ (P2 B) (w₁, w₂) = Icc (w₂ - 2) (w₂ + 2) := by
  ext t
  constructor
  · rintro ⟨T, ⟨_, hT⟩, rfl⟩
    obtain ⟨_, h1⟩ := h2 hT
    obtain ⟨a, b⟩ := abs_le.1 h1
    have e : ((w₁, w₂) - T).2 = w₂ - T.2 := rfl
    rw [e] at a b
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    refine ⟨(t + (w₁ - w₂), t), ⟨trivial, h0 ?_⟩, rfl⟩
    show |w₁ - (t + (w₁ - w₂))| ≤ 2 ∧ |w₂ - t| ≤ 2 ∧ w₁ - (t + (w₁ - w₂)) = w₂ - t
    have e : w₁ - (t + (w₁ - w₂)) = w₂ - t := by ring
    rw [e]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩

/-- **Same marginals**: `B₀`, `B₁`, `B₂` give the same compatible temperature sets, one
reading at a time. -/
theorem marginals_agree (w₁ w₂ : ℝ) :
    Prod.fst '' compat univ (P2 B₀) (w₁, w₂) = Prod.fst '' compat univ (P2 B₁) (w₁, w₂) ∧
    Prod.fst '' compat univ (P2 B₁) (w₁, w₂) = Prod.fst '' compat univ (P2 B₂) (w₁, w₂) ∧
    Prod.snd '' compat univ (P2 B₀) (w₁, w₂) = Prod.snd '' compat univ (P2 B₁) (w₁, w₂) ∧
    Prod.snd '' compat univ (P2 B₁) (w₁, w₂) = Prod.snd '' compat univ (P2 B₂) (w₁, w₂) := by
  have a := B₀_subset_B₁
  have b := B₁_subset_B₂
  rw [marginal_fst subset_rfl (a.trans b), marginal_fst a b, marginal_fst (a.trans b) subset_rfl,
    marginal_snd subset_rfl (a.trans b), marginal_snd a b, marginal_snd (a.trans b) subset_rfl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Every reading pair is compatible** when temperatures are unrestricted and `B` is nonempty. -/
theorem every_reading_compatible {B : Set (ℝ × ℝ)} (hB : B.Nonempty) (w : ℝ × ℝ) :
    (compat univ (P2 B) w).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨w - b, trivial, by simp only [P2, sub_sub_cancel]; exact hb⟩

/-- Hence readings alone cannot discriminate `B₀`, `B₁`, `B₂`: each can produce every reading. -/
theorem readings_do_not_discriminate (w : ℝ × ℝ) :
    (compat univ (P2 B₀) w).Nonempty ∧ (compat univ (P2 B₁) w).Nonempty ∧
      (compat univ (P2 B₂) w).Nonempty := by
  have h0 : B₀.Nonempty := ⟨(0, 0), by norm_num, by norm_num, rfl⟩
  exact ⟨every_reading_compatible h0 w, every_reading_compatible (h0.mono B₀_subset_B₁) w,
    every_reading_compatible ((h0.mono B₀_subset_B₁).mono B₁_subset_B₂) w⟩

end TwoReadings

/-! ## Target 8: guard sharpness -/

section Guard

open Set

/-- **Exact case.**  With `O = f = R = id` on `ℝ` and gain `1`, the guard `R w + 1·ε ≤ c` is
exactly the direct test `values ⊆ Iic c`. -/
theorem guard_exact_id (w ε c : ℝ) (hε : 0 ≤ ε) :
    values univ (fun x w : ℝ => ‖id x - w‖ ≤ ε) id w ⊆ Iic c ↔ id w + 1 * ε ≤ c := by
  constructor
  · intro h
    have : w + ε ∈ values univ (fun x w : ℝ => ‖id x - w‖ ≤ ε) id w :=
      ⟨w + ε, ⟨trivial, by simp [Real.norm_eq_abs, abs_of_nonneg hε]⟩, rfl⟩
    have := h this
    simp only [mem_Iic] at this
    simp only [id, one_mul]; exact this
  · intro h
    refine guard_accepts (R := id) (κ := 1) (fun x hx => ?_) h
    have := (abs_le.1 (by simpa [Real.norm_eq_abs] using hx.2 : |x - w| ≤ ε)).2
    simp only [id, one_mul]; linarith

/-- The diagonal reading `x ↦ (x, x)` into `ℝ × ℝ` (sup norm). -/
def Odiag : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prod LinearMap.id LinearMap.id

/-- The averaging recovery `(w₁ + w₂)/2`. -/
noncomputable def Ravg : ℝ × ℝ →ₗ[ℝ] ℝ := (1/2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

theorem Odiag_apply (x : ℝ) : Odiag x = (x, x) := rfl

theorem Ravg_apply (z : ℝ × ℝ) : Ravg z = (1/2) * (z.1 + z.2) := by
  simp only [Ravg, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]

theorem Ravg_comp : Ravg.comp Odiag = LinearMap.id := by
  ext; simp [Ravg_apply, Odiag_apply]; ring

/-- Gain `1` in the sup norm. -/
theorem Ravg_gain (z : ℝ × ℝ) : ‖Ravg z‖ ≤ 1 * ‖z‖ := by
  rw [Ravg_apply, Real.norm_eq_abs, one_mul]
  have h1 : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have := abs_add_le z.1 z.2
  linarith

/-- The compatible values of the diagonal reading. -/
theorem values_diag (w : ℝ × ℝ) (ε : ℝ) :
    values univ (fun x w => ‖Odiag x - w‖ ≤ ε) id w = Icc (max w.1 w.2 - ε) (min w.1 w.2 + ε) := by
  ext x
  simp only [values, image_id, mem_compat, mem_univ, true_and, Odiag_apply, Prod.norm_def,
    Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    exact ⟨by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith),
      by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have := le_max_left w.1 w.2
    have := le_max_right w.1 w.2
    have := min_le_left w.1 w.2
    have := min_le_right w.1 w.2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The guard is strictly conservative for the diagonal reading.**  If `w₁ ≠ w₂`, at
`c = min w₁ w₂ + ε` the direct test certifies `x ≤ c` while the guard with `R = Ravg`, gain `1`,
fails. -/
theorem guard_conservative_diag (w : ℝ × ℝ) (hw : w.1 ≠ w.2) (ε : ℝ) :
    values univ (fun x w => ‖Odiag x - w‖ ≤ ε) id w ⊆ Iic (min w.1 w.2 + ε) ∧
      ¬ (Ravg w + 1 * ε ≤ min w.1 w.2 + ε) := by
  refine ⟨?_, ?_⟩
  · rw [values_diag]; intro x hx; exact hx.2
  · rw [Ravg_apply, one_mul, not_le]
    rcases lt_or_gt_of_ne hw with h | h
    · rw [min_eq_left h.le]; linarith
    · rw [min_eq_right h.le]; linarith

/-- A concrete instance: `w = (0, 1)`, `ε = 1`, `c = 1`. -/
theorem guard_conservative_example :
    values univ (fun x w => ‖Odiag x - w‖ ≤ 1) id ((0 : ℝ), (1 : ℝ)) ⊆ Iic 1 ∧
      ¬ (Ravg (0, 1) + 1 * 1 ≤ (1 : ℝ)) := by
  have := guard_conservative_diag ((0 : ℝ), (1 : ℝ)) (by norm_num) 1
  norm_num at this ⊢
  exact ⟨by simpa using this.1, by rw [Ravg_apply]; norm_num⟩

end Guard

/-! ## Corollaries: the earlier experimental declarations -/

section Corollaries

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The bound a linear recovery with gain `κ` gives on every compatible condition. -/
theorem linear_recovery_bound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] Z} {R : W →ₗ[ℝ] Z} (hR : R.comp O = f) {κ : ℝ}
    (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x : V}
    (hx : ‖O x - w‖ ≤ ε) : ‖f x - R w‖ ≤ κ * ε := by
  have e : f x - R w = R (O x - w) := by rw [map_sub, ← hR]; rfl
  rw [e]; exact (hκ _).trans (mul_le_mul_of_nonneg_left hx hκ0)

/-- **`B3A09.LinearRecovery.guarded_decision`**, proved again as an instance of
`guard_accepts` with `Γ = univ` and `P x w := ‖O x - w‖ ≤ ε`. -/
example {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] ℝ} {R : W →ₗ[ℝ] ℝ} (hR : R.comp O = f)
    {κ : ℝ} (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε c : ℝ}
    (hmargin : R w + κ * ε ≤ c) {x : V} (hx : ‖O x - w‖ ≤ ε) : f x ≤ c := by
  have hsub := guard_accepts (Γ := Set.univ) (P := fun x w => ‖O x - w‖ ≤ ε) (f := f) (R := R)
    (w := w) (fun y hy => by
      have := linear_recovery_bound hR hκ hκ0 hy.2
      rw [Real.norm_eq_abs] at this
      linarith [(abs_le.1 this).2]) hmargin
  exact hsub ⟨x, ⟨trivial, hx⟩, rfl⟩

/-- **`B3A09.LinearRecovery.target_error_bound`**, proved again from `confusable_norm_iff`
(two conditions compatible with one reading are within `2ε` in output). -/
example {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {O : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Z} {κ : ℝ}
    (hκ : ∀ x, ‖F x‖ ≤ κ * ‖O x‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x x' : V}
    (hx : ‖O x - w‖ ≤ ε) (hx' : ‖O x' - w‖ ≤ ε) : ‖F x - F x'‖ ≤ 2 * κ * ε := by
  have h1 : ‖O (x - x')‖ ≤ 2 * ε := by
    rw [map_sub]
    exact (confusable_norm_iff (O x) (O x')).1 ⟨w, by rw [norm_sub_rev]; exact hx,
      by rw [norm_sub_rev]; exact hx'⟩
  calc ‖F x - F x'‖ = ‖F (x - x')‖ := by rw [map_sub]
    _ ≤ κ * ‖O (x - x')‖ := hκ _
    _ ≤ κ * (2 * ε) := mul_le_mul_of_nonneg_left h1 hκ0
    _ = 2 * κ * ε := by ring

end Corollaries

section CorollaryA06

/-- **`B3A06.Nonlinear.tolerance_resolved`**, proved again: the exact reading
`B3A06.Nonlinear.h` settles `x² ≤ 1` at every reading (the value factors through the reading),
translated by `settled_exact_iff_resolves_decide`. -/
example :
    Cascade.Observation.Resolves Set.univ B3A06.Nonlinear.h (fun x => decide (x ^ 2 ≤ 1)) := by
  classical
  have := (settled_exact_iff_resolves_decide (Γ := Set.univ) (O := B3A06.Nonlinear.h)
    (f := B3A06.Nonlinear.h)
    (C := Set.Iic 1)).1 (settled_exact_of_factor id (fun _ _ => rfl))
  intro x hx y hy hxy
  exact decide_eq_decide.2 (decide_eq_decide.1 (this x hx y hy hxy))

end CorollaryA06

end B038.ReadingVerdicts
