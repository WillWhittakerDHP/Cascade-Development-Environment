import Mathlib
import Cascade.Observation

/-!
# When an imprecise reading settles a criterion

Conditions `X`, readings `W`, values `V`; `P x w` says "condition `x`
can produce reading `w`"; `Γ` is the admitted family; `f : X → V`; `C : Set V` is a criterion.

* `compat Γ P w = {x ∈ Γ | P x w}`, `values Γ P f w = f '' compat Γ P w`.
* A verdict on a set of values: inconsistent / accept / reject / open.
* `SettledAt Γ P f C w`: the values at `w` lie inside `C` or inside `Cᶜ`.  Every reading is settled iff no two admitted
  conditions with opposite answers share a reading (`settled_all_iff_no_confusion`); for exact readings this is
  `Cascade.Observation.Resolves` (`settled_exact_iff_resolves`).  A settled prior settles every reading
  (`settledAt_of_prior`), and not conversely (`settled_everywhere_not_prior`).
* Under additive error in `A` at one condition and in `B` at another, the two can share a reading iff the difference of
  their outputs lies in `B - A` (`confusable_iff_mem_sub`); for errors of norm at most `r` and `s`, iff the outputs are
  within `r + s` (`confusable_radii_iff`, and `confusable_norm_iff` for `r = s`).
* `exp x` read with error at most `1/2`: at `1/2` the criterion `x ≤ 0` is accepted (`accept_exp_below`), and just above
  `1/2` it is open (`exp_unstable_at_half`).  On the family `Γgap` every reading settles `x ≤ 0`, while at `1/2` no
  estimate has a finite guaranteed error (`gap_no_finite_error`).
* The convex hull keeps the answer field of every nonempty set iff `C` and `Cᶜ` are convex
  (`convex_both_iff_answerField`).  So no criterion that is convex with its complement, such as a ray, separates
  `{0, 2}` from `[0, 2]` (`field_hull_zero_two`), and a band does (`band_separates`).
* For two readings with joint additive error the compatible rises are the observed rise minus the rises of the error
  (`rise_values`).  The error sets `B₀`, `B₁`, `B₂` give the same compatible values of each temperature separately
  (`marginals_agree`), and each can produce every reading (`readings_do_not_discriminate`).
* A margin `R w + κ ε ≤ c` certifies `x ≤ c` (`guard_accepts`).  For the identity it is the direct test
  (`guard_exact_id`); for the diagonal reading and the averaging recovery it can fail where the direct test accepts
  (`guard_conservative_diag`).
-/

namespace Cascade.Observation.ReadingVerdicts

/-! ## 1. Compatible sets, values, verdicts -/

section General

variable {X W V : Type*}

/-- Admitted conditions that can produce the reading `w`. -/
def compat (Γ : Set X) (P : X → W → Prop) (w : W) : Set X := {x | x ∈ Γ ∧ P x w}

/-- Values of the admitted conditions compatible with `w`. -/
def values (Γ : Set X) (P : X → W → Prop) (f : X → V) (w : W) : Set V := f '' compat Γ P w

theorem mem_compat {Γ : Set X} {P : X → W → Prop} {w : W} {x : X} :
    x ∈ compat Γ P w ↔ x ∈ Γ ∧ P x w := Iff.rfl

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
noncomputable def verdict (S C : Set V) : ReadingVerdicts.Verdict :=
  if S = ∅ then .inconsistent else if S ⊆ C then .accept else if Disjoint S C then .reject
  else .«open»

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

theorem verdict_eq_open_iff {S C : Set V} : verdict S C = .«open» ↔ ReadingVerdicts.IsOpen S C := by
  unfold verdict ReadingVerdicts.IsOpen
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

theorem verdict_exhaustive (S C : Set V) :
    IsInconsistent S ∨ IsAccept S C ∨ IsReject S C ∨ ReadingVerdicts.IsOpen S C := by
  cases h : verdict S C
  · exact Or.inl (verdict_eq_inconsistent_iff.1 h)
  · exact Or.inr (Or.inl (verdict_eq_accept_iff.1 h))
  · exact Or.inr (Or.inr (Or.inl (verdict_eq_reject_iff.1 h)))
  · exact Or.inr (Or.inr (Or.inr (verdict_eq_open_iff.1 h)))

theorem verdict_exclusive (S C : Set V) :
    ¬ (IsInconsistent S ∧ IsAccept S C) ∧ ¬ (IsInconsistent S ∧ IsReject S C) ∧
    ¬ (IsInconsistent S ∧ ReadingVerdicts.IsOpen S C) ∧ ¬ (IsAccept S C ∧ IsReject S C) ∧
    ¬ (IsAccept S C ∧ ReadingVerdicts.IsOpen S C) ∧ ¬ (IsReject S C ∧ ReadingVerdicts.IsOpen S C) := by
  rw [← verdict_eq_inconsistent_iff (C := C), ← verdict_eq_accept_iff, ← verdict_eq_reject_iff,
    ← verdict_eq_open_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)

/-- The reading settles the criterion: its values are all inside or all outside `C`.  An inconsistent reading counts as
settled. -/
def SettledAt (Γ : Set X) (P : X → W → Prop) (f : X → V) (C : Set V) (w : W) : Prop :=
  values Γ P f w ⊆ C ∨ values Γ P f w ⊆ Cᶜ

theorem settledAt_iff_not_open {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V} {w : W} :
    SettledAt Γ P f C w ↔ ¬ ReadingVerdicts.IsOpen (values Γ P f w) C := by
  unfold SettledAt ReadingVerdicts.IsOpen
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

/-! ### Monotonicity in the family and in the relation -/

theorem compat_mono {Γ Γ' : Set X} {P P' : X → W → Prop} (hΓ : Γ' ⊆ Γ)
    (hP : ∀ x w, P' x w → P x w) (w : W) : compat Γ' P' w ⊆ compat Γ P w :=
  fun x hx => ⟨hΓ hx.1, hP x w hx.2⟩

theorem values_mono {Γ Γ' : Set X} {P P' : X → W → Prop} (f : X → V) (hΓ : Γ' ⊆ Γ)
    (hP : ∀ x w, P' x w → P x w) (w : W) : values Γ' P' f w ⊆ values Γ P f w :=
  Set.image_mono (compat_mono hΓ hP w)

theorem accept_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : IsAccept (values Γ P f w) C)
    (hne : (compat Γ' P' w).Nonempty) : IsAccept (values Γ' P' f w) C :=
  ⟨hne.image f, (values_mono f hΓ hP w).trans h.2⟩

theorem reject_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : IsReject (values Γ P f w) C)
    (hne : (compat Γ' P' w).Nonempty) : IsReject (values Γ' P' f w) C :=
  ⟨hne.image f, h.2.mono_left (values_mono f hΓ hP w)⟩

theorem settledAt_mono {Γ Γ' : Set X} {P P' : X → W → Prop} {f : X → V} {C : Set V} {w : W}
    (hΓ : Γ' ⊆ Γ) (hP : ∀ x w, P' x w → P x w) (h : SettledAt Γ P f C w) :
    SettledAt Γ' P' f C w :=
  h.imp (values_mono f hΓ hP w).trans (values_mono f hΓ hP w).trans

theorem values_subset_prior (Γ : Set X) (P : X → W → Prop) (f : X → V) (w : W) :
    values Γ P f w ⊆ f '' Γ := Set.image_mono fun _ hx => hx.1

theorem settledAt_of_prior {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V}
    (h : f '' Γ ⊆ C ∨ f '' Γ ⊆ Cᶜ) (w : W) : SettledAt Γ P f C w :=
  h.imp (values_subset_prior Γ P f w).trans (values_subset_prior Γ P f w).trans

theorem prior_eq_values_trivial (Γ : Set X) (f : X → V) :
    values Γ (fun _ _ => True) f () = f '' Γ := by
  simp [values, compat]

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

/-! ### Resolution at every reading iff no confused opposite-answer pair -/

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

/-! ### Exact readings and `Cascade.Observation.Resolves` -/

section Bridge

variable {X W V : Type}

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

theorem settled_exact_of_factor {Γ : Set X} {O : X → W} {f : X → V} {C : Set V} (g : W → V)
    (hg : ∀ x ∈ Γ, f x = g (O x)) (w : W) : SettledAt Γ (fun x w => O x = w) f C w := by
  by_cases hw : g w ∈ C
  · left; rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩; rw [hg x hx]; exact hw
  · right; rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩; rw [hg x hx]; exact hw

end Bridge

section General2

variable {X W V : Type*}

/-! ### Outer bounds and enlargements -/

theorem outer_accept {S T C : Set V} (hST : S ⊆ T) (hT : IsAccept T C) (hS : S.Nonempty) :
    IsAccept S C := ⟨hS, hST.trans hT.2⟩

theorem outer_reject {S T C : Set V} (hST : S ⊆ T) (hT : IsReject T C) (hS : S.Nonempty) :
    IsReject S C := ⟨hS, hT.2.mono_left hST⟩

/-- The answer field of `S` for `C`: which answers to "in `C`?" occur on `S`. -/
def answerField (S C : Set V) : Set Prop := (fun v => v ∈ C) '' S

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

theorem enlargement_preserves_iff (E : Set V → Set V) (hE : ∀ S, S ⊆ E S) (C : Set V) :
    (∀ S : Set V, S.Nonempty → answerField (E S) C = answerField S C) ↔
      ∀ S : Set V, S.Nonempty → (S ⊆ C → E S ⊆ C) ∧ (S ⊆ Cᶜ → E S ⊆ Cᶜ) :=
  forall_congr' fun S => forall_congr' fun hS => answerField_eq_iff_of_subset (hE S) hS

theorem compat_eq_inter (Γ : Set X) (P : X → W → Prop) (w : W) :
    compat Γ P w = Γ ∩ compat Set.univ P w := by
  ext x; simp [compat]

theorem guard_accepts {Γ : Set X} {P : X → W → Prop} {f : X → ℝ} {R : W → ℝ} {w : W}
    {κ ε c : ℝ} (hb : ∀ x ∈ compat Γ P w, f x ≤ R w + κ * ε) (hm : R w + κ * ε ≤ c) :
    values Γ P f w ⊆ Set.Iic c := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hb x hx).trans hm

end General2

/-! ## 2. Additive error -/

section Additive

open scoped Pointwise

variable {X V G : Type*}

theorem confusable_iff_mem_sub [AddCommGroup G] {A B : Set G} {a b : G} :
    (∃ w, w - a ∈ A ∧ w - b ∈ B) ↔ a - b ∈ B - A := by
  rw [Set.mem_sub]
  exact ⟨fun ⟨w, ha, hb⟩ => ⟨_, hb, _, ha, by abel⟩,
    fun ⟨y, hy, x, hx, h⟩ => ⟨a + x, by simpa using hx, by rwa [add_sub_right_comm, ← h, sub_add_cancel]⟩⟩

theorem settled_all_iff_sub [AddCommGroup G] {Γ : Set X} {O : X → G} {E : Set G} {f : X → V}
    {C : Set V} :
    (∀ w, SettledAt Γ (fun x w => w - O x ∈ E) f C w) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, f x ∈ C → f y ∉ C → O x - O y ∉ E - E := by
  rw [settled_all_iff_no_confusion]
  constructor
  · intro h x hx y hy hxC hyC hd
    exact h x hx y hy hxC hyC (confusable_iff_mem_sub.2 hd)
  · intro h x hx y hy hxC hyC hc
    exact h x hx y hy hxC hyC (confusable_iff_mem_sub.1 hc)

theorem confusable_radii_iff [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : G} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : (∃ w, ‖w - a‖ ≤ r ∧ ‖w - b‖ ≤ s) ↔ ‖a - b‖ ≤ r + s := by
  simp only [← dist_eq_norm]
  refine ⟨fun ⟨w, ha, hb⟩ => (dist_triangle_left a b w).trans (add_le_add ha hb), fun h => ?_⟩
  obtain ⟨w, ha, hb⟩ := exists_dist_le_le hr hs (by rwa [add_comm s])
  exact ⟨w, by rwa [dist_comm], hb⟩

theorem confusable_norm_iff [NormedAddCommGroup G] [NormedSpace ℝ G] {ε : ℝ} (a b : G) :
    (∃ w, ‖w - a‖ ≤ ε ∧ ‖w - b‖ ≤ ε) ↔ ‖a - b‖ ≤ 2 * ε := by
  rcases le_or_gt 0 ε with h | h
  · rw [confusable_radii_iff h h, two_mul]
  · exact iff_of_false (fun ⟨w, hw, _⟩ => by linarith [norm_nonneg (w - a)])
      (fun hw => by linarith [norm_nonneg (a - b)])

theorem confusable_abs_iff {ε : ℝ} (a b : ℝ) :
    (∃ w, |w - a| ≤ ε ∧ |w - b| ≤ ε) ↔ |a - b| ≤ 2 * ε := by
  simpa only [Real.norm_eq_abs] using confusable_norm_iff (G := ℝ) (ε := ε) a b

theorem mem_Icc_sub_Icc_iff {ε d : ℝ} : d ∈ Set.Icc (-ε) ε - Set.Icc (-ε) ε ↔ |d| ≤ 2 * ε := by
  have h1 := confusable_iff_mem_sub (A := Set.Icc (-ε) ε) (B := Set.Icc (-ε) ε) (a := d) (b := 0)
  have h2 := confusable_abs_iff (ε := ε) d 0
  simp only [sub_zero] at h1 h2
  rw [← h1, ← h2]
  exact exists_congr fun w => by simp only [Set.mem_Icc, abs_le]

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

/-! ## 3. The exponential example -/

section Exp

open Set

/-- Reading `w` of `exp x` with additive error at most `1/2`. -/
def PExp (x w : ℝ) : Prop := |w - Real.exp x| ≤ 1/2

theorem compat_exp_half : compat univ PExp (1/2) = Iic 0 := by
  ext x
  simp only [mem_compat, mem_univ, true_and, PExp, mem_Iic, abs_le]
  have hpos := Real.exp_pos x
  constructor
  · rintro ⟨_, h2⟩
    exact Real.exp_le_one_iff.1 (by linarith)
  · intro hx
    have := Real.exp_le_one_iff.2 hx
    constructor <;> linarith

theorem values_exp_half : values univ PExp id (1/2) = Iic 0 := by
  rw [values, compat_exp_half, image_id]

theorem open_strict_exp_half : ReadingVerdicts.IsOpen (values univ PExp id (1/2)) (Iio 0) := by
  rw [values_exp_half]
  exact ⟨⟨-1, by norm_num, by norm_num⟩, ⟨0, by simp, by simp⟩⟩

theorem accept_exp_below {w : ℝ} (hw : -1/2 < w) (hw' : w ≤ 1/2) :
    IsAccept (values univ PExp id w) (Iic 0) := by
  refine ⟨⟨Real.log (w + 1/2), Real.log (w + 1/2), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; rw [abs_le]; constructor <;> linarith
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    simp only [PExp, abs_le] at hx
    show x ≤ 0
    exact Real.exp_le_one_iff.1 (by linarith)

theorem open_exp_above {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ReadingVerdicts.IsOpen (values univ PExp id (1/2 + δ)) (Iic 0) := by
  refine ⟨⟨0, ⟨0, ⟨trivial, ?_⟩, rfl⟩, show (0 : ℝ) ≤ 0 from le_refl 0⟩,
    ⟨Real.log (1 + δ), ⟨Real.log (1 + δ), ⟨trivial, ?_⟩, rfl⟩, ?_⟩⟩
  · simp only [PExp, Real.exp_zero]; rw [abs_le]; constructor <;> linarith
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; rw [abs_le]; constructor <;> linarith
  · simp only [mem_Iic, not_le]; exact Real.log_pos (by linarith)

theorem reject_exp_far {δ : ℝ} (hδ : 1 < δ) :
    IsReject (values univ PExp id (1/2 + δ)) (Iic 0) := by
  refine ⟨⟨Real.log (1/2 + δ), Real.log (1/2 + δ), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
  · simp only [PExp]; rw [Real.exp_log (by linarith)]; simp
  · rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩ hxC
    simp only [PExp, abs_le] at hx
    have := Real.exp_le_one_iff.2 (show x ≤ 0 from hxC)
    linarith

theorem exp_unstable_at_half :
    ∀ η > 0, ∃ w, 1/2 < w ∧ w < 1/2 + η ∧ ReadingVerdicts.IsOpen (values univ PExp id w) (Iic 0) := by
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

theorem gap_no_finite_error : ∀ e r : ℝ, ∃ x ∈ compat Γgap PExp (1/2), r < |x - e| := by
  intro e r
  refine ⟨min (-1) (e - |r| - 1), ?_, ?_⟩
  · rw [compat_gap_half]; exact min_le_left (-1 : ℝ) _
  · have h1 := min_le_right (-1) (e - |r| - 1)
    have h2 := le_abs_self r
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Exp

/-! ## 4. Convex hulls and Boolean criteria -/

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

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

theorem convex_both_iff_answerField {C : Set E} :
    Convex ℝ C ∧ Convex ℝ Cᶜ ↔
      ∀ S : Set E, S.Nonempty → answerField (convexHull ℝ S) C = answerField S C := by
  rw [convex_both_iff_hull]
  exact (enlargement_preserves_iff (convexHull ℝ) (subset_convexHull ℝ) C).symm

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

/-! ## 5. Two readings with joint additive error -/

section TwoReadings

open Set

/-- `w = T + b` with `b ∈ B`. -/
def P2 (B : Set (ℝ × ℝ)) (T w : ℝ × ℝ) : Prop := w - T ∈ B

/-- The rise `T₂ - T₁`. -/
def rise (T : ℝ × ℝ) : ℝ := T.2 - T.1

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

theorem rise_B₁_pos : values univ (P2 B₁) rise ((19 : ℝ), (21 : ℝ)) ⊆ Ioi 0 := by
  rw [rise_B₁]; intro r hr; exact lt_of_lt_of_le one_pos hr.1

theorem rise_B₂_open : ReadingVerdicts.IsOpen (values univ (P2 B₂) rise ((19 : ℝ), (21 : ℝ))) (Ioi 0) := by
  rw [rise_B₂]
  exact ⟨⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩⟩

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

theorem every_reading_compatible {B : Set (ℝ × ℝ)} (hB : B.Nonempty) (w : ℝ × ℝ) :
    (compat univ (P2 B) w).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨w - b, trivial, by simp only [P2, sub_sub_cancel]; exact hb⟩

theorem readings_do_not_discriminate (w : ℝ × ℝ) :
    (compat univ (P2 B₀) w).Nonempty ∧ (compat univ (P2 B₁) w).Nonempty ∧
      (compat univ (P2 B₂) w).Nonempty := by
  have h0 : B₀.Nonempty := ⟨(0, 0), by norm_num, by norm_num, rfl⟩
  exact ⟨every_reading_compatible h0 w, every_reading_compatible (h0.mono B₀_subset_B₁) w,
    every_reading_compatible ((h0.mono B₀_subset_B₁).mono B₁_subset_B₂) w⟩

end TwoReadings

/-! ## 6. Guard sharpness -/

section Guard

open Set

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

theorem Ravg_gain (z : ℝ × ℝ) : ‖Ravg z‖ ≤ 1 * ‖z‖ := by
  rw [Ravg_apply, Real.norm_eq_abs, one_mul]
  have h1 : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have := abs_add_le z.1 z.2
  linarith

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

theorem guard_conservative_diag (w : ℝ × ℝ) (hw : w.1 ≠ w.2) (ε : ℝ) :
    values univ (fun x w => ‖Odiag x - w‖ ≤ ε) id w ⊆ Iic (min w.1 w.2 + ε) ∧
      ¬ (Ravg w + 1 * ε ≤ min w.1 w.2 + ε) := by
  refine ⟨?_, ?_⟩
  · rw [values_diag]; intro x hx; exact hx.2
  · rw [Ravg_apply, one_mul, not_le]
    rcases lt_or_gt_of_ne hw with h | h
    · rw [min_eq_left h.le]; linarith
    · rw [min_eq_right h.le]; linarith

theorem guard_conservative_example :
    values univ (fun x w => ‖Odiag x - w‖ ≤ 1) id ((0 : ℝ), (1 : ℝ)) ⊆ Iic 1 ∧
      ¬ (Ravg (0, 1) + 1 * 1 ≤ (1 : ℝ)) := by
  have := guard_conservative_diag ((0 : ℝ), (1 : ℝ)) (by norm_num) 1
  norm_num at this ⊢
  exact ⟨by simpa using this.1, by rw [Ravg_apply]; norm_num⟩

end Guard

section ExactTolerance

/-- The value `x²` factors through the exact reading `x²`, so every reading settles `x² ≤ 1`. -/
example :
    Cascade.Observation.Resolves Set.univ (fun x : ℝ => x ^ 2) (fun x => decide (x ^ 2 ≤ 1)) := by
  classical
  have := (settled_exact_iff_resolves_decide (Γ := Set.univ) (O := fun x : ℝ => x ^ 2)
    (f := fun x : ℝ => x ^ 2)
    (C := Set.Iic 1)).1 (settled_exact_of_factor id (fun _ _ => rfl))
  intro x hx y hy hxy
  exact decide_eq_decide.2 (decide_eq_decide.1 (this x hx y hy hxy))

end ExactTolerance

end Cascade.Observation.ReadingVerdicts
