import CascadeMemory.Settling.Remedies.ChangingAccess

/-!
# Readings that destroy access to other tests

After test `i` is read, the tests in `D i` are no longer accessible.  The case is unchanged, so `settles` applies as it
stands: the access that is left is a state that readings change (`SettleableFrom`).  With `D i = ∅` for every `i` this
is settleability with undisturbed access (`settleableD_empty_iff`).

If some settling strategy reads `i` first, the report of `i` is sufficient (`reportSuffices_of_settlesFrom_ask`).  A
sufficient report of an accessible test is worth one reading if that reading destroys nothing accessible
(`settleableD_succ_of_report_disjoint`).

Disjointness is needed in the last statement: when each bit's reading destroys access to the other, parity is settleable
at no allowance (`Examples.TwoSwitchParity.not_settleableD`), although the report of the first bit is sufficient with
one reading (`Examples.TwoSwitchParity.report_not_worth_reading`).  The two tests together tell all four cases apart, so
inseparable cases are not necessary for failure when readings remove access.  If reading the first bit destroys access
to the second and not conversely, a strategy that begins with the second settles parity in two readings
(`Examples.TwoSwitchParity.oneWay_settles_two`), and none that begins with the first settles it
(`Examples.TwoSwitchParity.oneWay_x_first_never`).
-/

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.Schema
open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- `σ` uses only accessible tests, at most `n` along any branch, where reading `i` removes the
tests `D i` from access for the rest of that branch. -/
abbrev _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinD (D : ι → Set ι) (A : Set ι)
    (σ : Tree ι O Y) (n : ℕ) : Prop := σ.WithinFrom id (fun A i _ => A \ D i) A n

/-- `Γ` is settleable within `n` readings from access `A`, where reading `i` removes the tests `D i`. -/
abbrev SettleableD (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Prop :=
  SettleableFrom R t id (fun A i _ => A \ D i) A n Γ

def ReportSufficesD {β : Type} (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι)
    (n : ℕ) (Γ : Set X) (f : X → β) : Prop :=
  ∀ b, SettleableD R t D A n (OutcomeCells.cell Γ f b)

/-! ## No destruction -/

theorem settleableD_empty_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : SettleableD R t (fun _ => ∅) A n Γ ↔ Settleable R t A n Γ :=
  settleableFrom_iff_settleable (S := {A}) (by simp) (by simp) rfl

/-! ## Basic facts -/

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.within_of_withinD (D : ι → Set ι) {A : Set ι}
    (σ : Tree ι O Y) (n : ℕ) (h : Tree.WithinD D A σ n) : σ.Within A n :=
  Tree.WithinFrom.within (acc := id) (S := {B | B ⊆ A}) (fun _ h => h) (fun _ h _ _ => Set.sdiff_subset.trans h)
    (Set.Subset.refl A) h

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.withinD_one_iff (D : ι → Set ι)
    (A : Set ι) (σ : Tree ι O Y) :
    Tree.WithinD D A σ 1 ↔ σ.Within A 1 := by
  cases σ with
  | done _ => simp [Tree.WithinFrom, Tree.Within]
  | ask i k =>
      simp only [Tree.WithinFrom, Tree.Within, id]
      refine and_congr_right fun _ => forall_congr' fun o => ?_
      cases k o <;> simp [Tree.WithinFrom, Tree.Within]

/-! ## Reports -/

theorem settleableD_succ_of_report_disjoint (R : X → Y → Prop) (t : ι → X → O)
    (D : ι → Set ι) {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (hD : Disjoint (D i) A) (h : ReportSufficesD R t D A n Γ (t i)) :
    SettleableD R t D (A \ D i) (n + 1) Γ ∧ SettleableD R t D A (n + 1) Γ := by
  have hA : A \ D i = A := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxD => Set.disjoint_left.mp hD hxD hx⟩⟩
  have : SettleableD R t D A (n + 1) Γ :=
    let ⟨_, h⟩ := settlesFrom_ask_iff.2 ⟨hi, fun o => by rw [hA]; exact h o⟩; ⟨_, h⟩
  exact ⟨by rw [hA]; exact this, this⟩

/-! ## Parity under mutual destruction -/

namespace Examples.TwoSwitchParity

open TwoSwitchParity

/-- Reading either bit destroys access to the other. -/
def D (i : Bool) : Set Bool := {!i}

theorem not_settleableD (n : ℕ) :
    ¬ SettleableD R t D Set.univ n (Set.univ : Set Case) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | done p =>
      have h1 := hs (false, false) trivial; have h2 := hs (false, true) trivial
      simp [R] at h1 h2; simp_all
  | ask i k =>
      cases n with
      | zero => exact hw
      | succ m =>
          obtain ⟨-, hk⟩ := hw
          have hw' : Tree.Within (Set.univ \ D i) (k false) m :=
            Tree.within_of_withinD D (k false) m (hk false)
          cases i with
          | false =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (false, true)) ?_ ?_ (k false) m (cell t Set.univ false false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = «false» := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all
          | true =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (true, false)) ?_ ?_ (k false) m (cell t Set.univ true false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = «true» := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all

theorem reportX_sufficesD : ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) :=
  fun b => by
    obtain ⟨σ, hw, hs⟩ := reportX_suffices Set.univ trivial b
    exact ⟨σ, (Tree.withinD_one_iff D _ σ).mpr hw, hs⟩

theorem report_not_worth_reading :
    readX ∈ (Set.univ : Set Bool) ∧
      ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) ∧
      ¬ SettleableD R t D Set.univ (1 + 1) (Set.univ : Set Case) :=
  ⟨trivial, reportX_sufficesD, not_settleableD 2⟩

/-! ## Destruction in one direction -/

/-- Reading `x` destroys `y`; reading `y` destroys nothing. -/
def D1 (i : Bool) : Set Bool := if i then ∅ else {true}

theorem oneWay_settles_two :
    SettleableD R t D1 Set.univ 2 (Set.univ : Set Case) := by
  refine ⟨.ask true (fun b => .ask false (fun a => .done (xor a b))), ?_, ?_⟩
  · refine ⟨trivial, fun _ => ⟨by simp [D1], fun _ => trivial⟩⟩
  · rintro b a ⟨x, y⟩ ⟨⟨-, hb⟩, ha⟩
    simp [t] at ha hb
    simp [R, ha, hb]

theorem oneWay_x_first_never (n : ℕ) (k : Bool → Tree Bool Bool Bool)
    (hw : Tree.WithinD D1 Set.univ (.ask false k) n) :
    ¬ settles R t (.ask false k) Set.univ := fun hs => by
  cases n with
  | zero => exact hw
  | succ n =>
    refine not_settles_of_inseparable_within _ _ (a := (false, false)) (b := (false, true)) ?_ ?_ (k false) n
      (cell _ Set.univ false false) (Tree.within_of_withinD D1 _ n (hw.2 false))
      ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
    · simp [D1, t]
    · simp [R]

end Examples.TwoSwitchParity

end Cascade.Settling.Remedies
