import Mathlib

/-!
# B050 — remedies for an obstructed inquiry

The framework is A009's (`A009/Settle.lean`, exp:b59ce880), restated here so this file is
self-contained: `R x y` (response `y` acceptable in case `x`), deterministic non-disturbing tests
`t i x : O`, adaptive strategies `Strat`, `Within A n` (only tests in `A`, at most `n` along any
branch), `settles`, `Settleable R t A n Γ`.
-/

namespace B050.Remedy

variable {X Y ι O : Type}

inductive Strat (ι O Y : Type) where
  | stop : Y → Strat ι O Y
  | ask : ι → (O → Strat ι O Y) → Strat ι O Y

def Strat.Within (A : Set ι) : Strat ι O Y → ℕ → Prop
  | .stop _, _ => True
  | .ask _ _, 0 => False
  | .ask i k, n + 1 => i ∈ A ∧ ∀ o, Strat.Within A (k o) n

def cell (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

def settles (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → Prop
  | .stop y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)

def Settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ σ : Strat ι O Y, σ.Within A n ∧ settles R t σ Γ

theorem settles_mono (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) {Γ Γ' : Set X}, Γ' ⊆ Γ → settles R t σ Γ → settles R t σ Γ'
  | .stop _, _, _, h, hs => fun x hx => hs x (h hx)
  | .ask i k, _, _, h, hs => fun o =>
      settles_mono R t (k o)
        (fun x (hx : x ∈ _ ∧ t i x = o) => (⟨h hx.1, hx.2⟩ : x ∈ _ ∧ t i x = o)) (hs o)

theorem settleable_subset {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ Γ' : Set X} (h : Γ' ⊆ Γ) : Settleable R t A n Γ → Settleable R t A n Γ' := by
  rintro ⟨σ, hw, hs⟩; exact ⟨σ, hw, settles_mono R t σ h hs⟩

theorem settleable_empty [Inhabited Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) :
    Settleable R t A n (∅ : Set X) :=
  ⟨.stop default, trivial, fun _ hx => hx.elim⟩

/-- Two cases that no test separates and that share no acceptable response defeat every strategy,
whatever the access and allowance. -/
theorem not_settles_of_inseparable (R : X → Y → Prop) (t : ι → X → O) {a b : X}
    (hab : ∀ i, t i a = t i b) (hR : ∀ y, ¬ (R a y ∧ R b y)) :
    ∀ (σ : Strat ι O Y) (Γ : Set X), a ∈ Γ → b ∈ Γ → ¬ settles R t σ Γ
  | .stop y, _, ha, hb, hs => hR y ⟨hs a ha, hs b hb⟩
  | .ask i k, Γ, ha, hb, hs =>
      not_settles_of_inseparable R t hab hR (k (t i a)) (cell t Γ i (t i a))
        (show a ∈ cell t Γ i (t i a) from ⟨ha, rfl⟩)
        (show b ∈ cell t Γ i (t i a) from ⟨hb, (hab i).symm⟩) (hs _)

/-! ## Reports -/

/-- The fibre of the report `f` reading `b`. -/
def fibre {β : Type} (f : X → β) (Γ : Set X) (b : β) : Set X := {x | x ∈ Γ ∧ f x = b}

/-- An advance report of `f` lets us finish: whatever it reads, the remaining inquiry is
settleable with access `A` and allowance `n`. -/
def ReportSuffices {β : Type} (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) (f : X → β) : Prop :=
  ∀ b, Settleable R t A n (fibre f Γ b)

/-- A report of an accessible test is worth one reading. -/
theorem report_test_worth_one_reading (R : X → Y → Prop) (t : ι → X → O) {A : Set ι} {n : ℕ}
    {Γ : Set X} {i : ι} (hi : i ∈ A) (h : ReportSuffices R t A n Γ (t i)) :
    Settleable R t A (n + 1) Γ := by
  choose k hk using h
  exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

/-- A finer report suffices whenever a coarser one does. -/
theorem reportSuffices_of_refines [Inhabited Y] {β γ : Type} (R : X → Y → Prop)
    (t : ι → X → O) {A : Set ι} {n : ℕ} {Γ : Set X} {f : X → β} {g : X → γ}
    (hfg : ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → f x = f x')
    (h : ReportSuffices R t A n Γ f) : ReportSuffices R t A n Γ g := by
  intro c
  by_cases hc : ∃ x ∈ Γ, g x = c
  · obtain ⟨x₀, hx₀, rfl⟩ := hc
    refine settleable_subset ?_ (h (f x₀))
    rintro x ⟨hx, hgx⟩
    exact ⟨hx, hfg x hx x₀ hx₀ hgx⟩
  · refine settleable_subset ?_ (settleable_empty R t A n)
    rintro x ⟨hx, rfl⟩; exact hc ⟨x, hx, rfl⟩

/-- Over all circumstances on `Γ` (here: the question "which fibre of `f`?", no readings), a
report `g` suffices whenever `f` does only if `g` refines `f` on `Γ`: the qualitative Blackwell
order of reports is refinement. -/
theorem refines_of_reportSuffices_fibreQuestion {β γ : Type} (t : ι → X → O) {A : Set ι}
    {Γ : Set X} {f : X → β} {g : X → γ}
    (h : ReportSuffices (fun x b => f x = b) t A 0 Γ g) :
    ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → f x = f x' := by
  intro x hx x' hx' hg
  obtain ⟨σ, hw, hs⟩ := h (g x)
  cases σ with
  | stop b => exact (hs x ⟨hx, rfl⟩).trans (hs x' ⟨hx', hg.symm⟩).symm
  | ask i k => exact hw.elim

/-! ## One visit left: parity -/

namespace Parity

/-- Cases: the two bits. Tests: `false` reads `x`, `true` reads `y`. -/
abbrev Case := Bool × Bool
def t (i : Bool) (c : Case) : Bool := if i then c.2 else c.1
def R (c : Case) (p : Bool) : Prop := p = xor c.1 c.2

def readX : Bool := false
def readY : Bool := true

/-- No single reading settles parity. -/
theorem not_one (A : Set Bool) : ¬ Settleable R t A 1 (Set.univ : Set Case) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | stop p =>
      have h1 := hs (false, false) trivial; have h2 := hs (false, true) trivial
      simp [R] at h1 h2; simp_all
  | ask i k =>
      obtain ⟨-, hk⟩ := hw
      cases i with
      | false =>
          have hf := hs false
          cases hkf : k false with
          | ask j k' => have := hk false; rw [hkf] at this; exact this
          | stop p =>
              rw [hkf] at hf
              have h1 := hf (false, false) ⟨trivial, rfl⟩
              have h2 := hf (false, true) ⟨trivial, rfl⟩
              simp [R] at h1 h2; simp_all
      | true =>
          have hf := hs false
          cases hkf : k false with
          | ask j k' => have := hk false; rw [hkf] at this; exact this
          | stop p =>
              rw [hkf] at hf
              have h1 := hf (false, false) ⟨trivial, rfl⟩
              have h2 := hf (true, false) ⟨trivial, rfl⟩
              simp [R] at h1 h2; simp_all

/-- With access to `y`, an advance report of `x` lets one reading finish. -/
theorem reportX_suffices (A : Set Bool) (hA : readY ∈ A) :
    ReportSuffices R t A 1 (Set.univ : Set Case) (t readX) := by
  intro b
  refine ⟨.ask readY (fun c => .stop (xor b c)), ⟨hA, fun _ => trivial⟩, ?_⟩
  intro c
  rintro ⟨x, y⟩ ⟨⟨-, hx⟩, hy⟩
  simp [t, readX, readY] at hx hy
  simp [R, hx, hy]

/-- With access to `x`, an advance report of `y` lets one reading finish. -/
theorem reportY_suffices (A : Set Bool) (hA : readX ∈ A) :
    ReportSuffices R t A 1 (Set.univ : Set Case) (t readY) := by
  intro b
  refine ⟨.ask readX (fun c => .stop (xor c b)), ⟨hA, fun _ => trivial⟩, ?_⟩
  intro c
  rintro ⟨x, y⟩ ⟨⟨-, hy⟩, hx⟩
  simp [t, readX, readY] at hx hy
  simp [R, hx, hy]

/-- If access to `x` is lost, a report of `y` no longer lets us finish, at any allowance. -/
theorem reportY_fails_without_x (n : ℕ) :
    ¬ ReportSuffices R t {readY} n (Set.univ : Set Case) (t readY) := by
  intro h
  obtain ⟨σ, hw, hs⟩ := h false
  -- within the fibre `y = false`, the cases (false,false) and (true,false) agree on `y`
  -- and every strategy confined to `{readY}` reads only `y`.
  have key : ∀ (σ : Strat Bool Bool Bool) (m : ℕ), σ.Within {readY} m →
      ∀ Γ : Set Case, (false, false) ∈ Γ → (true, false) ∈ Γ → ¬ settles R t σ Γ := by
    intro σ
    induction σ with
    | stop p =>
        intro m _ Γ h1 h2 hs
        have a := hs _ h1; have b := hs _ h2; simp [R] at a b; simp_all
    | ask i k ih =>
        intro m hw Γ h1 h2 hs
        cases m with
        | zero => exact hw
        | succ m =>
            obtain ⟨hi, hk⟩ := hw
            simp [readY] at hi; subst hi
            exact ih false m (hk false) (cell t Γ true false)
              (show (false, false) ∈ cell t Γ true false from ⟨h1, rfl⟩)
              (show (true, false) ∈ cell t Γ true false from ⟨h2, rfl⟩) (hs false)
  exact key σ n hw _ (show (false, false) ∈ fibre (t readY) Set.univ false from ⟨trivial, rfl⟩)
    (show (true, false) ∈ fibre (t readY) Set.univ false from ⟨trivial, rfl⟩) hs

/-- If access to `y` is lost, a report of `x` no longer lets us finish, at any allowance. -/
theorem reportX_fails_without_y (n : ℕ) :
    ¬ ReportSuffices R t {readX} n (Set.univ : Set Case) (t readX) := by
  intro h
  obtain ⟨σ, hw, hs⟩ := h false
  have key : ∀ (σ : Strat Bool Bool Bool) (m : ℕ), σ.Within {readX} m →
      ∀ Γ : Set Case, (false, false) ∈ Γ → (false, true) ∈ Γ → ¬ settles R t σ Γ := by
    intro σ
    induction σ with
    | stop p =>
        intro m _ Γ h1 h2 hs
        have a := hs _ h1; have b := hs _ h2; simp [R] at a b; simp_all
    | ask i k ih =>
        intro m hw Γ h1 h2 hs
        cases m with
        | zero => exact hw
        | succ m =>
            obtain ⟨hi, hk⟩ := hw
            simp [readX] at hi; subst hi
            exact ih false m (hk false) (cell t Γ false false)
              (show (false, false) ∈ cell t Γ false false from ⟨h1, rfl⟩)
              (show (false, true) ∈ cell t Γ false false from ⟨h2, rfl⟩) (hs false)
  exact key σ n hw _ (show (false, false) ∈ fibre (t readX) Set.univ false from ⟨trivial, rfl⟩)
    (show (false, true) ∈ fibre (t readX) Set.univ false from ⟨trivial, rfl⟩) hs

/-- No least remedy among reports: there is no report that every sufficient report refines and
that itself suffices (one reading, full access). -/
theorem no_coarsest_sufficient_report :
    ¬ ∃ (β : Type) (L : Case → β), ReportSuffices R t Set.univ 1 Set.univ L ∧
      ∀ (γ : Type) (g : Case → γ), ReportSuffices R t Set.univ 1 Set.univ g →
        ∀ c c', g c = g c' → L c = L c' := by
  rintro ⟨β, L, hL, hleast⟩
  have hx := hleast Bool (t readX) (reportX_suffices _ trivial)
  have hy := hleast Bool (t readY) (reportY_suffices _ trivial)
  have hconst : ∀ c, L c = L (false, false) := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · rfl
    · exact hx _ _ rfl
    · exact hy _ _ rfl
    · exact (hx (true, true) (true, false) rfl).trans (hy _ _ rfl)
  apply not_one Set.univ
  refine settleable_subset ?_ (hL (L (false, false)))
  intro c _; exact ⟨trivial, hconst c⟩

end Parity

/-! ## Lifts: a new case dimension alone changes nothing -/

/-- Pull the problem back along `π`: same question, same tests, read through `π`. -/
theorem settles_lift_iff {X' : Type} (π : X' → X) (hπ : Function.Surjective π)
    (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) (Γ : Set X),
      settles (fun x' y => R (π x') y) (fun i x' => t i (π x')) σ (π ⁻¹' Γ) ↔ settles R t σ Γ
  | .stop y, Γ => by
      constructor
      · intro h x hx
        obtain ⟨x', rfl⟩ := hπ x
        exact h x' hx
      · intro h x' hx'; exact h _ hx'
  | .ask i k, Γ => by
      have hc : ∀ o, cell (fun i x' => t i (π x')) (π ⁻¹' Γ) i o = π ⁻¹' (cell t Γ i o) := by
        intro o; rfl
      simp only [settles]
      exact forall_congr' fun o => by rw [hc o]; exact settles_lift_iff π hπ R t (k o) _

theorem settleable_lift_iff {X' : Type} (π : X' → X) (hπ : Function.Surjective π)
    (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) :
    Settleable (fun x' y => R (π x') y) (fun i x' => t i (π x')) A n (π ⁻¹' Γ) ↔
      Settleable R t A n Γ := by
  unfold Settleable
  exact exists_congr fun σ => and_congr_right fun _ => settles_lift_iff π hπ R t σ Γ

/-! ## The polarity instrument -/

namespace Polarity

/-- One polarity shared by both channels: cases `(x, y, h)`; one test, reading `(x ⊕ h, y ⊕ h)`. -/
abbrev Case1 := Bool × Bool × Bool
def inst1 (_ : Unit) (c : Case1) : Bool × Bool := (xor c.1 c.2.2, xor c.2.1 c.2.2)
def R1 (c : Case1) (p : Bool) : Prop := p = xor c.1 c.2.1

theorem shared_settles_one :
    Settleable R1 inst1 Set.univ 1 (Set.univ : Set Case1) := by
  refine ⟨.ask () (fun o => .stop (xor o.1 o.2)), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨x, y, h⟩ ⟨-, hab⟩
  simp only [inst1, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  simp [R1]; cases x <;> cases y <;> cases h <;> rfl

/-- Each channel with its own polarity: cases `(x, y, h₁, h₂)`; the reading `(x ⊕ h₁, y ⊕ h₂)`
carries no information about parity, and no allowance helps. -/
abbrev Case2 := Bool × Bool × Bool × Bool
def inst2 (_ : Unit) (c : Case2) : Bool × Bool := (xor c.1 c.2.2.1, xor c.2.1 c.2.2.2)
def R2 (c : Case2) (p : Bool) : Prop := p = xor c.1 c.2.1

theorem separate_never (A : Set Unit) (n : ℕ) :
    ¬ Settleable R2 inst2 A n (Set.univ : Set Case2) := by
  rintro ⟨σ, -, hs⟩
  refine not_settles_of_inseparable R2 inst2 (a := (false, false, false, false))
    (b := (false, true, false, true)) (fun _ => rfl) ?_ σ _ trivial trivial hs
  intro p ⟨h1, h2⟩; simp [R2] at h1 h2; simp_all

end Polarity

end B050.Remedy
