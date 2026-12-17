import Mathlib

/-!
# Preservation of answers across two presentations (B015, Part B)

Two deterministic presentations `(S₁, Op₁, act₁, Q₁, A₁, obs₁)` and `(S₂, …)`, with a
correspondence `σ : Q₁ → Q₂`, `ρ : A₁ → A₂`, `ω : Op₁ → List Op₂`, `τ : S₁ → S₂`.

* `Fut act obs s s'`: full future equivalence (every word, every question).
* `FutR act₂ obs₂ σ ω t t'`: restricted future equivalence: only words of the form `ω* w`
  (= `w.flatMap ω`, concatenations of translated operations) and only questions `σ q`.
* `HStrong`: `τ (act₁ s o) = runOps act₂ (τ s) (ω o)`.
* `HWeak`: the two sides are `FutR`-equivalent.

B1 `hweak_of_hstrong`; B2 `obs_transfer`; B3 `fut_iff_futR`; B4 the example `Ex` separates
`HWeak` from `HStrong`, and a native question or native operation detects the difference.
Also: `HWeakFull` (full `Fut₂` instead of `FutR`) makes the translated run future-equivalent to the
translation of the source run for the whole native repertoire (`futFull_transfer`).
-/

namespace CascadeResearch.B015.Transfer

universe u v w x y z

/-- Run a word of operations, left to right. -/
def runOps {S : Type u} {Op : Type v} (act : S → Op → S) (s : S) (w : List Op) : S :=
  w.foldl act s

@[simp] theorem runOps_nil {S Op} (act : S → Op → S) (s : S) : runOps act s [] = s := rfl

@[simp] theorem runOps_cons {S Op} (act : S → Op → S) (s : S) (o : Op) (w : List Op) :
    runOps act s (o :: w) = runOps act (act s o) w := rfl

theorem runOps_append {S Op} (act : S → Op → S) (s : S) (w w' : List Op) :
    runOps act s (w ++ w') = runOps act (runOps act s w) w' := List.foldl_append ..

/-- Full future equivalence. -/
def Fut {S Op Q A : Type*} (act : S → Op → S) (obs : S → Q → A) (s s' : S) : Prop :=
  ∀ (w : List Op) (q : Q), obs (runOps act s w) q = obs (runOps act s' w) q

/-- Future equivalence restricted to `σ`-questions and `ω*`-words. -/
def FutR {S₂ Op₁ Op₂ Q₁ Q₂ A₂ : Type*} (act₂ : S₂ → Op₂ → S₂) (obs₂ : S₂ → Q₂ → A₂)
    (σ : Q₁ → Q₂) (ω : Op₁ → List Op₂) (t t' : S₂) : Prop :=
  ∀ (w : List Op₁) (q : Q₁),
    obs₂ (runOps act₂ t (w.flatMap ω)) (σ q) = obs₂ (runOps act₂ t' (w.flatMap ω)) (σ q)

section
variable {S₁ S₂ Op₁ Op₂ Q₁ Q₂ A₁ A₂ : Type*}
  (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂)
  (obs₁ : S₁ → Q₁ → A₁) (obs₂ : S₂ → Q₂ → A₂)
  (σ : Q₁ → Q₂) (ρ : A₁ → A₂) (ω : Op₁ → List Op₂) (τ : S₁ → S₂)

def HObs : Prop := ∀ s q, obs₂ (τ s) (σ q) = ρ (obs₁ s q)

def HWeak : Prop := ∀ s o, FutR act₂ obs₂ σ ω (τ (act₁ s o)) (runOps act₂ (τ s) (ω o))

def HStrong : Prop := ∀ s o, τ (act₁ s o) = runOps act₂ (τ s) (ω o)

/-- Full-repertoire version of `HWeak`. -/
def HWeakFull : Prop := ∀ s o, Fut act₂ obs₂ (τ (act₁ s o)) (runOps act₂ (τ s) (ω o))

/-- B1. -/
theorem hweak_of_hstrong (h : HStrong act₁ act₂ ω τ) : HWeak act₁ act₂ obs₂ σ ω τ := by
  intro s o w q; rw [h s o]

theorem hweakFull_of_hstrong (h : HStrong act₁ act₂ ω τ) : HWeakFull act₁ act₂ obs₂ ω τ := by
  intro s o w q; rw [h s o]

theorem hweak_of_hweakFull (h : HWeakFull act₁ act₂ obs₂ ω τ) : HWeak act₁ act₂ obs₂ σ ω τ := by
  intro s o w q; exact h s o _ _

/-- B2. Under `HObs` and `HWeak`, all observable answers agree after every sequence of source
operations run on the source and, translated, on the target. -/
theorem obs_transfer (hobs : HObs obs₁ obs₂ σ ρ τ) (hw : HWeak act₁ act₂ obs₂ σ ω τ)
    (w : List Op₁) (s : S₁) (q : Q₁) :
    obs₂ (runOps act₂ (τ s) (w.flatMap ω)) (σ q) = ρ (obs₁ (runOps act₁ s w) q) := by
  induction w generalizing s with
  | nil => exact hobs s q
  | cons o w ih =>
    rw [List.flatMap_cons, runOps_append, ← hw s o w q, ih (act₁ s o)]
    rfl

/-- B3 (preservation, no injectivity needed). -/
theorem futR_of_fut (hobs : HObs obs₁ obs₂ σ ρ τ) (hw : HWeak act₁ act₂ obs₂ σ ω τ)
    {s s' : S₁} (h : Fut act₁ obs₁ s s') : FutR act₂ obs₂ σ ω (τ s) (τ s') := by
  intro w q
  rw [obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hw, obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hw,
    h w q]

/-- B3. With `ρ` injective, `τ` preserves and reflects future equivalence (target side restricted
to `σ`-questions and `ω*`-words). -/
theorem fut_iff_futR (hobs : HObs obs₁ obs₂ σ ρ τ) (hw : HWeak act₁ act₂ obs₂ σ ω τ)
    (hρ : Function.Injective ρ) (s s' : S₁) :
    Fut act₁ obs₁ s s' ↔ FutR act₂ obs₂ σ ω (τ s) (τ s') := by
  refine ⟨futR_of_fut act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hw, fun h w q => hρ ?_⟩
  rw [← obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hw,
    ← obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hw]
  exact h w q

/-- Full future equivalence is a congruence for runs. -/
theorem fut_runOps {S Op Q A : Type*} {act : S → Op → S} {obs : S → Q → A} {t t' : S}
    (h : Fut act obs t t') (u : List Op) : Fut act obs (runOps act t u) (runOps act t' u) := by
  intro w q; rw [← runOps_append, ← runOps_append]; exact h _ q

theorem fut_trans {S Op Q A : Type*} {act : S → Op → S} {obs : S → Q → A} {a b c : S}
    (h₁ : Fut act obs a b) (h₂ : Fut act obs b c) : Fut act obs a c :=
  fun w q => (h₁ w q).trans (h₂ w q)

/-- With `HWeakFull`, after any source word the translated run is fully future-equivalent
(every native word, every native question) to the translation of the source run. -/
theorem futFull_transfer (hw : HWeakFull act₁ act₂ obs₂ ω τ) (w : List Op₁) (s : S₁) :
    Fut act₂ obs₂ (runOps act₂ (τ s) (w.flatMap ω)) (τ (runOps act₁ s w)) := by
  induction w generalizing s with
  | nil => intro u q; rfl
  | cons o w ih =>
    rw [List.flatMap_cons, runOps_append, runOps_cons]
    exact fut_trans (fut_runOps (fun u q => (hw s o u q).symm) _) (ih (act₁ s o))

end

/-! ## B4: separation -/

namespace Ex

/-- Source: a single visible flag; one op `raise`; one question `look`. -/
def act₁ (_ : Bool) (_ : Unit) : Bool := true
def obs₁ (s : Bool) (_ : Unit) : Bool := s

/-- Target: (visible, hidden). -/
inductive Op₂ | raise | swap
  deriving DecidableEq
inductive Q₂ | visible | hidden
  deriving DecidableEq

/-- `raise` also sets the hidden bit; `swap` exchanges the bits (a native op). -/
def act₂ : Bool × Bool → Op₂ → Bool × Bool
  | (_, _), .raise => (true, true)
  | (x, y), .swap => (y, x)

def obs₂ : Bool × Bool → Q₂ → Bool
  | p, .visible => p.1
  | p, .hidden => p.2

def σ (_ : Unit) : Q₂ := .visible
def ρ : Bool → Bool := id
def ω (_ : Unit) : List Op₂ := [.raise]
def τ (s : Bool) : Bool × Bool := (s, false)

theorem hobs : HObs obs₁ obs₂ σ ρ τ := fun _ _ => rfl

theorem hrho : Function.Injective ρ := fun _ _ h => h

/-- Under `ω*` words only `raise` occurs, so a raised visible bit stays raised. -/
theorem vis_true (w : List Unit) : ∀ p : Bool × Bool, p.1 = true →
    (runOps act₂ p (w.flatMap ω)).1 = true := by
  induction w with
  | nil => intro p h; exact h
  | cons a v ih =>
    intro p _
    rw [List.flatMap_cons, runOps_append]
    exact ih _ rfl

theorem hweak : HWeak act₁ act₂ obs₂ σ ω τ := by
  intro s o w q
  show (runOps act₂ (τ (act₁ s o)) (w.flatMap ω)).1 = (runOps act₂ (runOps act₂ (τ s) (ω o)) (w.flatMap ω)).1
  rw [vis_true w _ rfl, vis_true w _ rfl]

theorem not_hstrong : ¬ HStrong act₁ act₂ ω τ := fun h => absurd (h false ()) (by decide)

/-- The native operation `swap` is not in the image of `ω`; the native question `hidden` is not in
the image of `σ`. -/
theorem swap_not_translated : ∀ o, Op₂.swap ∉ ω o := by decide

theorem hidden_not_translated : ∀ q, σ q ≠ Q₂.hidden := by decide

/-- A native question distinguishes the translated-after state from the run of the translation. -/
theorem native_question_distinguishes :
    obs₂ (τ (act₁ false ())) .hidden ≠ obs₂ (runOps act₂ (τ false) (ω ())) .hidden := by decide

/-- A native operation followed by a translated question distinguishes them too. -/
theorem native_op_distinguishes :
    obs₂ (runOps act₂ (τ (act₁ false ())) [.swap]) (σ ()) ≠
      obs₂ (runOps act₂ (runOps act₂ (τ false) (ω ())) [.swap]) (σ ()) := by decide

theorem not_hweakFull : ¬ HWeakFull act₁ act₂ obs₂ ω τ :=
  fun h => native_op_distinguishes (h false () [.swap] (σ ()))

/-- The full separation statement. -/
theorem separation :
    HObs obs₁ obs₂ σ ρ τ ∧ HWeak act₁ act₂ obs₂ σ ω τ ∧ Function.Injective ρ ∧
      ¬ HStrong act₁ act₂ ω τ ∧ ¬ HWeakFull act₁ act₂ obs₂ ω τ :=
  ⟨hobs, hweak, hrho, not_hstrong, not_hweakFull⟩

/-- B2 applies in the example: all translated answers agree after every source word. -/
theorem transfer_holds (w : List Unit) (s : Bool) :
    obs₂ (runOps act₂ (τ s) (w.flatMap ω)) (σ ()) = ρ (obs₁ (runOps act₁ s w) ()) :=
  obs_transfer act₁ act₂ obs₁ obs₂ σ ρ ω τ hobs hweak w s ()

end Ex

#print axioms hweak_of_hstrong
#print axioms obs_transfer
#print axioms fut_iff_futR
#print axioms futFull_transfer
#print axioms Ex.separation
#print axioms Ex.native_question_distinguishes

end CascadeResearch.B015.Transfer
