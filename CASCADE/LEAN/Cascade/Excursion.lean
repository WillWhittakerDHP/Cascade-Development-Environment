import Mathlib.Logic.Relation

/-!
# Cascade.Excursion — reachability through a separating interface

A step relation `E` on vertices `V` is split by two predicates: `In` (the **inside**) and `Face`
(the **interface**).  Every other vertex is **outside**.  The split is **sealed** when no step joins
an inside vertex to an outside one, in either direction (`Sealed`): a step leaving the inside lands
on the inside or on the interface, and a step entering the inside comes from the inside or from the
interface.

Every step either touches the inside (`InStep`) or does not (`OutStep`).  An **excursion** is a
walk of out-steps that starts and ends on the interface (`Exc`); it carries its length.

## The excursion theorem

For a sealed split and endpoints on the inside or the interface, a walk of exactly `k` steps in `E`
exists **iff** a weighted walk of total length `k` exists whose steps are single in-steps (length `1`) or whole
excursions (their own length) (`steps_iff_summary`).  So everything the outside contributes to
reachability between inner vertices is the **excursion relation** among interface vertices,
with lengths.  The bounded route question between inner endpoints is read off the in-steps and
the excursions (`route_iff_summary`), and two sealed step relations with the same in-steps and the
same excursions answer every such route question alike (`route_congr_summary`).

The interface vertices alone do not determine route questions: two step relations with the same
in-steps and the same interface but different excursions answer a route question between inside
vertices differently (`Detour.route_differs`).  And excursion relations cannot be combined
independently: a family of outside parts each of which supplies one of two excursions answers a
route question needing both negatively in every member, while the union of the possible
excursions answers it positively (`Correlated.union_not_exact`) — a summary of a *family* of
outsides must keep which excursions occur together.

The proof of `steps_iff_summary` follows a walk step by step; the only fact about the inside it uses
is sealing, and sealing is needed: when a step joins the inside to the outside, a walk can leave the
inside without passing the interface, and no excursion records it (`Unsealed.steps_not_summary`).
Nothing here assumes finiteness.
-/

namespace Cascade.Excursion

variable {V : Type}

/-- Walks of exactly `k` steps of `E`. -/
inductive Steps (E : V → V → Prop) : Nat → V → V → Prop
  | nil (a : V) : Steps E 0 a a
  | cons {k : Nat} {a m b : V} : E a m → Steps E k m b → Steps E (k + 1) a b

/-- Weighted walks: each step `F j a m` contributes length `j`; lengths add. -/
inductive WSteps (F : Nat → V → V → Prop) : Nat → V → V → Prop
  | nil (a : V) : WSteps F 0 a a
  | cons {j k : Nat} {a m b : V} : F j a m → WSteps F k m b → WSteps F (j + k) a b

namespace Steps
variable {E E' : V → V → Prop}

theorem mono (h : ∀ x y, E x y → E' x y) {k : Nat} {a b : V} (w : Steps E k a b) :
    Steps E' k a b := by
  induction w with
  | nil a => exact .nil a
  | cons he _ ih => exact .cons (h _ _ he) ih

theorem append {k k' : Nat} {a b c : V} (w : Steps E k a b) (w' : Steps E k' b c) :
    Steps E (k + k') a c := by
  induction w with
  | nil a => simpa using w'
  | cons he _ ih => rw [Nat.add_right_comm]; exact .cons he (ih w')

/-- A positive walk starts and ends on steps. -/
theorem ends {k : Nat} {a b : V} (w : Steps E k a b) (hk : 1 ≤ k) : (∃ m, E a m) ∧ (∃ m, E m b) := by
  induction w with
  | nil a => omega
  | @cons k a m b he w ih =>
    refine ⟨⟨m, he⟩, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · cases w; exact ⟨a, he⟩
    · exact (ih hk').2

end Steps

namespace WSteps
variable {F : Nat → V → V → Prop}

theorem append {k k' : Nat} {a b c : V} (w : WSteps F k a b) (w' : WSteps F k' b c) :
    WSteps F (k + k') a c := by
  induction w with
  | nil a => simpa using w'
  | cons hf _ ih => rw [Nat.add_assoc]; exact .cons hf (ih w')

/-- Weighted walks are monotone in their step relation. -/
theorem mono {F' : Nat → V → V → Prop} (h : ∀ j x y, F j x y → F' j x y) {k : Nat} {a b : V}
    (w : WSteps F k a b) : WSteps F' k a b := by
  induction w with
  | nil a => exact .nil a
  | cons hf _ ih => exact .cons (h _ _ _ hf) ih

end WSteps

/-! ## Sealed splits, in-steps, out-steps and excursions -/

/-- **A sealed split**: no step joins the inside to the outside. -/
structure Sealed (E : V → V → Prop) (In Face : V → Prop) : Prop where
  fwd : ∀ x y, E x y → In x → In y ∨ Face y
  bwd : ∀ x y, E x y → In y → In x ∨ Face x

/-- A step touching the inside. -/
def InStep (E : V → V → Prop) (In : V → Prop) (x y : V) : Prop := E x y ∧ (In x ∨ In y)

/-- A step touching no inside vertex. -/
def OutStep (E : V → V → Prop) (In : V → Prop) (x y : V) : Prop := E x y ∧ ¬ In x ∧ ¬ In y

/-- **An excursion of length `k`**: a walk of `k ≥ 1` out-steps between interface vertices. -/
def Exc (E : V → V → Prop) (In Face : V → Prop) (k : Nat) (x y : V) : Prop :=
  Face x ∧ Face y ∧ 1 ≤ k ∧ Steps (OutStep E In) k x y

/-- **The summary relation** of an inside step relation `Ein` and an excursion relation `σ`:
single steps of `Ein` (length `1`) and the excursions of `σ` (their own lengths). -/
def Summary (Ein : V → V → Prop) (σ : Nat → V → V → Prop) (j : Nat) (x y : V) : Prop :=
  (j = 1 ∧ Ein x y) ∨ σ j x y

section Theorem
variable {E : V → V → Prop} {In Face : V → Prop}

/-- The walk invariant: from an inner vertex the rest of the walk is a summary walk; from an
outside vertex the walk begins with an out-step segment ending at an interface vertex. -/
private theorem invariant (hs : Sealed E In Face) {c : V} (hc : In c ∨ Face c) :
    ∀ {k : Nat} {a : V}, Steps E k a c →
      ((In a ∨ Face a) → WSteps (Summary (InStep E In) (Exc E In Face)) k a c) ∧
      (¬ In a ∧ ¬ Face a → ∃ f j, Face f ∧ 1 ≤ j ∧ j ≤ k ∧ Steps (OutStep E In) j a f ∧
        WSteps (Summary (InStep E In) (Exc E In Face)) (k - j) f c) := by
  intro k a w
  induction w with
  | nil a =>
    exact ⟨fun _ => .nil a, fun ⟨h1, h2⟩ => absurd hc (by rintro (h | h) <;> contradiction)⟩
  | @cons k a m b hE w ih =>
    obtain ⟨ih1, ih2⟩ := ih hc
    constructor
    · intro ha
      by_cases hin : In a ∨ In m
      · -- an in-step, then the rest from an inner vertex
        have hm : In m ∨ Face m := by
          rcases hin with h | h
          · exact hs.fwd a m hE h
          · exact Or.inl h
        have := WSteps.cons (F := Summary (InStep E In) (Exc E In Face)) (j := 1)
          (Or.inl ⟨rfl, hE, hin⟩) (ih1 hm)
        rwa [Nat.add_comm] at this
      · rw [not_or] at hin
        have hfa : Face a := ha.resolve_left hin.1
        have hout : OutStep E In a m := ⟨hE, hin.1, hin.2⟩
        by_cases hfm : Face m
        · have := WSteps.cons (F := Summary (InStep E In) (Exc E In Face)) (j := 1)
            (Or.inr ⟨hfa, hfm, Nat.le_refl 1, .cons hout (.nil m)⟩) (ih1 (Or.inr hfm))
          rwa [Nat.add_comm] at this
        · obtain ⟨f, j, hf, hj1, hjk, ws, rest⟩ := ih2 ⟨hin.2, hfm⟩
          have hx : Exc E In Face (j + 1) a f := ⟨hfa, hf, by omega, Steps.cons hout ws⟩
          have := WSteps.cons (F := Summary (InStep E In) (Exc E In Face)) (Or.inr hx) rest
          have e : j + 1 + (k - j) = k + 1 := by omega
          rwa [e] at this
    · rintro ⟨hia, hfa⟩
      have him : ¬ In m := fun h => by
        rcases hs.bwd a m hE h with h' | h'
        · exact hia h'
        · exact hfa h'
      have hout : OutStep E In a m := ⟨hE, hia, him⟩
      by_cases hfm : Face m
      · refine ⟨m, 1, hfm, Nat.le_refl 1, by omega, .cons hout (.nil m), ?_⟩
        simpa using ih1 (Or.inr hfm)
      · obtain ⟨f, j, hf, hj1, hjk, ws, rest⟩ := ih2 ⟨him, hfm⟩
        refine ⟨f, j + 1, hf, by omega, by omega, ?_, ?_⟩
        · exact Steps.cons hout ws
        · have e : k + 1 - (j + 1) = k - j := by omega
          rwa [e]

/-- **The excursion theorem.**  Between inner endpoints (inside or interface), a walk of exactly
`k` steps exists iff a weighted walk of total length `k` exists through in-steps and excursions. -/
theorem steps_iff_summary (hs : Sealed E In Face) {k : Nat} {a c : V} (ha : In a ∨ Face a)
    (hc : In c ∨ Face c) :
    Steps E k a c ↔ WSteps (Summary (InStep E In) (Exc E In Face)) k a c := by
  constructor
  · intro w; exact (invariant hs hc w).1 ha
  · intro w
    clear ha hc
    induction w with
    | nil a => exact .nil a
    | @cons j k a m b hF _ ih =>
      rcases hF with ⟨rfl, hE, -⟩ | ⟨-, -, -, ws⟩
      · have := Steps.cons hE ih; rwa [Nat.add_comm] at this
      · exact (ws.mono (fun _ _ h => h.1)).append ih

/-- The bounded route question: some vertex of `S` reaches some vertex of `T` in `1 … ℓ` steps. -/
def Route (E : V → V → Prop) (S T : V → Prop) (ℓ : Nat) : Prop :=
  ∃ a c k, S a ∧ T c ∧ 1 ≤ k ∧ k ≤ ℓ ∧ Steps E k a c

/-- The same question read through a summary relation. -/
def RouteW (F : Nat → V → V → Prop) (S T : V → Prop) (ℓ : Nat) : Prop :=
  ∃ a c k, S a ∧ T c ∧ 1 ≤ k ∧ k ≤ ℓ ∧ WSteps F k a c

/-- **Route questions between inner endpoints are read off the in-steps and the excursions.** -/
theorem route_iff_summary (hs : Sealed E In Face) {S T : V → Prop}
    (hS : ∀ a, S a → In a ∨ Face a) (hT : ∀ c, T c → In c ∨ Face c) (ℓ : Nat) :
    Route E S T ℓ ↔ RouteW (Summary (InStep E In) (Exc E In Face)) S T ℓ := by
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, (steps_iff_summary hs (hS a ha) (hT c hc)).1 w⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, (steps_iff_summary hs (hS a ha) (hT c hc)).2 w⟩

/-- **Two step relations with the same in-steps and the same excursions answer every route
question between inner endpoints alike.** -/
theorem route_congr_summary {E' : V → V → Prop} (hs : Sealed E In Face) (hs' : Sealed E' In Face)
    (hin : ∀ x y, InStep E In x y ↔ InStep E' In x y)
    (hexc : ∀ j x y, Exc E In Face j x y ↔ Exc E' In Face j x y) {S T : V → Prop}
    (hS : ∀ a, S a → In a ∨ Face a) (hT : ∀ c, T c → In c ∨ Face c) (ℓ : Nat) :
    Route E S T ℓ ↔ Route E' S T ℓ := by
  rw [route_iff_summary hs hS hT, route_iff_summary hs' hS hT]
  have hF : ∀ j x y, Summary (InStep E In) (Exc E In Face) j x y ↔
      Summary (InStep E' In) (Exc E' In Face) j x y := by
    intro j x y; unfold Summary; rw [hin, hexc]
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, w.mono (fun j x y h => (hF j x y).1 h)⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, w.mono (fun j x y h => (hF j x y).2 h)⟩

end Theorem

/-! ## The interface alone is not enough -/

namespace Detour

/-- Inside `0`, `3`; interface `1`, `2`; outside `4`. -/
def In : Fin 5 → Prop := fun x => x = 0 ∨ x = 3
def Face : Fin 5 → Prop := fun x => x = 1 ∨ x = 2

/-- `0 → 1 → 4 → 2 → 3`: the route leaves through `1`, crosses the outside and re-enters at `2`. -/
def E₁ : Fin 5 → Fin 5 → Prop := fun x y =>
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
/-- The same in-steps; no outside connection. -/
def E₂ : Fin 5 → Fin 5 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)

theorem sealed₁ : Sealed E₁ In Face :=
  ⟨by intro x y h hx; simp only [E₁, In, Face] at *; omega,
   by intro x y h hy; simp only [E₁, In, Face] at *; omega⟩

theorem sealed₂ : Sealed E₂ In Face :=
  ⟨by intro x y h hx; simp only [E₂, In, Face] at *; omega,
   by intro x y h hy; simp only [E₂, In, Face] at *; omega⟩

theorem same_inSteps (x y : Fin 5) : InStep E₁ In x y ↔ InStep E₂ In x y := by
  simp only [InStep, E₁, E₂, In]; omega

/-- Only `0` and `1` are reachable from `0` in `E₂`. -/
theorem reach₂ : ∀ {k : Nat} {a b : Fin 5}, Steps E₂ k a b → (a = 0 ∨ a = 1) → b = 0 ∨ b = 1 := by
  intro k a b w
  induction w with
  | nil a => exact id
  | cons he _ ih => intro ha; apply ih; simp only [E₂] at he; omega

/-- **Same in-steps, same interface, different route answer**: `0` reaches `3` through the outside
in `E₁` and not at all in `E₂`. -/
theorem route_differs :
    (∀ x y, InStep E₁ In x y ↔ InStep E₂ In x y) ∧
      Route E₁ (· = 0) (· = 3) 4 ∧ ¬ Route E₂ (· = 0) (· = 3) 4 := by
  refine ⟨same_inSteps, ⟨0, 3, 4, rfl, rfl, by omega, Nat.le_refl _, ?_⟩, ?_⟩
  · exact .cons (m := 1) (Or.inl ⟨rfl, rfl⟩) (.cons (m := 4) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (.cons (m := 2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (.cons (m := 3) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (.nil 3))))
  · rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
    rcases reach₂ w (Or.inl rfl) with h | h <;> exact absurd h (by decide)

/-- …and the difference is exactly an excursion: `E₁` has the excursion `1 ⇝ 2` of length `2`,
`E₂` has none. -/
theorem excursion_differs : Exc E₁ In Face 2 1 2 ∧ ∀ j x y, ¬ Exc E₂ In Face j x y := by
  refine ⟨⟨Or.inl rfl, Or.inr rfl, by omega, .cons (m := 4) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
    by simp [In], by simp [In]⟩ (.cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [In],
    by simp [In]⟩ (.nil 2))⟩, ?_⟩
  rintro j x y ⟨-, -, hj, w⟩
  cases w with
  | nil => omega
  | cons h _ => obtain ⟨he, hx, hy⟩ := h; simp only [E₂, In] at he hx hy; omega

end Detour

/-! ## Excursions of a family of outsides cannot be combined independently -/

namespace Correlated

/-- Inside `0`, `5`; interface `1 … 4`. -/
def Ein : Fin 6 → Fin 6 → Prop := fun x y =>
  (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5)

/-- Outside part one: the excursion `1 ⇝ 2` (length `1`). -/
def σ₁ : Nat → Fin 6 → Fin 6 → Prop := fun j x y => j = 1 ∧ x = 1 ∧ y = 2
/-- Outside part two: the excursion `3 ⇝ 4` (length `1`). -/
def σ₂ : Nat → Fin 6 → Fin 6 → Prop := fun j x y => j = 1 ∧ x = 3 ∧ y = 4
/-- The union of the possible excursions. -/
def σu : Nat → Fin 6 → Fin 6 → Prop := fun j x y => σ₁ j x y ∨ σ₂ j x y

/-- An invariant set is closed under summary steps. -/
theorem closed {F : Nat → Fin 6 → Fin 6 → Prop} (P : Fin 6 → Prop)
    (h : ∀ j x y, F j x y → P x → P y) : ∀ {k a b}, WSteps F k a b → P a → P b := by
  intro k a b w
  induction w with
  | nil a => exact id
  | cons hf _ ih => exact fun ha => ih (h _ _ _ hf ha)

theorem no_route₁ : ¬ RouteW (Summary Ein σ₁) (· = 0) (· = 5) 10 := by
  rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
  have := closed (F := Summary Ein σ₁) (fun x => x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)
    (by intro j x y h hx; simp only [Summary, Ein, σ₁] at h; omega) w (Or.inl rfl)
  omega

theorem no_route₂ : ¬ RouteW (Summary Ein σ₂) (· = 0) (· = 5) 10 := by
  rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
  have := closed (F := Summary Ein σ₂) (fun x => x = 0 ∨ x = 1)
    (by intro j x y h hx; simp only [Summary, Ein, σ₂] at h; omega) w (Or.inl rfl)
  omega

/-- **The union of possible excursions is not an exact summary of a family**: each outside part
answers "does `0` reach `5`?" negatively, while their union of excursions answers positively. -/
theorem union_not_exact :
    ¬ RouteW (Summary Ein σ₁) (· = 0) (· = 5) 10 ∧ ¬ RouteW (Summary Ein σ₂) (· = 0) (· = 5) 10 ∧
      RouteW (Summary Ein σu) (· = 0) (· = 5) 10 := by
  refine ⟨no_route₁, no_route₂, 0, 5, 5, rfl, rfl, by omega, by omega, ?_⟩
  have s : ∀ x y, Ein x y → Summary Ein σu 1 x y := fun x y h => Or.inl ⟨rfl, h⟩
  exact .cons (s 0 1 (Or.inl ⟨rfl, rfl⟩)) (.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (.cons (s 2 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (.cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      (.cons (s 4 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))) (.nil 5)))))

end Correlated

/-! ## Sealing is needed -/

namespace Unsealed

/-- Inside `{0}`, interface `{2}`, outside `{1}`. -/
def In : Fin 3 → Prop := fun x => x = 0
def Face : Fin 3 → Prop := fun x => x = 2
/-- Steps `0 → 1 → 2`: the inside touches the outside directly. -/
def E : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

theorem not_sealed : ¬ Sealed E In Face := by
  rintro ⟨h, -⟩; have := h 0 1 (Or.inl ⟨rfl, rfl⟩) rfl; simp [In, Face] at this

theorem walk : Steps E 2 0 2 :=
  .cons (m := 1) (Or.inl ⟨rfl, rfl⟩) (.cons (Or.inr ⟨rfl, rfl⟩) (.nil 2))

/-- Through in-steps and excursions the walk from `0` never reaches the interface: the only step
leaving `0` is an in-step into the outside, and no excursion starts outside the interface. -/
theorem summary_stays : ∀ {n : Nat} {a b : Fin 3},
    WSteps (Summary (InStep E In) (Exc E In Face)) n a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
  intro n a b w
  induction w with
  | nil a => exact id
  | cons h _ ih =>
    rename_i j k x m y
    intro hx; apply ih
    rcases h with ⟨-, hE, hin⟩ | ⟨hf, -, -, -⟩
    · rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; rfl
      · simp [In] at hin
    · rcases hx with rfl | rfl <;> simp [Face] at hf

/-- **Sealing is needed for the excursion theorem**: for the unsealed split above, a walk of two
steps joins the inside vertex `0` to the interface vertex `2`, while no weighted walk of in-steps and
excursions does. -/
theorem steps_not_summary :
    ¬ Sealed E In Face ∧ Steps E 2 0 2 ∧ ¬ WSteps (Summary (InStep E In) (Exc E In Face)) 2 0 2 :=
  ⟨not_sealed, walk, fun w => by
    rcases summary_stays w (Or.inl rfl) with h | h <;> exact absurd h (by decide)⟩

end Unsealed

end Cascade.Excursion
