import Std

/-!
# How many cases distinguish two fixed cuts?

Verbatim copy of `Research/CrossedCuts.lean` from the informal workspace
`companion-crossed-cuts` (B061 brief), so that `Research.AndOrDecision` can cite
`CrossedCuts.three_cases` from a published commit.

Write the four intersections of the two cuts as a square with entries a,b
in the top row and c,d in the bottom row. Each entry can itself be a tuple.
AND combines two row tests, OR combines two column tests. The local tests
may be chosen afresh for each proposed extension of the observed table.
-/
namespace CrossedCuts

variable {A B C D : Type}

def rowAnd (f : A → B → Bool) (g : C → D → Bool) (a : A) (b : B) (c : C) (d : D) :=
  f a b && g c d

def colOr (p : A → C → Bool) (q : B → D → Bool) (a : A) (b : B) (c : C) (d : D) :=
  p a c || q b d

/-- Two witnessed flips in diagonally opposite cells. -/
def Diagonal (T : A → B → C → D → Bool) (a₀ a₁ a₂ : A) (b₀ b₁ : B)
    (c₀ c₁ : C) (d₀ d₁ d₂ : D) : Prop :=
  T a₀ b₀ c₁ d₂ = false ∧ T a₁ b₀ c₁ d₂ = true ∧
  T a₂ b₁ c₀ d₀ = false ∧ T a₂ b₁ c₀ d₁ = true

def Triple (T : A → B → C → D → Bool) (a₀ a₁ : A) (b₁ : B) (c₁ : C) (d₀ d₁ : D) :=
  (T a₀ b₁ c₁ d₀, T a₀ b₁ c₁ d₁, T a₁ b₁ c₁ d₀)

private theorem or_rule : ∀ u v w t r s : Bool,
    (u || r) = false → (v || r) = true → (s || w) = false → (s || t) = true →
    ((u || w), (u || t), (v || w)) = (false, true, true) := by decide

private theorem and_rule : ∀ u v w t : Bool,
    ((u && w), (u && t), (v && w)) ≠ (false, true, true) := by decide

/-- The locations depend only on the two witnessed flips. The OR answers
are forced. No AND on this row cut can give those three answers. -/
theorem three_cases (f : A → B → Bool) (g : C → D → Bool) (p : A → C → Bool)
    (q : B → D → Bool) (a₀ a₁ a₂ : A) (b₀ b₁ : B) (c₀ c₁ : C) (d₀ d₁ d₂ : D)
    (h : Diagonal (colOr p q) a₀ a₁ a₂ b₀ b₁ c₀ c₁ d₀ d₁ d₂) :
    Triple (colOr p q) a₀ a₁ b₁ c₁ d₀ d₁ = (false, true, true) ∧
    Triple (rowAnd f g) a₀ a₁ b₁ c₁ d₀ d₁ ≠ (false, true, true) := by
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  exact ⟨or_rule (p a₀ c₁) (p a₁ c₁) (q b₁ d₀) (q b₁ d₁) (q b₀ d₂) (p a₂ c₀)
    h₀ h₁ h₂ h₃, and_rule (f a₀ b₁) (f a₁ b₁) (g c₁ d₀) (g c₁ d₁)⟩

namespace Sharp

abbrev Digit := Fin 3
abbrev Row := Digit × Digit × Digit × Digit
abbrev Test := Digit → Digit → Bool
abbrev Verdict := Digit → Digit → Digit → Digit → Bool

def readAt (T : Verdict) (x : Row) := T x.1 x.2.1 x.2.2.1 x.2.2.2

/-- Each coordinate has a flip, starting from 0022 or 2200. -/
def Fits (T : Verdict) : Prop :=
  T 0 0 2 2 = false ∧ T 2 2 0 0 = false ∧
  T 1 0 2 2 = true ∧ T 0 1 2 2 = true ∧ T 2 2 1 0 = true ∧ T 2 2 0 1 = true

theorem decisive (f g p q : Test) (h : Fits (colOr p q)) :
    Triple (colOr p q) 0 1 2 2 0 1 = (false, true, true) ∧
    Triple (rowAnd f g) 0 1 2 2 0 1 ≠ (false, true, true) := by
  rcases h with ⟨h₀,h₁,h₂,_,_,h₅⟩
  exact three_cases f g p q 0 1 2 0 2 0 2 0 1 2 ⟨h₀,h₂,h₁,h₅⟩

-- Three pairs of completions. For each input, at most one pair disagrees.
private def r (x y : Digit) := y != 0 || x == 1
private def s (x y : Digit) := x != 0 || y != 0
private def u (x y : Digit) := x == 1 || (x == 2 && y != 0)
private def v (x y : Digit) := x == 1 || (x == 2 && y == 1)
private def f₁ := rowAnd r r
private def g₁ : Verdict := colOr (fun x y => (x != 0 && y != 0) && (x == 1 || y == 1))
                         (fun x y => x != 0 && y != 0)
private def f₂ := rowAnd (fun x y => r y x) s
private def g₂ := colOr u v
private def f₃ := rowAnd s (fun x y => r y x)
private def g₃ := colOr (fun x y => u y x) (fun x y => v y x)

private def agree (F G : Verdict) (x : Row) := readAt F x == readAt G x

private theorem cover : ∀ a b c d : Digit,
    let x := (a,b,c,d)
    (agree f₁ g₁ x && agree f₂ g₂ x) ||
    (agree f₁ g₁ x && agree f₃ g₃ x) ||
    (agree f₂ g₂ x && agree f₃ g₃ x) := by
  set_option maxRecDepth 8192 in
    decide

private theorem common (x y : Row) :
    (agree f₁ g₁ x = true ∧ agree f₁ g₁ y = true) ∨
    (agree f₂ g₂ x = true ∧ agree f₂ g₂ y = true) ∨
    (agree f₃ g₃ x = true ∧ agree f₃ g₃ y = true) := by
  have hx := cover x.1 x.2.1 x.2.2.1 x.2.2.2
  have hy := cover y.1 y.2.1 y.2.2.1 y.2.2.2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx hy
  grind

/-- Even allowing repetitions and old cases, no pair of locations forces a
choice. For each pair there are total completions fitting all six old cases
whose answers coincide at both locations. -/
theorem two_insufficient (x y : Row) :
    ∃ f g p q : Test, Fits (rowAnd f g) ∧ Fits (colOr p q) ∧
      readAt (rowAnd f g) x = readAt (colOr p q) x ∧
      readAt (rowAnd f g) y = readAt (colOr p q) y := by
  rcases common x y with h | h | h
  · refine ⟨r,r,(fun i j => (i != 0 && j != 0) && (i == 1 || j == 1)),
      (fun i j => i != 0 && j != 0), ?_, ?_, eq_of_beq h.1, eq_of_beq h.2⟩ <;>
      unfold Fits <;> decide
  · refine ⟨(fun i j => r j i),s,u,v,?_,?_,eq_of_beq h.1,eq_of_beq h.2⟩ <;>
      unfold Fits <;> decide
  · refine ⟨s,(fun i j => r j i),(fun i j => u j i),(fun i j => v j i),?_,?_,
      eq_of_beq h.1,eq_of_beq h.2⟩ <;> unfold Fits <;> decide

/-- First read 0120. On failure read 1220 and on success read 0100.
The second verdict alone then names the root under the two-cut promise. -/
def second (T : Verdict) : Bool :=
  if T 0 1 2 0 then T 0 1 0 0 else T 1 2 2 0

private theorem row_second : ∀ a b c d e l : Bool,
    (a && b) = true → (c && d) = false → (c && e) = true →
    ∀ t : Bool, (if a && t then a && d else l && t) = false := by decide

private theorem col_second : ∀ a b c d e l : Bool,
    (a || b) = false → (c || b) = true →
    (if a || d then e || d else c || l) = true := by decide

theorem adaptive_two (f g p q : Test) (ha : Fits (rowAnd f g)) (ho : Fits (colOr p q)) :
    second (rowAnd f g) = false ∧ second (colOr p q) = true := by
  rcases ha with ⟨_,h₂,_,h₄,h₅,_⟩
  rcases ho with ⟨j₁,_,j₃,_,_,_⟩
  exact ⟨row_second (f 0 1) (g 2 2) (f 2 2) (g 0 0) (g 1 0) (f 1 2)
           h₄ h₂ h₅ (g 2 0),
         col_second (p 0 2) (q 0 2) (p 1 2) (q 1 0) (p 0 0) (q 2 0) j₁ j₃⟩

end Sharp
end CrossedCuts
