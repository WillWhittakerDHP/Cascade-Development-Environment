import Research.B048.UnavoidableCuts
import Research.B048.TwoPartReturn

/-!
# B048 · Separating the grades of warrant for a joint return

Nothing here is adopted.  Each example fixes a joinable pair `(u, v)` and local state sequences
`sA`, `sB`; its set of realizing words is computed by `merges` and checked by `decide` in both
directions (`realizes_iff_of`), so every universal claim over realizing words is a claim over that
finite list.

Letters `a, s, d` are in `A`, letters `b, c, s` in `B`; `s` is the only shared letter.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

namespace Research.B048.UnavoidableCuts.Examples

open Research.B048.OrderedCuts Research.B048.UnavoidableCuts
open CascadeResearch.Histories (proj)

/-! The letters, the two alphabets and the lead example's admitted words are those of
`Research/B048/TwoPartReturn.lean` (`Ev`, `inA`, `inB`, `admittedWords`). -/

open B048.TwoPart (Ev inA inB admittedWords admittedWords_eq)
open B048.TwoPart.Ev

def A : Ev → Prop := fun x => inA x = true
def B : Ev → Prop := fun x => inB x = true
instance : DecidablePred A := fun x => inferInstanceAs (Decidable (inA x = true))
instance : DecidablePred B := fun x => inferInstanceAs (Decidable (inB x = true))

/-- Realizing words equal a given finite list, from two `decide`-checkable inclusions. -/
theorem realizes_iff_of {u v : List Ev} (W : List (List Ev))
    (h1 : ∀ x ∈ merges A B (u.length + v.length) u v, x ∈ W)
    (h2 : ∀ x ∈ W, x ∈ merges A B (u.length + v.length) u v) (w : List Ev) :
    Realizes A B w u v ↔ w ∈ W := by
  rw [realizes_iff_mem_merges]
  exact ⟨h1 w, h2 w⟩

theorem passes_iff_bounded {w u v : List Ev} {c : ℕ × ℕ} :
    PassesThrough A B w u v c ↔
      ∃ k ∈ List.range (w.length + 1),
        proj A (w.take k) = u.take c.1 ∧ proj B (w.take k) = v.take c.2 := by
  unfold PassesThrough
  constructor
  · rintro ⟨k, hk, h⟩; exact ⟨k, List.mem_range.2 (by omega), h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, by have := List.mem_range.1 hk; omega, h⟩

/-- Unavoidable cuts of a pair with known realizing words `W`, from a `decide`-checkable table. -/
theorem unavoidable_iff_of {u v : List Ev} (W : List (List Ev))
    (hW : ∀ w, Realizes A B w u v ↔ w ∈ W) (U : List (ℕ × ℕ))
    (htab : ∀ i < u.length + 1, ∀ j < v.length + 1,
      ((∀ w ∈ W, ∃ k ∈ List.range (w.length + 1), proj A (w.take k) = u.take i ∧
          proj B (w.take k) = v.take j) ↔ (i, j) ∈ U))
    (hU : ∀ c ∈ U, IsCut u v c) (c : ℕ × ℕ) :
    Unavoidable A B u v c ↔ c ∈ U := by
  obtain ⟨i, j⟩ := c
  constructor
  · rintro ⟨hcut, hall⟩
    refine (htab i (by have := hcut.1; omega) j (by have := hcut.2; omega)).1 ?_
    intro w hw
    exact passes_iff_bounded.1 (hall w ((hW w).2 hw))
  · intro hmem
    have hcut := hU _ hmem
    refine ⟨hcut, fun w hw => passes_iff_bounded.2 ?_⟩
    exact (htab i (by have := hcut.1; omega) j (by have := hcut.2; omega)).2 hmem w ((hW w).1 hw)

/-! ## Example 1 (lead): (ii) certain somewhere, but not (iii) certain state -/

def u1 : List Ev := [a, s, d]
def v1 : List Ev := [b, c, s]
def sA1 : ℕ → ℕ := fun i => [0, 1, 0, 1].getD i 0
def sB1 : ℕ → ℕ := fun j => [0, 1, 2, 1].getD j 0

/-- The realizing words of the lead example are `admittedWords`
(`= [[a, b, c, s, d], [b, a, c, s, d], [b, c, a, s, d]]`, `admittedWords_eq`). -/
theorem ex1_realizes_iff (w : List Ev) : Realizes A B w u1 v1 ↔ w ∈ admittedWords :=
  realizes_iff_of admittedWords (by decide) (by decide) w

theorem ex1_certainReturn : CertainReturn A B u1 v1 sA1 sB1 := by
  intro w hw
  rw [ex1_realizes_iff, admittedWords_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨2, 5, by decide, by decide, by decide⟩
  · exact ⟨1, 4, by decide, by decide, by decide⟩
  · exact ⟨1, 4, by decide, by decide, by decide⟩

/-- In `abcsd` every joint return is at state `(1,1)`; in `bcasd` every one is at `(0,1)`. -/
theorem ex1_returns :
    (∀ k₂ < 6, ∀ k₁ < k₂, jointState A B sA1 sB1 [a, b, c, s, d] k₁ =
        jointState A B sA1 sB1 [a, b, c, s, d] k₂ →
        jointState A B sA1 sB1 [a, b, c, s, d] k₁ = (1, 1)) ∧
    (∀ k₂ < 6, ∀ k₁ < k₂, jointState A B sA1 sB1 [b, c, a, s, d] k₁ =
        jointState A B sA1 sB1 [b, c, a, s, d] k₂ →
        jointState A B sA1 sB1 [b, c, a, s, d] k₁ = (0, 1)) := by
  decide

theorem ex1_not_certainState : ¬ CertainState A B u1 v1 sA1 sB1 := by
  rintro ⟨p, hp⟩
  obtain ⟨k₁, k₂, ⟨h12, hk2, he⟩, hp1⟩ := hp [a, b, c, s, d] ((ex1_realizes_iff _).2 (by decide))
  obtain ⟨m₁, m₂, ⟨g12, gk2, ge⟩, hp2⟩ := hp [b, c, a, s, d] ((ex1_realizes_iff _).2 (by decide))
  have r1 := ex1_returns.1 k₂ (by simp at hk2; omega) k₁ h12 he
  have r2 := ex1_returns.2 m₂ (by simp at gk2; omega) m₁ g12 ge
  rw [hp1] at r1
  rw [hp2, r1] at r2
  simp at r2

theorem ex1_not_identified : ¬ IdentifiedReturn A B u1 v1 sA1 sB1 :=
  fun h => ex1_not_certainState (certainState_of_identified A B h)

/-- The unavoidable cuts of the lead example: `∅`, `{a,b,c}`, `{a,b,c,s}` and everything. -/
theorem ex1_unavoidable_iff (c : ℕ × ℕ) :
    Unavoidable A B u1 v1 c ↔ c ∈ [(0, 0), (1, 2), (2, 3), (3, 3)] :=
  unavoidable_iff_of admittedWords ex1_realizes_iff [(0, 0), (1, 2), (2, 3), (3, 3)] (by decide)
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) c

/-- Their state pairs are `00, 12, 01, 11`: pairwise distinct. -/
theorem ex1_unavoidable_states :
    [(0, 0), (1, 2), (2, 3), (3, 3)].map (fun c : ℕ × ℕ => (sA1 c.1, sB1 c.2)) =
      [(0, 0), (1, 2), (0, 1), (1, 1)] := by decide

/-! ## Example 2: (iii) certain state, but not (iv) identified endpoints

No shared letters.  `u = a` with `A`-states `0,0` (the letter `a` leaves `A`'s state unchanged),
`v = b c` with `B`-states `0,0,1`.  Every realizing word revisits `(0,0)` at prefixes `0` and `1`,
but the cut reached after one letter is `(1,0)` in `abc` and `(0,1)` in `bac`, `bca`; the only
unavoidable cuts are `(0,0)` and `(1,2)`, with distinct states `(0,0)` and `(0,1)`. -/

def u2 : List Ev := [a]
def v2 : List Ev := [b, c]
def sA2 : ℕ → ℕ := fun _ => 0
def sB2 : ℕ → ℕ := fun j => [0, 0, 1].getD j 0

def W2 : List (List Ev) := [[a, b, c], [b, a, c], [b, c, a]]

theorem ex2_realizes_iff (w : List Ev) : Realizes A B w u2 v2 ↔ w ∈ W2 :=
  realizes_iff_of W2 (by decide) (by decide) w

theorem ex2_certainState : CertainState A B u2 v2 sA2 sB2 := by
  refine ⟨(0, 0), fun w hw => ?_⟩
  rw [ex2_realizes_iff] at hw
  simp only [W2, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨0, 1, ⟨by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨0, 1, ⟨by decide, by decide, by decide⟩, by decide⟩
  · exact ⟨0, 1, ⟨by decide, by decide, by decide⟩, by decide⟩

theorem ex2_unavoidable_iff (c : ℕ × ℕ) :
    Unavoidable A B u2 v2 c ↔ c ∈ [(0, 0), (1, 2)] :=
  unavoidable_iff_of W2 ex2_realizes_iff [(0, 0), (1, 2)] (by decide)
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩) c

theorem ex2_not_identified : ¬ IdentifiedReturn A B u2 v2 sA2 sB2 := by
  rw [identifiedReturn_iff A B (by decide) (by decide) (by decide)]
  rintro ⟨c₁, c₂, h₁, h₂, hne, -, eB⟩
  rw [ex2_unavoidable_iff] at h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact hne rfl
  · exact absurd eB (by decide)
  · exact absurd eB (by decide)
  · exact hne rfl

/-! ## Example 3: (i) possible, but not (ii) certain somewhere

The lead example truncated through `s`: `u = a s` (`A`-states `0,1,0`), `v = b c s`
(`B`-states `0,1,2,1`).  `bacs` returns to `(0,1)` at prefixes 1 and 4; `abcs` has no return. -/

def u3 : List Ev := [a, s]
def sA3 : ℕ → ℕ := fun i => [0, 1, 0].getD i 0
/-! The `B` part is the lead example's: `v1` with states `sB1`. -/

def W3 : List (List Ev) := [[a, b, c, s], [b, a, c, s], [b, c, a, s]]

theorem ex3_realizes_iff (w : List Ev) : Realizes A B w u3 v1 ↔ w ∈ W3 :=
  realizes_iff_of W3 (by decide) (by decide) w

theorem ex3_possibleReturn : PossibleReturn A B u3 v1 sA3 sB1 :=
  ⟨[b, a, c, s], (ex3_realizes_iff _).2 (by decide), 1, 4, by decide, by decide, by decide⟩

theorem ex3_not_certainReturn : ¬ CertainReturn A B u3 v1 sA3 sB1 := by
  intro h
  obtain ⟨k₁, k₂, h12, hk2, he⟩ := h [a, b, c, s] ((ex3_realizes_iff _).2 (by decide))
  have r : ∀ k₂ < 5, ∀ k₁ < k₂, jointState A B sA3 sB1 [a, b, c, s] k₁ ≠
      jointState A B sA3 sB1 [a, b, c, s] k₂ := by decide
  exact r k₂ (by simp at hk2; omega) k₁ h12 he

/-! ## Joinability of the three examples (so `grades_chain` applies to each) -/

theorem ex_joinable :
    ((∀ x ∈ u1, A x) ∧ (∀ x ∈ v1, B x) ∧ proj (fun a => A a ∧ B a) u1 = proj (fun a => A a ∧ B a) v1) ∧
    ((∀ x ∈ u2, A x) ∧ (∀ x ∈ v2, B x) ∧ proj (fun a => A a ∧ B a) u2 = proj (fun a => A a ∧ B a) v2) ∧
    ((∀ x ∈ u3, A x) ∧ (∀ x ∈ v1, B x) ∧ proj (fun a => A a ∧ B a) u3 = proj (fun a => A a ∧ B a) v1) := by
  decide

end Research.B048.UnavoidableCuts.Examples
