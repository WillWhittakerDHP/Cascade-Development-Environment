import ASIDyn.Dynamics02.Math.Refine

/-!
# ASIDyn.Dynamics02.Math.Common — the common subdivision of two independently cut words

Module path `ASIDyn.Dynamics02.Math.Common` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time; generic over two retained-value types.  No dynamics is used in this file.

## Construction

`common w₁ w₂` reads the two words from one start and emits a cell at the EARLIER of the two next cuts,
carrying the two profiles then current; a cut shared by both words is emitted once and advances both.  The
result is a list of `(cut, profile₁, profile₂)`; `cLeft`, `cRight`, `cPair` are the three segment words on
those common cuts (first component, second component, paired profile).

## Results (two ascending words on the same span)

* `common_refines`: `cLeft (common w₁ w₂)` subdivides `w₁` and `cRight (common w₁ w₂)` subdivides `w₂`.
  With `Refine`, every common cell lies in one segment of each input and keeps that segment's profile.
* `common_asc`: the common cuts strictly increase (so they are distinct).
* `mem_ccuts_common`: the common cuts are exactly the cuts of `w₁` together with the cuts of `w₂` — the
  ordered union of the distinct cut times.
* `common_endT`, `common_cover`: the common cells end at the common end and cover the span.
* `cell_cPair`, `common_cell_within`: each common cell lies in one segment of each input and its paired
  profile is the pair of those segments' profiles on the cell.
* `common_of_cuts_eq`: when the two inputs already have the same cuts, the construction returns the two
  inputs unchanged (`cLeft = w₁`, `cRight = w₂`); this is the inherited supplied-alignment case.

The construction needs only the two cut lists.  It supplies no history and no connector witness; those are
the subject of `ASIDyn.Dynamics02.Math.Assemble`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

/-- Cells on common cuts: `(cut, first profile, second profile)`. -/
abbrev CWord (K₁ K₂ : Type) : Type := List (ℝ × (ℝ → K₁) × (ℝ → K₂))

section Cells

variable {K₁ K₂ : Type}

/-- The first component's word on the common cuts. -/
def cLeft (cs : CWord K₁ K₂) : SegWord K₁ := cs.map (fun c => (c.1, c.2.1))

/-- The second component's word on the common cuts. -/
def cRight (cs : CWord K₁ K₂) : SegWord K₂ := cs.map (fun c => (c.1, c.2.2))

/-- The joint word on the common cuts: paired profiles. -/
def cPair (cs : CWord K₁ K₂) : SegWord (K₁ × K₂) := cs.map (fun c => (c.1, fun t => (c.2.1 t, c.2.2 t)))

/-- The common cut times. -/
def ccuts (cs : CWord K₁ K₂) : List ℝ := cs.map (fun c => c.1)

@[simp] theorem cLeft_nil : cLeft ([] : CWord K₁ K₂) = [] := rfl
@[simp] theorem cRight_nil : cRight ([] : CWord K₁ K₂) = [] := rfl
@[simp] theorem cPair_nil : cPair ([] : CWord K₁ K₂) = [] := rfl
@[simp] theorem ccuts_nil : ccuts ([] : CWord K₁ K₂) = [] := rfl

@[simp] theorem cLeft_cons (c : ℝ) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (cs : CWord K₁ K₂) :
    cLeft ((c, q₁, q₂) :: cs) = (c, q₁) :: cLeft cs := rfl

@[simp] theorem cRight_cons (c : ℝ) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (cs : CWord K₁ K₂) :
    cRight ((c, q₁, q₂) :: cs) = (c, q₂) :: cRight cs := rfl

@[simp] theorem cPair_cons (c : ℝ) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (cs : CWord K₁ K₂) :
    cPair ((c, q₁, q₂) :: cs) = (c, fun t => (q₁ t, q₂ t)) :: cPair cs := rfl

@[simp] theorem ccuts_cons (c : ℝ) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (cs : CWord K₁ K₂) :
    ccuts ((c, q₁, q₂) :: cs) = c :: ccuts cs := rfl

/-- The three words on the common cells have the same cuts. -/
theorem cuts_cLeft : ∀ cs : CWord K₁ K₂, cuts (cLeft cs) = ccuts cs
  | [] => rfl
  | (_, _, _) :: cs => congrArg (List.cons _) (cuts_cLeft cs)

theorem cuts_cRight : ∀ cs : CWord K₁ K₂, cuts (cRight cs) = ccuts cs
  | [] => rfl
  | (_, _, _) :: cs => congrArg (List.cons _) (cuts_cRight cs)

theorem cuts_cPair : ∀ cs : CWord K₁ K₂, cuts (cPair cs) = ccuts cs
  | [] => rfl
  | (_, _, _) :: cs => congrArg (List.cons _) (cuts_cPair cs)

end Cells

/-! ## The construction -/

section Construction

variable {K₁ K₂ : Type}

/-- **The common subdivision.**  Emit a cell at the earlier of the two next cuts, with the two profiles
current there; a shared cut is emitted once.  The definition stops when either word is exhausted, so on
words with DIFFERENT spans it drops the longer tail; every guarantee below assumes equal ends. -/
def common : SegWord K₁ → SegWord K₂ → CWord K₁ K₂
  | [], _ => []
  | _ :: _, [] => []
  | (b₁, q₁) :: w₁, (b₂, q₂) :: w₂ =>
      if b₁ < b₂ then (b₁, q₁, q₂) :: common w₁ ((b₂, q₂) :: w₂)
      else if b₂ < b₁ then (b₂, q₁, q₂) :: common ((b₁, q₁) :: w₁) w₂
      else (b₁, q₁, q₂) :: common w₁ w₂
termination_by w₁ w₂ => w₁.length + w₂.length

theorem common_nil_left (w₂ : SegWord K₂) : common ([] : SegWord K₁) w₂ = [] := by
  rw [common]

theorem common_nil_right (w₁ : SegWord K₁) : common w₁ ([] : SegWord K₂) = [] := by
  cases w₁ with
  | nil => rw [common]
  | cons c w₁ => rw [common]

/-- The first input's cut comes first: it ends a common cell; the second input stays in its segment. -/
theorem common_lt {b₁ b₂ : ℝ} (h : b₁ < b₂) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (w₁ : SegWord K₁)
    (w₂ : SegWord K₂) :
    common ((b₁, q₁) :: w₁) ((b₂, q₂) :: w₂) = (b₁, q₁, q₂) :: common w₁ ((b₂, q₂) :: w₂) := by
  rw [common]
  simp [h]

/-- The second input's cut comes first. -/
theorem common_gt {b₁ b₂ : ℝ} (h : b₂ < b₁) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (w₁ : SegWord K₁)
    (w₂ : SegWord K₂) :
    common ((b₁, q₁) :: w₁) ((b₂, q₂) :: w₂) = (b₂, q₁, q₂) :: common ((b₁, q₁) :: w₁) w₂ := by
  rw [common]
  simp [h, not_lt.mpr (le_of_lt h)]

/-- A cut shared by both inputs is emitted once and advances both. -/
theorem common_eq (b : ℝ) (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) (w₁ : SegWord K₁) (w₂ : SegWord K₂) :
    common ((b, q₁) :: w₁) ((b, q₂) :: w₂) = (b, q₁, q₂) :: common w₁ w₂ := by
  rw [common]
  simp

end Construction

/-! ## What the construction guarantees -/

section Guarantees

variable {K₁ K₂ : Type}

/-- A word with zero span next to an ascending word on the same span: both are empty. -/
theorem asc_nil_of_endT_eq {K : Type} {w : SegWord K} {a : ℝ} (h : Asc a w) (he : a = endT a w) :
    w = [] :=
  asc_endT_eq_start h he.symm

/-- **The common cells subdivide both inputs.** -/
theorem common_refines : ∀ (n : ℕ) (w₁ : SegWord K₁) (w₂ : SegWord K₂) (a : ℝ),
    w₁.length + w₂.length ≤ n → Asc a w₁ → Asc a w₂ → endT a w₁ = endT a w₂ →
      Refines a (cLeft (common w₁ w₂)) w₁ ∧ Refines a (cRight (common w₁ w₂)) w₂
  | _, [], w₂, a, _, _, h₂, he => by
      have e : w₂ = [] := asc_nil_of_endT_eq h₂ he
      subst e
      rw [common_nil_left]
      exact ⟨Refines.nil a, Refines.nil a⟩
  | _, (b₁, q₁) :: w₁, [], a, _, h₁, _, he => by
      have e := asc_nil_of_endT_eq h₁ he.symm
      exact absurd e (List.cons_ne_nil _ _)
  | 0, (_, _) :: _, (_, _) :: _, _, hn, _, _, _ => by
      simp only [List.length_cons] at hn
      omega
  | n + 1, (b₁, q₁) :: w₁, (b₂, q₂) :: w₂, a, hn, h₁, h₂, he => by
      have hn' : w₁.length + w₂.length + 1 ≤ n := by
        simp only [List.length_cons] at hn
        omega
      rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
      · rw [common_lt hlt]
        obtain ⟨r₁, r₂⟩ := common_refines n w₁ ((b₂, q₂) :: w₂) b₁
          (by simp only [List.length_cons]; omega) h₁.2 ⟨hlt, h₂.2⟩ he
        exact ⟨Refines.last (fun _ _ _ => rfl) r₁,
          Refines.cut (le_of_lt h₁.1) (le_of_lt hlt) (fun _ _ _ => rfl) r₂⟩
      · subst heq
        rw [common_eq]
        obtain ⟨r₁, r₂⟩ := common_refines n w₁ w₂ _ (by omega) h₁.2 h₂.2 he
        exact ⟨Refines.last (fun _ _ _ => rfl) r₁, Refines.last (fun _ _ _ => rfl) r₂⟩
      · rw [common_gt hgt]
        obtain ⟨r₁, r₂⟩ := common_refines n ((b₁, q₁) :: w₁) w₂ b₂
          (by simp only [List.length_cons]; omega) ⟨hgt, h₁.2⟩ h₂.2 he
        exact ⟨Refines.cut (le_of_lt h₂.1) (le_of_lt hgt) (fun _ _ _ => rfl) r₁,
          Refines.last (fun _ _ _ => rfl) r₂⟩

/-- The first input is subdivided by the first word on the common cells. -/
theorem common_refines_left {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) : Refines a (cLeft (common w₁ w₂)) w₁ :=
  (common_refines _ w₁ w₂ a (le_refl _) h₁ h₂ he).1

/-- The second input is subdivided by the second word on the common cells. -/
theorem common_refines_right {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁)
    (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) : Refines a (cRight (common w₁ w₂)) w₂ :=
  (common_refines _ w₁ w₂ a (le_refl _) h₁ h₂ he).2

/-- **The common cuts strictly increase** from the start (hence they are distinct). -/
theorem common_ascL : ∀ (n : ℕ) (w₁ : SegWord K₁) (w₂ : SegWord K₂) (a : ℝ),
    w₁.length + w₂.length ≤ n → Asc a w₁ → Asc a w₂ → AscL a (ccuts (common w₁ w₂))
  | _, [], w₂, _, _, _, _ => by
      rw [common_nil_left]
      exact trivial
  | _, (_, _) :: _, [], _, _, _, _ => by
      rw [common_nil_right]
      exact trivial
  | 0, (_, _) :: _, (_, _) :: _, _, hn, _, _ => by
      simp only [List.length_cons] at hn
      omega
  | n + 1, (b₁, q₁) :: w₁, (b₂, q₂) :: w₂, a, hn, h₁, h₂ => by
      have hn' : w₁.length + w₂.length + 1 ≤ n := by
        simp only [List.length_cons] at hn
        omega
      rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
      · rw [common_lt hlt]
        exact ⟨h₁.1, common_ascL n w₁ ((b₂, q₂) :: w₂) b₁ (by simp only [List.length_cons]; omega)
          h₁.2 ⟨hlt, h₂.2⟩⟩
      · subst heq
        rw [common_eq]
        exact ⟨h₁.1, common_ascL n w₁ w₂ _ (by omega) h₁.2 h₂.2⟩
      · rw [common_gt hgt]
        exact ⟨h₂.1, common_ascL n ((b₁, q₁) :: w₁) w₂ b₂ (by simp only [List.length_cons]; omega)
          ⟨hgt, h₁.2⟩ h₂.2⟩

/-- The three words on the common cells are ascending. -/
theorem common_asc {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁) (h₂ : Asc a w₂) :
    Asc a (cLeft (common w₁ w₂)) ∧ Asc a (cRight (common w₁ w₂)) ∧ Asc a (cPair (common w₁ w₂)) := by
  have h := common_ascL _ w₁ w₂ a (le_refl _) h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · show AscL a (cuts (cLeft (common w₁ w₂)))
    rw [cuts_cLeft]
    exact h
  · show AscL a (cuts (cRight (common w₁ w₂)))
    rw [cuts_cRight]
    exact h
  · show AscL a (cuts (cPair (common w₁ w₂)))
    rw [cuts_cPair]
    exact h

/-- **The common cuts are exactly the cuts of the two inputs together.** -/
theorem mem_ccuts_common : ∀ (n : ℕ) (w₁ : SegWord K₁) (w₂ : SegWord K₂) (a : ℝ),
    w₁.length + w₂.length ≤ n → Asc a w₁ → Asc a w₂ → endT a w₁ = endT a w₂ →
      ∀ t : ℝ, t ∈ ccuts (common w₁ w₂) ↔ t ∈ cuts w₁ ∨ t ∈ cuts w₂
  | _, [], w₂, a, _, _, h₂, he => by
      have e : w₂ = [] := asc_nil_of_endT_eq h₂ he
      subst e
      intro t
      rw [common_nil_left]
      simp
  | _, (b₁, q₁) :: w₁, [], a, _, h₁, _, he => by
      have e := asc_nil_of_endT_eq h₁ he.symm
      exact absurd e (List.cons_ne_nil _ _)
  | 0, (_, _) :: _, (_, _) :: _, _, hn, _, _, _ => by
      simp only [List.length_cons] at hn
      omega
  | n + 1, (b₁, q₁) :: w₁, (b₂, q₂) :: w₂, a, hn, h₁, h₂, he => by
      have hn' : w₁.length + w₂.length + 1 ≤ n := by
        simp only [List.length_cons] at hn
        omega
      intro t
      rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
      · rw [common_lt hlt]
        have ih := mem_ccuts_common n w₁ ((b₂, q₂) :: w₂) b₁
          (by simp only [List.length_cons]; omega) h₁.2 ⟨hlt, h₂.2⟩ he t
        simp only [ccuts_cons, cuts_cons, List.mem_cons] at ih ⊢
        rw [ih]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      · subst heq
        rw [common_eq]
        have ih := mem_ccuts_common n w₁ w₂ _ (by omega) h₁.2 h₂.2 he t
        simp only [ccuts_cons, cuts_cons, List.mem_cons]
        rw [ih]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rw [common_gt hgt]
        have ih := mem_ccuts_common n ((b₁, q₁) :: w₁) w₂ b₂
          (by simp only [List.length_cons]; omega) ⟨hgt, h₁.2⟩ h₂.2 he t
        simp only [ccuts_cons, cuts_cons, List.mem_cons] at ih ⊢
        rw [ih]
        constructor
        · rintro (h | (h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-- The ordered union: a time is a common cut iff it is a cut of one of the inputs. -/
theorem common_cuts_union {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) (t : ℝ) :
    t ∈ ccuts (common w₁ w₂) ↔ t ∈ cuts w₁ ∨ t ∈ cuts w₂ :=
  mem_ccuts_common _ w₁ w₂ a (le_refl _) h₁ h₂ he t

/-- The common cells end at the common end of the two inputs. -/
theorem common_endT {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) :
    endT a (cLeft (common w₁ w₂)) = endT a w₁ ∧ endT a (cRight (common w₁ w₂)) = endT a w₁ ∧
      endT a (cPair (common w₁ w₂)) = endT a w₁ := by
  have e₁ := refines_endT (common_refines_left h₁ h₂ he)
  refine ⟨e₁, ?_, ?_⟩
  · show endL a (cuts (cRight (common w₁ w₂))) = endT a w₁
    rw [cuts_cRight, ← cuts_cLeft]
    exact e₁
  · show endL a (cuts (cPair (common w₁ w₂))) = endT a w₁
    rw [cuts_cPair, ← cuts_cLeft]
    exact e₁

/-- A cell of the joint word is, on the same interval, a cell of each component word on the common cuts,
and its profile is the pairing of theirs. -/
theorem cell_cPair : ∀ {cs : CWord K₁ K₂} {a s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a (cPair cs) s e r →
    ∃ (q₁ : ℝ → K₁) (q₂ : ℝ → K₂), Cell a (cLeft cs) s e q₁ ∧ Cell a (cRight cs) s e q₂ ∧
      r = fun t => (q₁ t, q₂ t)
  | [], _, _, _, _, hc => False.elim hc
  | (_, q₁, q₂) :: cs, _, _, _, _, hc => by
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨q₁, q₂, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨r₁, r₂, c₁, c₂, e⟩ := cell_cPair (cs := cs) hc
        exact ⟨r₁, r₂, Or.inr c₁, Or.inr c₂, e⟩

/-- **Each common cell lies in one segment of each input, with that segment's profile.**  A cell `[s, e]`
of the joint word lies in a segment `[s₁, e₁]` of the first input and a segment `[s₂, e₂]` of the second,
and on `[s, e]` its paired profile is the pair of those two segments' profiles. -/
theorem common_cell_within {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) {s e : ℝ} {r : ℝ → K₁ × K₂}
    (hc : Cell a (cPair (common w₁ w₂)) s e r) :
    ∃ (s₁ e₁ : ℝ) (q₁ : ℝ → K₁) (s₂ e₂ : ℝ) (q₂ : ℝ → K₂), Cell a w₁ s₁ e₁ q₁ ∧ Cell a w₂ s₂ e₂ q₂ ∧
      s₁ ≤ s ∧ e ≤ e₁ ∧ s₂ ≤ s ∧ e ≤ e₂ ∧ ∀ t, s ≤ t → t ≤ e → r t = (q₁ t, q₂ t) := by
  obtain ⟨r₁, r₂, c₁, c₂, rfl⟩ := cell_cPair hc
  obtain ⟨s₁, e₁, q₁, k₁, l₁, m₁, g₁⟩ := refines_cell_within (common_refines_left h₁ h₂ he) c₁
  obtain ⟨s₂, e₂, q₂, k₂, l₂, m₂, g₂⟩ := refines_cell_within (common_refines_right h₁ h₂ he) c₂
  exact ⟨s₁, e₁, q₁, s₂, e₂, q₂, k₁, k₂, l₁, m₁, l₂, m₂,
    fun t h1 h2 => Prod.ext (g₁ t h1 h2) (g₂ t h1 h2)⟩

/-- **The common cells cover the span**: every instant of the span of two nonempty ascending words on the
same span lies in a closed cell of the joint word (the three words on the common cuts have the same cell
intervals). -/
theorem common_cover {w₁ : SegWord K₁} {w₂ : SegWord K₂} {a : ℝ} (h₁ : Asc a w₁) (h₂ : Asc a w₂)
    (he : endT a w₁ = endT a w₂) (hne : w₁ ≠ []) {t : ℝ} (ht₁ : a ≤ t) (ht₂ : t ≤ endT a w₁) :
    ∃ s e r, Cell a (cPair (common w₁ w₂)) s e r ∧ s ≤ t ∧ t ≤ e := by
  have hE := (common_endT h₁ h₂ he).2.2
  have hne' : cPair (common w₁ w₂) ≠ [] := by
    intro hnil
    have h0 : endT a (cPair (common w₁ w₂)) = a := by
      rw [hnil]
      rfl
    exact absurd (hE.symm.trans h0) (ne_of_gt (asc_lt_endT h₁ hne))
  exact cell_cover (common_asc h₁ h₂).2.2 hne' ht₁ (by rw [hE]; exact ht₂)

/-- **Inputs whose cuts already agree are returned unchanged.**  The construction then adds no cut: the
derived alignment is the supplied one. -/
theorem common_of_cuts_eq : ∀ (w₁ : SegWord K₁) (w₂ : SegWord K₂), cuts w₁ = cuts w₂ →
    cLeft (common w₁ w₂) = w₁ ∧ cRight (common w₁ w₂) = w₂
  | [], [], _ => by
      rw [common_nil_left]
      exact ⟨rfl, rfl⟩
  | [], (_, _) :: _, h => by
      simp at h
  | (_, _) :: _, [], h => by
      simp at h
  | (b₁, q₁) :: w₁, (b₂, q₂) :: w₂, h => by
      simp only [cuts_cons, List.cons.injEq] at h
      obtain ⟨hb, hw⟩ := h
      subst hb
      obtain ⟨e₁, e₂⟩ := common_of_cuts_eq w₁ w₂ hw
      rw [common_eq, cLeft_cons, cRight_cons, e₁, e₂]
      exact ⟨rfl, rfl⟩

/-- For ONE cut list carrying one profile per component, the joint word on the common cells is the single
paired profile on that list. -/
theorem cPair_common_const (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) : ∀ bs : List ℝ,
    cPair (common (constWord q₁ bs) (constWord q₂ bs)) = constWord (fun t => (q₁ t, q₂ t)) bs
  | [] => by
      show cPair (common ([] : SegWord K₁) (constWord q₂ [])) = _
      rw [common_nil_left]
      rfl
  | b :: bs => by
      show cPair (common ((b, q₁) :: constWord q₁ bs) ((b, q₂) :: constWord q₂ bs)) = _
      rw [common_eq]
      show (b, fun t => (q₁ t, q₂ t)) :: cPair (common (constWord q₁ bs) (constWord q₂ bs)) = _
      rw [cPair_common_const q₁ q₂ bs]
      rfl

end Guarantees

end

end ASIMath.Dynamics.TimeSubdivision
