import Research.B048.OrderedCuts

/-!
# B048 · Unavoidable cuts and grades of warrant for a joint return

Nothing here is adopted.  Builds on `Research/B048/OrderedCuts.lean` (Dev-Env commit
`7028eb83ec805cabdd6cacd445789bdc47f8fe8e`, unchanged).

* `Unavoidable A B u v c`: `c` is a cut and every realizing joint word passes through it.
* `unavoidable_iff` (target 1): for a joinable pair and a cut `c`, unavoidable iff consistent and
  comparable with every consistent cut.  The "if" direction uses `no_jump`: consecutive prefix
  cuts of a realizing word have no consistent cut strictly between them.
* Grades (target 3): `PossibleReturn` (i), `CertainReturn` (ii), `CertainState` (iii),
  `IdentifiedReturn` (iv), with `certainState_of_identified`, `certainReturn_of_certainState`,
  `possibleReturn_of_certainReturn` and `grades_chain`.
* `identifiedReturn_iff` (target 2): (iv) iff two distinct unavoidable cuts have equal states;
  `identifiedReturn_iff_consistent` restates it through target 1.
* `merges`, `realizes_iff_mem_merges`: the finite list of all realizing words, used by the examples
  in `ReturnGradesExamples.lean`.
-/

set_option autoImplicit false

namespace Research.B048.UnavoidableCuts

open Research.B048.OrderedCuts
open CascadeResearch.Histories (exists_merge_iff proj proj_cons_neg proj_cons_pos proj_nil proj_of_all proj_proj)
open Research.A010.Joint (proj_append)

variable {L : Type}

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- The cut reached by the prefix `w.take k`. -/
def cutAt (w : List L) (k : ℕ) : ℕ × ℕ :=
  ((proj A (w.take k)).length, (proj B (w.take k)).length)

/-- A cut passed through by every realizing joint word. -/
def Unavoidable (u v : List L) (c : ℕ × ℕ) : Prop :=
  IsCut u v c ∧ ∀ w, Realizes A B w u v → PassesThrough A B w u v c

theorem proj_take_eq_A {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    proj A (w.take k) = u.take (cutAt A B w k).1 := by
  have : proj A (w.take k) <+: u := by rw [← hw.2.1]; exact (List.take_prefix k w).filter _
  exact List.prefix_iff_eq_take.1 this

theorem proj_take_eq_B {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    proj B (w.take k) = v.take (cutAt A B w k).2 := by
  have : proj B (w.take k) <+: v := by rw [← hw.2.2]; exact (List.take_prefix k w).filter _
  exact List.prefix_iff_eq_take.1 this

theorem isCut_cutAt {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    IsCut u v (cutAt A B w k) := by
  constructor
  · have := congrArg List.length (proj_take_eq_A A B hw k)
    simp only [List.length_take] at this; unfold cutAt at this ⊢; omega
  · have := congrArg List.length (proj_take_eq_B A B hw k)
    simp only [List.length_take] at this; unfold cutAt at this ⊢; omega

theorem passes_cutAt {w u v : List L} (hw : Realizes A B w u v) {k : ℕ} (hk : k ≤ w.length) :
    PassesThrough A B w u v (cutAt A B w k) :=
  ⟨k, hk, proj_take_eq_A A B hw k, proj_take_eq_B A B hw k⟩

theorem cutAt_length {w u v : List L} (hw : Realizes A B w u v) :
    cutAt A B w w.length = (u.length, v.length) := by
  simp [cutAt, List.take_length, hw.2.1, hw.2.2]

/-- **No jump.**  Consecutive prefix cuts of a realizing word leave no consistent cut strictly
between them: a step by a private letter moves one coordinate by one, and a step by a shared letter
moves both, and the two cuts strictly between are inconsistent. -/
theorem no_jump {w u v : List L} (hw : Realizes A B w u v) {k : ℕ} (hk : k < w.length)
    {c : ℕ × ℕ} (h1 : cutAt A B w k ≤ c) (h2 : c ≤ cutAt A B w (k + 1))
    (n1 : c ≠ cutAt A B w k) (n2 : c ≠ cutAt A B w (k + 1))
    (hc : ConsistentCut A B u v c) : False := by
  have hsucc : w.take (k + 1) = w.take k ++ [w[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have pa : ∀ (P : L → Prop) [DecidablePred P], P w[k] →
      (proj P (w.take (k + 1))).length = (proj P (w.take k)).length + 1 := by
    intro P _ h
    rw [hsucc, proj_append, proj_cons_pos P h, proj_nil, List.length_append]; rfl
  have pn : ∀ (P : L → Prop) [DecidablePred P], ¬ P w[k] →
      (proj P (w.take (k + 1))).length = (proj P (w.take k)).length := by
    intro P _ h
    rw [hsucc, proj_append, proj_cons_neg P h, proj_nil, List.append_nil]
  have sA : ∀ m, proj (fun a => A a ∧ B a) (u.take (cutAt A B w m).1) = proj (fun a => A a ∧ B a) (w.take m) := fun m => by
    rw [← proj_take_eq_A A B hw m, shared_proj_left]
  have sB : ∀ m, proj (fun a => A a ∧ B a) (v.take (cutAt A B w m).2) = proj (fun a => A a ∧ B a) (w.take m) := fun m => by
    rw [← proj_take_eq_B A B hw m, shared_proj_right]
  rw [Prod.le_def] at h1 h2
  rw [Ne, Prod.ext_iff] at n1 n2
  obtain ⟨c1, c2⟩ := c
  simp only at h1 h2 n1 n2
  have hmem : w[k] ∈ w := List.getElem_mem hk
  by_cases hA : A w[k] <;> by_cases hB : B w[k]
  · have e1 : (cutAt A B w (k + 1)).1 = (cutAt A B w k).1 + 1 := pa A hA
    have e2 : (cutAt A B w (k + 1)).2 = (cutAt A B w k).2 + 1 := pa B hB
    have es : (proj (fun a => A a ∧ B a) (w.take (k + 1))).length = (proj (fun a => A a ∧ B a) (w.take k)).length + 1 :=
      pa (fun a => A a ∧ B a) ⟨hA, hB⟩
    have hc2 := congrArg List.length hc.2
    simp only at hc2
    rcases (show (c1 = (cutAt A B w (k + 1)).1 ∧ c2 = (cutAt A B w k).2) ∨
        (c1 = (cutAt A B w k).1 ∧ c2 = (cutAt A B w (k + 1)).2) by omega) with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [r1, r2, sA, sB] at hc2; omega
    · rw [r1, r2, sA, sB] at hc2; omega
  · have e1 : (cutAt A B w (k + 1)).1 = (cutAt A B w k).1 + 1 := pa A hA
    have e2 : (cutAt A B w (k + 1)).2 = (cutAt A B w k).2 := pn B hB
    omega
  · have e1 : (cutAt A B w (k + 1)).1 = (cutAt A B w k).1 := pn A hA
    have e2 : (cutAt A B w (k + 1)).2 = (cutAt A B w k).2 + 1 := pa B hB
    omega
  · rcases hw.1 _ hmem with h | h
    exacts [hA h, hB h]

/-- **Target 1 (unavoidable cut).**  For a joinable pair and a bounded cut `c`, every realizing
joint word passes through `c` iff `c` is consistent and comparable with every consistent cut. -/
theorem unavoidable_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) {c : ℕ × ℕ} (hcut : IsCut u v c) :
    Unavoidable A B u v c ↔
      ConsistentCut A B u v c ∧ ∀ d, ConsistentCut A B u v d → c ≤ d ∨ d ≤ c := by
  constructor
  · rintro ⟨-, hall⟩
    obtain ⟨w, hw, -⟩ := realize_chain A B hu hv hj [] (by simp) (by simp)
    refine ⟨consistent_of_passes A B hcut (hall w hw), fun d hd => ?_⟩
    obtain ⟨w', hw', hp⟩ := (realize_cut_iff A B hu hv hj hd.1).2 hd
    exact comparable_of_passes A B hcut hd.1 (hall w' hw') hp
  · rintro ⟨hc, hcomp⟩
    refine ⟨hcut, fun w hw => ?_⟩
    by_contra hnp
    have hne : ∀ k ≤ w.length, cutAt A B w k ≠ c := fun k hk he =>
      hnp (he ▸ passes_cutAt A B hw hk)
    have hle : ∀ k ≤ w.length, cutAt A B w k ≤ c := by
      intro k
      induction k with
      | zero => intro _; simp [cutAt, Prod.le_def]
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        rcases hcomp _ (consistent_of_passes A B (isCut_cutAt A B hw (k + 1))
            (passes_cutAt A B hw hk)) with h | h
        · exact (no_jump A B hw (by omega) ihk h (fun e => hne k (by omega) e.symm)
            (fun e => hne (k + 1) hk e.symm) hc).elim
        · exact h
    have := hle w.length le_rfl
    rw [cutAt_length A B hw] at this
    apply hne w.length le_rfl
    rw [cutAt_length A B hw]
    exact le_antisymm this (Prod.le_def.2 hcut)

/-- Two unavoidable cuts of a joinable pair are comparable. -/
theorem unavoidable_comparable {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) {c d : ℕ × ℕ}
    (hc : Unavoidable A B u v c) (hd : Unavoidable A B u v d) : c ≤ d ∨ d ≤ c := by
  obtain ⟨w, hw, -⟩ := realize_chain A B hu hv hj [] (by simp) (by simp)
  exact comparable_of_passes A B hc.1 hd.1 (hc.2 w hw) (hd.2 w hw)

/-! ## Grades of warrant for a joint return -/

variable {X Y : Type}

/-- Prefixes `k₁ < k₂ ≤ |w|` of `w` with the same pair of local states. -/
def ReturnAt (sA : ℕ → X) (sB : ℕ → Y) (w : List L) (k₁ k₂ : ℕ) : Prop :=
  k₁ < k₂ ∧ k₂ ≤ w.length ∧ jointState A B sA sB w k₁ = jointState A B sA sB w k₂

/-- (i) possible: some realizing word has a joint return. -/
def PossibleReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ w, Realizes A B w u v ∧ ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂

/-- (ii) certain somewhere: every realizing word has a joint return. -/
def CertainReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∀ w, Realizes A B w u v → ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂

/-- (iii) certain state: one fixed pair of states recurs in every realizing word. -/
def CertainState (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ p : X × Y, ∀ w, Realizes A B w u v →
    ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂ ∧ jointState A B sA sB w k₁ = p

/-- (iv) identified endpoints: fixed cuts `c₁ < c₂` with equal `A`-states and equal `B`-states,
passed through by every realizing word. -/
def IdentifiedReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ c₁ c₂ : ℕ × ℕ, c₁ < c₂ ∧ IsCut u v c₁ ∧ IsCut u v c₂ ∧
    sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 ∧
    ∀ w, Realizes A B w u v → PassesThrough A B w u v c₁ ∧ PassesThrough A B w u v c₂

theorem jointState_of_passes (sA : ℕ → X) (sB : ℕ → Y) {w u v : List L} {c : ℕ × ℕ}
    (hc : IsCut u v c) {k : ℕ} (ha : proj A (w.take k) = u.take c.1)
    (hb : proj B (w.take k) = v.take c.2) :
    jointState A B sA sB w k = (sA c.1, sB c.2) := by
  simp only [jointState, ha, hb, List.length_take_of_le hc.1, List.length_take_of_le hc.2]

/-- (iv) ⇒ (iii). -/
theorem certainState_of_identified {u v : List L} {sA : ℕ → X} {sB : ℕ → Y}
    (h : IdentifiedReturn A B u v sA sB) : CertainState A B u v sA sB := by
  obtain ⟨c₁, c₂, hlt, hc₁, hc₂, eA, eB, hall⟩ := h
  refine ⟨(sA c₁.1, sB c₁.2), fun w hw => ?_⟩
  obtain ⟨⟨k₁, hk₁, a1, b1⟩, ⟨k₂, hk₂, a2, b2⟩⟩ := hall w hw
  have s1 := jointState_of_passes A B sA sB hc₁ a1 b1
  have s2 := jointState_of_passes A B sA sB hc₂ a2 b2
  have hkne : k₁ ≠ k₂ := by
    rintro rfl
    apply hlt.ne
    have x1 := congrArg List.length (a1.symm.trans a2)
    have x2 := congrArg List.length (b1.symm.trans b2)
    rw [List.length_take_of_le hc₁.1, List.length_take_of_le hc₂.1] at x1
    rw [List.length_take_of_le hc₁.2, List.length_take_of_le hc₂.2] at x2
    exact Prod.ext x1 x2
  rcases lt_or_gt_of_ne hkne with hk | hk
  · exact ⟨k₁, k₂, ⟨hk, hk₂, by rw [s1, s2, eA, eB]⟩, s1⟩
  · exact ⟨k₂, k₁, ⟨hk, hk₁, by rw [s1, s2, eA, eB]⟩, by rw [s2, ← eA, ← eB]⟩

/-- (iii) ⇒ (ii). -/
theorem certainReturn_of_certainState {u v : List L} {sA : ℕ → X} {sB : ℕ → Y}
    (h : CertainState A B u v sA sB) : CertainReturn A B u v sA sB := by
  obtain ⟨p, hp⟩ := h
  intro w hw
  obtain ⟨k₁, k₂, hr, -⟩ := hp w hw
  exact ⟨k₁, k₂, hr⟩

/-- (ii) ⇒ (i), given at least one realizing word. -/
theorem possibleReturn_of_certainReturn {u v : List L} {sA : ℕ → X} {sB : ℕ → Y}
    (hex : ∃ w, Realizes A B w u v) (h : CertainReturn A B u v sA sB) :
    PossibleReturn A B u v sA sB := by
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, h w hw⟩

/-- The chain (iv) ⇒ (iii) ⇒ (ii) ⇒ (i) for a joinable pair (which has a realizing word). -/
theorem grades_chain {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    (IdentifiedReturn A B u v sA sB → CertainState A B u v sA sB) ∧
    (CertainState A B u v sA sB → CertainReturn A B u v sA sB) ∧
    (CertainReturn A B u v sA sB → PossibleReturn A B u v sA sB) := by
  obtain ⟨w, hw, -⟩ := realize_chain A B hu hv hj [] (by simp) (by simp)
  exact ⟨certainState_of_identified A B, certainReturn_of_certainState A B,
    possibleReturn_of_certainReturn A B ⟨w, hw⟩⟩

/-- Grade (i) restated through `joint_return_iff` (the earlier file's theorem). -/
theorem possibleReturn_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    PossibleReturn A B u v sA sB ↔
      ∃ c₁ c₂ : ℕ × ℕ, c₁ ≤ c₂ ∧ c₁ ≠ c₂ ∧ ConsistentCut A B u v c₁ ∧
        ConsistentCut A B u v c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 :=
  joint_return_iff A B hu hv hj sA sB

/-- **Target 2 (uniform witness of return).**  Grade (iv) holds iff there are two distinct
unavoidable cuts with equal `A`-states and equal `B`-states. -/
theorem identifiedReturn_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    IdentifiedReturn A B u v sA sB ↔
      ∃ c₁ c₂, Unavoidable A B u v c₁ ∧ Unavoidable A B u v c₂ ∧ c₁ ≠ c₂ ∧
        sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 := by
  constructor
  · rintro ⟨c₁, c₂, hlt, hc₁, hc₂, eA, eB, hall⟩
    exact ⟨c₁, c₂, ⟨hc₁, fun w hw => (hall w hw).1⟩, ⟨hc₂, fun w hw => (hall w hw).2⟩,
      hlt.ne, eA, eB⟩
  · rintro ⟨c₁, c₂, h₁, h₂, hne, eA, eB⟩
    rcases unavoidable_comparable A B hu hv hj h₁ h₂ with h | h
    · exact ⟨c₁, c₂, lt_of_le_of_ne h hne, h₁.1, h₂.1, eA, eB,
        fun w hw => ⟨h₁.2 w hw, h₂.2 w hw⟩⟩
    · exact ⟨c₂, c₁, lt_of_le_of_ne h hne.symm, h₂.1, h₁.1, eA.symm, eB.symm,
        fun w hw => ⟨h₂.2 w hw, h₁.2 w hw⟩⟩

/-- Target 2 with target 1 substituted: grade (iv) in terms of consistent cuts only. -/
theorem identifiedReturn_iff_consistent {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    IdentifiedReturn A B u v sA sB ↔
      ∃ c₁ c₂ : ℕ × ℕ, c₁ ≠ c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 ∧
        ConsistentCut A B u v c₁ ∧ ConsistentCut A B u v c₂ ∧
        (∀ d, ConsistentCut A B u v d → c₁ ≤ d ∨ d ≤ c₁) ∧
        (∀ d, ConsistentCut A B u v d → c₂ ≤ d ∨ d ≤ c₂) := by
  rw [identifiedReturn_iff A B hu hv hj]
  constructor
  · rintro ⟨c₁, c₂, h₁, h₂, hne, eA, eB⟩
    obtain ⟨k₁, m₁⟩ := (unavoidable_iff A B hu hv hj h₁.1).1 h₁
    obtain ⟨k₂, m₂⟩ := (unavoidable_iff A B hu hv hj h₂.1).1 h₂
    exact ⟨c₁, c₂, hne, eA, eB, k₁, k₂, m₁, m₂⟩
  · rintro ⟨c₁, c₂, hne, eA, eB, k₁, k₂, m₁, m₂⟩
    exact ⟨c₁, c₂, (unavoidable_iff A B hu hv hj k₁.1).2 ⟨k₁, m₁⟩,
      (unavoidable_iff A B hu hv hj k₂.1).2 ⟨k₂, m₂⟩, hne, eA, eB⟩

end

/-! ## Enumerating the realizing words -/

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

theorem cons_eq_iff' {x : L} {l u : List L} : x :: l = u ↔ u.head? = some x ∧ l = u.tail := by
  cases u <;> simp [eq_comm]

theorem realizes_nil {u v : List L} : Realizes A B [] u v ↔ u = [] ∧ v = [] := by
  simp [Realizes, eq_comm]

theorem realizes_cons {x : L} {w u v : List L} :
    Realizes A B (x :: w) u v ↔ (A x ∨ B x) ∧ (A x → u.head? = some x) ∧
      (B x → v.head? = some x) ∧
      Realizes A B w (if A x then u.tail else u) (if B x then v.tail else v) := by
  unfold Realizes
  by_cases hA : A x <;> by_cases hB : B x
  · rw [proj_cons_pos A hA, proj_cons_pos B hB, cons_eq_iff', cons_eq_iff']
    simp only [List.mem_cons, forall_eq_or_imp, hA, hB, ↓reduceIte]
    tauto
  · rw [proj_cons_pos A hA, proj_cons_neg B hB, cons_eq_iff']
    simp only [List.mem_cons, forall_eq_or_imp, hA, hB, ↓reduceIte]
    tauto
  · rw [proj_cons_neg A hA, proj_cons_pos B hB, cons_eq_iff']
    simp only [List.mem_cons, forall_eq_or_imp, hA, hB, ↓reduceIte]
    tauto
  · simp only [List.mem_cons, forall_eq_or_imp, hA, hB]
    tauto

theorem length_le_proj {w : List L} (hw : ∀ a ∈ w, A a ∨ B a) :
    w.length ≤ (proj A w).length + (proj B w).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have ih := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    by_cases hA : A x <;> by_cases hB : B x
    · rw [proj_cons_pos A hA, proj_cons_pos B hB]; simp only [List.length_cons]; omega
    · rw [proj_cons_pos A hA, proj_cons_neg B hB]; simp only [List.length_cons]; omega
    · rw [proj_cons_neg A hA, proj_cons_pos B hB]; simp only [List.length_cons]; omega
    · exact absurd (hw x List.mem_cons_self) (by tauto)

theorem length_le_of_realizes {w u v : List L} (h : Realizes A B w u v) :
    w.length ≤ u.length + v.length := by
  have := length_le_proj A B h.1
  rwa [h.2.1, h.2.2] at this

variable [DecidableEq L]

/-- All realizing joint words, with fuel `n` (enough when `n ≥ |u| + |v|`).  The first letter `x`
of a realizing word is a head of `u` (if `x ∈ A`) and of `v` (if `x ∈ B`).  Duplicates allowed. -/
def merges : ℕ → List L → List L → List (List L)
  | 0, u, v => if u = [] ∧ v = [] then [[]] else []
  | n + 1, u, v => (if u = [] ∧ v = [] then [[]] else []) ++
      (u.head?.toList ++ v.head?.toList).flatMap fun x =>
        if (A x ∨ B x) ∧ (A x → u.head? = some x) ∧ (B x → v.head? = some x) then
          (merges n (if A x then u.tail else u) (if B x then v.tail else v)).map (x :: ·)
        else []

theorem mem_merges_iff : ∀ (n : ℕ) (w u v : List L), w.length ≤ n →
    (Realizes A B w u v ↔ w ∈ merges A B n u v)
  | 0, [], u, v, _ => by
    rw [realizes_nil]; simp only [merges]; split_ifs with h <;> simp [h]
  | n + 1, [], u, v, _ => by
    rw [realizes_nil]; simp only [merges, List.mem_append, List.mem_flatMap]
    constructor
    · intro h; left; simp [h]
    · rintro (h | ⟨x, -, hx⟩)
      · split_ifs at h with h'
        · exact h'
        · simp at h
      · split_ifs at hx <;> simp at hx
  | 0, x :: w, u, v, h => by simp at h
  | n + 1, x :: w, u, v, h => by
    rw [realizes_cons, mem_merges_iff n w _ _ (by simp at h; omega)]
    simp only [merges, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ⟨hx, hAu, hBv, hw⟩
      right
      refine ⟨x, ?_, ?_⟩
      · rcases hx with h' | h'
        · left; simp [hAu h']
        · right; simp [hBv h']
      · rw [ite_eq_left (show (A x ∨ B x) ∧ (A x → u.head? = some x) ∧
            (B x → v.head? = some x) from ⟨hx, hAu, hBv⟩)]
        exact List.mem_map.2 ⟨w, hw, rfl⟩
    · rintro (h' | ⟨y, -, hy⟩)
      · split_ifs at h' <;> simp at h'
      · by_cases hc : (A y ∨ B y) ∧ (A y → u.head? = some y) ∧ (B y → v.head? = some y)
        · rw [ite_eq_left hc] at hy
          obtain ⟨z, hz, e⟩ := List.mem_map.1 hy
          obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact ⟨hc.1, hc.2.1, hc.2.2, hz⟩
        · rw [ite_eq_right hc] at hy; simp at hy

theorem length_le_of_mem_merges : ∀ (n : ℕ) (u v w : List L), w ∈ merges A B n u v →
    w.length ≤ n
  | 0, u, v, w, h => by
    simp only [merges] at h; split_ifs at h <;> simp_all
  | n + 1, u, v, w, h => by
    simp only [merges, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨y, -, hy⟩
    · split_ifs at h <;> simp_all
    · by_cases hc : (A y ∨ B y) ∧ (A y → u.head? = some y) ∧ (B y → v.head? = some y)
      · rw [ite_eq_left hc] at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have := length_le_of_mem_merges n _ _ z hz
        simp only [List.length_cons]; omega
      · rw [ite_eq_right hc] at hy; simp at hy

/-- The realizing words are exactly the members of `merges A B (|u| + |v|) u v`. -/
theorem realizes_iff_mem_merges {w u v : List L} :
    Realizes A B w u v ↔ w ∈ merges A B (u.length + v.length) u v := by
  constructor
  · intro h
    exact (mem_merges_iff A B _ w u v (length_le_of_realizes A B h)).1 h
  · intro h
    have hl : w.length ≤ u.length + v.length := length_le_of_mem_merges A B _ u v w h
    exact (mem_merges_iff A B _ w u v hl).2 h

end

end Research.B048.UnavoidableCuts
