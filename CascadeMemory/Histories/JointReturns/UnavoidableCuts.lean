import CascadeMemory.Histories.JointReturns.OrderedCuts

/-!
# Unavoidable cuts and grades of warrant for a joint return

A cut is unavoidable when every joint word realizing the two local words passes through it (`Unavoidable`).  For a
joinable pair, a cut is unavoidable iff it is consistent and comparable with every consistent cut (`unavoidable_iff`).
A realizing word passes through every consistent cut that is comparable with all the cuts it reaches
(`passes_of_comparable`).

That a joint return occurs can be warranted to four degrees, each implying the next for a joinable pair
(`grades_chain`):
* (iv) `IdentifiedReturn`: two fixed cuts with equal states are passed through by every realizing word;
* (iii) `CertainState`: one fixed joint state recurs in every realizing word;
* (ii) `CertainReturn`: every realizing word has a joint return;
* (i) `PossibleReturn`: some realizing word has one; `joint_return_iff` decides it by consistent cuts.

They are `IdentifiedIn`, `CertainStateIn`, `CertainIn` and `PossibleIn` for the set of realizing words.  For any set `W`
of words each of these implies the next, the last if `W` is nonempty.

(iv) holds iff two distinct unavoidable cuts have equal states (`identifiedReturn_iff`), which
`identifiedReturn_iff_consistent` states by consistent cuts alone.  `merges` lists all realizing words
(`realizes_iff_mem_merges`); `Examples/ReturnGrades.lean` uses it to show that no implication reverses.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts
open JointReturns (exists_merge_iff proj proj_append proj_cons_neg proj_cons_pos proj_nil proj_of_all proj_proj)

variable {L : Type}

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- A cut passed through by every realizing joint word. -/
def Unavoidable (u v : List L) (c : ℕ × ℕ) : Prop :=
  IsCut u v c ∧ ∀ w, Realizes A B w u v → PassesThrough A B w u v c

theorem cutAt_length {w u v : List L} (hw : Realizes A B w u v) :
    cutAt A B w w.length = (u.length, v.length) := by
  simp [cutAt, List.take_length, hw.2.1, hw.2.2]

theorem passes_of_comparable {w u v : List L} {c : ℕ × ℕ} (hw : Realizes A B w u v) (hc : ConsistentCut A B u v c)
    (hcomp : ∀ k ≤ w.length, c ≤ cutAt A B w k ∨ cutAt A B w k ≤ c) : PassesThrough A B w u v c := by
  have hu : ∀ a ∈ u, A a := fun a ha => ((mem_proj _).1 (hw.2.1 ▸ ha)).2
  have hv : ∀ a ∈ v, B a := fun a ha => ((mem_proj _).1 (hw.2.2 ▸ ha)).2
  have e : ∀ k, ManyPartCuts.cutAt (twoParts A B) w k = twoCut (cutAt A B w k) := fun k => by
    funext i; cases i <;> rfl
  obtain ⟨k, hk, h⟩ := ManyPartCuts.passes_of_comparable (A := twoParts A B) (u := twoWords u v)
    (Bool.forall_bool.2 ⟨hw.2.2, hw.2.1⟩)
    ((consistentCut_two A B hu hv).2 hc) fun k hk => by simpa only [e, twoCut_le] using hcomp k hk
  exact ⟨k, hk, (cutAt_two A B hw hc.1).1 h⟩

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
  · exact fun ⟨hc, hcomp⟩ => ⟨hcut, fun _ hw => passes_of_comparable A B hw hc fun k hk =>
      hcomp _ (consistent_cutAt A B hw hk)⟩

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

/-- Some word of `W` returns. -/
def PossibleIn (W : Set (List L)) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ w ∈ W, ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂

/-- Every word of `W` returns. -/
def CertainIn (W : Set (List L)) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∀ w ∈ W, ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂

/-- One fixed joint state recurs in every word of `W`. -/
def CertainStateIn (W : Set (List L)) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ p : X × Y, ∀ w ∈ W, ∃ k₁ k₂, ReturnAt A B sA sB w k₁ k₂ ∧ jointState A B sA sB w k₁ = p

/-- Every word of `W` returns at the same two cuts. -/
def IdentifiedIn (W : Set (List L)) (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ c₁ c₂ : ℕ × ℕ, c₁ < c₂ ∧ IsCut u v c₁ ∧ IsCut u v c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 ∧
    ∀ w ∈ W, PassesThrough A B w u v c₁ ∧ PassesThrough A B w u v c₂

/-- (i) possible: some realizing word has a joint return. -/
def PossibleReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  PossibleIn A B {w | Realizes A B w u v} sA sB

/-- (ii) certain somewhere: every realizing word has a joint return. -/
def CertainReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  CertainIn A B {w | Realizes A B w u v} sA sB

/-- (iii) certain state: one fixed pair of states recurs in every realizing word. -/
def CertainState (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  CertainStateIn A B {w | Realizes A B w u v} sA sB

/-- (iv) identified endpoints: fixed cuts `c₁ < c₂` with equal `A`-states and equal `B`-states,
passed through by every realizing word. -/
def IdentifiedReturn (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  IdentifiedIn A B {w | Realizes A B w u v} u v sA sB

theorem jointState_of_passes (sA : ℕ → X) (sB : ℕ → Y) {w u v : List L} {c : ℕ × ℕ}
    (hc : IsCut u v c) {k : ℕ} (ha : proj A (w.take k) = u.take c.1)
    (hb : proj B (w.take k) = v.take c.2) :
    jointState A B sA sB w k = (sA c.1, sB c.2) := by
  simp only [jointState, ha, hb, List.length_take_of_le hc.1, List.length_take_of_le hc.2]

theorem certainState_of_identified {W : Set (List L)} {u v : List L} {sA : ℕ → X} {sB : ℕ → Y}
    (h : IdentifiedIn A B W u v sA sB) : CertainStateIn A B W sA sB := by
  obtain ⟨c₁, c₂, hlt, h₁, h₂, eA, eB, hall⟩ := h
  refine ⟨(sA c₁.1, sB c₁.2), fun w hw => ?_⟩
  obtain ⟨k₁, k₂, h, hk, rfl, rfl⟩ := exists_cutAt_lt A B h₁ h₂ hlt (hall w hw).1 (hall w hw).2
  exact ⟨k₁, k₂, ⟨h, hk, Prod.ext eA eB⟩, rfl⟩

theorem certainReturn_of_certainState {W : Set (List L)} {sA : ℕ → X} {sB : ℕ → Y}
    (h : CertainStateIn A B W sA sB) : CertainIn A B W sA sB := by
  obtain ⟨p, hp⟩ := h
  intro w hw
  obtain ⟨k₁, k₂, hr, -⟩ := hp w hw
  exact ⟨k₁, k₂, hr⟩

theorem possibleReturn_of_certainReturn {W : Set (List L)} {sA : ℕ → X} {sB : ℕ → Y}
    (hex : W.Nonempty) (h : CertainIn A B W sA sB) : PossibleIn A B W sA sB := by
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, h w hw⟩

theorem grades_chain {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    (IdentifiedReturn A B u v sA sB → CertainState A B u v sA sB) ∧
    (CertainState A B u v sA sB → CertainReturn A B u v sA sB) ∧
    (CertainReturn A B u v sA sB → PossibleReturn A B u v sA sB) := by
  obtain ⟨w, hw, -⟩ := realize_chain A B hu hv hj [] (by simp) (by simp)
  exact ⟨certainState_of_identified A B, certainReturn_of_certainState A B,
    possibleReturn_of_certainReturn A B ⟨w, hw⟩⟩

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

theorem realizes_iff_mem_merges {w u v : List L} :
    Realizes A B w u v ↔ w ∈ merges A B (u.length + v.length) u v := by
  constructor
  · intro h
    exact (mem_merges_iff A B _ w u v (length_le_of_realizes A B h)).1 h
  · intro h
    have hl : w.length ≤ u.length + v.length := length_le_of_mem_merges A B _ u v w h
    exact (mem_merges_iff A B _ w u v hl).2 h

end

end Cascade.Histories.JointReturns.UnavoidableCuts
