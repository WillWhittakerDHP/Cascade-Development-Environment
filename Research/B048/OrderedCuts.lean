import Mathlib.Tactic

/-!
# B048 · Realizing ordered consistent cuts by one joint word

Nothing here is adopted.  Two components with alphabets `A` and `B` (predicates on a label type
`L`); the shared letters are those satisfying both.  Local words `u` (over `A`) and `v` (over `B`).

* `Realizes A B w u v`: `w` is a joint word over `A ∪ B` whose projections are `u` and `v`.
* `IsCut u v c`: `c.1 ≤ u.length ∧ c.2 ≤ v.length`.
* `ConsistentCut A B u v c`: a cut whose prefixes have equal shared projections (`shared A B`,
  the projection to `A ∩ B`).
* `PassesThrough A B w u v c`: some prefix `w.take k` (`k ≤ w.length`) projects to
  `(u.take c.1, v.take c.2)`.

**Provenance.**  `proj`, `proj_cons_pos`, `proj_cons_neg`, `proj_proj`, `proj_of_all` and
`exists_merge_iff` are copied (statement and proof) from
`Research/A010/JointReturn.lean` at Dev-Env commit `ef7d540796e81b32cbfbb6d77912fda7bbbb328f`
(itself copied from `COMMISSIONS/B3-A10/histories/Joint.lean` at `166b6d6f`), so that this file
is self-contained and checked on the current build.  Everything else is new.

**Results.**
1. `realize_two_cuts`: two componentwise-ordered consistent cuts of a joinable pair are passed
   through by one realizing joint word.
2. `realize_chain` (pairwise comparable finite family, any list order) and `realize_sorted`
   (a list sorted by componentwise `≤`).
3. `joint_return_iff`: with local state sequences `sA`, `sB`, some realizing joint word revisits
   a pair of local states at two distinct prefixes iff there are two distinct, componentwise
   ordered consistent cuts with equal `A`-state and equal `B`-state.
4. Converse (`consistent_of_passes`, `comparable_of_passes`, `exists_realizing_through_iff`):
   every cut passed through is consistent, and any two cuts passed through by one word are
   comparable.  Minimal witnesses in `Witness`.
-/

set_option autoImplicit false

namespace Research.B048.OrderedCuts

variable {L : Type}

/-! ## Projections (copied from A010 / B3-A10) -/

/-- Projection of a word onto an alphabet. -/
def proj (A : L → Prop) [DecidablePred A] (w : List L) : List L := w.filter (fun a => decide (A a))

@[simp] theorem proj_nil (A : L → Prop) [DecidablePred A] : proj A ([] : List L) = [] := rfl

theorem proj_cons_pos (A : L → Prop) [DecidablePred A] {a : L} (h : A a) (w : List L) :
    proj A (a :: w) = a :: proj A w := by simp [proj, h]

theorem proj_cons_neg (A : L → Prop) [DecidablePred A] {a : L} (h : ¬ A a) (w : List L) :
    proj A (a :: w) = proj A w := by simp [proj, h]

theorem proj_append (A : L → Prop) [DecidablePred A] (u v : List L) :
    proj A (u ++ v) = proj A u ++ proj A v := List.filter_append u v

theorem mem_proj (A : L → Prop) [DecidablePred A] {a : L} {w : List L} :
    a ∈ proj A w ↔ a ∈ w ∧ A a := by simp [proj]

/-- Projections of projections commute. -/
theorem proj_proj (A B : L → Prop) [DecidablePred A] [DecidablePred B] (w : List L) :
    proj B (proj A w) = proj A (proj B w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hA : A a <;> by_cases hB : B a <;>
      simp [proj_cons_pos, proj_cons_neg, hA, hB, ih]

theorem proj_of_all (A : L → Prop) [DecidablePred A] {w : List L} (h : ∀ a ∈ w, A a) :
    proj A w = w :=
  List.filter_eq_self.2 fun a ha => by simpa using h a ha

/-- **Merge theorem** (copied from A010 / B3-A10, reproved here on the current build).  Two words
over `A` and over `B` are the projections of one word iff they agree on shared occurrences. -/
theorem exists_merge_iff (A B : L → Prop) [DecidablePred A] [DecidablePred B] :
    ∀ (u v : List L), (∀ a ∈ u, A a) → (∀ b ∈ v, B b) →
      ((∃ w, proj A w = u ∧ proj B w = v) ↔ proj B u = proj A v)
  | u, v, hu, hv => by
    constructor
    · rintro ⟨w, rfl, rfl⟩; exact proj_proj A B w
    · intro h
      match u, v with
      | [], v =>
        refine ⟨v, ?_, proj_of_all B hv⟩
        have : proj A v = [] := by simpa using h.symm
        exact this
      | a :: u, [] =>
        refine ⟨a :: u, proj_of_all A hu, ?_⟩
        simpa using h
      | a :: u, b :: v =>
        by_cases hBa : B a
        · by_cases hAb : A b
          · rw [proj_cons_pos B hBa, proj_cons_pos A hAb] at h
            obtain ⟨rfl, h'⟩ := List.cons.inj h
            obtain ⟨w, hw1, hw2⟩ := (exists_merge_iff A B u v
              (fun x hx => hu x (List.mem_cons_of_mem _ hx))
              (fun x hx => hv x (List.mem_cons_of_mem _ hx))).2 h'
            exact ⟨a :: w, by rw [proj_cons_pos A (hu a List.mem_cons_self), hw1],
              by rw [proj_cons_pos B hBa, hw2]⟩
          · rw [proj_cons_neg A hAb] at h
            obtain ⟨w, hw1, hw2⟩ := (exists_merge_iff A B (a :: u) v hu
              (fun x hx => hv x (List.mem_cons_of_mem _ hx))).2 h
            exact ⟨b :: w, by rw [proj_cons_neg A hAb, hw1],
              by rw [proj_cons_pos B (hv b List.mem_cons_self), hw2]⟩
        · rw [proj_cons_neg B hBa] at h
          obtain ⟨w, hw1, hw2⟩ := (exists_merge_iff A B u (b :: v)
            (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hv).2 h
          exact ⟨a :: w, by rw [proj_cons_pos A (hu a List.mem_cons_self), hw1],
            by rw [proj_cons_neg B hBa, hw2]⟩
  termination_by u v => u.length + v.length

/-! ## New: shared projections, realization, cuts -/

theorem proj_congr (P Q : L → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a)
    (w : List L) : proj P w = proj Q w := by
  unfold proj
  exact List.filter_congr (fun a _ => by simp [h a])

theorem proj_proj_of_imp (P Q : L → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, P a → Q a) (w : List L) : proj P (proj Q w) = proj P w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hP : P a
    · rw [proj_cons_pos Q (hPQ a hP), proj_cons_pos P hP, proj_cons_pos P hP, ih]
    · by_cases hQ : Q a
      · rw [proj_cons_pos Q hQ, proj_cons_neg P hP, proj_cons_neg P hP, ih]
      · rw [proj_cons_neg Q hQ, proj_cons_neg P hP, ih]

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- Shared projection: the projection to `A ∩ B`. -/
def shared (w : List L) : List L := proj (fun a => A a ∧ B a) w

theorem proj_proj_eq_shared (w : List L) : proj B (proj A w) = shared A B w := by
  unfold shared
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hA : A a
    · by_cases hB : B a
      · rw [proj_cons_pos A hA, proj_cons_pos B hB,
          proj_cons_pos (fun c => A c ∧ B c) (show A a ∧ B a from ⟨hA, hB⟩), ih]
      · rw [proj_cons_pos A hA, proj_cons_neg B hB,
          proj_cons_neg (fun c => A c ∧ B c) (show ¬ (A a ∧ B a) from fun h => hB h.2), ih]
    · rw [proj_cons_neg A hA,
        proj_cons_neg (fun c => A c ∧ B c) (show ¬ (A a ∧ B a) from fun h => hA h.1), ih]

/-- For a word over `A`, the shared projection is the projection to `B`
(the form used by `Research.A010.Joint.consistent_cut_iff`). -/
theorem shared_eq_proj_right {x : List L} (hx : ∀ a ∈ x, A a) : shared A B x = proj B x := by
  rw [← proj_proj_eq_shared, proj_of_all A hx]

/-- For a word over `B`, the shared projection is the projection to `A`. -/
theorem shared_eq_proj_left {x : List L} (hx : ∀ b ∈ x, B b) : shared A B x = proj A x := by
  have e : shared A B x = shared B A x := proj_congr _ _ (fun a => and_comm) x
  rw [e, ← proj_proj_eq_shared B A, proj_of_all B hx]

theorem shared_proj_left (x : List L) : shared A B (proj A x) = shared A B x := by
  rw [shared_eq_proj_right A B (fun a ha => ((mem_proj A).1 ha).2), proj_proj_eq_shared]

theorem shared_proj_right (x : List L) : shared A B (proj B x) = shared A B x := by
  rw [shared_eq_proj_left A B (fun a ha => ((mem_proj B).1 ha).2), ← proj_proj,
    proj_proj_eq_shared]

/-- `w` is a joint word over `A ∪ B` realizing the local words `u` and `v`. -/
def Realizes (w u v : List L) : Prop :=
  (∀ a ∈ w, A a ∨ B a) ∧ proj A w = u ∧ proj B w = v

/-- A cut of `(u, v)`. -/
def IsCut (u v : List L) (c : ℕ × ℕ) : Prop := c.1 ≤ u.length ∧ c.2 ≤ v.length

/-- A consistent cut: a cut whose two prefixes have the same shared projection. -/
def ConsistentCut (u v : List L) (c : ℕ × ℕ) : Prop :=
  IsCut u v c ∧ shared A B (u.take c.1) = shared A B (v.take c.2)

/-- `w` passes through the cut `c`: some prefix of `w` projects to the two prefixes. -/
def PassesThrough (w u v : List L) (c : ℕ × ℕ) : Prop :=
  ∃ k ≤ w.length, proj A (w.take k) = u.take c.1 ∧ proj B (w.take k) = v.take c.2

/-- A joinable pair is realized by a joint word over `A ∪ B` (merge, then drop foreign letters). -/
theorem exists_realizes {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (h : proj B u = proj A v) : ∃ w, Realizes A B w u v := by
  obtain ⟨w, h1, h2⟩ := (exists_merge_iff A B u v hu hv).2 h
  refine ⟨proj (fun a => A a ∨ B a) w, ?_, ?_, ?_⟩
  · intro a ha
    exact ((mem_proj _).1 ha).2
  · rw [proj_proj_of_imp A _ (fun a h => Or.inl h), h1]
  · rw [proj_proj_of_imp B _ (fun a h => Or.inr h), h2]

end

/-- A nonempty finite family of pairwise comparable cuts has a top element. -/
theorem exists_top : ∀ (cs : List (ℕ × ℕ)), cs ≠ [] →
    (∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c) → ∃ m ∈ cs, ∀ c ∈ cs, c ≤ m
  | [], h, _ => absurd rfl h
  | [c], _, _ => ⟨c, by simp, by simp⟩
  | c :: d :: rest, _, hcomp => by
    obtain ⟨m, hm, hmax⟩ := exists_top (d :: rest) (by simp)
      (fun x hx y hy => hcomp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rcases hcomp c List.mem_cons_self m (List.mem_cons_of_mem _ hm) with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h, hmax x hx]
    · refine ⟨c, List.mem_cons_self, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [le_refl _, (hmax x hx).trans h]

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- Core of the realization theorem, in the `proj` form, without cut bounds. -/
theorem realize_core : ∀ (n : ℕ) (cs : List (ℕ × ℕ)) (u v : List L), cs.length ≤ n →
    (∀ a ∈ u, A a) → (∀ b ∈ v, B b) → proj B u = proj A v →
    (∀ c ∈ cs, proj B (u.take c.1) = proj A (v.take c.2)) →
    (∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c) →
    ∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, ∃ k ≤ w.length,
      proj A (w.take k) = u.take c.1 ∧ proj B (w.take k) = v.take c.2 := by
  intro n
  induction n with
  | zero =>
    intro cs u v hl hu hv hj _ _
    have : cs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    obtain ⟨w, hw⟩ := exists_realizes A B hu hv hj
    exact ⟨w, hw, by simp⟩
  | succ n ih =>
    intro cs u v hl hu hv hj hcons hcomp
    by_cases hcs : cs = []
    · subst hcs
      obtain ⟨w, hw⟩ := exists_realizes A B hu hv hj
      exact ⟨w, hw, by simp⟩
    obtain ⟨m, hm, hmax⟩ := exists_top cs hcs hcomp
    have hlen : (cs.erase m).length ≤ n := by
      rw [List.length_erase_of_mem hm]; omega
    have hm1 := hcons m hm
    obtain ⟨w₁, hw₁, hp₁⟩ := ih (cs.erase m) (u.take m.1) (v.take m.2) hlen
      (fun a ha => hu a (List.mem_of_mem_take ha)) (fun b hb => hv b (List.mem_of_mem_take hb)) hm1
      (fun c hc => by
        have hcm := Prod.le_def.1 (hmax c (List.mem_of_mem_erase hc))
        rw [List.take_take, List.take_take, min_eq_left hcm.1, min_eq_left hcm.2]
        exact hcons c (List.mem_of_mem_erase hc))
      (fun c hc d hd => hcomp c (List.mem_of_mem_erase hc) d (List.mem_of_mem_erase hd))
    have hd : proj B (u.drop m.1) = proj A (v.drop m.2) := by
      have e1 := congrArg (proj B) (List.take_append_drop m.1 u)
      have e2 := congrArg (proj A) (List.take_append_drop m.2 v)
      rw [proj_append] at e1 e2
      have e := e1.trans (hj.trans e2.symm)
      rw [hm1] at e
      exact List.append_cancel_left e
    obtain ⟨w₂, hw₂⟩ := exists_realizes A B (fun a ha => hu a (List.mem_of_mem_drop ha))
      (fun b hb => hv b (List.mem_of_mem_drop hb)) hd
    refine ⟨w₁ ++ w₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      exacts [hw₁.1 a h, hw₂.1 a h]
    · rw [proj_append, hw₁.2.1, hw₂.2.1, List.take_append_drop]
    · rw [proj_append, hw₁.2.2, hw₂.2.2, List.take_append_drop]
    · intro c hc
      have htk : (w₁ ++ w₂).take w₁.length = w₁ := by simp
      by_cases hcm : c = m
      · subst hcm
        exact ⟨w₁.length, by simp, by rw [htk, hw₁.2.1], by rw [htk, hw₁.2.2]⟩
      · obtain ⟨k, hk, h1, h2⟩ := hp₁ c ((List.mem_erase_of_ne hcm).2 hc)
        have hcm' := Prod.le_def.1 (hmax c hc)
        refine ⟨k, by simp; omega, ?_, ?_⟩
        · rw [List.take_append_of_le_length hk, h1, List.take_take, min_eq_left hcm'.1]
        · rw [List.take_append_of_le_length hk, h2, List.take_take, min_eq_left hcm'.2]

/-- **Realization of a chain of consistent cuts.**  If `(u, v)` is joinable and the finite family
`cs` of consistent cuts is pairwise comparable componentwise (in any list order), one joint word
realizing `(u, v)` passes through every cut of `cs`. -/
theorem realize_chain {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) (cs : List (ℕ × ℕ))
    (hc : ∀ c ∈ cs, ConsistentCut A B u v c) (hcomp : ∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c) :
    ∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, PassesThrough A B w u v c := by
  rw [shared_eq_proj_right A B hu, shared_eq_proj_left A B hv] at hj
  exact realize_core A B cs.length cs u v le_rfl hu hv hj
    (fun c h => by
      have := (hc c h).2
      rwa [shared_eq_proj_right A B (fun a ha => hu a (List.mem_of_mem_take ha)),
        shared_eq_proj_left A B (fun b hb => hv b (List.mem_of_mem_take hb))] at this)
    hcomp

/-- **Item 2 (n cuts), list form.**  A list of consistent cuts sorted by componentwise `≤`. -/
theorem realize_sorted {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) (cs : List (ℕ × ℕ))
    (hc : ∀ c ∈ cs, ConsistentCut A B u v c) (hs : cs.Pairwise (· ≤ ·)) :
    ∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, PassesThrough A B w u v c := by
  refine realize_chain A B hu hv hj cs hc ?_
  have hs' : cs.Pairwise (fun c d : ℕ × ℕ => c ≤ d ∨ d ≤ c) := hs.imp (fun h => Or.inl h)
  have : Std.Symm (fun c d : ℕ × ℕ => c ≤ d ∨ d ≤ c) := ⟨fun _ _ h => h.symm⟩
  intro c hc' d hd
  by_cases hcd : c = d
  · subst hcd; exact Or.inl le_rfl
  · exact hs'.forall hc' hd hcd

/-- **Item 1 (two ordered cuts).** -/
theorem realize_two_cuts {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) {c₁ c₂ : ℕ × ℕ}
    (h₁ : ConsistentCut A B u v c₁) (h₂ : ConsistentCut A B u v c₂) (h₁₂ : c₁ ≤ c₂) :
    ∃ w, Realizes A B w u v ∧ PassesThrough A B w u v c₁ ∧ PassesThrough A B w u v c₂ := by
  obtain ⟨w, hw, hp⟩ := realize_sorted A B hu hv hj [c₁, c₂]
    (by simp [h₁, h₂]) (by simp [h₁₂])
  exact ⟨w, hw, hp c₁ (by simp), hp c₂ (by simp)⟩

/-! ### Converse: what a single realizing word forces -/

theorem proj_take_prefix (P : L → Prop) [DecidablePred P] (w : List L) {k l : ℕ} (h : k ≤ l) :
    proj P (w.take k) <+: proj P (w.take l) := by
  have : w.take k = (w.take l).take k := by rw [List.take_take, min_eq_left h]
  rw [this]
  exact (List.take_prefix k _).filter _

/-- Every cut a word passes through is consistent (no realization hypothesis needed). -/
theorem consistent_of_passes {w u v : List L} {c : ℕ × ℕ} (hcut : IsCut u v c)
    (hp : PassesThrough A B w u v c) : ConsistentCut A B u v c := by
  obtain ⟨k, -, h1, h2⟩ := hp
  refine ⟨hcut, ?_⟩
  rw [← h1, ← h2, shared_proj_left, shared_proj_right]

/-- Any two cuts that one word passes through are componentwise comparable. -/
theorem comparable_of_passes {w u v : List L} {c d : ℕ × ℕ}
    (hc : IsCut u v c) (hd : IsCut u v d)
    (pc : PassesThrough A B w u v c) (pd : PassesThrough A B w u v d) : c ≤ d ∨ d ≤ c := by
  obtain ⟨k, -, hk1, hk2⟩ := pc
  obtain ⟨l, -, hl1, hl2⟩ := pd
  have key : ∀ (k l : ℕ) (c d : ℕ × ℕ), IsCut u v c → k ≤ l →
      proj A (w.take k) = u.take c.1 → proj B (w.take k) = v.take c.2 →
      proj A (w.take l) = u.take d.1 → proj B (w.take l) = v.take d.2 → c ≤ d := by
    intro k l c d hc hkl h1 h2 h3 h4
    have p1 := (proj_take_prefix A w hkl).length_le
    have p2 := (proj_take_prefix B w hkl).length_le
    rw [h1, h3, List.length_take_of_le hc.1] at p1
    rw [h2, h4, List.length_take_of_le hc.2] at p2
    simp only [List.length_take] at p1 p2
    exact Prod.le_def.2 ⟨le_trans p1 (min_le_left _ _), le_trans p2 (min_le_left _ _)⟩
  rcases le_total k l with h | h
  · exact Or.inl (key k l c d hc h hk1 hk2 hl1 hl2)
  · exact Or.inr (key l k d c hd h hl1 hl2 hk1 hk2)

/-- **Characterization.**  For a joinable pair and a finite family of cuts, one realizing joint
word passes through all of them iff each is consistent and they are pairwise comparable. -/
theorem exists_realizing_through_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) (cs : List (ℕ × ℕ)) (hcut : ∀ c ∈ cs, IsCut u v c) :
    (∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, PassesThrough A B w u v c) ↔
      (∀ c ∈ cs, ConsistentCut A B u v c) ∧ ∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c := by
  constructor
  · rintro ⟨w, -, hp⟩
    exact ⟨fun c h => consistent_of_passes A B (hcut c h) (hp c h),
      fun c h d h' => comparable_of_passes A B (hcut c h) (hcut d h') (hp c h) (hp d h')⟩
  · rintro ⟨hc, hcomp⟩
    exact realize_chain A B hu hv hj cs hc hcomp

/-- Single cut (compare `Research.A010.Joint.consistent_cut_iff`). -/
theorem realize_cut_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) {c : ℕ × ℕ} (hcut : IsCut u v c) :
    (∃ w, Realizes A B w u v ∧ PassesThrough A B w u v c) ↔ ConsistentCut A B u v c := by
  have := exists_realizing_through_iff A B hu hv hj [c] (by simp [hcut])
  simp only [List.mem_singleton, forall_eq] at this
  rw [this]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl le_rfl⟩⟩

/-! ### Item 3: possible joint return -/

/-- The pair of local states after the prefix `w.take k`, read through the local state sequences
`sA` (state of `A` after `u.take i`) and `sB` (state of `B` after `v.take j`). -/
def jointState {X Y : Type} (sA : ℕ → X) (sB : ℕ → Y) (w : List L) (k : ℕ) : X × Y :=
  (sA (proj A (w.take k)).length, sB (proj B (w.take k)).length)

/-- Over `A ∪ B`, two distinct prefixes of a joint word have distinct projection lengths. -/
theorem cut_ne_of_lt {w : List L} (hw : ∀ a ∈ w, A a ∨ B a) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hk : k₂ ≤ w.length) :
    ((proj A (w.take k₁)).length, (proj B (w.take k₁)).length) ≠
      ((proj A (w.take k₂)).length, (proj B (w.take k₂)).length) := by
  intro heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have ht : w.take k₂ = w.take k₁ ++ (w.drop k₁).take (k₂ - k₁) := by
    rw [← List.take_add]; congr 1; omega
  have hy : (w.drop k₁).take (k₂ - k₁) ≠ [] := by
    intro hy0
    have := congrArg List.length hy0
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  rw [ht, proj_append, List.length_append] at h1 h2
  have hA : proj A ((w.drop k₁).take (k₂ - k₁)) = [] := List.length_eq_zero_iff.1 (by omega)
  have hB : proj B ((w.drop k₁).take (k₂ - k₁)) = [] := List.length_eq_zero_iff.1 (by omega)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hy
  have haw : a ∈ w := List.mem_of_mem_drop (List.mem_of_mem_take ha)
  rcases hw a haw with h | h
  · have : a ∈ proj A ((w.drop k₁).take (k₂ - k₁)) := (mem_proj A).2 ⟨ha, h⟩
    rw [hA] at this; simp at this
  · have : a ∈ proj B ((w.drop k₁).take (k₂ - k₁)) := (mem_proj B).2 ⟨ha, h⟩
    rw [hB] at this; simp at this

/-- **Possible joint return.**  Some joint word realizing the joinable pair `(u, v)` has two
distinct prefixes with the same pair of local states iff there are two distinct, componentwise
ordered consistent cuts with equal `A`-state and equal `B`-state. -/
theorem joint_return_iff {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : shared A B u = shared A B v) (sA : ℕ → X) (sB : ℕ → Y) :
    (∃ w, Realizes A B w u v ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
        jointState A B sA sB w k₁ = jointState A B sA sB w k₂) ↔
      ∃ c₁ c₂ : ℕ × ℕ, c₁ ≤ c₂ ∧ c₁ ≠ c₂ ∧ ConsistentCut A B u v c₁ ∧
        ConsistentCut A B u v c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 := by
  constructor
  · rintro ⟨w, hw, k₁, k₂, hlt, hk, hst⟩
    let cut : ℕ → ℕ × ℕ := fun k => ((proj A (w.take k)).length, (proj B (w.take k)).length)
    have hpA : ∀ k, proj A (w.take k) <+: u := fun k => by
      rw [← hw.2.1]; exact (List.take_prefix k w).filter _
    have hpB : ∀ k, proj B (w.take k) <+: v := fun k => by
      rw [← hw.2.2]; exact (List.take_prefix k w).filter _
    have hcut : ∀ k, IsCut u v (cut k) := fun k => ⟨(hpA k).length_le, (hpB k).length_le⟩
    have hpass : ∀ k, k ≤ w.length → PassesThrough A B w u v (cut k) := fun k hk =>
      ⟨k, hk, List.prefix_iff_eq_take.1 (hpA k), List.prefix_iff_eq_take.1 (hpB k)⟩
    refine ⟨cut k₁, cut k₂, ?_, cut_ne_of_lt A B hw.1 hlt hk,
      consistent_of_passes A B (hcut k₁) (hpass k₁ (by omega)),
      consistent_of_passes A B (hcut k₂) (hpass k₂ hk), ?_, ?_⟩
    · exact Prod.le_def.2 ⟨(proj_take_prefix A w hlt.le).length_le,
        (proj_take_prefix B w hlt.le).length_le⟩
    · exact (Prod.mk.inj hst).1
    · exact (Prod.mk.inj hst).2
  · rintro ⟨c₁, c₂, h12, hne, h₁, h₂, eA, eB⟩
    obtain ⟨w, hw, ⟨k₁, hk₁, a1, b1⟩, ⟨k₂, hk₂, a2, b2⟩⟩ := realize_two_cuts A B hu hv hj h₁ h₂ h12
    have st : ∀ (k : ℕ) (c : ℕ × ℕ), IsCut u v c → proj A (w.take k) = u.take c.1 →
        proj B (w.take k) = v.take c.2 → jointState A B sA sB w k = (sA c.1, sB c.2) := by
      intro k c hc ha hb
      simp only [jointState, ha, hb, List.length_take_of_le hc.1, List.length_take_of_le hc.2]
    have s1 := st k₁ c₁ h₁.1 a1 b1
    have s2 := st k₂ c₂ h₂.1 a2 b2
    have hkne : k₁ ≠ k₂ := by
      rintro rfl
      apply hne
      have x1 := congrArg List.length (a1.symm.trans a2)
      have x2 := congrArg List.length (b1.symm.trans b2)
      rw [List.length_take_of_le h₁.1.1, List.length_take_of_le h₂.1.1] at x1
      rw [List.length_take_of_le h₁.1.2, List.length_take_of_le h₂.1.2] at x2
      exact Prod.ext x1 x2
    refine ⟨w, hw, ?_⟩
    rcases lt_or_gt_of_ne hkne with h | h
    · exact ⟨k₁, k₂, h, hk₂, by rw [s1, s2, eA, eB]⟩
    · exact ⟨k₂, k₁, h, hk₁, by rw [s1, s2, eA, eB]⟩

/-! ### Item 4: minimality of the necessary conditions -/

/-- Incomparable cuts need both words nonempty. -/
theorem incomparable_needs_letters {u v : List L} {c d : ℕ × ℕ} (hc : IsCut u v c)
    (hd : IsCut u v d) (h1 : ¬ c ≤ d) (h2 : ¬ d ≤ c) : 1 ≤ u.length ∧ 1 ≤ v.length := by
  rw [Prod.le_def] at h1 h2
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  omega

/-- An inconsistent cut needs a nonempty word. -/
theorem inconsistent_needs_letter {u v : List L} {c : ℕ × ℕ} (hc : IsCut u v c)
    (h : ¬ ConsistentCut A B u v c) : u ≠ [] ∨ v ≠ [] := by
  by_contra hh
  simp only [not_or, not_not] at hh
  obtain ⟨rfl, rfl⟩ := hh
  exact h ⟨hc, by simp⟩

end

namespace Witness

/-- `A` is `{true}`, `B` is `{false}`: no shared letters. -/
def A : Bool → Prop := fun b => b = true
def B : Bool → Prop := fun b => b = false
instance : DecidablePred A := fun b => inferInstanceAs (Decidable (b = true))
instance : DecidablePred B := fun b => inferInstanceAs (Decidable (b = false))

/-- **Unordered pair.**  With `u = [true]`, `v = [false]` and no shared letters, the cuts `(1,0)`
and `(0,1)` are each consistent and each passed through by some realizing word, but they are
incomparable and no single realizing word passes through both. -/
theorem incomparable :
    ConsistentCut A B [true] [false] (1, 0) ∧ ConsistentCut A B [true] [false] (0, 1) ∧
    ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1) ∧ ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) ∧
    (Realizes A B [true, false] [true] [false] ∧ PassesThrough A B [true, false] [true] [false] (1, 0)) ∧
    (Realizes A B [false, true] [true] [false] ∧ PassesThrough A B [false, true] [true] [false] (0, 1)) ∧
    ¬ ∃ w, Realizes A B w [true] [false] ∧ PassesThrough A B w [true] [false] (1, 0) ∧
      PassesThrough A B w [true] [false] (0, 1) := by
  have c1 : ConsistentCut A B [true] [false] (1, 0) := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩; decide
  have c2 : ConsistentCut A B [true] [false] (0, 1) := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩; decide
  have n1 : ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1) := by simp [Prod.le_def]
  have n2 : ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) := by simp [Prod.le_def]
  refine ⟨c1, c2, n1, n2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a _; cases a <;> simp [A, B]
    · decide
    · decide
  · exact ⟨1, by simp, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a _; cases a <;> simp [A, B]
    · decide
    · decide
  · exact ⟨1, by simp, by decide, by decide⟩
  · rintro ⟨w, -, p1, p2⟩
    rcases comparable_of_passes A B c1.1 c2.1 p1 p2 with h | h
    exacts [n1 h, n2 h]

/-- All letters shared. -/
def S : Bool → Prop := fun _ => True
instance : DecidablePred S := fun _ => isTrue trivial

/-- **Inconsistent cut.**  With every letter shared and `u = v = [true]`, the cut `(1,0)` is not
consistent, and no word (realizing or not) passes through it. -/
theorem inconsistent :
    ¬ ConsistentCut S S [true] [true] (1, 0) ∧
    ¬ ∃ w, PassesThrough S S w [true] [true] (1, 0) := by
  have h : ¬ ConsistentCut S S [true] [true] (1, 0) := by
    rintro ⟨-, h⟩; revert h; decide
  exact ⟨h, fun ⟨w, hp⟩ => h (consistent_of_passes S S ⟨by simp, by simp⟩ hp)⟩

/-! Hand-built example with a shared letter: alphabets `A = {0,1}`, `B = {1,2}` over `Fin 3`,
shared `{1}`; `u = [0,1,0]`, `v = [2,1,2]`; ordered consistent cuts `(1,1) ≤ (3,2)`, passed by
`[0,2,1,0,2]` at prefixes 2 and 4; the cut `(2,1)` is inconsistent. -/

def A3 : Fin 3 → Prop := fun a => a ≠ 2
def B3 : Fin 3 → Prop := fun a => a ≠ 0
instance : DecidablePred A3 := fun a => inferInstanceAs (Decidable (a ≠ 2))
instance : DecidablePred B3 := fun a => inferInstanceAs (Decidable (a ≠ 0))

theorem example_two_cuts :
    ConsistentCut A3 B3 [0, 1, 0] [2, 1, 2] (1, 1) ∧ ConsistentCut A3 B3 [0, 1, 0] [2, 1, 2] (3, 2) ∧
    proj A3 [0, 2, 1, 0, 2] = [0, 1, 0] ∧ proj B3 [0, 2, 1, 0, 2] = [2, 1, 2] ∧
    PassesThrough A3 B3 [0, 2, 1, 0, 2] [0, 1, 0] [2, 1, 2] (1, 1) ∧
    PassesThrough A3 B3 [0, 2, 1, 0, 2] [0, 1, 0] [2, 1, 2] (3, 2) ∧
    ¬ ConsistentCut A3 B3 [0, 1, 0] [2, 1, 2] (2, 1) := by
  refine ⟨⟨⟨by simp, by simp⟩, by decide⟩, ⟨⟨by simp, by simp⟩, by decide⟩, by decide, by decide,
    ⟨2, by simp, by decide, by decide⟩, ⟨4, by simp, by decide, by decide⟩, ?_⟩
  rintro ⟨-, h⟩; revert h; decide

end Witness

end Research.B048.OrderedCuts
