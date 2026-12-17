import Mathlib.Tactic

/-!
# A010 · When local returns make a return of the whole

Nothing here is adopted.  Untimed synchronous composition (Hoare CSP) of two labelled transition
systems `S` (alphabet `A`) and `T` (alphabet `B`); shared labels are those in both alphabets.

**Provenance.**  The first section (`LTS`, `Run`, `Run.nil_iff`, `Run.cons_iff`, `Run.single`,
`Run.append`, `run_append_iff`, `sync`, `proj`, `proj_nil`, `proj_cons_pos`, `proj_cons_neg`,
`run_sync_iff`, `proj_proj`, `proj_of_all`, `exists_merge_iff`, `joinable_iff`) is copied with
statements and proofs unchanged from Cascade-Development-Environment commit
`166b6d6fe010d55a2608a99d45c5cd3b2bdd877b`, files `COMMISSIONS/B3-A10/histories/Runs.lean` and
`COMMISSIONS/B3-A10/histories/Joint.lean` (built there on 1.0.0).  Only the namespace changed
(`CascadeResearch.Histories` → `Research.A010.Joint`); the `Cascade.*` imports and the `Field`
corollaries were dropped.  `joinable_iff` was copied too because the loop results use it.

**New results.**
1. `consistent_cut_iff`, `joint_occasion_iff`: a pair of local occasions (cut `a` of `u`, cut `b`
   of `v`) is a joint occasion iff the shared-event prefixes agree.
   `Witness1.each_returns_whole_never`: each component returns, the whole never does.
2. `joint_loop_iff`: local loops `p`, `q` give a joint loop projecting to `p^m`, `q^n` iff
   `(proj B p)^m = (proj A q)^n`.  `joint_loop_of_common_root`; witnesses
   `Witness2.once_no_twice_yes`, `Witness2.no_powers_distinct_letters`,
   `Witness2.no_powers_swapped`.
3. `pow_eq_pow_iff_comm`: for nonempty words, `(∃ m n ≥ 1, x^m = y^n) ↔ x ++ y = y ++ x`
   (both directions proved); `exists_joint_loop_iff_comm` combines it with 2.
4. `joint_loop_repeat`: a joint loop can be repeated any number of times (permitted repetition).
-/

set_option autoImplicit false

namespace Research.A010.Joint

/-! ## Copied unchanged from commit 166b6d6f (Runs.lean, Joint.lean) -/

/-- A labelled transition system: `step x a y` says that operation `a` can take present `x` to `y`. -/
structure LTS (X L : Type) where
  step : X → L → X → Prop

variable {X Y L : Type}

/-- A run from `x` along the word `w` ending at `z`. -/
inductive Run (S : LTS X L) : X → List L → X → Prop
  | nil (x : X) : Run S x [] x
  | cons {x y z : X} {a : L} {w : List L} : S.step x a y → Run S y w z → Run S x (a :: w) z

namespace Run
variable {S : LTS X L}

theorem nil_iff {x z : X} : Run S x [] z ↔ x = z := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Run.nil x

theorem cons_iff {x z : X} {a : L} {w : List L} :
    Run S x (a :: w) z ↔ ∃ y, S.step x a y ∧ Run S y w z := by
  constructor
  · intro h; cases h with
    | cons hs hr => exact ⟨_, hs, hr⟩
  · rintro ⟨y, hs, hr⟩; exact Run.cons hs hr

theorem single {x y : X} {a : L} (h : S.step x a y) : Run S x [a] y := Run.cons h (Run.nil y)

/-- Runs glue. -/
theorem append {x y z : X} {u v : List L} (h₁ : Run S x u y) (h₂ : Run S y v z) :
    Run S x (u ++ v) z := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => exact Run.cons hs (ih h₂)

end Run

/-- **Cut and glue at any position of the word.**  A run along `u ++ v` is exactly two runs meeting at
one present.  No premise is needed: an untimed word has no segment interior in which a cut could fall. -/
theorem run_append_iff {S : LTS X L} {x z : X} {u v : List L} :
    Run S x (u ++ v) z ↔ ∃ y, Run S x u y ∧ Run S y v z := by
  constructor
  · intro h
    induction u generalizing x with
    | nil => exact ⟨x, Run.nil x, by simpa using h⟩
    | cons a u ih =>
      obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
      obtain ⟨m, h₁, h₂⟩ := ih hr
      exact ⟨m, Run.cons hs h₁, h₂⟩
  · rintro ⟨y, h₁, h₂⟩; exact h₁.append h₂

/-- Synchronous composition over the alphabets `A` and `B`. -/
def sync (S : LTS X L) (T : LTS Y L) (A B : L → Prop) : LTS (X × Y) L where
  step p a q := (A a → S.step p.1 a q.1) ∧ (¬ A a → q.1 = p.1) ∧
    (B a → T.step p.2 a q.2) ∧ (¬ B a → q.2 = p.2)

/-- Projection of a word onto an alphabet. -/
def proj (A : L → Prop) [DecidablePred A] (w : List L) : List L := w.filter (fun a => decide (A a))

@[simp] theorem proj_nil (A : L → Prop) [DecidablePred A] : proj A ([] : List L) = [] := rfl

theorem proj_cons_pos (A : L → Prop) [DecidablePred A] {a : L} (h : A a) (w : List L) :
    proj A (a :: w) = a :: proj A w := by simp [proj, h]

theorem proj_cons_neg (A : L → Prop) [DecidablePred A] {a : L} (h : ¬ A a) (w : List L) :
    proj A (a :: w) = proj A w := by simp [proj, h]

/-- **The trace theorem of synchronous composition.** -/
theorem run_sync_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x x' : X} {y y' : Y} {w : List L} :
    Run (sync S T A B) (x, y) w (x', y') ↔ Run S x (proj A w) x' ∧ Run T y (proj B w) y' := by
  induction w generalizing x y with
  | nil => simp [Run.nil_iff, Prod.ext_iff]
  | cons a w ih =>
    rw [Run.cons_iff]
    by_cases hA : A a <;> by_cases hB : B a
    · rw [proj_cons_pos A hA, proj_cons_pos B hB, Run.cons_iff, Run.cons_iff]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨h1, -, h3, -⟩, hr⟩
        obtain ⟨r1, r2⟩ := ih.1 hr
        exact ⟨⟨x₁, h1 hA, r1⟩, ⟨y₁, h3 hB, r2⟩⟩
      · rintro ⟨⟨x₁, s1, r1⟩, ⟨y₁, s2, r2⟩⟩
        exact ⟨(x₁, y₁), ⟨fun _ => s1, fun h => absurd hA h, fun _ => s2, fun h => absurd hB h⟩,
          ih.2 ⟨r1, r2⟩⟩
    · rw [proj_cons_pos A hA, proj_cons_neg B hB, Run.cons_iff]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨h1, -, -, h4⟩, hr⟩
        have : y₁ = y := h4 hB
        subst this
        obtain ⟨r1, r2⟩ := ih.1 hr
        exact ⟨⟨x₁, h1 hA, r1⟩, r2⟩
      · rintro ⟨⟨x₁, s1, r1⟩, r2⟩
        exact ⟨(x₁, y), ⟨fun _ => s1, fun h => absurd hA h, fun h => absurd h hB, fun _ => rfl⟩,
          ih.2 ⟨r1, r2⟩⟩
    · rw [proj_cons_neg A hA, proj_cons_pos B hB, Run.cons_iff]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨-, h2, h3, -⟩, hr⟩
        have : x₁ = x := h2 hA
        subst this
        obtain ⟨r1, r2⟩ := ih.1 hr
        exact ⟨r1, ⟨y₁, h3 hB, r2⟩⟩
      · rintro ⟨r1, ⟨y₁, s2, r2⟩⟩
        exact ⟨(x, y₁), ⟨fun h => absurd h hA, fun _ => rfl, fun _ => s2, fun h => absurd hB h⟩,
          ih.2 ⟨r1, r2⟩⟩
    · rw [proj_cons_neg A hA, proj_cons_neg B hB]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨-, h2, -, h4⟩, hr⟩
        have e1 : x₁ = x := h2 hA
        have e2 : y₁ = y := h4 hB
        subst e1; subst e2
        exact ih.1 hr
      · intro h
        exact ⟨(x, y), ⟨fun h' => absurd h' hA, fun _ => rfl, fun h' => absurd h' hB, fun _ => rfl⟩,
          ih.2 h⟩

/-- Projections of projections commute. -/
theorem proj_proj (A B : L → Prop) [DecidablePred A] [DecidablePred B] (w : List L) :
    proj B (proj A w) = proj A (proj B w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hA : A a <;> by_cases hB : B a <;>
      simp [proj_cons_pos, proj_cons_neg, hA, hB, ih]

theorem proj_of_all (A : L → Prop) [DecidablePred A] {w : List L} (h : ∀ a ∈ w, A a) : proj A w = w :=
  List.filter_eq_self.2 fun a ha => by simpa using h a ha

/-- **Two separately described histories interleave into one joint word exactly when they agree on
the shared occurrences, in order.** -/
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

/-- **Joinability of separately realized histories.**  Component runs along `u` and `v` are the two
projections of one joint run exactly when the shared occurrences agree in order. -/
theorem joinable_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x x' : X} {y y' : Y} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (r₁ : Run S x u x') (r₂ : Run T y v y') :
    (∃ w, Run (sync S T A B) (x, y) w (x', y') ∧ proj A w = u ∧ proj B w = v) ↔
      proj B u = proj A v := by
  rw [← exists_merge_iff A B u v hu hv]
  constructor
  · rintro ⟨w, -, h1, h2⟩; exact ⟨w, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, (run_sync_iff S T A B).2 ⟨h1 ▸ r₁, h2 ▸ r₂⟩, h1, h2⟩

/-! ## New in A010 -/

theorem proj_append (A : L → Prop) [DecidablePred A] (u v : List L) :
    proj A (u ++ v) = proj A u ++ proj A v := List.filter_append u v

/-! ### 1. Consistent cuts -/

/-- **Consistent cut.**  Given component words `u` (over `A`) and `v` (over `B`) that agree on
shared events, the cut at position `a` of `u` and position `b` of `v` is a cut of some joint word
`w = w₁ ++ w₂` (with `w₁` projecting to the two prefixes and `w₂` to the two suffixes) iff the
shared-event prefixes agree.  No hypothesis `a ≤ u.length`, `b ≤ v.length` is needed. -/
theorem consistent_cut_iff (A B : L → Prop) [DecidablePred A] [DecidablePred B]
    {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) (h : proj B u = proj A v) (a b : ℕ) :
    (∃ w w₁ w₂, w = w₁ ++ w₂ ∧ proj A w = u ∧ proj B w = v ∧
        proj A w₁ = u.take a ∧ proj B w₁ = v.take b ∧
        proj A w₂ = u.drop a ∧ proj B w₂ = v.drop b) ↔
      proj B (u.take a) = proj A (v.take b) := by
  constructor
  · rintro ⟨w, w₁, w₂, -, -, -, h1, h2, -, -⟩
    rw [← h1, ← h2]; exact proj_proj A B w₁
  · intro hc
    have hd : proj B (u.drop a) = proj A (v.drop b) := by
      have e1 := congrArg (proj B) (List.take_append_drop a u)
      have e2 := congrArg (proj A) (List.take_append_drop b v)
      rw [proj_append] at e1 e2
      have e := e1.trans (h.trans e2.symm)
      rw [hc] at e
      exact List.append_cancel_left e
    obtain ⟨w₁, h11, h12⟩ := (exists_merge_iff A B (u.take a) (v.take b)
      (fun x hx => hu x (List.mem_of_mem_take hx))
      (fun x hx => hv x (List.mem_of_mem_take hx))).2 hc
    obtain ⟨w₂, h21, h22⟩ := (exists_merge_iff A B (u.drop a) (v.drop b)
      (fun x hx => hu x (List.mem_of_mem_drop hx))
      (fun x hx => hv x (List.mem_of_mem_drop hx))).2 hd
    refine ⟨w₁ ++ w₂, w₁, w₂, rfl, ?_, ?_, h11, h12, h21, h22⟩
    · rw [proj_append, h11, h21, List.take_append_drop]
    · rw [proj_append, h12, h22, List.take_append_drop]

/-- **A pair of local occasions is a joint occasion iff their shared-event prefixes agree** (run
form).  The component runs pass through `xa` after `u.take a` and `yb` after `v.take b`; a joint run
along a merge of `u` and `v` passes through `(xa, yb)` at the cut iff the shared prefixes agree. -/
theorem joint_occasion_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x xa x' : X} {y yb y' : Y} {u v : List L}
    (hu : ∀ c ∈ u, A c) (hv : ∀ c ∈ v, B c) (h : proj B u = proj A v) (a b : ℕ)
    (ru₁ : Run S x (u.take a) xa) (ru₂ : Run S xa (u.drop a) x')
    (rv₁ : Run T y (v.take b) yb) (rv₂ : Run T yb (v.drop b) y') :
    (∃ w₁ w₂, Run (sync S T A B) (x, y) w₁ (xa, yb) ∧ Run (sync S T A B) (xa, yb) w₂ (x', y') ∧
        proj A (w₁ ++ w₂) = u ∧ proj B (w₁ ++ w₂) = v ∧
        proj A w₁ = u.take a ∧ proj B w₁ = v.take b) ↔
      proj B (u.take a) = proj A (v.take b) := by
  rw [← consistent_cut_iff A B hu hv h a b]
  constructor
  · rintro ⟨w₁, w₂, r1, r2, hA, hB, h1, h2⟩
    have e1 := (run_sync_iff S T A B).1 r1
    have e2 := (run_sync_iff S T A B).1 r2
    refine ⟨w₁ ++ w₂, w₁, w₂, rfl, hA, hB, h1, h2, ?_, ?_⟩
    · have := hA; rw [proj_append, h1] at this
      exact List.append_cancel_left (this.trans (List.take_append_drop a u).symm)
    · have := hB; rw [proj_append, h2] at this
      exact List.append_cancel_left (this.trans (List.take_append_drop b v).symm)
  · rintro ⟨w, w₁, w₂, rfl, hA, hB, h1, h2, h3, h4⟩
    refine ⟨w₁, w₂, (run_sync_iff S T A B).2 ⟨h1 ▸ ru₁, h2 ▸ rv₁⟩,
      (run_sync_iff S T A B).2 ⟨h3 ▸ ru₂, h4 ▸ rv₂⟩, hA, hB, h1, h2⟩

/-! Witness for 1: every label shared; each component returns, the whole never returns. -/
namespace Witness1

/-- Every label is shared. -/
def all : Bool → Prop := fun _ => True

instance : DecidablePred all := fun _ => isTrue trivial

/-- `S`: `0 -false-> 1 -true-> 1`: it returns between cuts 1 and 2. -/
def S : LTS (Fin 2) Bool := ⟨fun x a y => (x = 0 ∧ a = false ∧ y = 1) ∨ (x = 1 ∧ a = true ∧ y = 1)⟩

/-- `T`: `0 -false-> 0 -true-> 1`: it returns between cuts 0 and 1. -/
def T : LTS (Fin 2) Bool := ⟨fun x a y => (x = 0 ∧ a = false ∧ y = 0) ∨ (x = 0 ∧ a = true ∧ y = 1)⟩

theorem proj_all (w : List Bool) : proj all w = w := proj_of_all all (fun _ _ => trivial)

theorem S_run0 {p : Fin 2} (h : Run S 0 [] p) : p = 0 := (Run.nil_iff.1 h).symm

theorem S_run1 {p : Fin 2} (h : Run S 0 [false] p) : p = 1 := by
  obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
  rw [Run.nil_iff] at hr; subst hr
  rcases hs with ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact h
  · exact absurd h (by decide)

theorem S_run2 {p : Fin 2} (h : Run S 0 [false, true] p) : p = 1 := by
  obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
  have hy : y = 1 := by
    rcases hs with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · exact h
    · exact absurd h (by decide)
  subst hy
  obtain ⟨z, hs', hr'⟩ := Run.cons_iff.1 hr
  rw [Run.nil_iff] at hr'; subst hr'
  rcases hs' with ⟨-, h, -⟩ | ⟨-, -, h⟩
  · exact absurd h (by decide)
  · exact h

theorem T_run0 {p : Fin 2} (h : Run T 0 [] p) : p = 0 := (Run.nil_iff.1 h).symm

theorem T_run1 {p : Fin 2} (h : Run T 0 [false] p) : p = 0 := by
  obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
  rw [Run.nil_iff] at hr; subst hr
  rcases hs with ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact h
  · exact absurd h (by decide)

theorem T_run2 {p : Fin 2} (h : Run T 0 [false, true] p) : p = 1 := by
  obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
  have hy : y = 0 := by
    rcases hs with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd h (by decide)
  subst hy
  obtain ⟨z, hs', hr'⟩ := Run.cons_iff.1 hr
  rw [Run.nil_iff] at hr'; subst hr'
  rcases hs' with ⟨-, h, -⟩ | ⟨-, -, h⟩
  · exact absurd h (by decide)
  · exact h

/-- **Each part returns; the whole never does.**  Along the common history `[false, true]`, `S` is at
`1` after cuts 1 and 2, and `T` is at `0` after cuts 0 and 1.  A cut pair `(a, b)` is consistent iff
`a = b` (all labels shared).  Every joint word with these projections (there is exactly one) visits
no joint present twice at two distinct prefix positions. -/
theorem each_returns_whole_never :
    (Run S 0 ([false, true].take 1) 1 ∧ Run S 0 ([false, true].take 2) 1) ∧
    (Run T 0 ([false, true].take 0) 0 ∧ Run T 0 ([false, true].take 1) 0) ∧
    (∀ a b : ℕ, a ≤ 2 → b ≤ 2 →
      (proj all ([false, true].take a) = proj all ([false, true].take b) ↔ a = b)) ∧
    ∀ w : List Bool, proj all w = [false, true] → proj all w = [false, true] →
      ∀ i j : ℕ, i < j → j ≤ w.length → ∀ p : Fin 2 × Fin 2,
        Run (sync S T all all) (0, 0) (w.take i) p →
        ¬ Run (sync S T all all) (0, 0) (w.take j) p := by
  refine ⟨⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩),
      Run.cons (Or.inl ⟨rfl, rfl, rfl⟩) (Run.single (Or.inr ⟨rfl, rfl, rfl⟩))⟩,
    ⟨Run.nil _, Run.single (Or.inl ⟨rfl, rfl, rfl⟩)⟩, ?_, ?_⟩
  · intro a b ha hb
    rw [proj_all, proj_all]
    interval_cases a <;> interval_cases b <;> decide
  · intro w hw _ i j hij hj p h1 h2
    rw [proj_all] at hw
    subst hw
    obtain ⟨p1, p2⟩ := p
    rw [run_sync_iff, proj_all] at h1 h2
    simp only [List.length_cons, List.length_nil] at hj
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ((S_run0 h1.1).symm.trans (S_run1 h2.1)) (by decide)
    · exact absurd ((S_run0 h1.1).symm.trans (S_run2 h2.1)) (by decide)
    · exact absurd ((T_run1 h1.2).symm.trans (T_run2 h2.2)) (by decide)

end Witness1

/-! ### 2. Joint loops -/

/-- The `m`-th power of a word. -/
def lpow (p : List L) (m : ℕ) : List L := (List.replicate m p).flatten

@[simp] theorem lpow_zero (p : List L) : lpow p 0 = [] := rfl

theorem lpow_succ (p : List L) (m : ℕ) : lpow p (m + 1) = p ++ lpow p m := by
  simp [lpow, List.replicate_succ]

theorem lpow_succ' (p : List L) (m : ℕ) : lpow p (m + 1) = lpow p m ++ p := by
  induction m with
  | zero => simp [lpow_succ]
  | succ m ih => rw [lpow_succ p (m + 1), ih, ← List.append_assoc, ← lpow_succ, ih]

theorem lpow_add (p : List L) (m n : ℕ) : lpow p (m + n) = lpow p m ++ lpow p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, lpow_succ, lpow_succ, ih, List.append_assoc]

theorem lpow_mul (p : List L) (m n : ℕ) : lpow p (m * n) = lpow (lpow p m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, lpow_add, ih, lpow_succ']

theorem length_lpow (p : List L) (m : ℕ) : (lpow p m).length = m * p.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [lpow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_of_mem_lpow {p : List L} {m : ℕ} {a : L} (h : a ∈ lpow p m) : a ∈ p := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [lpow_succ, List.mem_append] at h
    exact h.elim id ih

theorem proj_lpow (A : L → Prop) [DecidablePred A] (p : List L) (m : ℕ) :
    proj A (lpow p m) = lpow (proj A p) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lpow_succ, lpow_succ, proj_append, ih]

theorem Run.lpow {S : LTS X L} {x : X} {p : List L} (h : Run S x p x) (m : ℕ) :
    Run S x (lpow p m) x := by
  induction m with
  | zero => exact Run.nil x
  | succ m ih => rw [lpow_succ]; exact h.append ih

/-- **Joint loop.**  Local loops `p` at `x` (over `A`) and `q` at `y` (over `B`) yield a joint loop
at `(x, y)` whose projections are `p^m` and `q^n` iff `(proj B p)^m = (proj A q)^n`.  Holds for all
`m n` (the target's `m, n ≥ 1` is not needed; `m = n = 0` gives the empty loop). -/
theorem joint_loop_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x : X} {y : Y} {p q : List L} (hp : ∀ a ∈ p, A a) (hq : ∀ b ∈ q, B b)
    (rp : Run S x p x) (rq : Run T y q y) (m n : ℕ) :
    (∃ w, Run (sync S T A B) (x, y) w (x, y) ∧ proj A w = lpow p m ∧ proj B w = lpow q n) ↔
      lpow (proj B p) m = lpow (proj A q) n := by
  rw [← proj_lpow, ← proj_lpow]
  exact joinable_iff S T A B (fun a ha => hp a (mem_of_mem_lpow ha))
    (fun b hb => hq b (mem_of_mem_lpow hb)) (rp.lpow m) (rq.lpow n)

/-- **Common root.**  If the shared projections are powers `t^a` and `t^b` of one word, the loops
join after `b` turns of `p` and `a` turns of `q`. -/
theorem joint_loop_of_common_root (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x : X} {y : Y} {p q t : List L} (hp : ∀ c ∈ p, A c) (hq : ∀ c ∈ q, B c)
    (rp : Run S x p x) (rq : Run T y q y) {a b : ℕ}
    (ha : proj B p = lpow t a) (hb : proj A q = lpow t b) :
    ∃ w, Run (sync S T A B) (x, y) w (x, y) ∧ proj A w = lpow p b ∧ proj B w = lpow q a :=
  (joint_loop_iff S T A B hp hq rp rq b a).2 (by
    rw [ha, hb, ← lpow_mul, ← lpow_mul, Nat.mul_comm])

/-! ### 3. Equal powers iff commuting words (Lyndon–Schützenberger, the part needed here) -/

theorem lpow_append_comm {x y : List L} (h : x ++ y = y ++ x) (k : ℕ) :
    lpow x k ++ y = y ++ lpow x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lpow_succ, List.append_assoc, ih, ← List.append_assoc, h, List.append_assoc]

theorem lpow_comm_lpow {x y : List L} (h : x ++ y = y ++ x) (k l : ℕ) :
    lpow x k ++ lpow y l = lpow y l ++ lpow x k :=
  (lpow_append_comm (lpow_append_comm h k).symm l).symm

theorem eq_of_append_comm_of_length_eq {P Q : List L} (h : P ++ Q = Q ++ P)
    (hl : P.length = Q.length) : P = Q := by
  have := congrArg (List.take P.length) h
  rwa [List.take_left' rfl, List.take_left' hl.symm] at this

/-- Commuting words have equal powers: `x^|y| = y^|x|`. -/
theorem lpow_eq_of_comm {x y : List L} (h : x ++ y = y ++ x) :
    lpow x y.length = lpow y x.length :=
  eq_of_append_comm_of_length_eq (lpow_comm_lpow h _ _)
    (by rw [length_lpow, length_lpow, Nat.mul_comm])

/-- **Equal positive powers force commutation.**  With `z = x^m = y^n` and `Z = z z`, both `xy` and
`yx` are the prefix of `Z` of length `|x| + |y|`. -/
theorem comm_of_lpow_eq {x y : List L} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : lpow x m = lpow y n) : x ++ y = y ++ x := by
  set z := lpow x m with hzdef
  have xz : x ++ z = z ++ x := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hzdef, ← lpow_succ, ← lpow_succ']
  have yz : y ++ z = z ++ y := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [h, ← lpow_succ, ← lpow_succ']
  have xZ : x ++ (z ++ z) = (z ++ z) ++ x := by
    rw [← List.append_assoc, xz, List.append_assoc, xz, List.append_assoc]
  have yZ : y ++ (z ++ z) = (z ++ z) ++ y := by
    rw [← List.append_assoc, yz, List.append_assoc, yz, List.append_assoc]
  have hx : x.length ≤ z.length := by
    rw [hzdef, length_lpow]; exact Nat.le_mul_of_pos_left _ hm
  have hy : y.length ≤ z.length := by
    rw [h, length_lpow]; exact Nat.le_mul_of_pos_left _ hn
  have key : ∀ u v : List L, u ++ (z ++ z) = (z ++ z) ++ u → v ++ (z ++ z) = (z ++ z) ++ v →
      u.length ≤ z.length → v.length ≤ z.length →
      u ++ v = List.take (u.length + v.length) (z ++ z) := by
    intro u v hu hv hul hvl
    have e : (u ++ v) ++ (z ++ z) = (z ++ z) ++ (u ++ v) := by
      rw [List.append_assoc, hv, ← List.append_assoc, hu, List.append_assoc]
    have := congrArg (List.take (u.length + v.length)) e
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at this
    exact this
  rw [key x y xZ yZ hx hy, key y x yZ xZ hy hx, Nat.add_comm]

/-- **Equal positive powers iff commuting** (for nonempty words). -/
theorem pow_eq_pow_iff_comm {x y : List L} (hx : x ≠ []) (hy : y ≠ []) :
    (∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ lpow x m = lpow y n) ↔ x ++ y = y ++ x := by
  constructor
  · rintro ⟨m, n, hm, hn, h⟩; exact comm_of_lpow_eq hm hn h
  · intro h
    exact ⟨y.length, x.length, List.length_pos_iff.2 hy, List.length_pos_iff.2 hx,
      lpow_eq_of_comm h⟩

/-- **Some positive powers of the local loops join iff their shared projections commute.** -/
theorem exists_joint_loop_iff_comm (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x : X} {y : Y} {p q : List L} (hp : ∀ a ∈ p, A a) (hq : ∀ b ∈ q, B b)
    (rp : Run S x p x) (rq : Run T y q y) (hp' : proj B p ≠ []) (hq' : proj A q ≠ []) :
    (∃ m n, 1 ≤ m ∧ 1 ≤ n ∧
        ∃ w, Run (sync S T A B) (x, y) w (x, y) ∧ proj A w = lpow p m ∧ proj B w = lpow q n) ↔
      proj B p ++ proj A q = proj A q ++ proj B p := by
  rw [← pow_eq_pow_iff_comm hp' hq']
  constructor
  · rintro ⟨m, n, hm, hn, hw⟩
    exact ⟨m, n, hm, hn, (joint_loop_iff S T A B hp hq rp rq m n).1 hw⟩
  · rintro ⟨m, n, hm, hn, he⟩
    exact ⟨m, n, hm, hn, (joint_loop_iff S T A B hp hq rp rq m n).2 he⟩

namespace Witness2

/-- A one-present system that permits every step. -/
def U : LTS Unit (Fin 3) := ⟨fun _ _ _ => True⟩

theorem run_U (w : List (Fin 3)) : Run U () w () := by
  induction w with
  | nil => exact Run.nil _
  | cons a w ih => exact Run.cons trivial ih

/-- Labels: `0` shared `s`, `1` private to `S`, `2` private to `T`. -/
def A : Fin 3 → Prop := fun a => a ≠ 2
def B : Fin 3 → Prop := fun a => a ≠ 1
instance : DecidablePred A := fun a => inferInstanceAs (Decidable (a ≠ 2))
instance : DecidablePred B := fun a => inferInstanceAs (Decidable (a ≠ 1))

/-- **One turn each does not join; two turns of `p` with one of `q` does.**  `p = [1, 0]` (one `s`),
`q = [0, 2, 0]` (two `s`). -/
theorem once_no_twice_yes :
    ¬ (∃ w, Run (sync U U A B) ((), ()) w ((), ()) ∧
        proj A w = lpow [1, 0] 1 ∧ proj B w = lpow [0, 2, 0] 1) ∧
      ∃ w, Run (sync U U A B) ((), ()) w ((), ()) ∧
        proj A w = lpow [1, 0] 2 ∧ proj B w = lpow [0, 2, 0] 1 := by
  have hp : ∀ a ∈ ([1, 0] : List (Fin 3)), A a := by decide
  have hq : ∀ b ∈ ([0, 2, 0] : List (Fin 3)), B b := by decide
  refine ⟨?_, ?_⟩
  · rw [joint_loop_iff U U A B hp hq (run_U _) (run_U _)]; decide
  · rw [joint_loop_iff U U A B hp hq (run_U _) (run_U _)]; decide

/-- **No powers join when the shared projections are distinct letters** (`[s]` against `[r]`). -/
theorem no_powers_distinct_letters (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ ∃ w, Run (sync U U (fun _ => True) (fun _ => True)) ((), ()) w ((), ()) ∧
        proj (fun _ => True) w = lpow [0] m ∧ proj (fun _ => True) w = lpow [1] n := by
  rw [joint_loop_iff U U _ _ (fun _ _ => trivial) (fun _ _ => trivial) (run_U _) (run_U _)]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [proj_of_all _ (fun _ _ => trivial), proj_of_all _ (fun _ _ => trivial), lpow_succ, lpow_succ]
  simp

/-- **No powers join when the shared projections are `[s, r]` and `[r, s]`** (they do not
commute), from `exists_joint_loop_iff_comm`. -/
theorem no_powers_swapped :
    ¬ ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧
      ∃ w, Run (sync U U (fun _ => True) (fun _ => True)) ((), ()) w ((), ()) ∧
        proj (fun _ => True) w = lpow [0, 1] m ∧ proj (fun _ => True) w = lpow [1, 0] n := by
  rw [exists_joint_loop_iff_comm U U _ _ (fun _ _ => trivial) (fun _ _ => trivial)
    (run_U _) (run_U _) (by decide) (by decide)]
  decide

end Witness2

/-! ### 4. Repeatability -/

/-- **A joint loop is repeatable (permitted repetition).**  If `w` is a joint loop at `(x, y)`
projecting to `p^m` and `q^n`, then `w^k` is a joint loop projecting to `p^(m*k)` and `q^(n*k)`.

This is *permission*, not compulsion: nothing forces the composite to take `w` again.  Forced
repetition (every continuation from `(x, y)` repeats `w`) needs determinism of the joint step
relation; it is not developed here (compare `periodic_of_return` in the source `Runs.lean`). -/
theorem joint_loop_repeat (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x : X} {y : Y} {w p q : List L} {m n : ℕ}
    (hw : Run (sync S T A B) (x, y) w (x, y)) (hA : proj A w = lpow p m)
    (hB : proj B w = lpow q n) (k : ℕ) :
    Run (sync S T A B) (x, y) (lpow w k) (x, y) ∧
      proj A (lpow w k) = lpow p (m * k) ∧ proj B (lpow w k) = lpow q (n * k) := by
  refine ⟨hw.lpow k, ?_, ?_⟩
  · rw [proj_lpow, hA, lpow_mul]
  · rw [proj_lpow, hB, lpow_mul]

end Research.A010.Joint
