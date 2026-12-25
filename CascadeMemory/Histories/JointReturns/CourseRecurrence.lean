import CascadeMemory.Histories.JointReturns.CertainState
import CascadeMemory.Inquiry.Wanted

/-!
# Recurring courses of joint states

A course is a sequence of joint states at successive prefixes of a joint word (`CourseAt`).  Every joint word has a
given course from a given cut exactly when a condition on the consistent cuts holds (`forall_courseAt_iff`).

If one fixed course is repeated in all joint words, it need not begin at two fixed cuts, even if every letter changes
the state of its parts: in `Examples.MovingRecurrence` a course of four states occurs twice in both joint words
(`course_recurs`), and not at two cuts common to them (`no_two_fixed_beginnings`).  For a single state it does if
every letter changes the state of its parts (`certainState_iff_identifiedReturn`); `shortCourse_fixed_beginnings`
states the same, under that hypothesis, for courses of two or three states.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

/-- From the prefix of length `k`, the joint states along `w` are `z 0, …, z m`. -/
def CourseAt {X Y L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B] (sA : ℕ → X) (sB : ℕ → Y)
    (w : List L) (m : ℕ) (z : ℕ → X × Y) (k : ℕ) : Prop :=
  k + m ≤ w.length ∧ ∀ i ≤ m, jointState A B sA sB w (k + i) = z i

section
variable {X Y L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- The number of letters of a joint word before the cut `c`: those of the second part, and those of the first part
that are not shared. -/
def lettersBefore (u : List L) (c : ℕ × ℕ) : ℕ := (proj (fun a => ¬ B a) (u.take c.1)).length + c.2

theorem lettersBefore_cutAt {w u v : List L} (hw : Realizes A B w u v) {k : ℕ} (hk : k ≤ w.length) :
    lettersBefore B u (cutAt A B w k) = k := by
  have key : ∀ x : List L, (∀ a ∈ x, A a ∨ B a) →
      (proj (fun a => ¬ B a) (proj A x)).length + (proj B x).length = x.length := by
    intro x hx
    rw [proj_proj_of_imp (fun a => ¬ B a) A fun a ha hb => (hx a ha).resolve_right hb]
    induction x with
    | nil => rfl
    | cons a x ih =>
      have ih := ih fun a ha => hx a (List.mem_cons_of_mem _ ha)
      by_cases hB : B a
      · rw [proj_cons_neg (fun a => ¬ B a) (not_not.2 hB), proj_cons_pos B hB]
        simp only [List.length_cons]; omega
      · rw [proj_cons_pos (fun a => ¬ B a) hB, proj_cons_neg B hB]
        simp only [List.length_cons]; omega
  have := key (w.take k) fun a ha => hw.1 a (List.mem_of_mem_take ha)
  rwa [List.length_take_of_le hk, proj_take_eq_A A B hw k] at this

theorem forall_courseAt_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) (m : ℕ)
    (z : ℕ → X × Y) {c : ℕ × ℕ} (hc : IsCut u v c) :
    (∀ w, Realizes A B w u v → ∃ k, cutAt A B w k = c ∧ CourseAt A B sA sB w m z k) ↔
      Unavoidable A B u v c ∧ lettersBefore B u c + m ≤ lettersBefore B u (u.length, v.length) ∧
        ∀ d, ConsistentCut A B u v d → c ≤ d → ∀ i ≤ m, lettersBefore B u d = lettersBefore B u c + i →
          (sA d.1, sB d.2) = z i := by
  constructor
  · intro h
    have hun : Unavoidable A B u v c := ⟨hc, fun w hw => by
      obtain ⟨k, rfl, hk, -⟩ := h w hw
      exact passes_cutAt A B hw (by omega)⟩
    refine ⟨hun, ?_, fun d hd hcd i hi e => ?_⟩
    · obtain ⟨w, hw, -⟩ := realize_chain A B hu hv hj [] (by simp) (by simp)
      obtain ⟨k, rfl, hk, -⟩ := h w hw
      rwa [← cutAt_length A B hw, lettersBefore_cutAt A B hw (by omega), lettersBefore_cutAt A B hw le_rfl]
    · obtain ⟨w, hw, hp⟩ := (realize_cut_iff A B hu hv hj hd.1).2 hd
      obtain ⟨l, hl, rfl⟩ := cutAt_eq_of_passes A B hd.1 hp
      obtain ⟨k, rfl, hk, hz⟩ := h w hw
      rw [lettersBefore_cutAt A B hw hl, lettersBefore_cutAt A B hw (by omega)] at e
      subst e
      exact hz i hi
  · rintro ⟨hun, hm, hz⟩ w hw
    obtain ⟨k, hk, rfl⟩ := cutAt_eq_of_passes A B hc (hun.2 w hw)
    rw [← cutAt_length A B hw, lettersBefore_cutAt A B hw hk, lettersBefore_cutAt A B hw le_rfl] at hm
    refine ⟨k, rfl, hm, fun i hi => hz (cutAt A B w (k + i)) ?_ ?_ i hi ?_⟩
    · exact consistent_of_passes A B (isCut_cutAt A B hw _) (passes_cutAt A B hw (by omega))
    · exact ⟨(proj_take_prefix A w (by omega)).length_le, (proj_take_prefix B w (by omega)).length_le⟩
    · rw [lettersBefore_cutAt A B hw (by omega), lettersBefore_cutAt A B hw hk]

end

def shortCourse_fixed_beginnings : Cascade.Wanted := ⟨∀ {X Y L : Type} (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {u v : List L} (sA : ℕ → X) (sB : ℕ → Y) (m : ℕ) (z : ℕ → X × Y), 1 ≤ m → m ≤ 2 →
    (∀ a ∈ u, A a) → (∀ b ∈ v, B b) → proj B u = proj A v →
    (∀ i < u.length, sA i ≠ sA (i + 1)) → (∀ j < v.length, sB j ≠ sB (j + 1)) →
    (∀ w, Realizes A B w u v → ∃ k₁ k₂, k₁ < k₂ ∧ CourseAt A B sA sB w m z k₁ ∧ CourseAt A B sA sB w m z k₂) →
    ∃ c₁ c₂ : ℕ × ℕ, c₁ ≠ c₂ ∧ ∀ w, Realizes A B w u v → ∃ k₁ k₂, cutAt A B w k₁ = c₁ ∧ cutAt A B w k₂ = c₂ ∧
      CourseAt A B sA sB w m z k₁ ∧ CourseAt A B sA sB w m z k₂⟩

/-! Letter `0` is shared, `1` belongs to the first part and `2` to the second.  Each letter flips the state of its
parts.  The two joint words differ in the order of the last `1` and the `2`. -/

namespace Examples.MovingRecurrence

/-- The letters of the first part. -/
def A : Fin 3 → Prop := fun a => a ≠ 2

/-- The letters of the second part. -/
def B : Fin 3 → Prop := fun a => a ≠ 1

instance : DecidablePred A := fun a => inferInstanceAs (Decidable (a ≠ 2))
instance : DecidablePred B := fun a => inferInstanceAs (Decidable (a ≠ 1))

/-- The word of the first part. -/
def u : List (Fin 3) := [1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- The word of the second part. -/
def v : List (Fin 3) := [0, 0, 0, 2, 0]

/-- The state of a part after `n` of its letters. -/
def flips (n : ℕ) : Bool := n % 2 == 1

/-- The course `(0,0), (1,0), (0,1), (1,1)`. -/
def z (i : ℕ) : Bool × Bool := (i % 2 == 1, 2 ≤ i)

instance (w : List (Fin 3)) (m k : ℕ) : Decidable (CourseAt A B flips flips w m z k) :=
  inferInstanceAs (Decidable (_ ∧ ∀ i ≤ m, _))

theorem realizes_iff (w : List (Fin 3)) :
    Realizes A B w u v ↔ w = [1, 0, 1, 0, 1, 0, 1, 2, 0, 1] ∨ w = [1, 0, 1, 0, 1, 0, 2, 1, 0, 1] := by
  constructor
  · rw [realizes_iff_mem_merges]
    revert w
    decide +kernel
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩

theorem flips_ne (n : ℕ) : flips n ≠ flips (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [flips, Nat.add_mod, h]

theorem course_recurs (w : List (Fin 3)) (hw : Realizes A B w u v) :
    ∃ k₁ k₂, k₁ < k₂ ∧ CourseAt A B flips flips w 3 z k₁ ∧ CourseAt A B flips flips w 3 z k₂ := by
  rcases (realizes_iff w).1 hw with rfl | rfl
  exacts [⟨0, 4, by decide, by decide, by decide⟩, ⟨0, 7, by decide, by decide, by decide⟩]

theorem no_two_fixed_beginnings : ¬ ∃ c₁ c₂ : ℕ × ℕ, c₁ ≠ c₂ ∧ ∀ w, Realizes A B w u v → ∃ k₁ k₂,
    cutAt A B w k₁ = c₁ ∧ cutAt A B w k₂ = c₂ ∧ CourseAt A B flips flips w 3 z k₁ ∧
      CourseAt A B flips flips w 3 z k₂ := by
  rintro ⟨c₁, c₂, hne, h⟩
  have h1 : ∀ k < 8, CourseAt A B flips flips [1, 0, 1, 0, 1, 0, 1, 2, 0, 1] 3 z k →
    cutAt A B [1, 0, 1, 0, 1, 0, 1, 2, 0, 1] k = (0, 0) ∨
      cutAt A B [1, 0, 1, 0, 1, 0, 1, 2, 0, 1] k = (4, 2) := by decide +kernel
  have h2 : ∀ k < 8, CourseAt A B flips flips [1, 0, 1, 0, 1, 0, 2, 1, 0, 1] 3 z k →
    cutAt A B [1, 0, 1, 0, 1, 0, 2, 1, 0, 1] k = (0, 0) ∨
      cutAt A B [1, 0, 1, 0, 1, 0, 2, 1, 0, 1] k = (6, 4) := by decide +kernel
  have only : ∀ c : ℕ × ℕ, c = (0, 0) ∨ c = (4, 2) → c = (0, 0) ∨ c = (6, 4) → c = (0, 0) := by
    rintro _ (rfl | rfl) <;> simp
  obtain ⟨a, b, ea, eb, ca, cb⟩ := h _ ((realizes_iff _).2 (Or.inl rfl))
  obtain ⟨a', b', ea', eb', ca', cb'⟩ := h _ ((realizes_iff _).2 (Or.inr rfl))
  have lt : ∀ {w : List (Fin 3)} {k}, w.length = 10 → CourseAt A B flips flips w 3 z k → k < 8 :=
    fun hl h => by have := h.1; omega
  exact hne ((only _ (ea ▸ h1 a (lt rfl ca) ca) (ea' ▸ h2 a' (lt rfl ca') ca')).trans
    (only _ (eb ▸ h1 b (lt rfl cb) cb) (eb' ▸ h2 b' (lt rfl cb') cb')).symm)

end Examples.MovingRecurrence

end Cascade.Histories.JointReturns.UnavoidableCuts
