import CascadeMemory.Dynamics.Runs.Returns
import Cascade.Family


/-!
# Joint histories and shared occurrences

System `S` takes part in the labels satisfying `A`, system `T` in those satisfying `B`; a label in both alphabets is a
**shared occurrence** that both perform together, and a label in only one leaves the other where it is (`sync`).
For words over the two alphabets this is the synchronous parallel composition of Hoare's *Communicating Sequential
Processes* (1985, ch. 2).

* `run_sync_iff`: a joint run along `w` is exactly a pair of component runs along the two projections of `w`
  (Hoare's trace law, for words whose labels all lie in `A` or `B`).
* `exists_merge_iff`, `joinable_iff`: component histories `u` over `A` and `v` over `B` come from one joint history
  exactly when `u` projected to `B` equals `v` projected to `A`.  Agreement of the endpoints and of an interface key at
  every stage does not give this (`Swap.endpoints_agree_no_joint`).
* `Swap.marginals_lose_correlation`: the pairs of component histories of the joint histories can be a strict subset of
  the product of the two component fields.
* `postObs`, `Examples.HiddenSteps.hidden_steps_grow`: when only some occurrences are recorded, a deterministic system
  entered from a known beginning can have several possible presents.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns

open Cascade.Answer
open Dynamics.Bisimulation (LTS)

variable {X Y : Type} {L : Type*}

/-- Synchronous composition over the alphabets `A` and `B`.  A label in neither alphabet is a step at which both parts
stand still, so it can be inserted anywhere in a word. -/
def sync (S : LTS X L) (T : LTS Y L) (A B : L → Prop) : LTS (X × Y) L where
  step a p q := (A a → S.step a p.1 q.1) ∧ (¬ A a → q.1 = p.1) ∧
    (B a → T.step a p.2 q.2) ∧ (¬ B a → q.2 = p.2)

/-- Projection of a word onto an alphabet. -/
def proj (A : L → Prop) [DecidablePred A] (w : List L) : List L := w.filter (fun a => decide (A a))

@[simp] theorem proj_nil (A : L → Prop) [DecidablePred A] : proj A ([] : List L) = [] := rfl

theorem proj_cons_pos (A : L → Prop) [DecidablePred A] {a : L} (h : A a) (w : List L) :
    proj A (a :: w) = a :: proj A w := by simp [proj, h]

theorem proj_cons_neg (A : L → Prop) [DecidablePred A] {a : L} (h : ¬ A a) (w : List L) :
    proj A (a :: w) = proj A w := by simp [proj, h]

theorem proj_append (A : L → Prop) [DecidablePred A] (u v : List L) :
    proj A (u ++ v) = proj A u ++ proj A v := List.filter_append u v

namespace OrderedCuts

theorem mem_proj (A : L → Prop) [DecidablePred A] {a : L} {w : List L} :
    a ∈ proj A w ↔ a ∈ w ∧ A a := by simp [proj]

theorem proj_congr (P Q : L → Prop) [DecidablePred P] [DecidablePred Q] {w : List L}
    (h : ∀ a ∈ w, P a ↔ Q a) : proj P w = proj Q w :=
  List.filter_congr fun a ha => by simp [h a ha]

theorem proj_proj_of_imp (P Q : L → Prop) [DecidablePred P] [DecidablePred Q] {w : List L}
    (hPQ : ∀ a ∈ w, P a → Q a) : proj P (proj Q w) = proj P w := by
  unfold proj
  rw [List.filter_filter]
  exact List.filter_congr fun a ha => by simpa using hPQ a ha

theorem proj_take_prefix (P : L → Prop) [DecidablePred P] (w : List L) {k l : ℕ} (h : k ≤ l) :
    proj P (w.take k) <+: proj P (w.take l) := by
  have : w.take k = (w.take l).take k := by rw [List.take_take, min_eq_left h]
  rw [this]
  exact (List.take_prefix k _).filter _

end OrderedCuts

theorem run_sync_iff {L : Type} (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x x' : X} {y y' : Y} {w : List L} :
    Dynamics.Runs.Run (sync S T A B) (x, y) w (x', y') ↔
      Dynamics.Runs.Run S x (proj A w) x' ∧ Dynamics.Runs.Run T y (proj B w) y' := by
  induction w generalizing x y with
  | nil => simp [Dynamics.Runs.Run.nil_iff, Prod.ext_iff]
  | cons a w ih =>
    rw [Dynamics.Runs.Run.cons_iff]
    by_cases hA : A a <;> by_cases hB : B a
    · rw [proj_cons_pos A hA, proj_cons_pos B hB, Dynamics.Runs.Run.cons_iff, Dynamics.Runs.Run.cons_iff]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨h1, -, h3, -⟩, hr⟩
        obtain ⟨r1, r2⟩ := ih.1 hr
        exact ⟨⟨x₁, h1 hA, r1⟩, ⟨y₁, h3 hB, r2⟩⟩
      · rintro ⟨⟨x₁, s1, r1⟩, ⟨y₁, s2, r2⟩⟩
        exact ⟨(x₁, y₁), ⟨fun _ => s1, fun h => absurd hA h, fun _ => s2, fun h => absurd hB h⟩,
          ih.2 ⟨r1, r2⟩⟩
    · rw [proj_cons_pos A hA, proj_cons_neg B hB, Dynamics.Runs.Run.cons_iff]
      constructor
      · rintro ⟨⟨x₁, y₁⟩, ⟨h1, -, -, h4⟩, hr⟩
        have : y₁ = y := h4 hB
        subst this
        obtain ⟨r1, r2⟩ := ih.1 hr
        exact ⟨⟨x₁, h1 hA, r1⟩, r2⟩
      · rintro ⟨⟨x₁, s1, r1⟩, r2⟩
        exact ⟨(x₁, y), ⟨fun _ => s1, fun h => absurd hA h, fun h => absurd h hB, fun _ => rfl⟩,
          ih.2 ⟨r1, r2⟩⟩
    · rw [proj_cons_neg A hA, proj_cons_pos B hB, Dynamics.Runs.Run.cons_iff]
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

theorem proj_proj (A B : L → Prop) [DecidablePred A] [DecidablePred B] (w : List L) :
    proj B (proj A w) = proj A (proj B w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hA : A a <;> by_cases hB : B a <;>
      simp [proj_cons_pos, proj_cons_neg, hA, hB, ih]

theorem proj_of_all (A : L → Prop) [DecidablePred A] {w : List L} (h : ∀ a ∈ w, A a) : proj A w = w :=
  List.filter_eq_self.2 fun a ha => by simpa using h a ha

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

theorem proj_eq_nil_iff (A : L → Prop) [DecidablePred A] {w : List L} :
    proj A w = [] ↔ ∀ a ∈ w, ¬ A a :=
  List.filter_eq_nil_iff.trans ⟨fun h a ha => by simpa using h a ha, fun h a ha => by simpa using h a ha⟩


theorem joinable_iff {L : Type} (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x x' : X} {y y' : Y} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (r₁ : Dynamics.Runs.Run S x u x') (r₂ : Dynamics.Runs.Run T y v y') :
    (∃ w, Dynamics.Runs.Run (sync S T A B) (x, y) w (x', y') ∧ proj A w = u ∧ proj B w = v) ↔
      proj B u = proj A v := by
  rw [← exists_merge_iff A B u v hu hv]
  constructor
  · rintro ⟨w, -, h1, h2⟩; exact ⟨w, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, (run_sync_iff S T A B).2 ⟨h1 ▸ r₁, h2 ▸ r₂⟩, h1, h2⟩


/-! ## Unrecorded occurrences and unknown beginnings -/

/-- The presents possible after an observed word `u`, from an unknown beginning in `A`, when only the
occurrences satisfying `Obs` are recorded. -/
def postObs {L : Type} (S : LTS X L) (Obs : L → Prop) [DecidablePred Obs] (A : Set X) (u : List L) : Set X :=
  {z | ∃ x ∈ A, ∃ w, proj Obs w = u ∧ Dynamics.Runs.Run S x w z}

theorem postObs_all {L : Type} (S : LTS X L) (A : Set X) (u : List L) :
    postObs S (fun _ => True) A u = Dynamics.Runs.post S A u := by
  ext z
  simp only [postObs, Dynamics.Runs.post, Set.mem_ofPred_eq, proj_of_all (fun _ => True) (fun _ _ => trivial)]
  constructor
  · rintro ⟨x, hx, w, rfl, hr⟩; exact ⟨x, hx, hr⟩
  · rintro ⟨x, hx, hr⟩; exact ⟨x, hx, u, rfl, hr⟩

namespace Examples.HiddenSteps

/-- A deterministic toggle: the unrecorded `tick` (`false`) flips the present, the recorded `look`
(`true`) keeps it. -/
def S : LTS Bool Bool := ⟨fun a x y => y = if a then x else !x⟩

theorem hidden_steps_grow : postObs S (fun a => a = true) {false} [] = Set.univ := by
  ext z
  simp only [postObs, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases z
  · exact ⟨[], rfl, Dynamics.Runs.Run.nil _⟩
  · exact ⟨[false], rfl, Dynamics.Runs.Run.single rfl⟩

end Examples.HiddenSteps

namespace Examples.Swap

/-! Two components sharing two occurrences, `c` and `d`, each able to do them in either order.
Labels: `0 = c`, `1 = d`. -/

/-- A component: from `0` either order of `c` and `d`, ending at `3`.  `1` is "after c", `2` is "after
d". -/
def C : LTS (Fin 4) (Fin 2) := ⟨fun a x y =>
  (x = 0 ∧ a = 0 ∧ y = 1) ∨ (x = 0 ∧ a = 1 ∧ y = 2) ∨ (x = 1 ∧ a = 1 ∧ y = 3) ∨ (x = 2 ∧ a = 0 ∧ y = 3)⟩

/-- Every label is shared. -/
def all : Fin 2 → Prop := fun _ => True

instance : DecidablePred all := fun _ => isTrue trivial

/-- The interface key: how many shared occurrences have happened. -/
def key : Fin 4 → ℕ := fun x => if x = 0 then 0 else if x = 3 then 2 else 1

theorem run_cd : Dynamics.Runs.Run C 0 [0, 1] 3 :=
  Dynamics.Runs.Run.cons (Or.inl ⟨rfl, rfl, rfl⟩)
    (Dynamics.Runs.Run.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))

theorem run_dc : Dynamics.Runs.Run C 0 [1, 0] 3 :=
  Dynamics.Runs.Run.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (Dynamics.Runs.Run.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

theorem endpoints_agree_no_joint :
    (key 0 = key 0 ∧ key 3 = key 3) ∧ (key 1 = key 2) ∧
      ¬ ∃ w, Dynamics.Runs.Run (sync C C all all) (0, 0) w (3, 3) ∧ proj all w = [0, 1] ∧ proj all w = [1, 0] := by
  refine ⟨⟨rfl, rfl⟩, by decide, ?_⟩
  rw [joinable_iff C C all all (fun _ _ => trivial) (fun _ _ => trivial) run_cd run_dc]
  simp [proj_of_all all (fun a (_ : a ∈ _) => trivial)]

/-- The joint histories: words of joint runs from `(0,0)` to `(3,3)`. -/
def joint : Set (List (Fin 2)) := {w | Dynamics.Runs.Run (sync C C all all) (0, 0) w (3, 3)}

theorem marginals_lose_correlation :
    ([0, 1], [1, 0]) ∈ Field joint (fun w => proj all w) ×ˢ Field joint (fun w => proj all w) ∧
      ([0, 1], [1, 0]) ∉ Field joint (fun w => (proj all w, proj all w)) := by
  have hj : ∀ w, w ∈ joint ↔ Dynamics.Runs.Run C 0 w 3 := fun w => by
    simp only [joint, Set.mem_ofPred_eq, run_sync_iff, proj_of_all all (fun a (_ : a ∈ w) => trivial),
      and_self]
  refine ⟨⟨⟨[0, 1], (hj _).2 run_cd, proj_of_all all (fun _ _ => trivial)⟩,
    ⟨[1, 0], (hj _).2 run_dc, proj_of_all all (fun _ _ => trivial)⟩⟩, ?_⟩
  rintro ⟨w, -, hw⟩
  simp only [Prod.mk.injEq] at hw
  exact absurd (hw.1.symm.trans hw.2) (by decide)

end Examples.Swap

end Cascade.Histories.JointReturns
