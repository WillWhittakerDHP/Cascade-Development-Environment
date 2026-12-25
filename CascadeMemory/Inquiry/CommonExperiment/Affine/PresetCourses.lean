import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import Mathlib

/-!
# Preset courses

A preset course is a word of commands fixed in advance.  Flat obstructions each avoided by some real
preset course are avoided together by one course on any menu wide for the family (`common_course`).  When all records
of the obstruction show the same readings before the last one, plans achieve no more than preset courses
(`avoids_iff_avoidsPreset_of_late`); nor do they if the commands answered after a past depend only on the commands
before (`AnswersByCommands.avoids_iff_avoidsPreset`).

`passive_courses` takes at each horizon the records `R` that occur and the records `P` to be avoided, `P` being closed
under cutting short, and a set of courses.  One of three cases holds: every record of `R` on a course is in `P`; some
record of `R` on a course is not in `P` while some course is never assured to separate; or every course is assured to
separate exactly from some date on, at which a plan avoids `P` too.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} {n : ℕ} {S : Set ℝ}

/-- The commands of a history, in order. -/
def commands : {n : ℕ} → Hist Y n → Fin n → ℝ
  | 0, _ => Fin.elim0
  | _ + 1, (h, u, _) => Fin.snoc (commands h) u

/-- The readings of a history: the initial one, then the replies. Command `k` follows readings `0, …, k`. -/
def readings : {n : ℕ} → Hist Y n → Fin (n + 1) → Y
  | 0, y => fun _ => y
  | _ + 1, (h, _, y) => Fin.snoc (readings h) y

@[simp] theorem commands_castSucc (h : Hist Y n) (u : ℝ) (y : Y) (k : Fin n) :
    commands (n := n + 1) (h, u, y) k.castSucc = commands h k := Fin.snoc_castSucc ..

@[simp] theorem commands_last (h : Hist Y n) (u : ℝ) (y : Y) :
    commands (n := n + 1) (h, u, y) (Fin.last n) = u := Fin.snoc_last ..

@[simp] theorem readings_castSucc (h : Hist Y n) (u : ℝ) (y : Y) (k : Fin (n + 1)) :
    readings (n := n + 1) (h, u, y) k.castSucc = readings h k := Fin.snoc_castSucc ..

@[simp] theorem readings_last (h : Hist Y n) (u : ℝ) (y : Y) :
    readings (n := n + 1) (h, u, y) (Fin.last (n + 1)) = y := Fin.snoc_last ..

theorem hist_ext {r s : Hist Y n} (hc : commands r = commands s) (hr : readings r = readings s) :
    r = s := by
  induction n with
  | zero => exact congrFun hr 0
  | succ n ih =>
    obtain ⟨h, u, y⟩ := r
    obtain ⟨k, v, z⟩ := s
    have e : h = k := ih (funext fun j => by simpa using congrFun hc j.castSucc)
      (funext fun j => by simpa using congrFun hr j.castSucc)
    have hu : u = v := by simpa using congrFun hc (Fin.last n)
    have hy : y = z := by simpa using congrFun hr (Fin.last (n + 1))
    rw [e, hu, hy]

theorem exists_hist (w : Fin n → ℝ) (c : Fin (n + 1) → Y) :
    ∃ r : Hist Y n, commands r = w ∧ readings r = c := by
  induction n with
  | zero => exact ⟨c 0, funext fun k => k.elim0, funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl⟩
  | succ n ih =>
    obtain ⟨h, hw, hc⟩ := ih (Fin.init w) (Fin.init c)
    exact ⟨(h, w (Fin.last n), c (Fin.last (n + 1))), by simp [commands, hw], by simp [readings, hc]⟩

theorem Follows.commands_mem {p : Plan Y S n} {r : Hist Y n} (h : Follows n p r) (k : Fin n) :
    commands r k ∈ S := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨p, f⟩ := p
    obtain ⟨g, u, y⟩ := r
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [commands_last, h.2]; exact (f g).2
    · rw [commands_castSucc]; exact ih h.1 j

theorem exists_follows (p : Plan Y S n) (c : Fin (n + 1) → Y) :
    ∃ r, Follows n p r ∧ readings r = c := by
  induction n with
  | zero => exact ⟨c 0, trivial, funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl⟩
  | succ n ih =>
    obtain ⟨p, f⟩ := p
    obtain ⟨h, hf, hc⟩ := ih p (Fin.init c)
    exact ⟨(h, (f h).1, c (Fin.last (n + 1))), ⟨hf, rfl⟩, by simp [readings, hc]⟩

/-- Some word of commands from `S`, fixed in advance, is the command word of no history in `P`. -/
def AvoidsPreset (S : Set ℝ) (P : Hist Y n → Prop) : Prop :=
  ∃ w : Fin n → ℝ, (∀ k, w k ∈ S) ∧ ∀ r, P r → commands r ≠ w

theorem AvoidsPreset.avoids {P : Hist Y n → Prop} (h : AvoidsPreset S P) : Avoids S P := by
  obtain ⟨w, hw, hP⟩ := h
  suffices ∃ p : Plan Y S n, ∀ r, Follows n p r → commands r = w from
    this.imp fun p hp r hr h => hP r h (hp r hr)
  clear hP P
  induction n with
  | zero => exact ⟨(), fun _ _ => funext fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (Fin.init w) fun k => hw k.castSucc
    refine ⟨(p, fun _ => ⟨w (Fin.last n), hw _⟩), ?_⟩
    rintro ⟨h, u, y⟩ ⟨hh, hu⟩
    simp only [commands, hp h hh, hu, Fin.snoc_init_self]

theorem avoids_iff_avoidsPreset_of_late [Nonempty Y] {P : Hist Y n → Prop}
    (late : ∀ r s, P r → P s → ∀ j, j ≠ Fin.last n → readings r j = readings s j) :
    Avoids S P ↔ AvoidsPreset S P := by
  refine ⟨fun ⟨p, hp⟩ => ?_, AvoidsPreset.avoids⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → Y, ∀ r, P r → ∀ j, j ≠ Fin.last n → readings r j = c j := by
    by_cases h : ∃ r, P r
    · exact ⟨_, fun r hr => late r h.choose hr h.choose_spec⟩
    · exact ⟨fun _ => Classical.arbitrary Y, fun r hr => (h ⟨r, hr⟩).elim⟩
  obtain ⟨s, hs, hsc⟩ := exists_follows p c
  refine ⟨commands s, hs.commands_mem, fun r hr e => hp r ?_ hr⟩
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨h, u, y⟩ := r
    obtain ⟨k, v, z⟩ := s
    have hk : h = k := hist_ext (funext fun j => by simpa using congrFun e j.castSucc)
      (funext fun j => by
        have := (hc _ hr j.castSucc (Fin.castSucc_lt_last j).ne).trans (congrFun hsc j.castSucc).symm
        simpa using this)
    have hu : u = v := by simpa using congrFun e (Fin.last n)
    subst hk hu
    exact hs

/-- At every round, under the iterated predecessor (`back`), all pasts with the same commands and some
answerable command from `S` have the same answerable commands. -/
def AnswersByCommands (S : Set ℝ) : (n : ℕ) → (Hist Y n → Prop) → Prop
  | 0, _ => True
  | n + 1, P => (∀ h k : Hist Y n, commands h = commands k →
      {u ∈ S | ∃ y, P (h, u, y)}.Nonempty → {u ∈ S | ∃ y, P (k, u, y)}.Nonempty →
        {u ∈ S | ∃ y, P (h, u, y)} = {u ∈ S | ∃ y, P (k, u, y)}) ∧
      AnswersByCommands S n (back S P)

theorem AnswersByCommands.avoids_iff_avoidsPreset (hne : S.Nonempty) {P : Hist Y n → Prop}
    (hP : AnswersByCommands S n P) : Avoids S P ↔ AvoidsPreset S P := by
  refine ⟨fun h => ?_, AvoidsPreset.avoids⟩
  induction n with
  | zero =>
    obtain ⟨p, hp⟩ := h
    exact ⟨Fin.elim0, fun k => k.elim0, fun r hr _ => hp r trivial hr⟩
  | succ n ih =>
    obtain ⟨w, hwS, hw⟩ := ih hP.2 (by rw [avoids_iff hne] at h ⊢; exact h)
    obtain ⟨u, huS, hu⟩ : ∃ u ∈ S, ∀ k y, commands k = w → ¬ P (k, u, y) := by
      by_cases ne : ∃ k, commands k = w ∧ {u ∈ S | ∃ y, P (k, u, y)}.Nonempty
      · obtain ⟨k, hk, hn⟩ := ne
        have := mt (hw k) (not_not.2 hk)
        simp only [back, not_forall] at this
        obtain ⟨u, huS, hu⟩ := this
        refine ⟨u, huS, fun j y hj hy => hu ?_⟩
        exact ((hP.1 j k (hj.trans hk.symm) ⟨u, huS, y, hy⟩ hn).subset ⟨huS, y, hy⟩).2
      · exact hne.imp fun u huS => ⟨huS, fun k y hk hy => ne ⟨k, hk, u, huS, y, hy⟩⟩
    refine ⟨Fin.snoc w u, Fin.lastCases (by simpa using huS) fun j => by simpa using hwS j, ?_⟩
    rintro ⟨k, v, y⟩ hy e
    obtain rfl : v = u := by simpa using congrFun e (Fin.last n)
    exact hu k y (funext fun j => by simpa using congrFun e j.castSucc) hy

/-- By horizon `n` the course `w` is assured to separate: no record in `P` has its commands. -/
def SeparatedAt (P : ∀ n, Hist Y n → Prop) (w : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ r, P n r → commands r ≠ fun k : Fin n => w k

theorem SeparatedAt.avoids {P : ∀ n, Hist Y n → Prop} {w : ℕ → ℝ} (h : SeparatedAt P w n)
    (hw : ∀ k, w k ∈ S) : Avoids S (P n) :=
  AvoidsPreset.avoids ⟨_, fun k => hw k, h⟩

theorem passive_courses (R : ∀ n, Hist Y n → Prop) {P : ∀ n, Hist Y n → Prop}
    (cut : ∀ n h u y, P (n + 1) (h, u, y) → P n h)
    {W : Set (ℕ → ℝ)} (hW : ∀ w ∈ W, ∀ k, w k ∈ S) :
    (∀ w ∈ W, ∀ n r, R n r → (commands r = fun k : Fin n => w k) → P n r) ∨
    ((∃ w ∈ W, ∃ n r, R n r ∧ (commands r = fun k : Fin n => w k) ∧ ¬ P n r) ∧
      ∃ w ∈ W, ∀ n, ¬ SeparatedAt P w n) ∨
    ∀ w ∈ W, ∃ m, Avoids S (P m) ∧ ∀ n, SeparatedAt P w n ↔ m ≤ n := by
  classical
  by_cases never : ∃ w ∈ W, ∀ n, ¬ SeparatedAt P w n
  · by_cases some : ∃ w ∈ W, ∃ n r, R n r ∧ (commands r = fun k : Fin n => w k) ∧ ¬ P n r
    · exact .inr (.inl ⟨some, never⟩)
    · push Not at some
      exact .inl some
  push Not at never
  refine .inr (.inr fun w hw => ⟨Nat.find (never w hw), (Nat.find_spec (never w hw)).avoids (hW w hw),
    fun n => ⟨Nat.find_min' _, fun h => ?_⟩⟩)
  refine Nat.le_induction (Nat.find_spec (never w hw)) (fun n _ ih => ?_) n h
  rintro ⟨g, u, y⟩ hg e
  exact ih g (cut n g u y hg) (funext fun j => by simpa using congrFun e j.castSucc)

variable [AddCommGroup Y] [Module ℝ Y]

theorem commands_blend (t : ℝ) (h k : Hist Y n) :
    commands (blend n t h k) = (1 - t) • commands h + t • commands k := by
  induction n with
  | zero => exact funext fun k => k.elim0
  | succ n ih =>
    obtain ⟨h, u, y⟩ := h
    obtain ⟨k, v, z⟩ := k
    refine funext (Fin.lastCases ?_ fun j => ?_) <;> simp [blend, ih]

theorem readings_blend (t : ℝ) (h k : Hist Y n) :
    readings (blend n t h k) = (1 - t) • readings h + t • readings k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h, u, y⟩ := h
    obtain ⟨k, v, z⟩ := k
    refine funext (Fin.lastCases ?_ fun j => ?_) <;> simp [blend, ih]

theorem common_course {ι : Type} (hs : Wide ι S) (P : ι → Hist Y n → Prop) (hp : ∀ i, Flat (P i)) :
    AvoidsPreset S (fun r => ∃ i, P i r) ↔ ∀ i, AvoidsPreset Set.univ (P i) := by
  -- forget the readings: a preset course is a plan for histories with trivial readings
  let Q (P : Hist Y n → Prop) (w : Hist PUnit n) : Prop := ∃ r, P r ∧ commands r = commands w
  have key (S : Set ℝ) (P : Hist Y n → Prop) : AvoidsPreset S P ↔ Avoids S (Q P) := by
    rw [avoids_iff_avoidsPreset_of_late fun _ _ _ _ _ _ => rfl]
    refine exists_congr fun w => and_congr_right fun _ => ⟨?_, fun h r hr e => ?_⟩
    · rintro h x ⟨r, hr, e⟩ hx
      exact h r hr (e.trans hx)
    · obtain ⟨x, hx, -⟩ := exists_hist w fun _ => PUnit.unit
      exact h x ⟨r, hr, e.trans hx.symm⟩ hx
  have hQ : Q (fun r => ∃ i, P i r) = fun w => ∃ i, Q (P i) w := by
    funext w; simp only [Q, ← exists_and_right, eq_iff_iff]; exact exists_comm
  simp only [key, hQ]
  refine common_plan hs _ fun i => ?_
  rintro w x ⟨r, hr, er⟩ ⟨s, hs, es⟩ t
  exact ⟨_, hp i r s hr hs t, by rw [commands_blend, commands_blend, er, es]⟩

end Cascade.Inquiry.CommonExperiment.Affine
