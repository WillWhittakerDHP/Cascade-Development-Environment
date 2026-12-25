import CascadeMemory.Dynamics.Courses.Excursions

/-!
# What a word does to a condition, read off the traces of the condition

`CondTrace S C x w v`: some run along `w` from `x` shows the values `v` of `C`.  A word permits a passage when some
trace of it passes (`permits_iff`), and forces one when it has a trace and all its traces pass (`forces_iff`).  A
simulation respecting `C` carries traces forward (`condTrace_of_sim`).

`Forces` ignores courses that block before the word is spent; `ForcesMax` counts them.  They agree under a total law
(`forcesMax_iff_forces`).

Inside any relation there is a greatest simulation, where a simulation is `IsSim` with the condition `True`, which says
only that steps are matched (`isGreatest_sim`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses
open Runs
open Bisimulation (LTS)

variable {X L : Type} {S : LTS X L} {C : X → Prop}

/-- Some run along the word shows these values of `C`, the starting one first. -/
inductive CondTrace (S : LTS X L) (C : X → Prop) : X → List L → List Prop → Prop
  | nil (x : X) : CondTrace S C x [] [C x]
  | cons {x y : X} {a : L} {w : List L} {v : List Prop} :
      S.step a x y → CondTrace S C y w v → CondTrace S C x (a :: w) (C x :: v)

/-- The same for a maximal course along the word, which may block before the word is spent. -/
inductive MaxTrace (S : LTS X L) (C : X → Prop) : X → List L → List Prop → Prop
  | nil (x : X) : MaxTrace S C x [] [C x]
  | cons {x y : X} {a : L} {w : List L} {v : List Prop} :
      S.step a x y → MaxTrace S C y w v → MaxTrace S C x (a :: w) (C x :: v)
  | block {x : X} {a : L} {w : List L} : (∀ y, ¬ S.step a x y) → MaxTrace S C x (a :: w) [C x]

/-- The condition fails somewhere and holds at the end. -/
def Passes (v : List Prop) : Prop := (∃ p ∈ v, ¬ p) ∧ v.getLast? = some True

/-- Every maximal course along the word leaves `C` and ends in `C`.  A course that blocks before the word is spent
counts, and ends where it blocks. -/
def ForcesMax (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop := ∀ v, MaxTrace S C x w v → Passes v

theorem CondTrace.exists_run {x : X} {w : List L} {v : List Prop} (h : CondTrace S C x w v) :
    ∃ z, Run S x w z ∧ v.getLast? = some (C z) ∧
      ∀ p ∈ v, ∃ u u' y, w = u ++ u' ∧ Run S x u y ∧ Run S y u' z ∧ p = C y := by
  induction h with
  | nil x => exact ⟨x, .nil x, rfl, fun p hp => ⟨[], [], x, rfl, .nil x, .nil x, by simpa using hp⟩⟩
  | @cons x y a w v hs _ ih =>
    obtain ⟨z, hr, hl, hv⟩ := ih
    refine ⟨z, .cons hs hr, by simp [List.getLast?_cons, hl], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨[], _, x, rfl, .nil x, .cons hs hr, rfl⟩
    · obtain ⟨u, u', y', rfl, h₁, h₂, rfl⟩ := hv p hp
      exact ⟨a :: u, u', y', rfl, .cons hs h₁, h₂, rfl⟩

theorem exists_condTrace {x y z : X} {u u' : List L} (h : Run S x u y) (h' : Run S y u' z) :
    ∃ v, CondTrace S C x (u ++ u') v ∧ C y ∈ v ∧ v.getLast? = some (C z) := by
  induction h with
  | nil x =>
    induction h' with
    | nil x => exact ⟨_, .nil x, by simp, rfl⟩
    | cons hs _ ih => obtain ⟨v, hv, -, hl⟩ := ih; exact ⟨_, .cons hs hv, by simp, by simp [List.getLast?_cons, hl]⟩
  | cons hs _ ih =>
    obtain ⟨v, hv, hy, hl⟩ := ih h'
    exact ⟨_, .cons hs hv, by simp [hy], by simp [List.getLast?_cons, hl]⟩

theorem exists_runIn_iff {x : X} {w : List L} :
    (∃ z, RunIn S C x w z) ↔ ∃ v, CondTrace S C x w v ∧ ∀ p ∈ v, p := by
  constructor
  · rintro ⟨z, h⟩
    induction h with
    | nil h => exact ⟨_, .nil _, List.forall_mem_singleton.2 h⟩
    | cons h hs _ ih => obtain ⟨v, hv, hp⟩ := ih; exact ⟨_, .cons hs hv, List.forall_mem_cons.2 ⟨h, hp⟩⟩
  · rintro ⟨v, h, hp⟩
    induction h with
    | nil x => exact ⟨x, .nil (hp _ (by simp))⟩
    | cons hs _ ih =>
      rw [List.forall_mem_cons] at hp
      obtain ⟨z, hz⟩ := ih hp.2
      exact ⟨z, .cons hp.1 hs hz⟩

theorem permits_iff {x : X} {w : List L} : Permits S C x w ↔ ∃ v, CondTrace S C x w v ∧ Passes v := by
  constructor
  · rintro ⟨u, u', y, z, rfl, h, hy, h', hz⟩
    obtain ⟨v, hv, hm, hl⟩ := exists_condTrace (C := C) h h'
    exact ⟨v, hv, ⟨_, hm, hy⟩, by simpa [hl] using hz⟩
  · rintro ⟨v, hv, ⟨p, hp, hn⟩, hl⟩
    obtain ⟨z, -, hz, h⟩ := hv.exists_run
    obtain ⟨u, u', y, rfl, h₁, h₂, rfl⟩ := h p hp
    exact ⟨u, u', y, z, rfl, h₁, hn, h₂, by simpa [hz] using hl⟩

theorem forces_iff {x : X} {w : List L} :
    Forces S C x w ↔ (∃ v, CondTrace S C x w v) ∧ ∀ v, CondTrace S C x w v → Passes v := by
  rw [Forces, exists_runIn_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, he, hn⟩
    refine ⟨(exists_condTrace (.nil x) hz).imp fun _ h => h.1, fun v hv => ⟨?_, ?_⟩⟩
    · by_contra! h; exact hn ⟨v, hv, h⟩
    · obtain ⟨z, hz, hl, -⟩ := hv.exists_run; simpa [hl] using he z hz
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨hv.exists_run.imp fun _ h => h.1, fun z hz => ?_, fun ⟨v, hv, hp⟩ => ?_⟩
    · obtain ⟨v, hv, -, hl⟩ := exists_condTrace (C := C) (.nil x) hz
      simpa [hl] using (h v hv).2
    · obtain ⟨p, hm, hn⟩ := (h v hv).1; exact hn (hp p hm)

theorem condTrace_of_sim {r : X → X → Prop} (hr : IsSim S C r) {x z : X} (h : r x z) :
    CondTrace S C x ≤ CondTrace S C z := by
  intro w v hv
  induction hv generalizing z with
  | nil x => rw [propext (hr.1 x z h)]; exact .nil z
  | cons hs _ ih =>
    obtain ⟨z', hz, h'⟩ := hr.2 _ _ _ _ h hs
    rw [propext (hr.1 _ z h)]; exact .cons hz (ih h')

/-! ## Courses that block -/

theorem CondTrace.maxTrace {x : X} {w : List L} {v : List Prop} (h : CondTrace S C x w v) : MaxTrace S C x w v := by
  induction h with
  | nil x => exact .nil x
  | cons hs _ ih => exact .cons hs ih

theorem MaxTrace.condTrace (hT : Total S) {x : X} {w : List L} {v : List Prop} (h : MaxTrace S C x w v) :
    CondTrace S C x w v := by
  induction h with
  | nil x => exact .nil x
  | cons hs _ ih => exact .cons hs ih
  | block h => exact (hT _ _).elim fun y hy => (h y hy).elim

theorem Total.exists_run (hT : Total S) (x : X) (w : List L) : ∃ z, Run S x w z := by
  induction w generalizing x with
  | nil => exact ⟨x, .nil x⟩
  | cons a w ih =>
    obtain ⟨y, hy⟩ := hT x a
    exact (ih y).imp fun _ h => .cons hy h

theorem ForcesMax.forces {x z : X} {w : List L} (hz : Run S x w z) (h : ForcesMax S C x w) : Forces S C x w :=
  forces_iff.2 ⟨(exists_condTrace (.nil x) hz).imp fun _ h => h.1, fun v hv => h v hv.maxTrace⟩

theorem forcesMax_iff_forces (hT : Total S) {x : X} {w : List L} : ForcesMax S C x w ↔ Forces S C x w :=
  ⟨fun h => h.forces (hT.exists_run x w).choose_spec, fun h v hv => (forces_iff.1 h).2 v (hv.condTrace hT)⟩

/-! ## The greatest simulation inside a relation -/

theorem isGreatest_sim (S : LTS X L) (q : X → X → Prop) :
    IsGreatest {r | IsSim S (fun _ => True) r ∧ r ≤ q}
      fun x z => ∃ r, (IsSim S (fun _ => True) r ∧ r ≤ q) ∧ r x z := by
  refine ⟨⟨⟨fun _ _ _ => Iff.rfl, ?_⟩, fun x z ⟨r, hr, h⟩ => hr.2 x z h⟩, fun r hr x z h => ⟨r, hr, h⟩⟩
  rintro x z a x' ⟨r, hr, h⟩ hs
  obtain ⟨z', hz, h'⟩ := hr.1.2 x z a x' h hs
  exact ⟨z', hz, r, hr, h'⟩

end Cascade.Dynamics.Courses
