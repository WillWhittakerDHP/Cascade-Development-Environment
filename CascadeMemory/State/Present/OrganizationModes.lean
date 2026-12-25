import CascadeMemory.Organization.Supplier.Modes
import CascadeMemory.State.Present.Routes

/-!
# The modes of an organization as presents

The edges of an organization are the links of a present, and a mode of the present puts some of them in effect
(`present`).  Every choice of edges is one of these modes (`exists_mode`), and a bearer reaches a whole in some number of
steps, with these edges in effect, iff the relation in effect joins a blob that has the bearer to the whole
(`exists_reaches_iff`).

* **Beyond a known organization** (`reach_freeOf_iff`).  Whether a bearer reaches a whole is free beyond the
  organization, over all its modes, iff it reaches the whole with every edge in effect and is no constituent of it.
* **Beyond an unknown one** (`reach_freeOf_unknown_iff`).  Over all well-formed organizations that fit some readings, and
  all their modes, reaching within `ℓ` steps is free beyond the organization iff the readings do not conflict with the
  bearer reaching within `ℓ` steps and being no constituent.
* **Two bearers at once** (`Examples.SharedLoad.same_readings_different_joint`).  In `fan n` two bearers in one blob have
  `n` paths to a whole.  For `k > 0` the modes of `fan n` can be sent to modes of `fan k`, in order, with the same
  bearers reaching the whole within the same steps.  Yet in `fan 2` the two bearers can reach it on edges used by one of
  them only, and in `fan 1` they never can.  So readings of one bearer at a time, in however many nested modes, do not
  settle what can be carried together.
-/

set_option autoImplicit false

namespace Cascade.State.Present.OrganizationModes

open Relation (ReflTransGen)
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open Cascade.Organization.Supplier.Readings (Fits Conflict exists_fits_iff_not_conflict)
open Cascade.Reference.Kinds.DegreesOfFreedom (FreeOf)

/-- The present whose links are the edges of an organization, in the mode `m`. -/
def present (O : Org) (m : Fin O.n → Fin O.n → Bool) : Present (Fin O.n) := ⟨⟨fun a b => (a, b) ∈ O.H.edge⟩, m⟩

/-- The relation in effect joins a blob that has the bearer to the whole. -/
def Joins (O : Org) (b X : ℕ) (p : Present (Fin O.n)) : Prop :=
  ∃ (hX : X < O.n) (a : Fin O.n), ConstituentOf O.H O.μ a b ∧ ReflTransGen (effective p) a ⟨X, hX⟩

theorem exists_mode {O : Org} {E : List (Fin O.n × Fin O.n)} (hE : E ⊆ O.H.edge) :
    ∃ m, ∀ a b, effective (present O m) a b ↔ (a, b) ∈ E :=
  ⟨fun a b => decide ((a, b) ∈ E), fun _ _ =>
    ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hE h, decide_eq_true h⟩⟩⟩

theorem exists_reaches_iff {O : Org} {E : List (Fin O.n × Fin O.n)} {p : Present (Fin O.n)}
    (hp : ∀ a b, effective p a b ↔ (a, b) ∈ E) {b X : ℕ} :
    (∃ ℓ, (inMode O E).atoms.reaches b X ℓ) ↔ Joins O b X p := by
  have walk {a z : Fin O.n} : (∃ k, (inMode O E).H.Walk k a z) ↔ ReflTransGen (effective p) a z := by
    constructor
    · rintro ⟨k, h⟩
      induction h with
      | nil => exact .refl
      | snoc _ he ih => exact ih.tail ((hp _ _).2 he)
    · intro h
      induction h with
      | refl => exact ⟨0, .nil _⟩
      | tail _ he ih => exact ih.elim fun k hk => ⟨k + 1, .snoc hk ((hp _ _).1 he)⟩
  constructor
  · rintro ⟨_, hX, y, a, hy, hb, hs, k, -, hw⟩
    exact ⟨hX, a, ⟨y, hs, hy, hb⟩, walk.1 ⟨k, hw⟩⟩
  · rintro ⟨hX, a, ⟨y, hs, hy, hb⟩, h⟩
    exact (walk.2 h).elim fun k hk => ⟨k, hX, y, a, hy, hb, hs, k, le_rfl, hk⟩

theorem reaches_of_constituent {O : Org} {E : List (Fin O.n × Fin O.n)} {b X : ℕ} (h : O.atoms.constituent X b)
    (ℓ : ℕ) : (inMode O E).atoms.reaches b X ℓ :=
  let ⟨hX, y, hs, hy, hb⟩ := h
  ⟨hX, y, _, hy, hb, hs, 0, Nat.zero_le _, .nil _⟩

theorem constituent_of_reaches_nil {O : Org} {b X ℓ : ℕ} (h : (inMode O []).atoms.reaches b X ℓ) :
    O.atoms.constituent X b := by
  obtain ⟨hX, y, a, hy, hb, hs, k, -, hw⟩ := h
  cases hw with
  | nil => exact ⟨hX, y, hs, hy, hb⟩
  | snoc _ he => exact absurd he List.not_mem_nil

theorem reach_freeOf_iff (O : Org) (b X : ℕ) :
    FreeOf {p : Present (Fin O.n) | p.org = ⟨fun a b => (a, b) ∈ O.H.edge⟩} (Joins O b X) (fun p => p.org) ↔
      (∃ ℓ, O.atoms.reaches b X ℓ) ∧ ¬ O.atoms.constituent X b := by
  have all : (∃ ℓ, O.atoms.reaches b X ℓ) ↔ Joins O b X (present O fun _ _ => true) :=
    exists_reaches_iff (E := O.H.edge) (p := present O fun _ _ => true) fun _ _ => and_iff_left rfl
  by_cases hX : X < O.n
  · have e : Joins O b X = fun p => ∃ a ∈ {a | ConstituentOf O.H O.μ a b}, ReflTransGen (effective p) a ⟨X, hX⟩ :=
      funext fun _ => propext ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩
    rw [e, routes_freeOf_iff, all]
    exact and_congr
      ⟨fun ⟨a, ha, h⟩ => ⟨hX, a, ha, ReflTransGen.mono (fun _ _ k => ⟨k, rfl⟩) _ _ h⟩,
        fun ⟨_, a, ha, h⟩ => ⟨a, ha, ReflTransGen.mono (fun _ _ k => k.1) _ _ h⟩⟩
      (not_congr ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩)
  · exact iff_of_false (fun ⟨_, _, _, _, _, hne⟩ => hne (propext (iff_of_false (fun h => hX h.1) fun h => hX h.1)))
      fun h => hX (all.1 h.1).1

theorem reach_freeOf_unknown_iff (r : List ((Key × ℕ) × Bool)) (b X ℓ N : ℕ) :
    FreeOf {m : Σ O : Org, List (Fin O.n × Fin O.n) | m.1.wellFormed = true ∧ N ≤ m.1.n ∧ Fits m.1.atoms r ∧
        m.2 ⊆ m.1.H.edge} (fun m => (inMode m.1 m.2).atoms.reaches b X ℓ) Sigma.fst ↔
      ¬ Conflict (((.reaches X ℓ, b), true) :: ((.constituent X, b), false) :: r) := by
  rw [← exists_fits_iff_not_conflict _ N]
  simp only [Fits, List.forall_mem_cons, Atoms.holds, iff_true, Bool.false_eq_true, iff_false]
  constructor
  · rintro ⟨⟨O, E⟩, ⟨w, hN, hf, hE⟩, ⟨O', E'⟩, ⟨-, -, -, hE'⟩, e, hne⟩
    obtain rfl : O = O' := e
    have up : ∀ {E : List (Fin O.n × Fin O.n)}, E ⊆ O.H.edge → (inMode O E).atoms.reaches b X ℓ →
        O.atoms.reaches b X ℓ := fun hE h => reaches_of_subset (E' := O.H.edge) hE h
    refine ⟨O, w, hN, ?_, fun hc => hne ?_, hf⟩
    · by_contra hn
      exact hne (propext (iff_of_false (fun h => hn (up hE h)) fun h => hn (up hE' h)))
    · exact propext (iff_of_true (reaches_of_constituent hc ℓ) (reaches_of_constituent hc ℓ))
  · rintro ⟨O, w, hN, hr, hc, hf⟩
    refine ⟨⟨O, O.H.edge⟩, ⟨w, hN, hf, List.Subset.refl _⟩, ⟨O, []⟩, ⟨w, hN, hf, List.nil_subset _⟩, rfl, fun e => ?_⟩
    exact hc (constituent_of_reaches_nil (ℓ := ℓ) (cast e hr))

/-! ## Two bearers at once -/

namespace Examples.SharedLoad

/-- With the edges `E` in effect and each used for one bearer only, both bearers reach the whole. -/
def CarriesBoth (O : Org) (E : List (Fin O.n × Fin O.n)) (b b' X ℓ : ℕ) : Prop :=
  ∃ E₁ E₂, E₁ ⊆ E ∧ E₂ ⊆ E ∧ (∀ e ∈ E₁, e ∉ E₂) ∧ (inMode O E₁).atoms.reaches b X ℓ ∧
    (inMode O E₂).atoms.reaches b' X ℓ

/-- Bearers `0` and `1` in blob `1`, and `n` paths from it to whole `0`, each through one blob of its own. -/
def fan (n : ℕ) : Org :=
  ⟨n + 2, ⟨fun _ => [], fun _ _ => 0, (List.finRange n).flatMap fun m => [(1, m.succ.succ), (m.succ.succ, 0)]⟩,
    fun a => if a = 1 then [0, 1] else []⟩

/-- The edges hold a path. -/
def Path {n : ℕ} (E : List (Fin (n + 2) × Fin (n + 2))) : Prop := ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E

theorem fan_edge {n : ℕ} {e : Fin (n + 2) × Fin (n + 2)} (h : e ∈ (fan n).H.edge) :
    (e.1 = 1 ∧ 2 ≤ e.2.val) ∨ (2 ≤ e.1.val ∧ e.2 = 0) := by
  obtain ⟨m, -, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl ⟨rfl, by simp⟩
  · obtain rfl := List.mem_singleton.1 h
    exact .inr ⟨by simp, rfl⟩

theorem mem_fan {n b : ℕ} {a : Fin (n + 2)} : b ∈ (fan n).μ a ↔ a = 1 ∧ b ∈ [0, 1] := by
  show b ∈ (if a = 1 then [0, 1] else []) ↔ _
  by_cases h : a = 1 <;> simp [h]

theorem fan_reaches {n : ℕ} {E : List (Fin (n + 2) × Fin (n + 2))} (hE : E ⊆ (fan n).H.edge) (b ℓ : ℕ) :
    (inMode (fan n) E).atoms.reaches b 0 ℓ ↔ b ∈ [0, 1] ∧ 2 ≤ ℓ ∧ Path E := by
  have v1 : (1 : Fin (n + 2)).val = 1 := rfl
  have v0 : (0 : Fin (n + 2)).val = 0 := rfl
  constructor
  · rintro ⟨hX, y, a, -, hb, hs, k, hk, hw⟩
    obtain rfl : a = y := by
      rcases ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
      · exact e
      · exact absurd hz List.not_mem_nil
    obtain ⟨ha, hb⟩ := mem_fan.1 hb
    have key : ∀ {k : ℕ} {a z : Fin (n + 2)}, (inMode (fan n) E).H.Walk k a z → a = 1 →
        (z.val = 1 → k = 0) ∧ (2 ≤ z.val → k = 1 ∧ (1, z) ∈ E) ∧ (z.val = 0 → k = 2 ∧ Path E) := by
      intro k a z h ha
      induction h with
      | nil z => subst ha; exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
      | @snoc k a y z _ he ih =>
        have ih := ih ha
        have he : (y, z) ∈ E := he
        rcases fan_edge (hE he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at h1 h2
          subst h1
          obtain rfl := ih.1 rfl
          exact ⟨fun h => by omega, fun _ => ⟨rfl, he⟩, fun h => by omega⟩
        · simp only at h1 h2
          subst h2
          obtain ⟨rfl, h3⟩ := ih.2.1 h1
          exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨rfl, y, h3, he⟩⟩
    obtain ⟨rfl, h⟩ := (key hw ha).2.2 rfl
    exact ⟨hb, hk, h⟩
  · rintro ⟨hb, hℓ, m, h1, h2⟩
    exact ⟨Nat.succ_pos _, (1 : Fin (n + 2)), (1 : Fin (n + 2)), rfl, (mem_fan (n := n)).2 ⟨rfl, hb⟩, .refl, 2, hℓ,
      .snoc (.snoc (.nil _) h1) h2⟩

open Classical in
/-- All edges of `fan k` if `E` holds a path, and none otherwise. -/
noncomputable def onto {n : ℕ} (k : ℕ) (E : List (Fin (n + 2) × Fin (n + 2))) : List (Fin (k + 2) × Fin (k + 2)) :=
  if Path E then (fan k).H.edge else []

theorem same_readings_different_joint :
    (∀ n k, 0 < k → ∃ f : List (Fin (n + 2) × Fin (n + 2)) → List (Fin (k + 2) × Fin (k + 2)),
        (∀ E, f E ⊆ (fan k).H.edge) ∧ (∀ E E', E ⊆ E' → f E ⊆ f E') ∧ ∀ E ⊆ (fan n).H.edge, ∀ b ℓ,
          ((inMode (fan n) E).atoms.reaches b 0 ℓ ↔ (inMode (fan k) (f E)).atoms.reaches b 0 ℓ)) ∧
      ((fan 1).wellFormed = true ∧ (fan 2).wellFormed = true) ∧
      CarriesBoth (fan 2) (fan 2).H.edge 0 1 0 2 ∧ ∀ E ⊆ (fan 1).H.edge, ∀ ℓ, ¬ CarriesBoth (fan 1) E 0 1 0 ℓ := by
  have path {n : ℕ} (m : Fin n) : [((1 : Fin (n + 2)), m.succ.succ), (m.succ.succ, 0)] ⊆ (fan n).H.edge :=
    fun _ he => List.mem_flatMap.2 ⟨m, List.mem_finRange m, he⟩
  have pos {n k : ℕ} {E : List (Fin (n + 2) × Fin (n + 2))} (h : Path E) : onto k E = (fan k).H.edge := ite_eq_left h
  have neg {n k : ℕ} {E : List (Fin (n + 2) × Fin (n + 2))} (h : ¬ Path E) : onto k E = [] := ite_eq_right h
  have sub {n : ℕ} (k : ℕ) (E : List (Fin (n + 2) × Fin (n + 2))) : onto k E ⊆ (fan k).H.edge := by
    by_cases h : Path E
    · rw [pos h]; exact List.Subset.refl _
    · rw [neg h]; exact List.nil_subset _
  refine ⟨fun n k hk => ⟨onto k, sub k, fun E E' h => ?_, fun E hE b ℓ => ?_⟩, ⟨by decide, by decide⟩,
    ⟨([(1, 2), (2, 0)] : List (Fin 4 × Fin 4)), ([(1, 3), (3, 0)] : List (Fin 4 × Fin 4)), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_cases h1 : Path E
    · rw [pos h1, pos (h1.imp fun _ hm => ⟨h hm.1, h hm.2⟩)]; exact List.Subset.refl _
    · rw [neg h1]; exact List.nil_subset _
  · refine (fan_reaches hE b ℓ).trans (Iff.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
      (fan_reaches (sub k E) b ℓ).symm)
    by_cases h : Path E
    · rw [pos h]
      refine iff_of_true h ⟨(⟨0, hk⟩ : Fin k).succ.succ, ?_, ?_⟩ <;>
        exact List.mem_flatMap.2 ⟨⟨0, hk⟩, List.mem_finRange _, by simp⟩
    · rw [neg h]
      exact iff_of_false h fun ⟨_, h, _⟩ => List.not_mem_nil h
  · exact path (0 : Fin 2)
  · exact path (1 : Fin 2)
  · exact (by decide : ∀ e ∈ ([(1, 2), (2, 0)] : List (Fin 4 × Fin 4)), e ∉ ([(1, 3), (3, 0)] : List _))
  · exact (fan_reaches (n := 2) (path (0 : Fin 2)) 0 2).2 ⟨by decide, le_rfl, 2, by decide⟩
  · exact (fan_reaches (n := 2) (path (1 : Fin 2)) 1 2).2 ⟨by decide, le_rfl, 3, by decide⟩
  · rintro E hE ℓ ⟨E₁, E₂, h1, h2, hd, r1, r2⟩
    have two : ∀ m : Fin 3, ((1 : Fin 3), m) ∈ (fan 1).H.edge → m = 2 := fun m h => by
      rcases fan_edge (n := 1) h with ⟨-, h⟩ | ⟨h, -⟩
      · exact Fin.ext (by have := m.2; show m.val = 2; simp only at h; omega)
      · exact absurd (show 2 ≤ (1 : Fin 3).val from h) (by decide)
    obtain ⟨-, -, m, hm, -⟩ := (fan_reaches (List.Subset.trans h1 hE) 0 ℓ).1 r1
    obtain ⟨-, -, m', hm', -⟩ := (fan_reaches (List.Subset.trans h2 hE) 1 ℓ).1 r2
    obtain rfl := two m (hE (h1 hm))
    obtain rfl := two m' (hE (h2 hm'))
    exact hd _ hm hm'

end Examples.SharedLoad

end Cascade.State.Present.OrganizationModes
