import Mathlib.Tactic
import CascadeMemory.Organization.Occupancy.Replacement

open Cascade.Organization.Occupancy.Replacement (Config install repair repairRole)

/-!
# Target traces of mixed repair / install / role-repair words

The configurations and operations are `Config`, `repair`, `install` and `repairRole` of
`Organization/Occupancy/Replacement/RepairVersusReplacement.lean`.

* `Letter`: the three letters `rep k v` (constituent repair), `ins r k` (install), `role r v`
  (role repair, which repairs `σ.occ r` at the time it runs).
* `targetTrace w σ : List (Option K)`: position-aligned with `w`; `rep k v ↦ some k`,
  `ins ↦ none`, `role r v ↦ some (occupant of r at that moment)`.
* `S w`: roles role-repaired at some position before any install of that role
  (`mem_S_iff` gives the positional reading).
* `U w`: roles never installed in `w`.

The target trace of a known word depends on the occupancy of the roles in `S w` (`targetTrace_eq_iff`),
as does its translation into a word without role repairs (`translate_eq_iff`); those of all its continuations
depend on the occupancy of the roles in `S w ∪ U w` (`targetTrace_future_iff`).  When it is only known that a
word consists of role repairs, the whole occupancy is needed (`roleOnly_targetTrace_iff`).
The final conditions depend on less than the target trace does (`final_cond_eq_of_targetTrace_eq`,
`Examples.Witnesses.final_cond_coarser`): over all initial conditions, with at least two values, they depend on
the last write to each constituent (`final_cond_all_eq_iff`; one condition is not enough,
`Hypotheses.final_cond_all_eq_iff_needs_nontrivial`).  For a single initial condition they can agree although the last
writes differ (`Examples.Witnesses.final_cond_not_lastWrite`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Organization.Occupancy.TargetTraces

variable {R K V : Type}


/-- The three letters. -/
inductive Letter (R K V : Type) where
  | rep (k : K) (v : V)
  | ins (r : R) (k : K)
  | role (r : R) (v : V)

open Letter

section Run

variable [DecidableEq R] [DecidableEq K]

/-- Action of one letter. -/
def Letter.act : Letter R K V → Config R K V → Config R K V
  | rep k v, σ => repair k v σ
  | ins r k, σ => install r k σ
  | role r v, σ => repairRole r v σ

/-- Run a word from left to right. -/
def run : List (Letter R K V) → Config R K V → Config R K V
  | [], σ => σ
  | a :: w, σ => run w (a.act σ)

/-- The constituent a letter acts on, in configuration `σ` (`none` for an install). -/
def Letter.target : Letter R K V → Config R K V → Option K
  | rep k _, _ => some k
  | ins _ _, _ => none
  | role r _, σ => some (σ.occ r)

/-- **Target trace**: the constituent each letter acts on as `w` runs from `σ`. -/
def targetTrace : List (Letter R K V) → Config R K V → List (Option K)
  | [], _ => []
  | a :: w, σ => a.target σ :: targetTrace w (a.act σ)

/-- Occupancy-level action (only installs move occupancy). -/
def Letter.actOcc : Letter R K V → (R → K) → (R → K)
  | ins r k, o => Function.update o r k
  | _, o => o

/-- Occupancy after a word. -/
def occAfter : List (Letter R K V) → (R → K) → (R → K)
  | [], o => o
  | a :: w, o => occAfter w (a.actOcc o)

/-- Target trace computed from occupancy alone. -/
def occTrace : List (Letter R K V) → (R → K) → List (Option K)
  | [], _ => []
  | rep k _ :: w, o => some k :: occTrace w o
  | ins r k :: w, o => none :: occTrace w (Function.update o r k)
  | role r _ :: w, o => some (o r) :: occTrace w o

theorem act_occ (a : Letter R K V) (σ : Config R K V) : (a.act σ).occ = a.actOcc σ.occ := by
  cases a <;> rfl

theorem run_occ (w : List (Letter R K V)) (σ : Config R K V) :
    (run w σ).occ = occAfter w σ.occ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih => simp only [run, occAfter, ih, act_occ]

theorem targetTrace_eq_occTrace (w : List (Letter R K V)) (σ : Config R K V) :
    targetTrace w σ = occTrace w σ.occ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [targetTrace, occTrace, Letter.target, ih, Letter.act] <;> rfl

theorem targetTrace_cond_indep (w : List (Letter R K V)) (σ σ' : Config R K V)
    (h : σ.occ = σ'.occ) : targetTrace w σ = targetTrace w σ' := by
  rw [targetTrace_eq_occTrace, targetTrace_eq_occTrace, h]

end Run

/-! ## The sets `S w` and `U w` -/

/-- Roles role-repaired at some position before any install of that role. -/
def S : List (Letter R K V) → Set R
  | [] => ∅
  | rep _ _ :: w => S w
  | ins r _ :: w => S w \ {r}
  | role r _ :: w => insert r (S w)

/-- Roles never installed in `w`. -/
def U (w : List (Letter R K V)) : Set R := {r | ∀ k, ins r k ∉ w}

theorem mem_S_iff (w : List (Letter R K V)) (r : R) :
    r ∈ S w ↔ ∃ p q v, w = p ++ role r v :: q ∧ ∀ k, ins r k ∉ p := by
  induction w with
  | nil => simp [S]
  | cons a w ih =>
    cases a with
    | rep k v =>
      simp only [S, ih]
      constructor
      · rintro ⟨p, q, x, rfl, hp⟩
        exact ⟨rep k v :: p, q, x, rfl, by simpa using hp⟩
      · rintro ⟨p, q, x, he, hp⟩
        cases p with
        | nil => simp at he
        | cons b p =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact ⟨p, q, x, rfl, fun k hk => hp k (List.mem_cons_of_mem _ hk)⟩
    | ins s k =>
      simp only [S, Set.mem_sdiff, Set.mem_singleton_iff, ih]
      constructor
      · rintro ⟨⟨p, q, x, rfl, hp⟩, hrs⟩
        refine ⟨ins s k :: p, q, x, rfl, fun k' hk => ?_⟩
        rcases List.mem_cons.mp hk with h | h
        · cases h; exact hrs rfl
        · exact hp k' h
      · rintro ⟨p, q, x, he, hp⟩
        cases p with
        | nil => simp at he
        | cons b p =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨⟨p, q, x, rfl, fun k' hk => hp k' (List.mem_cons_of_mem _ hk)⟩, ?_⟩
          rintro rfl
          exact hp k List.mem_cons_self
    | role s v =>
      simp only [S, Set.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨p, q, x, rfl, hp⟩)
        · exact ⟨[], w, v, rfl, by simp⟩
        · exact ⟨role s v :: p, q, x, rfl, by simpa using hp⟩
      · rintro ⟨p, q, x, he, hp⟩
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Letter.role.injEq] at he
          exact Or.inl he.1.1.symm
        | cons b p =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact Or.inr ⟨p, q, x, rfl, fun k hk => hp k (List.mem_cons_of_mem _ hk)⟩

section Main

variable [DecidableEq R] [DecidableEq K]

/-! ## The target trace determines, and is determined by, the occupancy on `S w` -/

theorem occTrace_eq_iff (w : List (Letter R K V)) (o o' : R → K) :
    occTrace w o = occTrace w o' ↔ ∀ r ∈ S w, o r = o' r := by
  induction w generalizing o o' with
  | nil => simp [occTrace, S]
  | cons a w ih =>
    cases a with
    | rep k v => simp only [occTrace, S, List.cons.injEq, true_and, ih]
    | ins s k =>
      simp only [occTrace, S, List.cons.injEq, true_and, ih, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine forall_congr' fun r => ?_
      by_cases h : r = s
      · subst h; simp
      · simp [h]
    | role s v =>
      simp only [occTrace, S, List.cons.injEq, Option.some.injEq, ih, Set.mem_insert_iff,
        forall_eq_or_imp]

theorem targetTrace_eq_iff (w : List (Letter R K V)) (σ σ' : Config R K V) :
    targetTrace w σ = targetTrace w σ' ↔ ∀ r ∈ S w, σ.occ r = σ'.occ r := by
  rw [targetTrace_eq_occTrace, targetTrace_eq_occTrace, occTrace_eq_iff]

theorem length_occTrace (w : List (Letter R K V)) (o : R → K) :
    (occTrace w o).length = w.length := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => cases a <;> simp [occTrace, ih]

theorem occTrace_append (w u : List (Letter R K V)) (o : R → K) :
    occTrace (w ++ u) o = occTrace w o ++ occTrace u (occAfter w o) := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => cases a <;> simp [occTrace, occAfter, Letter.actOcc, ih]

/-! ## Translation into a word without role repairs -/

/-- Replace each role repair by a constituent repair of the current occupant, tracking
installs, starting from occupancy `o`. -/
def translate : List (Letter R K V) → (R → K) → List (Letter R K V)
  | [], _ => []
  | rep k v :: w, o => rep k v :: translate w o
  | ins r k :: w, o => ins r k :: translate w (Function.update o r k)
  | role r v :: w, o => rep (o r) v :: translate w o

/-- A letter is a role repair. -/
def Letter.isRole : Letter R K V → Bool
  | role _ _ => true
  | _ => false

theorem translate_no_role (w : List (Letter R K V)) (o : R → K) :
    ∀ a ∈ translate w o, a.isRole = «false» := by
  induction w generalizing o with
  | nil => simp [translate]
  | cons a w ih =>
    cases a <;> simp only [translate, List.mem_cons, forall_eq_or_imp] <;>
      exact ⟨rfl, ih _⟩

theorem run_translate (w : List (Letter R K V)) (σ : Config R K V) :
    run (translate w σ.occ) σ = run w σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | rep k v => exact ih (repair k v σ)
    | ins r k => exact ih (install r k σ)
    | role r v => exact ih (repair (σ.occ r) v σ)

theorem translate_eq_iff (w : List (Letter R K V)) (o o' : R → K) :
    translate w o = translate w o' ↔ ∀ r ∈ S w, o r = o' r := by
  induction w generalizing o o' with
  | nil => simp [translate, S]
  | cons a w ih =>
    cases a with
    | rep k v => simp only [translate, S, List.cons.injEq, true_and, ih]
    | ins s k =>
      simp only [translate, S, List.cons.injEq, true_and, ih, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine forall_congr' fun r => ?_
      by_cases h : r = s
      · subst h; simp
      · simp [h]
    | role s v =>
      simp only [translate, S, List.cons.injEq, Letter.rep.injEq, and_true, ih,
        Set.mem_insert_iff, forall_eq_or_imp]

theorem translate_eq_iff_targetTrace_eq (w : List (Letter R K V)) (σ σ' : Config R K V) :
    translate w σ.occ = translate w σ'.occ ↔ targetTrace w σ = targetTrace w σ' := by
  rw [translate_eq_iff, targetTrace_eq_iff]

/-! ## Unknown future words -/

theorem occAfter_of_mem_U (w : List (Letter R K V)) (o : R → K) (r : R) (hr : r ∈ U w) :
    occAfter w o r = o r := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    have hr' : r ∈ U w := fun k hk => hr k (List.mem_cons_of_mem _ hk)
    cases a with
    | ins s k =>
      simp only [occAfter, Letter.actOcc]
      rw [ih _ hr']
      have : r ≠ s := by
        rintro rfl; exact hr k List.mem_cons_self
      exact Function.update_of_ne this _ _
    | rep k v => exact ih _ hr'
    | role s v => exact ih _ hr'

theorem occAfter_of_not_mem_U (w : List (Letter R K V)) (o o' : R → K) (r : R) (hr : r ∉ U w) :
    occAfter w o r = occAfter w o' r := by
  induction w generalizing o o' with
  | nil => exact absurd (fun k hk => by simp at hk) hr
  | cons a w ih =>
    cases a with
    | ins s k =>
      simp only [occAfter, Letter.actOcc]
      by_cases hw : r ∈ U w
      · rw [occAfter_of_mem_U w _ r hw, occAfter_of_mem_U w _ r hw]
        by_cases hs : r = s
        · subst hs; simp
        · exfalso; apply hr
          intro k' hk
          rcases List.mem_cons.mp hk with h | h
          · cases h; exact hs rfl
          · exact hw k' h
      · exact ih _ _ hw
    | rep k v =>
      have hw : r ∉ U w := fun hw => hr fun k' hk => by
        rcases List.mem_cons.mp hk with h | h
        · cases h
        · exact hw k' h
      exact ih _ _ hw
    | role s v =>
      have hw : r ∉ U w := fun hw => hr fun k' hk => by
        rcases List.mem_cons.mp hk with h | h
        · cases h
        · exact hw k' h
      exact ih _ _ hw

theorem occAfter_eq_iff (w : List (Letter R K V)) (o o' : R → K) :
    occAfter w o = occAfter w o' ↔ ∀ r ∈ U w, o r = o' r := by
  constructor
  · intro h r hr
    rw [← occAfter_of_mem_U w o r hr, ← occAfter_of_mem_U w o' r hr, h]
  · intro h
    funext r
    by_cases hr : r ∈ U w
    · rw [occAfter_of_mem_U w o r hr, occAfter_of_mem_U w o' r hr, h r hr]
    · exact occAfter_of_not_mem_U w o o' r hr

theorem occTrace_all_eq_iff [Nonempty V] (p p' : R → K) :
    (∀ u : List (Letter R K V), occTrace u p = occTrace u p') ↔ p = p' := by
  constructor
  · intro h
    funext r
    obtain ⟨v⟩ := ‹Nonempty V›
    have := h [role r v]
    simpa [occTrace] using this
  · rintro rfl u; rfl

theorem targetTrace_future_iff (w : List (Letter R K V)) (σ σ' : Config R K V) :
    (∀ u, targetTrace (w ++ u) σ = targetTrace (w ++ u) σ') ↔
      ∀ r ∈ S w ∪ U w, σ.occ r = σ'.occ r := by
  rcases isEmpty_or_nonempty V with _ | _
  · have h : σ.occ = σ'.occ := funext fun r => isEmptyElim (σ.cond (σ.occ r))
    exact iff_of_true (fun _ => targetTrace_cond_indep _ σ σ' h) fun r _ => congrFun h r
  simp only [targetTrace_eq_occTrace, occTrace_append]
  have key : (∀ u : List (Letter R K V), occTrace w σ.occ ++ occTrace u (occAfter w σ.occ) =
      occTrace w σ'.occ ++ occTrace u (occAfter w σ'.occ)) ↔
      occTrace w σ.occ = occTrace w σ'.occ ∧
        ∀ u : List (Letter R K V), occTrace u (occAfter w σ.occ) = occTrace u (occAfter w σ'.occ) := by
    constructor
    · intro h
      have hl : (occTrace w σ.occ).length = (occTrace w σ'.occ).length := by
        rw [length_occTrace, length_occTrace]
      refine ⟨(List.append_inj (h []) hl).1, fun u => (List.append_inj (h u) hl).2⟩
    · rintro ⟨h1, h2⟩ u; rw [h1, h2 u]
  rw [key, occTrace_eq_iff, occTrace_all_eq_iff, occAfter_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ r (hr | hr)
    · exact h1 r hr
    · exact h2 r hr
  · intro h
    exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩

/-! ## Final conditions only -/

/-- Action of a letter on the conditions, at occupancy `o`. -/
def Letter.actCond (o : R → K) : Letter R K V → (K → V) → (K → V)
  | rep k v, c => Function.update c k v
  | ins _ _, c => c
  | role r v, c => Function.update c (o r) v

theorem run_cond_of_no_role (u : List (Letter R K V)) (hu : ∀ a ∈ u, a.isRole = false)
    (σ σ' : Config R K V) (hc : σ.cond = σ'.cond) : (run u σ).cond = (run u σ').cond := by
  induction u generalizing σ σ' with
  | nil => exact hc
  | cons a u ih =>
    have hu' : ∀ b ∈ u, b.isRole = «false» := fun b hb => hu b (List.mem_cons_of_mem _ hb)
    apply ih hu'
    cases a with
    | rep k v => simp only [Letter.act, repair, hc]
    | ins r k => exact hc
    | role r v => simp [Letter.isRole] at hu

theorem final_cond_eq_of_targetTrace_eq (w : List (Letter R K V)) (σ σ' : Config R K V)
    (hc : σ.cond = σ'.cond) (ht : targetTrace w σ = targetTrace w σ') :
    (run w σ).cond = (run w σ').cond := by
  rw [← run_translate w σ, ← run_translate w σ',
    (translate_eq_iff_targetTrace_eq w σ σ').mpr ht]
  exact run_cond_of_no_role _ (translate_no_role _ _) σ σ' hc

/-- Last write per constituent, with an accumulator (`none`: not written). -/
def lastWriteAux : List (Letter R K V) → (R → K) → (K → Option V) → (K → Option V)
  | [], _, m => m
  | rep k v :: w, o, m => lastWriteAux w o (Function.update m k (some v))
  | ins r k :: w, o, m => lastWriteAux w (Function.update o r k) m
  | role r v :: w, o, m => lastWriteAux w o (Function.update m (o r) (some v))

/-- The last-write map of `w` from occupancy `o`. -/
def lastWrite (w : List (Letter R K V)) (o : R → K) : K → Option V :=
  lastWriteAux w o fun _ => none

theorem run_cond_lastWriteAux (w : List (Letter R K V)) (σ : Config R K V) (m : K → Option V)
    (c₀ : K → V) (h : ∀ k, σ.cond k = (m k).getD (c₀ k)) :
    ∀ k, (run w σ).cond k = (lastWriteAux w σ.occ m k).getD (c₀ k) := by
  induction w generalizing σ m with
  | nil => exact h
  | cons a w ih =>
    cases a with
    | rep k v =>
      apply ih
      intro k'
      simp only [Letter.act, repair, Function.update_apply]
      split_ifs <;> simp [h]
    | ins r k => exact ih (install r k σ) m h
    | role r v =>
      apply ih
      intro k'
      simp only [Letter.act, repairRole, repair, Function.update_apply]
      split_ifs <;> simp [h]

theorem run_cond_eq (w : List (Letter R K V)) (σ : Config R K V) (k : K) :
    (run w σ).cond k = (lastWrite w σ.occ k).getD (σ.cond k) :=
  run_cond_lastWriteAux w σ _ σ.cond (fun _ => rfl) k

theorem lastWrite_eq_final_cond (w : List (Letter R K V)) (o o' : R → K) (c : K → V)
    (h : lastWrite w o = lastWrite w o') : (run w ⟨o, c⟩).cond = (run w ⟨o', c⟩).cond := by
  funext k; rw [run_cond_eq, run_cond_eq]; simp only [h]

theorem final_cond_all_eq_iff [Nontrivial V] (w : List (Letter R K V)) (o o' : R → K) :
    (∀ c : K → V, (run w ⟨o, c⟩).cond = (run w ⟨o', c⟩).cond) ↔
      lastWrite w o = lastWrite w o' :=
  ⟨fun h => funext fun k => Replacement.option_eq_of_getD_eq fun v => by
      simpa only [run_cond_eq] using congrFun (h fun _ => v) k,
    fun h c => lastWrite_eq_final_cond w o o' c h⟩

theorem lastWrite_eq_of_targetTrace_eq (w : List (Letter R K V))
    (o o' : R → K) (h : ∀ r ∈ S w, o r = o' r) : lastWrite w o = lastWrite w o' := by
  unfold lastWrite
  generalize (fun _ => none : K → Option V) = m
  induction w generalizing o o' m with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | rep k v => exact ih o o' (by simpa [S] using h) _
    | ins s k =>
      refine ih _ _ (fun r hr => ?_) m
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [Function.update_of_ne hrs]
        exact h r (by simp [S, hr, hrs])
    | role s v =>
      simp only [lastWriteAux, h s (by simp [S])]
      exact ih o o' (fun r hr => h r (by simp [S, hr])) _

/-! ## Only the letter class is known -/

theorem roleOnly_targetTrace_iff (σ σ' : Config R K V) :
    (∀ w : List (Letter R K V), (∀ a ∈ w, a.isRole = true) →
        targetTrace w σ = targetTrace w σ') ↔ σ.occ = σ'.occ := by
  constructor
  · intro h
    funext r
    have := h [role r (σ.cond (σ.occ r))] (by simp [Letter.isRole])
    simpa [targetTrace, Letter.target] using this
  · intro h w _; exact targetTrace_cond_indep w σ σ' h

end Main

/-! ## Witnesses -/

namespace Examples.Witnesses

open Replacement.Examples.TwoRoles (Cfg shared separate swapped)

/-- Repair role `false`, then role `true`, both to `true`. -/
def w : List (Letter Bool (Fin 2) Bool) := [role false true, role true true]

theorem final_cond_coarser :
    separate.cond = swapped.cond ∧ (run w separate).cond = (run w swapped).cond ∧
      lastWrite w separate.occ = lastWrite w swapped.occ ∧
      targetTrace w separate ≠ targetTrace w swapped := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · decide

theorem final_cond_not_lastWrite :
    let ρ : Cfg := ⟨fun r => if r then 1 else 0, fun _ => true⟩
    let ρ' : Cfg := ⟨fun r => if r then 0 else 1, fun _ => true⟩
    (run [role false true] ρ).cond = (run [role false true] ρ').cond ∧
      lastWrite [role false true] ρ.occ ≠ lastWrite [role false true] ρ'.occ := by
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k <;> rfl
  · intro h
    have := congrFun h 0
    simp [lastWrite, lastWriteAux] at this

/-! In `TwoRoles.shared` both roles are held by `0`; it is compared with `swapped` (role `true` by `0`,
role `false` by `1`), which agrees with it on role `true` only. -/

/-- A word role-repairing `true` only: `S = {true}`, `U = {false, true}`. -/
def w₁ : List (Letter Bool (Fin 2) Bool) := [role true true]

theorem S_w₁ : S w₁ = {true} := by simp [S, w₁]
theorem U_w₁ : U w₁ = Set.univ := by
  ext r; simp [U, w₁]

theorem future_needs_more :
    targetTrace w₁ shared = targetTrace w₁ swapped ∧
      targetTrace (w₁ ++ [role false true]) shared ≠ targetTrace (w₁ ++ [role false true]) swapped := by
  refine ⟨rfl, ?_⟩
  decide

end Examples.Witnesses

namespace Hypotheses

theorem final_cond_all_eq_iff_needs_nontrivial :
    (∀ c : Fin 2 → Unit,
        (run [role () ()] (⟨fun _ => 0, c⟩ : Config Unit (Fin 2) Unit)).cond =
        (run [role () ()] (⟨fun _ => 1, c⟩ : Config Unit (Fin 2) Unit)).cond) ∧
      lastWrite ([role () ()] : List (Letter Unit (Fin 2) Unit)) (fun _ => 0) ≠
        lastWrite [role () ()] (fun _ => 1) := by
  refine ⟨fun c => funext fun _ => rfl, fun h => ?_⟩
  have := congrFun h 1
  simp [lastWrite, lastWriteAux] at this

end Hypotheses

end Cascade.Organization.Occupancy.TargetTraces
