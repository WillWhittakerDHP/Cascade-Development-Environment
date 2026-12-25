import CascadeMemory.Histories.Edits.EditTargets
import Cascade.Answer.Field

/-!
# A reading found to indicate something else

One history in which a channel is chosen in order to read `P`, entry `1` reports `C`, entry `0` is read on the channel
as `P`, a reply says that `P` holds, and the channel's law is then corrected to one that indicates `C`.  Entry `0` is
asserted independently or, when `copy = true`, is a copy resting on entry `1`.

`reinterpreted`: after the correction (a) `P` is open and its reply is no longer warranted; (b) entry `1` stands and by
itself determines `C`, and `C` stays determined when entry `1` is withdrawn exactly if entry `0` is not a copy; (c) the
reply was warranted when made; (d) the reason for the choice, recorded with it, held then and fails now, while the
channel now settles `C`.  No content is corrected, and this holds for every correction policy.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Cascade.Answer

/-- Under `law`, whatever content is read settles `q`. -/
def LawSettles {M C B : Type} (law : C → M → Prop) (q : M → B) : Prop := ∀ c m m', law c m → law c m' → q m = q m'

namespace Examples.Reinterpreted

/-- A situation is the pair of truth values of `P` and `C`; entry `0` rests on entry `1` if it is a copy. -/
def S (copy : Bool) : Setup (Bool × Bool) (Fin 2) := ⟨Set.univ, fun t => if copy ∧ t = 0 then {{1}} else ∅⟩

def readsP : Bool → Bool × Bool → Prop := fun c m => m.1 = c
def readsC : Bool → Bool × Bool → Prop := fun c m => m.2 = c

/-- What is chosen or said. -/
inductive Act
  /-- Read the channel of entry `0`, in order to learn `q`. -/
  | choose (q : Bool × Bool → Bool)
  | sayP

/-- `sayP` is acceptable where `P` holds; every choice is acceptable. -/
def R : Bool × Bool → Act → Prop
  | m, .sayP => m.1 = true
  | _, .choose _ => True

def before (copy : Bool) : History (Bool × Bool) (Fin 2) Bool Act :=
  [.relaw 0 readsP, .reply (.choose Prod.fst), .assert 1 true readsC,
    if copy then .infer 0 true readsP else .assert 0 true readsP, .reply .sayP]

def after (copy : Bool) : History (Bool × Bool) (Fin 2) Bool Act := before copy ++ [.relaw 0 readsC]

theorem in_S (copy : Bool) (D : Set (Fin 2)) (t : Fin 2) :
    In (S copy) D t ↔ t ∈ D ∨ copy = true ∧ t = 0 ∧ 1 ∈ D := by
  rw [in_iff_of_flat]
  · cases copy <;> by_cases h : t = 0 <;> simp [S, h]
  · intro t B hB u hu
    by_cases h : copy = true ∧ t = 0
    · simp only [S, h, and_self, if_true, Set.mem_singleton_iff] at hB
      subst hB; rw [Set.mem_singleton_iff] at hu; subst hu; simp [S]
    · simp [S, h] at hB

theorem mem_fam_iff (copy : Bool) (s : St (Bool × Bool) (Fin 2) Bool) (m : Bool × Bool) :
    m ∈ fam (S copy) s ↔
      (0 < s.cnt 0 ∨ copy = true ∧ 0 < s.cnt 1 → Edits.cond s 0 m) ∧ (0 < s.cnt 1 → Edits.cond s 1 m) := by
  rw [mem_fam]
  simp [in_S, Fin.forall_fin_two, env, show (S copy).base = Set.univ from rfl]

theorem reinterpreted (copy : Bool) (pol : Edits.Policy (Fin 2) Bool) :
    let now := run (S copy) pol (after copy)
    (Field.Underdetermined (fam (S copy) now) Prod.fst ∧ ¬ Q2reread (S copy) pol R (after copy) 4) ∧
      (In (S copy) (env now) 1 ∧ Field.Determined (Support.fam Set.univ (Edits.cond now) {1}) Prod.snd true ∧
        (Field.Determined (fam (S copy) (run (S copy) pol (after copy ++ [.withdraw 1]))) Prod.snd true ↔
          copy = false)) ∧
      Q2 (S copy) pol R (after copy) 4 ∧
      Q1 (after copy) 1 = some (.choose Prod.fst) ∧
        LawSettles ((run (S copy) pol ((after copy).take 1)).law 0) (Prod.fst : Bool × Bool → Bool) ∧
        ¬ LawSettles (now.law 0) (Prod.fst : Bool × Bool → Bool) ∧
        LawSettles (now.law 0) (Prod.snd : Bool × Bool → Bool) := by
  cases copy <;>
    simp [in_S, env, Support.fam, Field.Underdetermined, Field.Determined, Set.Nonempty, mem_fam_iff, Q2reread, Q2, Q1,
      replyOf, Warranted, LawSettles, after, before, run, step, St.init, Edits.cond, readsP, readsC, R]

end Examples.Reinterpreted

end Cascade.Histories.Edits
