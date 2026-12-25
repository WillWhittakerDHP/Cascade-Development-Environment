import CascadeMemory.Inquiry.Revision.EditRepertoires
import CascadeMemory.Language.GapCodes.PairCode

/-!
# What a token pair must retain when reports are withdrawn

Reports of a token or of its complement stand until they are withdrawn, and an edit withdraws any set of reports and
accepts any other (`Inquiry.Revision.edit`).  Three ways of keeping exactly one token on differ in the least record
that determines the later pairs.  For any conclusion that depends on the entries in `R` alone, each of which makes a
difference beside some others, that record is the set of standing entries in `R` (`fut_edit_entries_iff`).

* The pair shows the standing reports, and exactly one token on is a premise checked after each edit.  The outcomes of
  the checks already need the set of standing reports (`forall_bivalent_iff`).
* The pair is computed from the standing reports by a rule that follows them where they do not conflict.  If the rule
  gives `d` where nothing is reported, the standing reports of `!d` are always needed (`standing_of_fut`).  They are
  enough when a conflict is settled as `!d`; when it is settled as `d` all standing reports are needed
  (`fut_settle_iff`).
* Each edit acts on the pair itself, with a refill.  The pair is then all that is kept, but after two reports and the
  withdrawal of one of them it no longer follows the report that stands (`pairEdit_ignores_standing`).
-/

set_option autoImplicit false

namespace Cascade.Language.GapCodes

open Inquiry.Revision (edit)
open Withdrawal.Ledgers.EntryLedger (Fut runOps)

theorem standing_of_edit {Tok O : Type} {A : Set Tok → O} {R E E' : Set Tok}
    (hA : ∀ x ∈ R, ∃ S, A (insert x S) ≠ A (S \ {x})) (h : ∀ D B, A (E \ D ∪ B) = A (E' \ D ∪ B)) :
    E ∩ R = E' ∩ R := by
  have key {E E' : Set Tok} (h : ∀ D B, A (E \ D ∪ B) = A (E' \ D ∪ B)) : E ∩ R ⊆ E' ∩ R :=
    fun x hx => ⟨by_contra fun hx' => by
      obtain ⟨S, hS⟩ := hA x hx.2
      refine hS ?_
      convert h {x}ᶜ (S \ {x}) using 2 <;> ext y <;> by_cases e : y = x <;> simp_all, hx.2⟩
  exact (key h).antisymm (key fun D B => (h D B).symm)

theorem fut_edit_entries_iff {Tok O : Type} {A : Set Tok → O} {R : Set Tok} (hR : ∀ S, A (S ∩ R) = A S)
    (hA : ∀ x ∈ R, ∃ S, A (insert x S) ≠ A (S \ {x})) (E E' : Set Tok) :
    Fut edit (fun s => s.1 s.2) Set.univ (A, E) (A, E') ↔ E ∩ R = E' ∩ R := by
  refine ⟨fun h => standing_of_edit hA fun D B => h [(D, B)] (by simp), fun h => ?_⟩
  refine Withdrawal.Ledgers.EntryLedger.le_fut (fun s s' => s.1 = A ∧ s'.1 = A ∧ s.2 ∩ R = s'.2 ∩ R) ?_ ?_ ⟨rfl, rfl, h⟩
  · rintro ⟨_, D⟩ ⟨_, D'⟩ ⟨rfl, rfl, h⟩
    exact (hR D).symm.trans ((congrArg _ h).trans (hR D'))
  · rintro ⟨_, D⟩ ⟨_, D'⟩ e - ⟨rfl, rfl, h⟩
    refine ⟨rfl, rfl, Set.ext fun x => ?_⟩
    have := Set.ext_iff.1 h x
    simp only [edit, Set.mem_inter_iff, Set.mem_union, Set.mem_diff] at *; tauto

section Reports
variable {Src : Type}

open Classical in
/-- The report `(s, true)` is of the token `R` by the source `s`, and `(s, false)` of its complement `R̄`.  A negative
report is a report of `R̄`.  Reports of both may stand together, and the pair then shows both. -/
noncomputable def tokenPair (E : Set (Src × Bool)) : Bool × Bool :=
  (decide (∃ s, (s, true) ∈ E), decide (∃ s, (s, false) ∈ E))

theorem forall_bivalent_iff (E E' : Set (Src × Bool)) :
    (∀ D B, Bivalent (tokenPair (E \ D ∪ B)) ↔ Bivalent (tokenPair (E' \ D ∪ B))) ↔ E = E' := by
  refine ⟨fun h => ?_, by rintro rfl _ _; rfl⟩
  have := standing_of_edit (A := fun E => Bivalent (tokenPair E)) (R := Set.univ)
    (fun ⟨s, b⟩ _ => ⟨∅, by cases b <;> simp [tokenPair, Bivalent]⟩) fun D B => propext (h D B)
  simpa using this

/-- Refill an empty pair from `d` and settle a conflict as `c`. -/
def settle (d c : Bool) (p : Bool × Bool) : Bool × Bool := if p = (true, true) then (c, !c) else refill d p

theorem bivalent_settle (d c : Bool) (p : Bool × Bool) : Bivalent (settle d c p) := by
  revert d c p; decide

theorem settle_of_unopposed (d c b : Bool) {E : Set (Src × Bool)} (hE : E.Nonempty) (hb : ∀ x ∈ E, x.2 = b) :
    settle d c (tokenPair E) = (b, !b) := by
  obtain ⟨⟨s, b'⟩, hs⟩ := hE
  obtain rfl : b' = b := hb _ hs
  have h : ∀ t, (t, !b') ∉ E := fun t ht => by simpa using hb _ ht
  cases b' <;> simp only [Bool.not_true, Bool.not_false] at h <;>
    simp [settle, tokenPair, refill, h, show ∃ t, (t, _) ∈ E from ⟨s, hs⟩]

theorem fut_settle_iff (d c : Bool) (E E' : Set (Src × Bool)) :
    Fut edit (fun s => s.1 s.2) Set.univ (fun E => settle d c (tokenPair E), E)
        (fun E => settle d c (tokenPair E), E') ↔
      E ∩ {x | x.2 = d → c = d} = E' ∩ {x | x.2 = d → c = d} := by
  refine fut_edit_entries_iff (fun S => ?_) (fun ⟨s, b⟩ hx => ?_) E E'
  · by_cases h1 : ∃ s, (s, true) ∈ S <;> by_cases h2 : ∃ s, (s, false) ∈ S <;> cases d <;> cases c <;>
      simp [tokenPair, settle, refill, h1, h2]
  · by_cases hb : b = d
    · obtain rfl := hx hb
      subst hb
      exact ⟨{(s, !b)}, by cases b <;> simp [tokenPair, settle, refill]⟩
    · exact ⟨∅, by cases b <;> cases d <;> simp_all [tokenPair, settle, refill]⟩

theorem standing_of_fut {p : Set (Src × Bool) → Bool × Bool} {d : Bool} (hd : p ∅ = (d, !d))
    (hp : ∀ (E : Set (Src × Bool)) b, E.Nonempty → (∀ x ∈ E, x.2 = b) → p E = (b, !b)) {E E' : Set (Src × Bool)}
    (h : Fut edit (fun s => s.1 s.2) Set.univ (p, E) (p, E')) : E ∩ {x | x.2 = !d} = E' ∩ {x | x.2 = !d} := by
  refine standing_of_edit (A := p) (fun x hx => ⟨∅, ?_⟩) fun D B => h [(D, B)] (by simp)
  rw [hp _ (!d) (by simp) (by simpa using hx), Set.empty_diff, hd]
  simp

/-- `(true, b)` accepts a report of `b`, and `(false, b)` withdraws one: the token goes off, and an empty pair is
refilled from `d`. -/
def pairEdit (d : Bool) (p : Bool × Bool) : Bool × Bool → Bool × Bool
  | (true, b) => (b, !b)
  | (false, b) => refill d (if b then withdrawR p else withdrawRbar p)

theorem pairEdit_preserves (d : Bool) (e : Bool × Bool) : PreservesBivalent (pairEdit d · e) := by
  revert d e; unfold PreservesBivalent; decide

theorem pairEdit_ignores_standing {p : Set (Src × Bool) → Bool × Bool} (d : Bool) (q : Bool × Bool)
    (hp : ∀ (E : Set (Src × Bool)) b, E.Nonempty → (∀ x ∈ E, x.2 = b) → p E = (b, !b)) {s t : Src} (hst : s ≠ t) :
    runOps (pairEdit d) q [(true, !d), (true, !d), (false, !d)] = (d, !d) ∧
      p (runOps edit (p, ∅) [(∅, {(s, !d)}), (∅, {(t, !d)}), ({(s, !d)}, ∅)]).2 = (!d, d) := by
  constructor
  · revert d q; decide
  · convert hp {(t, !d)} (!d) (by simp) (by simp) using 2
    · ext x; simp only [runOps, List.foldl, edit]; aesop
    · simp

end Reports

end Cascade.Language.GapCodes
