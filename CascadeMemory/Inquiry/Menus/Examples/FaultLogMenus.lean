import CascadeMemory.Inquiry.Menus.Examples.FaultLog
import CascadeMemory.Inquiry.Menus.MenuSize
import CascadeMemory.Inquiry.Menus.SharedControls

/-!
# The fault log with all targets, two readers, or two follow-ups

With every target as a question, the arming reader loses the menus whose members together need all three
readings (`repl_not_offers_iff`), and every minimal menu lost has three members (`encard_eq_three_of_minimal_lost`).

With two readers on one log, a whole can keep every menu though a part does not (`preserves_beside_orig`).  Two arming
readers offer the three questions when armed independently and not when one pair is broadcast to both
(`independent_offers_broadcast_not`).  No channel read alone determines the fault, nor does one channel read twice, and
channels `A` and `B` read together do (`both_reading_not_determined`).

With two follow-ups, the pairs of questions answerable in sequence depend on whether the first reading clears the log
(`inSequence_depends_on_clearing`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Examples.FaultLog

open Menus.Preservation

/-! ### All targets as questions -/

theorem repl_not_offers_iff {α : Type*} (M : Set (State → α)) :
    ¬ Offers (fun r => {g | Settles (replS r) g}) M ↔
      ∀ x, ∃ g ∈ M, ∀ q, Settles {q} g → q = x := by
  simp only [Offers, not_exists, Set.not_subset]
  refine forall_congr' fun x => exists_congr fun g => and_congr_right fun _ => ?_
  refine ⟨fun h q ⟨_, hq, hg⟩ => ?_, fun h ⟨q, hne, hq⟩ => hne (h q ⟨q, rfl, hq⟩)⟩
  subst hq
  by_contra hne
  exact h ⟨_, hne, hg⟩

theorem encard_eq_three_of_minimal_lost {α : Type*} {M : Set (State → α)}
    (hM : Minimal (fun M => Offers (fun u => {g | Settles (origS u) g}) M ∧
      ¬ Offers (fun r => {g | Settles (replS r) g}) M) M) : M.encard = 3 := by
  rw [encard_eq_of_minimal_lost ?_ hM, ENat.card_eq_coe_fintype_card, card_fault]; rfl
  rintro - g ⟨q, -, h⟩ r hr s hs
  have key : ∀ x, ¬ Settles (replS x) g → x = q := fun x hx => by
    by_contra hne
    exact hx ⟨q, fun h => hne h.symm, h⟩
  exact (key r hr).trans (key s hs).symm

/-! ### Two readers on one log -/

theorem preserves_beside_orig :
    Preserves Set.univ (fun p : Unit × Unit => origS p.1 ∪ origS p.2)
      (fun p : Unit × Fault => origS p.1 ∪ replS p.2) :=
  (preserves_univ_iff _ _).2 fun _ => ⟨((), .A), by simp [origS]⟩

theorem independent_offers_broadcast_not :
    Offers (whole (fun _ : Bool => id) Set.univ fun _ => replS) Set.univ ∧
      ¬ Offers (whole (fun _ : Bool => id) {a | a true = a false} fun _ => replS) Set.univ := by
  constructor
  · refine ⟨⟨fun b => if b then .A else .B, trivial⟩, fun x _ => Set.mem_iUnion.2 ?_⟩
    cases x <;> simp [replS]
  · rintro ⟨⟨p, hp⟩, h⟩
    have hp : p true = p false := hp
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (h (Set.mem_univ (p true)))
    cases b
    · exact hb hp
    · exact hb rfl

theorem both_reading_not_determined :
    (∀ q, ¬ (id : State → State).FactorsThrough (obs q)) ∧
      (∀ q, ¬ (id : State → State).FactorsThrough fun s => (obs q s, obs q s)) ∧
      (id : State → State).FactorsThrough fun s => (obs .A s, obs .B s) := by
  unfold Function.FactorsThrough
  decide

/-! ### Two follow-ups -/

/-- The pairs of questions "was it `i`?", then "was it `j`?" answerable in sequence, where `again q'` is what a
second reading shows on channel `q'`.  The first question alone does not involve `again`. -/
def inSequence (again : Fault → State → Bool × Bool) : Set (Fault × Fault) :=
  {p | ∃ q, (fun s : State => decide (s = some p.1)).FactorsThrough (obs q) ∧
    ∃ q', (fun s : State => decide (s = some p.2)).FactorsThrough fun s => (obs q s, again q' s)}

theorem inSequence_depends_on_clearing :
    (.A, .B) ∉ inSequence (fun _ _ => (true, false)) ∧ (.A, .B) ∈ inSequence obs := by
  simp only [inSequence, Set.mem_setOf_eq, Function.FactorsThrough]
  decide

end Cascade.Inquiry.Menus.Examples.FaultLog
