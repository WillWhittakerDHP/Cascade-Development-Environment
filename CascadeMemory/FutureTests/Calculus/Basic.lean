import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic
import CascadeMemory.Histories.Records.Retention
import CascadeMemory.Histories.Records.StepDetermination
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

open Cascade.Histories.Records (StepDet typeOf)
open Cascade.Withdrawal.Ledgers.EntryLedger (runOps runOps_append)

/-!
# Family reports and future tests

A family `D` meets a test `T` when some member lies in `T` (`Hit`).  Whether families meet `B` is a function of which
tests of `S` they meet iff `B` is a union of tests of `S` (`hit_iff_covered`).  `run R D w` is the family of successors
of `D` along the word `w` of relational letters, member by member (`mem_run_iff`).  Meeting `T` after a word of
relational letters is meeting `T` pulled back along the word (`hit_run`), so the record on `S` determines the record on
`Q` after the words of `L` iff the tests of `Q` pulled back along them are covered by `S` (`words_iff_covered`; for
every word `future_iff_covered`).  `hull S D` is the greatest family with the record of `D` (`hull_same`,
`hull_greatest`); it has the record of `D` on `S'` too, for every `D`, iff `S` covers the tests of `S'`
(`same_hull_iff`).

The next reading of a history is a function of the retained description, over all families, exactly when every next
reading of every history has a finite certificate among the sets of `Ψ` that contain it
(`Cascade.Histories.Records.stepDet_iff_finiteCertificate`), that is, when the histories with a given next reading are
a union of `Cells` (`Historical.stepDet_iff_covered`). In the overwrite example words of one letter do not separate
two states that a mixed word separates (`Examples.Overwrite.pure_agree`, `Examples.Overwrite.mixed_separates`).
-/

namespace Cascade.FutureTests.Calculus

variable {X O : Type*}

/-- `D` meets `T`. -/
def Hit (D T : Set X) : Prop := ∃ x ∈ D, x ∈ T

/-- `D` and `E` meet the same tests. -/
def Same (S : Set (Set X)) (D E : Set X) : Prop :=
  ∀ T ∈ S, Hit D T ↔ Hit E T

/-- `B` is a union of tests. -/
def Covered (S : Set (Set X)) (B : Set X) : Prop :=
  ∀ x ∈ B, ∃ T ∈ S, x ∈ T ∧ T ⊆ B

theorem hit_iff_covered (S : Set (Set X)) (B : Set X) :
    (∀ D E, Same S D E → (Hit D B ↔ Hit E B)) ↔ Covered S B := by
  classical
  constructor
  · intro h x hx
    by_contra bad
    have he : Same S (insert x Bᶜ) Bᶜ := by
      intro T hT
      constructor
      · rintro ⟨z, hz, hzT⟩
        rcases hz with rfl | hz
        · by_contra hmiss
          apply bad
          refine ⟨T, hT, hzT, ?_⟩
          intro y hy
          by_contra hyn
          exact hmiss ⟨y, hyn, hy⟩
        · exact ⟨z, hz, hzT⟩
      · rintro ⟨z, hz, hzT⟩
        exact ⟨z, Or.inr hz, hzT⟩
    obtain ⟨z, hz, hzB⟩ := (h _ _ he).mp ⟨x, Or.inl rfl, hx⟩
    exact hz hzB
  · intro cov D E h
    constructor
    · rintro ⟨x, hx, hxB⟩
      obtain ⟨T, ht, hxt, sub⟩ := cov x hxB
      obtain ⟨y, hy, hyt⟩ := (h T ht).mp ⟨x, hx, hxt⟩
      exact ⟨y, hy, sub hyt⟩
    · rintro ⟨x, hx, hxB⟩
      obtain ⟨T, ht, hxt, sub⟩ := cov x hxB
      obtain ⟨y, hy, hyt⟩ := (h T ht).mpr ⟨x, hx, hxt⟩
      exact ⟨y, hy, sub hyt⟩

theorem same_imp_iff (S S' : Set (Set X)) :
    (∀ D E, Same S D E → Same S' D E) ↔ ∀ T ∈ S', Covered S T := by
  constructor
  · intro h T hT
    exact (hit_iff_covered S T).mp (fun D E he => h D E he T hT)
  · intro h D E he T hT
    exact (hit_iff_covered S T).mpr (h T hT) D E he

variable (R : O → X → X → Prop)

def post (o : O) (D : Set X) : Set X := {y | ∃ x ∈ D, R o x y}
def pre (o : O) (T : Set X) : Set X := {x | ∃ y ∈ T, R o x y}

def run (D : Set X) : List O → Set X
  | [] => D
  | o :: w => run (post R o D) w

def pull (T : Set X) : List O → Set X
  | [] => T
  | o :: w => pre R o (pull T w)

theorem run_eq_runOps (D : Set X) (w : List O) : run R D w = runOps (fun D o => post R o D) D w := by
  induction w generalizing D with
  | nil => rfl
  | cons o w ih => exact ih _

theorem run_append (D : Set X) (u v : List O) : run R D (u ++ v) = run R (run R D u) v := by
  simp only [run_eq_runOps, runOps_append]

theorem mem_run_iff {D : Set X} {w : List O} {y : X} : y ∈ run R D w ↔ ∃ x ∈ D, y ∈ run R {x} w := by
  induction w generalizing D with
  | nil => simp [run]
  | cons o w ih =>
    have h (E : Set X) : y ∈ run R E (o :: w) ↔ ∃ z ∈ post R o E, y ∈ run R {z} w := ih
    simp only [h, post, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    tauto

theorem hit_post (D T : Set X) (o : O) :
    Hit (post R o D) T ↔ Hit D (pre R o T) := by
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, ⟨x, hx, hxy⟩, hy⟩

theorem hit_run (D T : Set X) (w : List O) :
    Hit (run R D w) T ↔ Hit D (pull R T w) := by
  induction w generalizing D with
  | nil => rfl
  | cons o w ih => rw [run, ih, pull, hit_post]

def Tests (Q : Set (Set X)) (L : Set (List O)) : Set (Set X) :=
  {B | ∃ w ∈ L, ∃ T ∈ Q, B = pull R T w}

theorem same_tests (Q : Set (Set X)) (L : Set (List O)) (D E : Set X) :
    Same (Tests R Q L) D E ↔ ∀ w ∈ L, Same Q (run R D w) (run R E w) := by
  constructor
  · intro h w hw T ht
    rw [hit_run, hit_run]
    exact h _ ⟨w, hw, T, ht, rfl⟩
  · intro h B hb
    obtain ⟨w, hw, T, ht, rfl⟩ := hb
    rw [← hit_run, ← hit_run]
    exact h w hw T ht

theorem words_iff_covered (S Q : Set (Set X)) (L : Set (List O)) :
    (∀ D E, Same S D E → ∀ w ∈ L, Same Q (run R D w) (run R E w)) ↔ ∀ w ∈ L, ∀ T ∈ Q, Covered S (pull R T w) := by
  simp only [← same_tests, same_imp_iff]
  exact ⟨fun h w hw T hT => h _ ⟨w, hw, T, hT, rfl⟩, fun h _ ⟨w, hw, T, hT, e⟩ => e ▸ h w hw T hT⟩

theorem future_iff_covered (S Q : Set (Set X)) :
    (∀ D E, Same S D E → ∀ w, Same Q (run R D w) (run R E w)) ↔
    ∀ w, ∀ T ∈ Q, Covered S (pull R T w) := by
  simpa using words_iff_covered R S Q Set.univ

theorem update_iff_covered (S : Set (Set X)) :
    (∀ D E, Same S D E → ∀ o, Same S (post R o D) (post R o E)) ↔
    ∀ o, ∀ T ∈ S, Covered S (pre R o T) := by
  simpa [run, pull] using words_iff_covered R S S (Set.range fun o => [o])

theorem mixed_iff_covered (Q : Set (Set X)) (L : Set (List O)) (empty : [] ∈ L) :
    (∀ D E, (∀ w ∈ L, Same Q (run R D w) (run R E w)) →
      ∀ w, Same Q (run R D w) (run R E w)) ↔
    ∀ o, ∀ B ∈ Tests R Q L, Covered (Tests R Q L) (pre R o B) := by
  rw [← update_iff_covered]
  constructor
  · intro h D E he o
    apply (same_tests R Q L _ _).mpr
    intro w _
    exact h D E ((same_tests R Q L D E).mp he) (o :: w)
  · intro step D E he w
    have hs := (same_tests R Q L D E).mpr he
    clear he
    induction w generalizing D E with
    | nil => exact (same_tests R Q L D E).mp hs [] empty
    | cons o w ih => exact ih _ _ (step D E hs o)

def hull (S : Set (Set X)) (D : Set X) : Set X :=
  {x | ∀ T ∈ S, x ∈ T → Hit D T}

theorem hull_same (S : Set (Set X)) (D : Set X) : Same S D (hull S D) := by
  intro T ht
  constructor
  · rintro ⟨x, hx, hxt⟩
    exact ⟨x, fun U _ hxu => ⟨x, hx, hxu⟩, hxt⟩
  · rintro ⟨x, hx, hxt⟩
    exact hx T ht hxt

theorem hull_greatest (S : Set (Set X)) (D E : Set X) (he : Same S D E) :
    E ⊆ hull S D := by
  intro x hx T ht hxt
  exact (he T ht).mpr ⟨x, hx, hxt⟩

theorem same_iff_hull_eq {S : Set (Set X)} {D E : Set X} : Same S D E ↔ hull S D = hull S E := by
  refine ⟨fun he => ?_, fun h T hT => (hull_same S D T hT).trans (h ▸ (hull_same S E T hT).symm)⟩
  ext x
  constructor
  · exact fun h T ht hxt => (he T ht).mp (h T ht hxt)
  · exact fun h T ht hxt => (he T ht).mpr (h T ht hxt)

theorem same_hull_iff (S S' : Set (Set X)) : (∀ D, Same S' D (hull S D)) ↔ ∀ T ∈ S', Covered S T :=
  Iff.trans ⟨fun h D E e T hT => (h D T hT).trans (same_iff_hull_eq.1 e ▸ (h E T hT).symm),
    fun h D => h _ _ (hull_same S D)⟩ (same_imp_iff S S')

theorem hull_hit_iff (S : Set (Set X)) (B : Set X) :
    (∀ D, Hit D B ↔ Hit (hull S D) B) ↔ Covered S B := by
  simpa [Same] using same_hull_iff S {B}

theorem all_recovered_iff (S : Set (Set X)) :
    (∀ D, hull S D = D) ↔ ∀ x : X, {x} ∈ S := by
  constructor
  · intro h x
    have c : Covered S {x} := (hull_hit_iff S {x}).mp (fun D => by rw [h])
    obtain ⟨T, ht, hxt, sub⟩ := c x rfl
    have eq : T = {x} := Set.Subset.antisymm sub (by
      intro z hz
      have ez : z = x := hz
      exact ez.symm ▸ hxt)
    exact eq ▸ ht
  · intro h D
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hx {x} (h x) rfl
      have eq : y = x := hxy
      exact eq ▸ hy
    · exact fun x hx T _ hxt => ⟨x, hx, hxt⟩

end Cascade.FutureTests.Calculus

namespace Cascade.FutureTests.Calculus.Historical

variable {Hist Z Z' Y Y' : Type*}


variable (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y) (Ψ : Set (Set Hist))

def Next (h : Hist) (y' : Y') : Prop := ∃ z', σ (fin h) z' ∧ v' z' = y'

def Cells : Set (Set Hist) :=
  {C | ∃ y G, C = {s | w (fin s) = y ∧ ↑(G : Finset (Set Hist)) ⊆ typeOf Ψ s}}

theorem stepDet_iff_covered :
    StepDet Set.univ fin σ v' w Ψ ↔
    ∀ y', Calculus.Covered (Cells fin w Ψ) {h | Next fin σ v' h y'} := by
  rw [Histories.Records.stepDet_iff_finiteCertificate]
  constructor
  · intro cert y' h hn
    obtain ⟨G, hG, force⟩ := cert h y' hn
    exact ⟨_, ⟨w (fin h), G, rfl⟩, ⟨rfl, hG⟩, fun s hs => force s hs.1 hs.2⟩
  · intro cov h y' hy
    obtain ⟨C, ⟨y, G, rfl⟩, hh, sub⟩ := cov y' h hy
    exact ⟨G, hh.2, fun s e hs => sub ⟨e.trans hh.1, hs⟩⟩

end Cascade.FutureTests.Calculus.Historical

namespace Cascade.FutureTests.Calculus.Examples.Overwrite

abbrev State := Bool × Bool × Bool

def q (x : State) : Bool := x.1 && x.2.1 && x.2.2

def act (target : Bool) (x : State) (letter : Bool) : State :=
  if letter then (true, x.2.1, x.2.2) else (x.1, target, x.2.2)

theorem commute (t : Bool) (x : State) :
    act t (act t x true) false = act t (act t x false) «true» := rfl

def run (t : Bool) (x : State) : List Bool → State
  | [] => x
  | l :: w => Overwrite.run t (act t x l) w

theorem normal (t : Bool) (x : State) (w : List Bool) :
    Overwrite.run t x w = (if true ∈ w then true else x.1,
                 if false ∈ w then t else x.2.1, x.2.2) := by
  induction w generalizing x with
  | nil => simp [Overwrite.run]
  | cons l w ih =>
    cases l <;> simp [Overwrite.run, ih, act, List.mem_cons]

def Pure (w : List Bool) : Prop := true ∉ w ∨ false ∉ w

def Separate (t : Bool) (x y : State) : Prop :=
  ∀ w, Pure w → q (Overwrite.run t x w) = q (Overwrite.run t y w)

theorem pure_agree : Separate true (false,false,false) (false,false,true) := by
  intro w hw
  rw [normal, normal]
  rcases hw with h | h <;> simp [q, h]

theorem mixed_separates :
    q (Overwrite.run true (false,false,false) [true,false]) ≠
    q (Overwrite.run true (false,false,true) [true,false]) := by decide

theorem control_composes (x y : State) (h : Separate false x y) (w : List Bool) :
    q (Overwrite.run false x w) = q (Overwrite.run false y w) := by
  by_cases hb : false ∈ w
  · simp [normal, hb, q]
  · exact h w (Or.inr hb)

end Cascade.FutureTests.Calculus.Examples.Overwrite
