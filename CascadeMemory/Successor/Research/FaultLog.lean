import Mathlib
import Research.MenuPreservation

/-!
# The fault log, concretely (B053, item 3)

States: `none` (no fault) or `some X` for a fault `X ∈ {A, B, C}`.
Questions: "Was it X?", indexed by `Fault`.

* Original reader: one procedure (`Unit`), after which all three questions are answerable.
* Replacement reader: three procedures; procedure `x` arms the pair of faults other than `x`
  (so procedure `.C` arms `{A, B}`), after which "Was it X?" is answerable iff `X` is armed.

A procedure with answerable set `S` *settles* a target `g : State → α` iff there is an
answerable question `q ∈ S` such that `g` is determined by the observation
(first verdict: none vs fault, answer to "Was it q?").
-/

namespace FaultLog

open MenuPreservation

inductive Fault
  | A | B | C
  deriving DecidableEq, Repr

instance : Fintype Fault :=
  Fintype.ofList [Fault.A, Fault.B, Fault.C] (fun x => by cases x <;> simp)

abbrev State := Option Fault

/-- Original reader: one procedure, all three questions answerable. -/
def origS : Unit → Set Fault := fun _ => Set.univ

/-- Replacement reader: procedure `x` arms the pair of faults other than `x`. -/
def replS : Fault → Set Fault := fun x => {x}ᶜ

/-- The observation available with channel `q`: first verdict, then "was it q?". -/
def obs (q : Fault) (s : State) : Bool × Bool := (s.isNone, decide (s = some q))

/-- A procedure with answerable set `S` settles `g`: some answerable `q` makes `g` a function
of the observation `obs q`. -/
def Settles {α : Type*} (S : Set Fault) (g : State → α) : Prop :=
  ∃ q ∈ S, ∀ s t : State, obs q s = obs q t → g s = g t

/-- The restriction of `g` to the three fault states takes at most two values. -/
def AtMostTwoOnFaults {α : Type*} (g : State → α) : Prop :=
  g (some .A) = g (some .B) ∨ g (some .A) = g (some .C) ∨ g (some .B) = g (some .C)

theorem settles_iff {α : Type*} (S : Set Fault) (g : State → α) :
    Settles S g ↔ ∃ q ∈ S, ∀ x y : Fault, x ≠ q → y ≠ q → g (some x) = g (some y) := by
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, fun x y hx hy => h _ _ ?_⟩
    simp [obs, hx, hy]
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, fun s t hst => ?_⟩
    simp only [obs, Prod.mk.injEq] at hst
    obtain ⟨h1, h2⟩ := hst
    rcases s with _ | x <;> rcases t with _ | y
    · rfl
    · simp at h1
    · simp at h1
    · by_cases hx : x = q
      · subst hx
        have : y = x := by simpa using h2
        rw [this]
      · have hy : y ≠ q := by
          intro hy; subst hy; simp [hx] at h2
        exact h x y hx hy

/-- Original reader settles exactly the targets taking at most two values on the faults. -/
theorem orig_settles_iff {α : Type*} (g : State → α) :
    Settles (origS ()) g ↔ AtMostTwoOnFaults g := by
  rw [settles_iff]
  constructor
  · rintro ⟨q, -, h⟩
    cases q
    · exact Or.inr (Or.inr (h .B .C (by decide) (by decide)))
    · exact Or.inr (Or.inl (h .A .C (by decide) (by decide)))
    · exact Or.inl (h .A .B (by decide) (by decide))
  · rintro (h | h | h)
    · exact ⟨.C, trivial, fun x y hx hy => by cases x <;> cases y <;> simp_all⟩
    · exact ⟨.B, trivial, fun x y hx hy => by cases x <;> cases y <;> simp_all⟩
    · exact ⟨.A, trivial, fun x y hx hy => by cases x <;> cases y <;> simp_all⟩

/-- Replacement reader (some procedure) settles exactly the same targets. -/
theorem repl_settles_iff {α : Type*} (g : State → α) :
    (∃ r, Settles (replS r) g) ↔ AtMostTwoOnFaults g := by
  rw [← orig_settles_iff]
  simp only [settles_iff]
  constructor
  · rintro ⟨r, q, -, h⟩
    exact ⟨q, trivial, h⟩
  · rintro ⟨q, -, h⟩
    refine ⟨if q = .A then .B else .A, q, ?_, h⟩
    cases q <;> simp [replS]

/-- (a) Every target whose restriction to the faults takes at most two values is settled by
both readers. -/
theorem both_settle {α : Type*} (g : State → α) (hg : AtMostTwoOnFaults g) :
    Settles (origS ()) g ∧ ∃ r, Settles (replS r) g :=
  ⟨(orig_settles_iff g).2 hg, (repl_settles_iff g).2 hg⟩

theorem bool_atMostTwo (f : State → Bool) : AtMostTwoOnFaults f := by
  unfold AtMostTwoOnFaults
  cases f (some .A) <;> cases f (some .B) <;> cases f (some .C) <;> simp

/-- (a) Every Boolean target is settled by both readers. -/
theorem both_settle_bool (f : State → Bool) :
    Settles (origS ()) f ∧ ∃ r, Settles (replS r) f :=
  both_settle f (bool_atMostTwo f)

theorem card_fault : Fintype.card Fault = 3 := rfl

theorem card_bool_targets : Fintype.card (State → Bool) = 16 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_option, card_fault]
  rfl

/-! ### (b) Menus -/

/-- The replacement offers every menu of at most two questions. -/
theorem repl_offers_two (M : Finset Fault) (hM : M.card ≤ 2) : Offers replS (M : Set Fault) := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ M := by
    by_contra h
    push Not at h
    have : M = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    subst this
    rw [Finset.card_univ, card_fault] at hM
    omega
  refine ⟨r, fun x hx => ?_⟩
  simp only [replS, Set.mem_compl_iff, Set.mem_singleton_iff]
  rintro rfl
  exact hr hx

/-- The replacement does not offer the three-question menu. -/
theorem repl_not_offers_three : ¬ Offers replS (Set.univ : Set Fault) := by
  rintro ⟨r, hr⟩
  exact hr (Set.mem_univ r) rfl

/-- The original offers every menu. -/
theorem orig_offers_all (M : Set Fault) : Offers origS M := ⟨(), Set.subset_univ M⟩

/-- Original → replacement fails menu preservation, even for finite menus. -/
theorem not_preserves_orig_repl :
    ¬ Preserves Set.univ origS replS ∧ ¬ Preserves {M | M.Finite} origS replS := by
  refine ⟨fun h => repl_not_offers_three (h _ trivial (orig_offers_all _)),
    fun h => repl_not_offers_three (h _ Set.finite_univ (orig_offers_all _))⟩

/-- Replacement → original holds. -/
theorem preserves_repl_orig : Preserves Set.univ replS origS :=
  fun M _ _ => orig_offers_all M

end FaultLog
