import Research.HorizonSimulation.SelfLoop

/-!
# Boundary examples (B068, target 5)

* `MachineB`: states `Option ℕ` (`none` = start, `some i` = `R i`), all admitted; the start has a
  choice `i` into `R i` for every `i`; `R (i+1)` has one choice, into `R i`; `R 0` has none.
  Every response set is a singleton.  Here `hle` is a simulation, `P L = ∅`, `L = {start}` and
  `V = ∅`; so without the adjoined state, `hle` being a simulation does not give `V = L`.
* `EmptyResponse`: one choice with an empty response set breaks 1(a) and 1(b).
* `VacMachineB`: `vac MachineB.M` breaks the literal dichotomy `IsSim (hle) → P L = ∅ ∨ V = L`
  when empty response sets are allowed.
-/

set_option autoImplicit false

namespace HorizonSimulation

open B040.ChoicePredecessor

namespace MachineB

/-- Start `none` with a choice into each `R i = some i`; `R (i+1) → R i`; `R 0` dead. -/
def M : ChoiceSys (Option ℕ) ℕ where
  adm := Set.univ
  en s c := match s with
    | none => True
    | some k => k = c + 1
  resp _ c := {some c}

theorem noEmptyResp : NoEmptyResp M := fun _ c _ => ⟨some c, rfl⟩

theorem some_mem_iter (n k : ℕ) : some k ∈ iter M n ↔ n ≤ k := by
  induction n generalizing k with
  | zero => exact iff_of_true trivial (Nat.zero_le k)
  | succ n ih =>
    change some k ∈ P M (iter M n) ↔ _
    constructor
    · rintro ⟨-, c, hc, hr⟩
      have h1 := (ih c).1 (hr rfl)
      change k = c + 1 at hc
      omega
    · intro h
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
      exact ⟨trivial, c, rfl, Set.singleton_subset_iff.2 ((ih c).2 (by omega))⟩

theorem none_mem_iter : ∀ n, (none : Option ℕ) ∈ iter M n
  | 0 => trivial
  | n + 1 => ⟨trivial, n, trivial, Set.singleton_subset_iff.2 ((some_mem_iter n n).2 le_rfl)⟩

theorem L_eq : L M = {none} := by
  ext z
  rw [mem_L_iff, Set.mem_singleton_iff]
  cases z with
  | none => exact iff_of_true none_mem_iter rfl
  | some k =>
    refine iff_of_false (fun h => ?_) (Option.some_ne_none k)
    have := (some_mem_iter (k + 1) k).1 (h (k + 1))
    omega

theorem P_L_eq_empty : P M (L M) = ∅ := by
  ext z
  refine iff_of_false ?_ (Set.notMem_empty z)
  rintro ⟨-, c, -, hr⟩
  have h := hr (Set.mem_singleton (some c))
  rw [L_eq] at h
  exact Option.some_ne_none c h

theorem V_eq_empty : V M = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro z hz
  have h := (P M).mono (V_sub_L M) ((P M).map_gfp.ge hz)
  rw [P_L_eq_empty] at h
  exact h

theorem start_mem_L : (none : Option ℕ) ∈ L M := by rw [L_eq]; rfl

theorem start_not_mem_V : (none : Option ℕ) ∉ V M := by rw [V_eq_empty]; exact id

theorem V_ne_L : V M ≠ L M := fun h => start_not_mem_V (h ▸ start_mem_L)

/-- **5(i).** In machine B the horizon preorder is a simulation, although `V ≠ L`. -/
theorem hle_isSim : IsSim M (hle M) := hle_isSim_of_dichotomy M (Or.inl P_L_eq_empty)

/-- With the self-loop adjoined, the horizon preorder of machine B is not a simulation. -/
theorem not_star_isSim : ¬ IsSim (star M) (hle (star M)) :=
  fun h => V_ne_L ((V_eq_L_iff_star_isSim M).2 h)

end MachineB

namespace EmptyResponse

/-- Two admitted states; `true` has one choice with empty response set, `false` has none. -/
def M : ChoiceSys Bool Unit where
  adm := Set.univ
  en s _ := s = true
  resp _ _ := ∅

/-- The relation `{(true, false)}`. -/
def R (a b : Bool) : Prop := a = true ∧ b = false

theorem R_isSim : IsSim M R := by
  rintro _ _ _ _ _ _ _ ⟨t, ht⟩
  exact ht.elim

theorem R_admPres : AdmPres M R := fun _ _ _ _ => trivial

/-- **5(ii).** Without `NoEmptyResp`, 1(a) fails: `R` is not contained in `hle`. -/
theorem not_hle : ¬ hle M true false := by
  intro h
  obtain ⟨-, c, hc, -⟩ := h 1 ⟨trivial, (), rfl, Set.empty_subset _⟩
  exact Bool.false_ne_true hc

theorem true_mem_V : true ∈ V M :=
  (P M).le_gfp (a := {true}) (fun _ hs => ⟨trivial, (), hs, Set.empty_subset _⟩) rfl

theorem false_not_mem_V : false ∉ V M := by
  intro h
  obtain ⟨-, c, hc, -⟩ := (P M).map_gfp.ge h
  exact Bool.false_ne_true hc

/-- **5(ii).** Without `NoEmptyResp`, 1(a) and 1(b) both fail. -/
theorem sim_le_hle_fails :
    IsSim M R ∧ AdmPres M R ∧ R true false ∧ ¬ hle M true false ∧ true ∈ V M ∧ false ∉ V M :=
  ⟨R_isSim, R_admPres, ⟨rfl, rfl⟩, not_hle, true_mem_V, false_not_mem_V⟩

end EmptyResponse

namespace VacMachineB

/-- Machine B with an adjoined state whose only choice has an empty response set. -/
abbrev N := vac MachineB.M

theorem L_eq : L N = lift (L MachineB.M) := L_adjoin _ (Set.empty_subset _)

theorem V_eq : V N = lift (V MachineB.M) := V_adjoin _ (Set.empty_subset _)

theorem P_L_ne_empty : P N (L N) ≠ ∅ := by
  intro h
  have : (none : Option (Option ℕ)) ∈ P N (L N) := ⟨trivial, none, trivial, Set.empty_subset _⟩
  rw [h] at this
  exact this

theorem V_ne_L : V N ≠ L N := by
  rw [V_eq, L_eq]
  exact fun h => MachineB.V_ne_L (lift_injective h)

theorem P_neChoices_L_eq_empty : P (neChoices N) (L N) = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rintro z ⟨-, c', ⟨hc', hne⟩, hr⟩
  rw [L_eq] at hr
  cases z with
  | none =>
    cases c' with
    | none => obtain ⟨t, ht⟩ := hne; exact ht
    | some c => exact hc'
  | some s =>
    cases c' with
    | none => exact hc'
    | some c =>
      have h : s ∈ P MachineB.M (L MachineB.M) :=
        ⟨trivial, c, hc', fun t ht => some_mem_lift.1 (hr ⟨t, ht, rfl⟩)⟩
      rw [MachineB.P_L_eq_empty] at h
      exact h

theorem hle_isSim : IsSim N (hle N) := (hle_isSim_iff_dichotomy N).2 (Or.inl P_neChoices_L_eq_empty)

/-- **5(ii).** With an empty response set, `hle` is a simulation while `P L ≠ ∅` and `V ≠ L`:
the direction `IsSim → P L = ∅ ∨ V = L` of the dichotomy needs `NoEmptyResp`. -/
theorem literal_dichotomy_fails :
    IsSim N (hle N) ∧ P N (L N) ≠ ∅ ∧ V N ≠ L N :=
  ⟨hle_isSim, P_L_ne_empty, V_ne_L⟩

end VacMachineB

end HorizonSimulation
