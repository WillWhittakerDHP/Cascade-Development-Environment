import Research.ReplacementOccupancyMonoid

open B3A13.Replacement (Config install repair repairRole roleState)


/-!
# Composition of future equivalences across operation classes (A011 critic-1)

Nothing here is adopted.  Checks of card hax3s2qw, items 1-3, on the B3-A13 Replacement
definitions as copied (byte-identical) in `ReplacementOccupancyMonoid.lean`.

For an alphabet `A` acting by `act : A → Config → Config`, `Fut act σ σ'` is agreement of
`roleState` after every word (left to right).  The union of two alphabets is `Sum.elim f g`.

* `fut_union_le`: the joint relation is always contained in each pure one.
* Item 1, `fut_rep_ins_iff`: Fut{repair, install} = Fut{repair} ∩ Fut{install}, with **no**
  hypotheses (the card's "a role and Nontrivial V" are not needed: without them every relation is
  total).
* Item 2, `RoleWitness.strict`: on one role, K = Fin 2, V = Bool, the pair (occ 0, all false) /
  (occ 1, all false) is in Fut{repairRole} ∩ Fut{install} but not in Fut{repairRole, install}.
* Item 3, `fut_rep_rr_iff`: Fut{repair, repairRole} = Fut{repair}, with no hypotheses.
* `SwapWitness.strict`: component-locality is not sufficient for composition.  On one role,
  K = Fin 2, V = Bool, the alphabets {repair 1 false} (reads and writes conditions only) and
  {swap the occupant} (reads and writes occupancy only) have joint future equivalence strictly
  finer than the intersection.
-/

set_option autoImplicit false

namespace Research.OperationClassComposition

open B3A13.Replacement

variable {R K V : Type}

/-- Run a word left to right. -/
def run {X A : Type} (act : A → X → X) (x : X) (w : List A) : X :=
  w.foldl (fun s a => act a s) x

/-- Future equivalence under an alphabet, observed at role level. -/
def Fut {A : Type} (act : A → Config R K V → Config R K V) (σ σ' : Config R K V) : Prop :=
  ∀ w : List A, roleState (run act σ w) = roleState (run act σ' w)

theorem run_map_inl {X A B : Type} (f : A → X → X) (g : B → X → X) (x : X) (w : List A) :
    run (Sum.elim f g) x (w.map Sum.inl) = run f x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (f a x)

theorem run_map_inr {X A B : Type} (f : A → X → X) (g : B → X → X) (x : X) (w : List B) :
    run (Sum.elim f g) x (w.map Sum.inr) = run g x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (g a x)

/-- The joint relation refines each pure one. -/
theorem fut_union_le {A B : Type} (f : A → Config R K V → Config R K V)
    (g : B → Config R K V → Config R K V) (σ σ' : Config R K V)
    (h : Fut (Sum.elim f g) σ σ') : Fut f σ σ' ∧ Fut g σ σ' := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := h (w.map Sum.inl); rwa [run_map_inl, run_map_inl] at this
  · have := h (w.map Sum.inr); rwa [run_map_inr, run_map_inr] at this

/-- An invariant that forces role-level agreement and is preserved by every letter lies inside
future equivalence. -/
theorem fut_of_invariant {A : Type} (act : A → Config R K V → Config R K V)
    (E : Config R K V → Config R K V → Prop)
    (h0 : ∀ σ σ', E σ σ' → roleState σ = roleState σ')
    (hs : ∀ a σ σ', E σ σ' → E (act a σ) (act a σ')) :
    ∀ σ σ', E σ σ' → Fut act σ σ' := by
  intro σ σ' h w
  induction w generalizing σ σ' with
  | nil => exact h0 _ _ h
  | cons a w ih => exact ih _ _ (hs a σ σ' h)

/-- With no role, or a subsingleton condition type, every future equivalence is total. -/
theorem fut_trivial {A : Type} (act : A → Config R K V → Config R K V)
    (h : IsEmpty R ∨ Subsingleton V) (σ σ' : Config R K V) : Fut act σ σ' := by
  intro w; funext r
  rcases h with h | h
  · exact (IsEmpty.false r).elim
  · exact Subsingleton.elim _ _

/-- Letters. -/
def repAct [DecidableEq K] : K × V → Config R K V → Config R K V :=
  fun kv σ => repair kv.1 kv.2 σ
def insAct [DecidableEq R] : R × K → Config R K V → Config R K V :=
  fun rk σ => install rk.1 rk.2 σ
def rrAct [DecidableEq K] : R × V → Config R K V → Config R K V :=
  fun rv σ => repairRole rv.1 rv.2 σ

/-- Under constituent repairs with `Nontrivial V`, future equivalence forces equal occupancy. -/
theorem occ_eq_of_fut_rep [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V)
    (h : Fut (repAct (R := R)) σ σ') : σ.occ = σ'.occ := by
  funext r
  by_contra hne
  obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
  have h0 : σ.cond (σ.occ r) = σ'.cond (σ'.occ r) := congrFun (h []) r
  have h1 := congrFun (h [(σ.occ r, v)]) r
  have e1 : roleState (run repAct σ [(σ.occ r, v)]) r = v := by
    simp [run, repAct, roleState, repair]
  have e2 : roleState (run repAct σ' [(σ.occ r, v)]) r = σ'.cond (σ'.occ r) := by
    simp only [run, List.foldl, repAct, roleState, repair, Function.comp_apply]
    exact Function.update_of_ne (Ne.symm hne) _ _
  rw [e1, e2] at h1
  exact hv (h0.trans h1.symm).symm

/-- Under installations with a role `r₀`, future equivalence forces equal conditions. -/
theorem cond_eq_of_fut_ins [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (h : Fut (insAct (V := V)) σ σ') : σ.cond = σ'.cond := by
  funext k
  have := congrFun (h [(r₀, k)]) r₀
  simpa [run, insAct, roleState, install] using this

/-- **Item 1.** Fut{repair, install} = Fut{repair} ∩ Fut{install}, unconditionally. -/
theorem fut_rep_ins_iff [DecidableEq R] [DecidableEq K] (σ σ' : Config R K V) :
    Fut (Sum.elim (repAct (R := R)) (insAct (V := V))) σ σ' ↔
      Fut (repAct (R := R)) σ σ' ∧ Fut (insAct (V := V)) σ σ' := by
  refine ⟨fut_union_le _ _ σ σ', fun ⟨hr, hi⟩ => ?_⟩
  by_cases hR : IsEmpty R
  · exact fut_trivial _ (Or.inl hR) σ σ'
  by_cases hV : Subsingleton V
  · exact fut_trivial _ (Or.inr hV) σ σ'
  obtain ⟨r₀⟩ := not_isEmpty_iff.mp hR
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  have : σ = σ' := Config.ext' (occ_eq_of_fut_rep σ σ' hr) (cond_eq_of_fut_ins r₀ σ σ' hi)
  subst this
  intro w; rfl

/-- **Item 3.** Fut{repair, repairRole} = Fut{repair}, unconditionally. -/
theorem fut_rep_rr_iff [DecidableEq K] (σ σ' : Config R K V) :
    Fut (Sum.elim (repAct (R := R)) (rrAct (R := R))) σ σ' ↔ Fut (repAct (R := R)) σ σ' := by
  refine ⟨fun h => (fut_union_le _ _ σ σ' h).1, fun h => ?_⟩
  by_cases hV : Subsingleton V
  · exact fut_trivial _ (Or.inr hV) σ σ'
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  refine fut_of_invariant _ (Fut (repAct (R := R))) (fun _ _ h => h []) ?_ σ σ' h
  intro a τ τ' hτ
  have step : ∀ k v, Fut (repAct (R := R)) (repair k v τ) (repair k v τ') :=
    fun k v w => hτ ((k, v) :: w)
  cases a with
  | inl kv => exact step kv.1 kv.2
  | inr rv =>
    have ho := occ_eq_of_fut_rep τ τ' hτ
    show Fut repAct (repair (τ.occ rv.1) rv.2 τ) (repair (τ'.occ rv.1) rv.2 τ')
    rw [← ho]
    exact step _ _

/-! ## Item 2: role-addressed repair and installation do not compose -/

namespace RoleWitness

/-! The pair is `InstallOnly.a`, `InstallOnly.b` of `COMMISSIONS/B3-A13/state/OpeningsBoundaries.lean`:
one role, pump 0 or pump 1 installed, both pumps failed. -/
open B3A13.Replacement.InstallOnly (a b)

theorem fut_rr : Fut (rrAct (K := Fin 2)) a b := by
  refine fut_of_invariant _ (fun σ σ' => roleState σ = roleState σ') (fun _ _ h => h) ?_ a b
    (funext fun _ => rfl)
  rintro ⟨r, v⟩ σ σ' _
  funext u
  simp [rrAct, repairRole, repair, roleState]

theorem fut_ins : Fut (insAct (V := Bool)) a b :=
  fut_of_invariant _ (fun σ σ' => σ.cond = σ'.cond ∧ roleState σ = roleState σ')
    (fun _ _ h => h.2) (fun rk σ σ' h => install_preserves σ σ' h.1 h.2 rk.1 rk.2) a b
    ⟨rfl, funext fun _ => rfl⟩

theorem not_fut_joint : ¬ Fut (Sum.elim (rrAct (K := Fin 2)) (insAct (V := Bool))) a b := by
  intro h
  have := congrFun (h [Sum.inl ((), true), Sum.inr ((), 0)]) ()
  revert this
  decide

/-- **Item 2.** The intersection strictly contains the joint relation. -/
theorem strict : (Fut (rrAct (K := Fin 2)) a b ∧ Fut (insAct (V := Bool)) a b) ∧
    ¬ Fut (Sum.elim (rrAct (K := Fin 2)) (insAct (V := Bool))) a b :=
  ⟨⟨fut_rr, fut_ins⟩, not_fut_joint⟩

end RoleWitness

/-! ## Component-locality is not sufficient -/

namespace SwapWitness

/-- Swap the occupant of the single role: reads and writes occupancy only. -/
def swap (σ : Pump.Cfg) : Pump.Cfg := ⟨fun r => if σ.occ r = 0 then 1 else 0, σ.cond⟩

/-- Repair constituent 1 to `false`: reads nothing, writes conditions only. -/
def rep1 (σ : Pump.Cfg) : Pump.Cfg := repair 1 false σ

def swapAct : Unit → Pump.Cfg → Pump.Cfg := fun _ => swap
def rep1Act : Unit → Pump.Cfg → Pump.Cfg := fun _ => rep1

theorem swap_swap (σ : Pump.Cfg) : swap (swap σ) = σ := by
  refine Config.ext' (funext fun r => ?_) rfl
  simp only [swap]
  have key : ∀ k : Fin 2, (if (if k = 0 then (1 : Fin 2) else 0) = 0 then (1 : Fin 2) else 0) = k := by
    decide
  exact key _

theorem rep1_rep1 (σ : Pump.Cfg) : rep1 (rep1 σ) = rep1 σ := by
  refine Config.ext' rfl ?_
  simp [rep1, repair]

/-- Occupant 1, conditions (true, false).  The other configuration of the witness is the pump's
`Pump.start`: occupant 0, conditions (false, true). -/
def b : Pump.Cfg := ⟨fun _ => 1, ![true, false]⟩

theorem fut_rep1 : Fut rep1Act Pump.start b := by
  refine fut_of_invariant _
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (rep1 σ) = roleState (rep1 σ'))
    (fun _ _ h => h.1) ?_ Pump.start b ⟨?_, ?_⟩
  · rintro _ σ σ' ⟨_, h2⟩
    exact ⟨h2, by simp only [rep1Act, rep1_rep1]; exact h2⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem fut_swap : Fut swapAct Pump.start b := by
  refine fut_of_invariant _
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (swap σ) = roleState (swap σ'))
    (fun _ _ h => h.1) ?_ Pump.start b ⟨?_, ?_⟩
  · rintro _ σ σ' ⟨h1, h2⟩
    exact ⟨h2, by simp only [swapAct, swap_swap]; exact h1⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem not_fut_joint : ¬ Fut (Sum.elim rep1Act swapAct) Pump.start b := by
  intro h
  have := congrFun (h [Sum.inr (), Sum.inl ()]) ()
  revert this
  decide

/-- **Component-locality does not give composition**: each operation reads and writes a single
component, yet the joint future equivalence is strictly finer than the intersection. -/
theorem strict : (Fut rep1Act Pump.start b ∧ Fut swapAct Pump.start b) ∧
    ¬ Fut (Sum.elim rep1Act swapAct) Pump.start b :=
  ⟨⟨fut_rep1, fut_swap⟩, not_fut_joint⟩

end SwapWitness

end Research.OperationClassComposition

#print axioms Research.OperationClassComposition.fut_rep_ins_iff
#print axioms Research.OperationClassComposition.fut_rep_rr_iff
#print axioms Research.OperationClassComposition.RoleWitness.strict
#print axioms Research.OperationClassComposition.SwapWitness.strict
