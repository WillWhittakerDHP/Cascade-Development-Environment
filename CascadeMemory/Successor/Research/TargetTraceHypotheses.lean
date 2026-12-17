import Research.ReplacementTargetTrace

open B3A13.Replacement (Config repair TwoRoles.shared)


/-!
# B029 critic-1 · Which hypotheses on `V` do work in the target-trace results

Review of bvyg4nj2.  A configuration `σ : Config R K V` has `cond : K → V`; so if `V` is empty,
a configuration exists only when `K` is empty, and then `occ : R → K` forces `R` empty.  Hence the
`[Nonempty V]` hypotheses of `targetTrace_future_iff` and `roleOnly_targetTrace_iff` are needed by
the proofs given but not by the statements: both hold for every `V`.  The `[Nontrivial V]` of
`lastWrite_eq_of_targetTrace_eq` is likewise unnecessary.  `final_cond_all_eq_iff` does need
`Nontrivial V` (witness below, `V = Unit`).
-/

set_option autoImplicit false

namespace B029.TargetTraceCritic

open B029.TargetTrace B029.TargetTrace.Letter

variable {R K V : Type}

/-- Any configuration gives `V` an element, or forces every occupancy function to agree. -/
theorem nonempty_or_occ_subsingleton (σ : Config R K V) :
    Nonempty V ∨ ∀ o o' : R → K, o = o' := by
  by_cases hK : Nonempty K
  · obtain ⟨k⟩ := hK; exact Or.inl ⟨σ.cond k⟩
  · right; intro o o'; funext r; exact absurd ⟨o r⟩ hK

/-- `targetTrace_future_iff` without `Nonempty V`. -/
theorem targetTrace_future_iff' [DecidableEq R] [DecidableEq K]
    (w : List (Letter R K V)) (σ σ' : Config R K V) :
    (∀ u, targetTrace (w ++ u) σ = targetTrace (w ++ u) σ') ↔
      ∀ r ∈ S w ∪ U w, σ.occ r = σ'.occ r := by
  rcases nonempty_or_occ_subsingleton σ with hV | hO
  · exact targetTrace_future_iff w σ σ'
  · have h := hO σ.occ σ'.occ
    constructor
    · intro _ r _; rw [h]
    · intro _ u; exact targetTrace_cond_indep _ σ σ' h

/-- `roleOnly_targetTrace_iff` without `Nonempty V`. -/
theorem roleOnly_targetTrace_iff' [DecidableEq R] [DecidableEq K] (σ σ' : Config R K V) :
    (∀ w : List (Letter R K V), (∀ a ∈ w, a.isRole = true) →
        targetTrace w σ = targetTrace w σ') ↔ σ.occ = σ'.occ := by
  rcases nonempty_or_occ_subsingleton σ with hV | hO
  · exact roleOnly_targetTrace_iff σ σ'
  · exact ⟨fun _ => hO _ _, fun h w _ => targetTrace_cond_indep w σ σ' h⟩

/-- `lastWrite` agrees with the run of the translation; it depends on `o` only through the
translation. -/
theorem lastWriteAux_eq_of_translate_eq [DecidableEq R] [DecidableEq K]
    (w : List (Letter R K V)) (o o' : R → K) (m : K → Option V)
    (h : ∀ r ∈ S w, o r = o' r) : lastWriteAux w o m = lastWriteAux w o' m := by
  induction w generalizing o o' m with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | rep k v => exact ih o o' _ (by simpa [S] using h)
    | ins s k =>
      apply ih
      intro r hr
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [Function.update_of_ne hrs]
        exact h r (by simp [S, hr, hrs])
    | role s v =>
      have hs : o s = o' s := h s (by simp [S])
      simp only [lastWriteAux, hs]
      exact ih o o' _ (fun r hr => h r (by simp [S, hr]))

/-- `lastWrite_eq_of_targetTrace_eq` without `Nontrivial V`. -/
theorem lastWrite_eq_of_S_agree [DecidableEq R] [DecidableEq K]
    (w : List (Letter R K V)) (o o' : R → K) (h : ∀ r ∈ S w, o r = o' r) :
    lastWrite w o = lastWrite w o' :=
  lastWriteAux_eq_of_translate_eq w o o' _ h

/-- `final_cond_all_eq_iff` does need `Nontrivial V`: with `V = Unit`, final conditions always
agree while last-write maps can differ. -/
theorem final_cond_all_eq_iff_needs_nontrivial :
    (∀ c : Fin 2 → Unit,
        (run [role () ()] (⟨fun _ => 0, c⟩ : Config Unit (Fin 2) Unit)).cond =
        (run [role () ()] (⟨fun _ => 1, c⟩ : Config Unit (Fin 2) Unit)).cond) ∧
      lastWrite ([role () ()] : List (Letter Unit (Fin 2) Unit)) (fun _ => 0) ≠
        lastWrite [role () ()] (fun _ => 1) := by
  refine ⟨fun c => funext fun _ => rfl, fun h => ?_⟩
  have := congrFun h 1
  simp [lastWrite, lastWriteAux] at this

/-- The full occupancy just before each role repair (one reading of the brief's candidate) is
strictly finer than the target trace: here the traces agree but the occupancy of the other role
before the role repair differs. -/
theorem occ_snapshot_finer :
    targetTrace ([role true true] : List (Letter Bool (Fin 2) Bool)) TwoRoles.shared =
        targetTrace [role true true] Witness.σ' ∧ TwoRoles.shared.occ ≠ Witness.σ'.occ := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrFun h false
  simp [TwoRoles.shared, Witness.σ'] at this

end B029.TargetTraceCritic
