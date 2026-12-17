import Research.B005.HullAccount

/-!
# B005 critic-3: finiteness is needed in `hullDecides_iff_unique`; every upper set is an `Excludes`

Research Lean (not adopted), commission B005, participant critic-3.

* `excludes_realize_iff`: every upward-closed family `U` of premise sets is exactly the family of
  excluding catalogues of one exclusion model (situations = premise sets, `prem p m := p ∈ m`,
  answer `m ∈ U`, excluded answer `False`).  So the withdrawal side (`ExU`) ranges over *all* upper
  sets, as the restriction side (`Iᶜ`) does.
* `hullDecides_needs_finite`: over `P = ℕ`, `U = {S | 0 ∈ S ∨ S infinite}`, the (infinite) catalogue
  `univ` has the unique support `{0}`, yet the hull's rule fails at `Y = {0}`: withdrawing `0` keeps
  the exclusion (the infinite rest still excludes) although `Y` meets `⋂₀ supports = {0}`.
-/

namespace B005.CriticHull

open Cascade.Support B005.HullAccount

section Realize

variable {P : Type}

theorem excludes_realize_iff (U : Set (Set P)) (hU : IsUpperSet U) (S : Set P) :
    Excludes (Set.univ : Set (Set P)) (fun p m => p ∈ m) (fun m => m ∈ U) ({False} : Set Prop) S ↔
      S ∈ U := by
  constructor
  · intro h
    by_contra hS
    exact h S ⟨trivial, fun p hp => hp⟩ (Set.mem_singleton_iff.2 (eq_false hS))
  · intro hS m hm hq
    have hmU : m ∈ U := hU (fun p hp => hm.2 p hp) hS
    exact cast (Set.mem_singleton_iff.1 hq) hmU

end Realize

/-- `U₀ = {S ⊆ ℕ | 0 ∈ S ∨ S infinite}`. -/
def U₀ : Set (Set ℕ) := {S | 0 ∈ S ∨ S.Infinite}

theorem isUpperSet_U₀ : IsUpperSet U₀ := by
  rintro S T hST (h | h)
  · exact Or.inl (hST h)
  · exact Or.inr (h.mono hST)

abbrev Ex (S : Set ℕ) : Prop :=
  Excludes (Set.univ : Set (Set ℕ)) (fun p m => p ∈ m) (fun m => m ∈ U₀) ({False} : Set Prop) S

theorem ex_iff (S : Set ℕ) : Ex S ↔ S ∈ U₀ := excludes_realize_iff U₀ isUpperSet_U₀ S

abbrev Sup (S : Set ℕ) : Prop :=
  IsSupport (Set.univ : Set (Set ℕ)) (fun p m => p ∈ m) (fun m => m ∈ U₀) ({False} : Set Prop)
    Set.univ S

theorem sup_zero : Sup {0} := by
  refine ⟨Set.subset_univ _, (ex_iff _).2 (Or.inl rfl), fun T hT => ?_⟩
  rw [Set.ssubset_singleton_iff] at hT
  subst hT
  intro hE
  rcases (ex_iff _).1 hE with h | h
  · exact h
  · exact h Set.finite_empty

theorem sup_unique (S : Set ℕ) (hS : Sup S) : S = {0} := by
  obtain ⟨-, hx, hmin⟩ := hS
  rcases (ex_iff S).1 hx with h0 | hinf
  · by_contra hne
    refine hmin {0} (Set.ssubset_iff_subset_ne.2 ⟨Set.singleton_subset_iff.2 h0, Ne.symm hne⟩) ?_
    exact (ex_iff _).2 (Or.inl rfl)
  · exfalso
    obtain ⟨x, hx⟩ := hinf.nonempty
    exact hmin _ (Set.sdiff_singleton_ssubset.2 hx)
      ((ex_iff _).2 (Or.inr (hinf.sdiff (Set.finite_singleton x))))

theorem supportFam_eq :
    supportFam (Set.univ : Set (Set ℕ)) (fun p m => p ∈ m) (fun m => m ∈ U₀) ({False} : Set Prop)
      Set.univ = {{0}} := by
  ext S
  exact ⟨fun h => sup_unique S h, fun h => (Set.mem_singleton_iff.1 h) ▸ sup_zero⟩

/-- **Witness.** For an infinite catalogue the support can be unique while the hull's rule fails:
the `←` direction of `hullDecides_iff_unique` needs finiteness (min-completeness). -/
theorem hullDecides_needs_finite :
    (∃! S, Sup S) ∧
      ¬ HullDecides (Set.univ : Set (Set ℕ)) (fun p m => p ∈ m) (fun m => m ∈ U₀)
        ({False} : Set Prop) Set.univ := by
  refine ⟨⟨{0}, sup_zero, sup_unique⟩, fun h => ?_⟩
  have hsurv : Ex (Set.univ \ {0}) :=
    (ex_iff _).2 (Or.inr (Set.infinite_univ.sdiff (Set.finite_singleton 0)))
  have := (h {0}).1 hsurv
  rw [supportFam_eq, Set.sInter_singleton] at this
  exact Set.disjoint_left.1 this rfl rfl

end B005.CriticHull
