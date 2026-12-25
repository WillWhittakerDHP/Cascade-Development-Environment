import CascadeMemory.Withdrawal.Partners.BoundaryEdits
import CascadeMemory.Withdrawal.Partners.ProfileCounts
import CascadeMemory.Inquiry.Revision.Acts

/-!
# Permanent acceptances and named reports in one edit language

The state is a base relation with the set of names in force.  Sets in `𝒜` may be accepted for good, and the reports
`A i` accepted and withdrawn by name.  Two bases with the same names in force give the same profile on the tests after
all these edits exactly when they have the same profile on the tests closed under intersection with the sets in `𝒜` and
the reports (`fut_edit_iff`); with only acceptances this is `fut_restrict_iff`.  The names in force are not themselves
determined by the futures: a report that excludes nothing may be in force or not (`fut_vacuous_report`).

A saved profile supports self-update under the acceptances, by a map on saved profiles for each accepted set that
commutes with the restriction, exactly when it performs the edits (`performsEdits_iff_update`).

The criterion `restrict_performable_iff` needs a nonempty type of readings: with none, all profiles agree
(`restrict_performable_needs_reading`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

open Ledgers.EntryLedger (Fut le_fut fut_act)
open Inquiry.Revision (fut_obs)
open Ledgers.Operations (Op)

variable {U T N : Type}

theorem fut_restrict_iff (𝒯 𝒜 : Set (Set T)) (L L' : U → T → Prop) :
    Fut restrict (profile 𝒯) 𝒜 L L' ↔ ProfileEq (Close 𝒯 𝒜) L L' := by
  simp only [Fut, profile_eq_iff, profileEq_close_iff]

theorem performsEdits_iff_update (𝒜 𝒮 : Set (Set T)) :
    PerformsEdits U 𝒜 𝒮 ↔ ∀ B ∈ 𝒜, ∃ u : (U → 𝒮 → Prop) → (U → 𝒮 → Prop),
      ∀ L, profile 𝒮 (restrict L B) = u (profile 𝒮 L) := by
  constructor
  · intro h B hB
    obtain ⟨u, hu⟩ := (Function.factorsThrough_iff (f := profile (U := U) 𝒮) fun L => profile 𝒮 (restrict L B)).1
      fun L L' e => profile_eq_iff.2 (h L L' (profile_eq_iff.1 e) B hB)
    exact ⟨u, congrFun hu⟩
  · intro h L L' e B hB
    obtain ⟨u, hu⟩ := h B hB
    exact profile_eq_iff.1 (by rw [hu, hu, profile_eq_iff.2 e])

variable [DecidableEq N]

/-- Accept a set for good, which restricts the base, or accept or withdraw a report by name. -/
def edit (s : (U → T → Prop) × Finset N) : Set T ⊕ Op N → (U → T → Prop) × Finset N
  | .inl B => (restrict s.1 B, s.2)
  | .inr o => (s.1, o.apply s.2)

theorem fut_edit_iff (𝒯 𝒜 : Set (Set T)) (A : N → Set T) (W : Finset N) (L L' : U → T → Prop) :
    Fut edit (fun s => profile 𝒯 (current s.1 A s.2)) (Sum.inl '' 𝒜 ∪ Set.range Sum.inr) (L, W) (L', W) ↔
      ProfileEq (Close 𝒯 (𝒜 ∪ Set.range A)) L L' := by
  constructor
  · intro h
    -- withdraw the names in force, then make the edits that a member of the closure calls for
    induction W using Finset.induction_on with
    | insert i W hi ih =>
      exact ih (by simpa [edit, Op.apply, Finset.erase_insert hi] using fut_act h (Or.inr ⟨.withdraw i, rfl⟩))
    | empty =>
      intro u S hS
      have key : ∀ W L L', Fut edit (fun s => profile 𝒯 (current s.1 A s.2)) (Sum.inl '' 𝒜 ∪ Set.range Sum.inr)
          (L, W) (L', W) → (Hits L u (S ∩ active A W) ↔ Hits L' u (S ∩ active A W)) := by
        induction hS with
        | base hS =>
          intro W L L' h
          have := fut_obs h
          exact (hits_restrict L _ u _).symm.trans
            ((profile_eq_iff.1 this u _ hS).trans (hits_restrict L' _ u _))
        | @inter S B _ hB ih =>
          intro W L L' h
          obtain hB | ⟨i, rfl⟩ := hB
          · have := ih _ _ _ (fut_act h (Or.inl ⟨B, hB, rfl⟩))
            rwa [hits_restrict, hits_restrict, Set.inter_right_comm] at this
          · -- accept `i` by name, the first constructor of `Op`
            have := ih _ _ _ (fut_act h (Or.inr ⟨by constructor; exact i, rfl⟩))
            simpa only [Op.apply, active, Finset.set_biInter_insert, ← Set.inter_assoc] using this
      have := key ∅ L L' h
      rwa [show S ∩ active A ∅ = S by simp [active]] at this
  · have sub : Close 𝒯 (Set.range A) ⊆ Close 𝒯 (𝒜 ∪ Set.range A) :=
      close_least (subset_close _ _) fun S hS B hB => close_inter hS (Set.mem_union_right _ hB)
    refine fun h => le_fut (fun s s' => s.2 = s'.2 ∧ ProfileEq (Close 𝒯 (𝒜 ∪ Set.range A)) s.1 s'.1) ?_ ?_ ⟨rfl, h⟩
    · rintro ⟨L, W⟩ ⟨L', _⟩ ⟨rfl, h⟩
      exact profile_eq_iff.2 fun u S hS => profileEq_current A (fun u S hS => h u S (sub hS)) W u S
        (subset_close _ _ hS)
    · rintro ⟨L, W⟩ ⟨L', _⟩ _ (⟨B, hB, rfl⟩ | ⟨o, rfl⟩) ⟨rfl, h⟩
      · exact ⟨rfl, profileEq_close_restrict h (.inl hB)⟩
      · exact ⟨rfl, h⟩

theorem fut_vacuous_report (𝒯 : Set (Set T)) (L : U → T → Prop) (W W' : Finset N) :
    Fut edit (fun s => profile 𝒯 (current s.1 (fun _ => Set.univ) s.2)) Set.univ (L, W) (L, W') :=
  le_fut (fun s s' => s.1 = s'.1) (fun s s' h => by simp [current, active, h])
    (by rintro ⟨L, W⟩ ⟨_, W'⟩ (B | o) - rfl <;> rfl) rfl

theorem restrict_performable_needs_reading :
    (∀ L L' : Empty → Bool → Prop, ProfileEq {Set.univ} L L' →
        ProfileEq {Set.univ} (restrict L {true}) (restrict L' {true})) ∧
      Set.univ ∩ {true} ∉ UnionClosure ({Set.univ} : Set (Set Bool)) := by
  refine ⟨fun _ _ _ u => u.elim, ?_⟩
  rintro ⟨F, hF, h⟩
  obtain ⟨S, hS, -⟩ : true ∈ ⋃₀ F := h ▸ ⟨trivial, rfl⟩
  have : false ∈ Set.univ ∩ {true} := h ▸ ⟨S, hS, hF hS ▸ trivial⟩
  simp at this

end Cascade.Withdrawal.Partners
