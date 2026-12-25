import Organization.Perspectives

/-!
# Realized signatures, supplied signatures, and two readings of a supply

A signature is realized or not by the bearers, and allowed, excluded or without an entry in the supply.  Consistency
of the supply with the bearers says that no realized signature is excluded; the other five combinations occur
together under one consistent supply (`five_statuses`).

The firm organization has the allowed signatures of the supply, the open one the single-valued signatures that are not
excluded.  They can agree on every class readout and differ on which classes may be had together
(`classification_leaves_reading_open`).  A bearer with no class, or two, in some perspective is a constituent of no
class of the open organization, whether or not the supply is consistent with the bearers
(`OpenOrganization.open_drops_nonSingleValued`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.SupplyReadings
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

theorem five_statuses : ∃ (S : Supply Unit fun _ => ℕ) (cls : Unit → Bool → ℕ → Prop), S.Consistent cls ∧
    let s : ℕ → Unit → Set ℕ := fun n _ => {n}
    let realized := fun n => ∃ b, sig cls b = s n
    (realized 0 ∧ s 0 ∈ S.allowed) ∧ (¬ realized 1 ∧ s 1 ∈ S.allowed) ∧ (¬ realized 2 ∧ s 2 ∈ S.excluded) ∧
      (realized 3 ∧ s 3 ∉ S.allowed ∪ S.excluded) ∧ (¬ realized 4 ∧ s 4 ∉ S.allowed ∪ S.excluded) := by
  have inj {m n : ℕ} : ((fun _ => {m} : Unit → Set ℕ) = fun _ => {n}) ↔ m = n :=
    ⟨fun h => Set.singleton_injective (congrFun h ()), fun h => h ▸ rfl⟩
  have hsig (b : Bool) : sig (fun (_ : Unit) b c => c = cond b 0 3) b = fun _ => {cond b 0 3} := rfl
  refine ⟨⟨{fun _ => {0}, fun _ => {1}}, {fun _ => {2}}, ?_⟩, fun _ b c => c = cond b 0 3, ?_, ?_⟩
  · simp [inj]
  · intro b; rw [hsig]; cases b <;> simp [inj]
  · simp only [hsig, Bool.exists_bool, inj, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

theorem classification_leaves_reading_open :
    let cls := AllowedUnrealized.cls
    let S := ThreeStatus.S
    (∀ p c d, (SetMeans (AllowOrg S.allowed) (allowModel cls S.allowed) (.cls p c) (.atom d) ↔ cls p d c) ∧
      (SetMeans (AllowOrg S.openAllow) (allowModel cls S.openAllow) (.cls p c) (.atom d) ↔ cls p d c)) ∧
    (∃ s ∈ S.openAllow, true ∈ s false ∧ true ∈ s true) ∧ ¬ ∃ s ∈ S.allowed, true ∈ s false ∧ true ∈ s true := by
  intro cls S
  have hs : ∀ b, sig cls b = ThreeStatus.sv false false := fun b => by
    funext p; cases p <;> rfl
  refine ⟨fun p c d => ⟨allow_const_iff cls _ (fun b => hs b) p c d, allow_const_iff cls _ (fun b => ?_) p c d⟩, ?_⟩
  · rw [hs]
    exact ⟨ThreeStatus.sv_single _ _, fun h => absurd (ThreeStatus.sv_inj h).2 (by decide)⟩
  · simpa only [allow_below_both_iff] using ThreeStatus.open_cell_firm_none

end Cascade.Organization.Perspectives.SupplyReadings

namespace Cascade.Organization.Perspectives.OpenOrganization
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

theorem open_drops_nonSingleValued {β P : Type} {Cl : P → Type} (S : Supply P Cl)
    (cls : (p : P) → β → Cl p → Prop) {d : β} (hd : ¬ SingleValued (sig cls d)) (p : P) (c : Cl p) :
    ¬ SetMeans (AllowOrg S.openAllow) (allowModel cls S.openAllow) (.cls p c) (.atom d) :=
  allow_disallowed_nowhere cls S.openAllow (fun h => hd h.1) p c

end Cascade.Organization.Perspectives.OpenOrganization
