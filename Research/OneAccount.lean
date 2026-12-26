import CascadeMemory.Withdrawal.ReplacedReadings
import CascadeMemory.Histories.Records.WithdrawnGrounds
import CascadeMemory.Family.UpperSets.MinimalMembers

set_option autoImplicit false

namespace Research.OneAccount

open Set Cascade.Family

section Abstract
variable {M A α : Type*}

/-- Readings of the members of `H` whose cost is at most `Y`. -/
def reads [LE α] (c : M → α) (v : M → A) (H : Set M) (Y : α) : Set A := v '' {m | m ∈ H ∧ c m ≤ Y}

/-- No hypothesis on the menu `D`, the order or the reading. -/
theorem agree_iff_matched [LE α] {c : M → α} {v : M → A} {H H' : Set M} {D : Set α} :
    (∀ Y ∈ D, reads c v H Y = reads c v H' Y) ↔
      ∀ Y ∈ D, (∀ m ∈ H, c m ≤ Y → ∃ m' ∈ H', v m' = v m ∧ c m' ≤ Y) ∧
        ∀ m ∈ H', c m ≤ Y → ∃ m' ∈ H, v m' = v m ∧ c m' ≤ Y := by
  refine forall₂_congr fun Y _ => ?_
  rw [Subset.antisymm_iff, reads, reads, image_subset_iff, image_subset_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun m hm hc => let ⟨x, hx, e⟩ := @h m ⟨hm, hc⟩; ⟨x, hx.1, e, hx.2⟩,
      fun m hm hc => let ⟨x, hx, e⟩ := @h' m ⟨hm, hc⟩; ⟨x, hx.1, e, hx.2⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨fun m hm => let ⟨x, hx, e, hc⟩ := h m hm.1 hm.2; ⟨x, ⟨hx, hc⟩, e⟩,
      fun m hm => let ⟨x, hx, e, hc⟩ := h' m hm.1 hm.2; ⟨x, ⟨hx, hc⟩, e⟩⟩

/-- On a menu closed downward the bound `Y` disappears: each cost is dominated within its fibre. -/
theorem agree_iff_dominated [Preorder α] {c : M → α} {v : M → A} {H H' : Set M} {D : Set α} (hD : IsLowerSet D) :
    (∀ Y ∈ D, reads c v H Y = reads c v H' Y) ↔
      (∀ m ∈ H, c m ∈ D → ∃ m' ∈ H', v m' = v m ∧ c m' ≤ c m) ∧
        ∀ m ∈ H', c m ∈ D → ∃ m' ∈ H, v m' = v m ∧ c m' ≤ c m := by
  rw [agree_iff_matched]
  constructor
  · exact fun h => ⟨fun m hm hc => (h _ hc).1 m hm le_rfl, fun m hm hc => (h _ hc).2 m hm le_rfl⟩
  · rintro ⟨h, h'⟩ Y hY
    exact ⟨fun m hm hc => let ⟨x, hx, e, l⟩ := h m hm (hD hc hY); ⟨x, hx, e, l.trans hc⟩,
      fun m hm hc => let ⟨x, hx, e, l⟩ := h' m hm (hD hc hY); ⟨x, hx, e, l.trans hc⟩⟩

/-- For a reading that identifies situations, any menu will do. -/
theorem agree_iff_of_injective [LE α] {c : M → α} {v : M → A} (hv : v.Injective) {H H' : Set M} {D : Set α} :
    (∀ Y ∈ D, reads c v H Y = reads c v H' Y) ↔ ∀ m, (∃ Y ∈ D, c m ≤ Y) → (m ∈ H ↔ m ∈ H') := by
  rw [agree_iff_matched]
  constructor
  · rintro h m ⟨Y, hY, hc⟩
    exact ⟨fun hm => let ⟨x, hx, e, _⟩ := (h Y hY).1 m hm hc; hv e ▸ hx,
      fun hm => let ⟨x, hx, e, _⟩ := (h Y hY).2 m hm hc; hv e ▸ hx⟩
  · exact fun h Y hY => ⟨fun m hm hc => ⟨m, (h m ⟨Y, hY, hc⟩).1 hm, rfl, hc⟩,
      fun m hm hc => ⟨m, (h m ⟨Y, hY, hc⟩).2 hm, rfl, hc⟩⟩

/-- On a well-founded menu closed downward the minimal withdrawals suffice. -/
theorem agree_iff_minimal [Preorder α] {c : M → α} {v : M → A} {H H' : Set M} {D : Set α} (hD : IsLowerSet D)
    (hw : D.WellFoundedOn (· < ·)) :
    (∀ Y ∈ D, reads c v H Y = reads c v H' Y) ↔
      ∀ a, ∀ Y ∈ D, (Minimal (fun Y => a ∈ reads c v H Y) Y ↔ Minimal (fun Y => a ∈ reads c v H' Y) Y) := by
  have up (H : Set M) (a : A) : IsUpperSet {Y | a ∈ reads c v H Y} := by
    rintro Y Y' h ⟨m, hm, e⟩
    exact ⟨m, ⟨hm.1, hm.2.trans h⟩, e⟩
  exact Iff.trans ⟨fun h a Y hY => Set.ext_iff.1 (h Y hY) a, fun h Y hY => Set.ext fun a => h a Y hY⟩
    (forall_congr' fun a => UpperSets.MinimalMembers.forall_mem_iff_iff_minimal hD hw (up H a) (up H' a))

end Abstract

section Instances
open Cascade.Support

/-- The first theorem, exactly, from the injective case. -/
theorem restrict_recovered {M P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P} {D : Set (Set P)}
    {e f : M → Prop} :
    (∀ Y ∈ D, Cascade.Family.restrict (fam base prem (C \ Y)) e =
        Cascade.Family.restrict (fam base prem (C \ Y)) f) ↔
      ∀ m ∈ base, (∃ Y ∈ D, {p | p ∈ C ∧ ¬ prem p m} ⊆ Y) → (e m ↔ f m) := by
  have key (g : M → Prop) (Y : Set P) : Cascade.Family.restrict (fam base prem (C \ Y)) g =
      reads (fun m => {p | p ∈ C ∧ ¬ prem p m}) id {m | m ∈ base ∧ g m} Y := by
    ext m
    simp only [reads, image_id, mem_ofPred_eq]
    exact (and_congr_left fun _ => Cascade.Withdrawal.ReplacedReadings.mem_fam_sdiff_iff).trans and_right_comm
  simp only [key]
  rw [agree_iff_of_injective Function.injective_id]
  exact forall_congr' fun m => ⟨fun h hb hY => and_congr_right_iff.1 (h hY) hb, fun h hY =>
    and_congr_right fun hb => h hb hY⟩

open scoped Classical in
theorem surv_eq_reads {Hist Y : Type*} (v : Hist → Y) (H : Set Hist) (A S : Finset (Set Hist)) :
    Cascade.Histories.Records.surv v H (A \ S) = reads (fun h => ({ψ ∈ A | h ∉ ψ} : Finset (Set Hist))) v H S := by
  ext y
  rw [Cascade.Histories.Records.mem_surv_sdiff_iff]
  simp only [reads, mem_image, mem_ofPred_eq]
  exact exists_congr fun h => by tauto

open scoped Classical in
/-- The second theorem, exactly, from the well-founded case. -/
theorem surv_recovered {Hist Y : Type*} {v : Hist → Y} {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ S : Finset (Set Hist), S.card ≤ n →
        Cascade.Histories.Records.surv v H (A \ S) = Cascade.Histories.Records.surv v H' (A \ S)) ↔
      ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ Cascade.Histories.Records.surv v H (A \ S)) S ↔
          Minimal (fun S => y ∈ Cascade.Histories.Records.surv v H' (A \ S)) S) := by
  simp only [surv_eq_reads]
  exact agree_iff_minimal (D := {S : Finset (Set Hist) | S.card ≤ n})
    (fun _ _ h hS => (Finset.card_le_card h).trans hS) (wellFounded_lt.wellFoundedOn)

/-- `surv` is the image under the reading of `fam` for the premises named by themselves. -/
theorem surv_eq_image_fam {Hist : Type} {Y : Type*} (v : Hist → Y) (H : Set Hist) (F : Finset (Set Hist)) :
    Cascade.Histories.Records.surv v H F = v '' fam H (fun ψ h => h ∈ ψ) (F : Set (Set Hist)) := rfl

/-- Any stock and any menu closed downward, infinite withdrawals included: what decides the readings is domination of
violated sets within a reading, not minimality. -/
theorem image_fam_agree_iff_dominated {M P : Type} {A : Type*} {prem : P → M → Prop} {v : M → A} {H H' : Set M}
    {C : Set P} {D : Set (Set P)} (hD : IsLowerSet D) :
    (∀ Y ∈ D, v '' fam H prem (C \ Y) = v '' fam H' prem (C \ Y)) ↔
      (∀ m ∈ H, {p | p ∈ C ∧ ¬ prem p m} ∈ D →
        ∃ m' ∈ H', v m' = v m ∧ {p | p ∈ C ∧ ¬ prem p m'} ⊆ {p | p ∈ C ∧ ¬ prem p m}) ∧
      ∀ m ∈ H', {p | p ∈ C ∧ ¬ prem p m} ∈ D →
        ∃ m' ∈ H, v m' = v m ∧ {p | p ∈ C ∧ ¬ prem p m'} ⊆ {p | p ∈ C ∧ ¬ prem p m} := by
  have key (H : Set M) (Y : Set P) : v '' fam H prem (C \ Y) =
      reads (fun m => {p | p ∈ C ∧ ¬ prem p m}) v H Y :=
    congrArg (v '' ·) (Set.ext fun _ => Cascade.Withdrawal.ReplacedReadings.mem_fam_sdiff_iff)
  simp only [key]
  exact agree_iff_dominated hD

/-- Finitely many withdrawals from any stock, finite or not, of named premises. -/
theorem image_fam_agree_iff_minimal {M P : Type} {A : Type*} {prem : P → M → Prop} {v : M → A} {H H' : Set M}
    {C : Set P} {D : Set (Finset P)} (hD : IsLowerSet D) :
    (∀ S ∈ D, v '' fam H prem (C \ S) = v '' fam H' prem (C \ S)) ↔
      ∀ a, ∀ S ∈ D, (Minimal (fun S : Finset P => a ∈ v '' fam H prem (C \ S)) S ↔
        Minimal (fun S : Finset P => a ∈ v '' fam H' prem (C \ S)) S) := by
  have up (H : Set M) (a : A) : IsUpperSet {S : Finset P | a ∈ v '' fam H prem (C \ S)} := by
    rintro S T h ⟨m, hm, e⟩
    exact ⟨m, fam_anti (sdiff_subset_sdiff_right (Finset.coe_subset.2 h)) hm, e⟩
  exact Iff.trans ⟨fun h a Y hY => Set.ext_iff.1 (h Y hY) a, fun h Y hY => Set.ext fun a => h a Y hY⟩
    (forall_congr' fun a => UpperSets.MinimalMembers.forall_mem_iff_iff_minimal hD
      wellFounded_lt.wellFoundedOn (up H a) (up H' a))

end Instances

section Limits
open Cascade.Support

/-- Agreement of readings on a menu does not descend below it: `true` and `false` have one reading, and each violates
its own premise only. After both are withdrawn the readings agree; after one is, they do not. -/
theorem no_descent :
    let prem : Bool → Bool → Prop := fun p m => p ≠ m
    let v : Bool → Unit := fun _ => ()
    v '' fam {true} prem (univ \ univ) = v '' fam {false} prem (univ \ univ) ∧
      v '' fam {true} prem (univ \ {true}) ≠ v '' fam {false} prem (univ \ {true}) := by
  refine ⟨by simp [fam], fun h => ?_⟩
  have := (Set.ext_iff.1 h ()).1 ⟨true, ⟨rfl, fun p hp => by simpa using hp⟩, rfl⟩
  obtain ⟨m, ⟨hm, hp⟩, -⟩ := this
  exact hp false (by simp) (Eq.symm hm)

/-- With arbitrary withdrawals from an infinite stock the minimal withdrawals no longer decide the readings:
situation `m` violates every premise `k ≥ m`, so no withdrawal that admits something is minimal. -/
theorem minimal_not_enough :
    let prem : ℕ → ℕ → Prop := fun k m => k < m
    let v : ℕ → Unit := fun _ => ()
    (∀ a Y, Minimal (fun Y : Set ℕ => a ∈ v '' fam univ prem (univ \ Y)) Y ↔
        Minimal (fun Y : Set ℕ => a ∈ v '' fam ∅ prem (univ \ Y)) Y) ∧
      v '' fam univ prem (univ \ univ) ≠ v '' fam ∅ prem (univ \ univ) := by
  intro prem v
  refine ⟨fun a Y => iff_of_false ?_ ?_, fun h => ?_⟩
  · rintro ⟨⟨m, ⟨-, hm⟩, -⟩, hmin⟩
    have hY : ∀ k, m ≤ k → k ∈ Y := fun k hk => by_contra fun hn => absurd (hm k ⟨trivial, hn⟩) (not_lt.2 hk)
    have := hmin (y := Y \ {m}) ⟨m + 1, ⟨trivial, fun k hk => ?_⟩, rfl⟩ sdiff_subset (hY m le_rfl)
    · exact this.2 rfl
    · by_contra hn
      exact hk.2 ⟨hY k (by simp only [prem] at hn; omega), by simp only [prem] at hn; simp; omega⟩
  · rintro ⟨⟨m, ⟨hm, -⟩, -⟩, -⟩
    exact hm
  · obtain ⟨m, ⟨hm, -⟩, -⟩ := (Set.ext_iff.1 h ()).1 ⟨0, ⟨trivial, fun k hk => absurd trivial hk.2⟩, rfl⟩
    exact hm

/-- The same readings after every withdrawal, from families with nothing in common. -/
theorem readings_forget {P : Type} (C : Set P) :
    let prem : P → Bool → Prop := fun _ _ => True
    let v : Bool → Unit := fun _ => ()
    ∀ Y, v '' fam {true} prem (C \ Y) = v '' fam {false} prem (C \ Y) ∧
      Disjoint (fam {true} prem (C \ Y)) (fam {false} prem (C \ Y)) := by
  simp [fam]

/-- What remains is read from the extensions of the remaining premises, for any names. -/
theorem fam_eq_fam_extensions {M P : Type} (base : Set M) (prem : P → M → Prop) (T : Set P) :
    fam base prem T = fam base (fun ψ m => m ∈ ψ) ((fun p => {m | prem p m}) '' T) := by
  ext m; simp [fam]

/-- What is withdrawn is not: two names of one ground, one of them withdrawn. -/
theorem names_matter :
    let prem : Bool → Bool → Prop := fun _ m => m = true
    let ext : Bool → Set Bool := fun p => {m | prem p m}
    false ∉ fam univ prem (univ \ {true}) ∧ false ∈ fam univ (fun ψ m => m ∈ ψ) (ext '' univ \ ext '' {true}) := by
  refine ⟨fun h => absurd (h.2 false (by simp)) (by simp), trivial, ?_⟩
  rintro _ ⟨⟨p, -, rfl⟩, hn⟩
  exact absurd ⟨true, rfl, rfl⟩ hn

end Limits

section Excluding
open Cascade.Support Cascade.Withdrawal

/-- A reading survives exactly when what remains does not exclude it. -/
theorem mem_image_fam_iff {M P A : Type} {base : Set M} {prem : P → M → Prop} {v : M → A} {T : Set P} {a : A} :
    a ∈ v '' fam base prem T ↔ ¬ Excludes base prem v {a} T :=
  ⟨fun ⟨m, hm, e⟩ h => h m hm e, fun h => by_contra fun hn => h fun m hm e => hn ⟨m, hm, e⟩⟩

end Excluding

end Research.OneAccount
