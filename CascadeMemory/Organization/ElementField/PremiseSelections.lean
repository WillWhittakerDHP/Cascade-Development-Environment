import CascadeMemory.Organization.ElementField.NamedPortions
import Organization.Rival

/-!
# The landing under selections of premises

`selection` is the family of integrated situations under a choice of named portions, of portions known to lie outside
`S`, and of premises.  Its landing field is that of the element family over `admissible` (`field_selection`), also when
the recorded endpoint is asked to be the landing.  The families `Γ`, `Γu` and `ΓT T` are instances.  In particular a
premise set admits a portion other than `3` as landing exactly when its translation licenses the connection to that
portion's referent (`mem_field_ΓT_iff`).  If `0` and `1` are the named portions, `0` lies outside `S`, and the outside
record, the interior premise and the typed relation are kept, the licence is idle (`licence_idle_of_unnamed`).  With the
recorded zone fixed, the zone premise is a licence on the landing (`field_ZΓe`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.Integrated
open Cascade.Answer _root_.Organization.Integrated _root_.Organization.Rival

/-- Situations with `N` the named portions and `O` outside `S`, keeping the licence, the outside record, the interior
premise and the typed relation as selected.  That the record reads `S` at the landing (`CompatS`) is always kept. -/
def selection (N O : Set ℕ) (licence record interior cross : Prop) : Set Sit :=
  {s | (licence → Lic s) ∧ CompatS s ∧ (record → OutEv s) ∧ (∀ x ∈ O, s.inS x = false) ∧
    (interior → ∀ x ∉ N, s.cls x = .liner) ∧ (cross → CrossLaw s)}

theorem field_selection (N O : Set ℕ) (licence record interior cross : Prop) {Δ : Set Sit}
    (h : Δ ⊆ selection N O licence record interior cross)
    (h' : ∀ s ∈ selection N O licence record interior cross, CompatR s → s ∈ Δ) :
    Field Δ Sit.land = {x | (licence → x ≠ 3) ∧ (record → x ∉ O ∧ (interior → cross → x ∈ N))} := by
  rw [← field_admissible]
  refine field_eq_of_codes _ _ _ _ _ enc
    (fun p => ⟨p.1, p.1, (p.2 p.1).1, fun x => (p.2 x).1, fun x => (p.2 x).2, fun _ => false⟩) (fun s hs => ?_) ?_
  · obtain ⟨hl, hc, hr, ho, hi, hx⟩ := h hs
    exact ⟨⟨hl, fun k => hc.symm.trans (hr k), fun x => ⟨fun j => hx j x, fun i => hi i x, ho x⟩⟩, rfl⟩
  · rintro ⟨l, v⟩ ⟨hl, hr, hv⟩
    exact ⟨h' _ ⟨hl, rfl, hr, fun x => (hv x).2.2, fun i x => (hv x).2.1 i, fun j x => (hv x).1 j⟩ rfl, rfl⟩

theorem field_Γu : Field Γu Sit.land = {x | ¬ Named x} := by
  rw [field_selection Set.univ {0, 1} True True False False (Δ := Γu)]
  · ext x; simp [Named]; tauto
  · rintro s ⟨hl, ⟨-, hc⟩, ho, h0, h1⟩
    exact ⟨fun _ => hl, hc, fun _ => ho, by rintro x (rfl | rfl) <;> assumption, False.elim, False.elim⟩
  · rintro s ⟨hl, hc, ho, h, -⟩ hr
    exact ⟨hl trivial, ⟨hr, hc⟩, ho trivial, h 0 (.inl rfl), h 1 (.inr rfl)⟩

theorem licence_idle_of_unnamed (licence : Prop) :
    Field (selection {0, 1} {0} licence True True True) Sit.land = {1} := by
  rw [field_selection _ _ _ _ _ _ subset_rfl fun _ h _ => h]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_const]
  omega

theorem mem_field_ΓT_iff (T : Prem) (x : ℕ) :
    x ∈ Field (ΓT T) Sit.land ↔ x ≠ 3 ∧ (τ T).lic (some 1) (some (refOf x)) = true := by
  have e : ΓT T = selection {x | Named x} {x | T.persp = true ∧ x = 0} True (T.outEv = true) (T.interior = true)
      (T.cross = true) := by
    ext s; simp [ΓT, selection, Interior]
  rw [e, field_selection _ _ _ _ _ _ subset_rfl fun _ h _ => h]
  have f := PBv_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
  unfold τ refOf
  by_cases h0 : x = 0
  · subst h0
    simp [f, Named]
    cases T.outEv <;> simp
  · by_cases h1 : x = 1
    · subst h1; simp [f, Named]
    · by_cases h3 : x = 3
      · simp [h3]
      · simp [f, h0, h1, h3, Named]
        cases T.outEv <;> cases T.interior <;> cases T.cross <;> decide

theorem field_ZΓe (e : Fin 3) :
    Field (ZΓe e) ZSit.land = Field (elementFamily (A False) (zoneK · e) R) Prod.fst := by
  refine field_eq_of_codes _ _ _ _ _ (fun s => (s.land, fun x => (s.inS x, s.cls x)))
    (fun p => ⟨p.1, e, true, fun x => (p.2 x).1, fun x => (p.2 x).2⟩) ?_ ?_
  · rintro s ⟨⟨hk, hc⟩, rfl, ho, hi, hx⟩
    exact ⟨⟨hk, hc.symm.trans ho, fun x => ⟨hx x, hi x, False.elim⟩⟩, rfl⟩
  · rintro ⟨l, v⟩ ⟨hl, hr, hv⟩
    exact ⟨⟨⟨hl, hr.symm⟩, rfl, rfl, fun x => (hv x).2.1, fun x => (hv x).1⟩, rfl⟩

end Cascade.Organization.ElementField.Integrated
