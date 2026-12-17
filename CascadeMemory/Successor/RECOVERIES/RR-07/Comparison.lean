import Organization.Perspectives
import Organization.Correspondence
import Organization.Occurrence
import Mathlib.Data.Fintype.BigOperators

/-! RR-07 retrospective comparisons on Cascade 1.0.1. All native definitions are imported. -/

namespace OrganizationalAlgebraRecovery

open Cascade.Relational Organization.Correspondence

section Correspondence
variable {A B : Type} (C : A → B → Prop)

def AllComposites : Prop :=
  ∀ (R S : A → A → Prop) x z,
    transR C (comp R S) x z ↔ comp (transR C R) (transR C S) x z

/-- The historical right back condition becomes necessary when every left test is available.
Only the direction that repairs a coarse composite is quantified. -/
theorem right_back_iff_all_left (S : A → A → Prop) :
    CBack C S ↔ ∀ (R : A → A → Prop) x z,
      comp (transR C R) (transR C S) x z → transR C (comp R S) x z := by
  constructor
  · intro hb R x z h
    obtain ⟨y, ⟨a, b, hax, hby, hr⟩, ⟨b', c, hb'y, hcz, hs⟩⟩ := h
    obtain ⟨c', hs', hc'z⟩ := hb b b' c z ⟨y, hby, hb'y⟩ hs hcz
    exact ⟨a, c', hax, hc'z, b, hr, hs'⟩
  · intro h b b' c z hs hs' hcz
    obtain ⟨y, hby, hb'y⟩ := hs
    let R : A → A → Prop := fun _ v => v = b
    obtain ⟨_, c', _, hc'z, m, hm, hmc'⟩ := h R y z
      ⟨y, ⟨b, b, hby, hby, rfl⟩, ⟨b', c, hb'y, hcz, hs'⟩⟩
    change m = b at hm
    exact ⟨c', hm ▸ hmc', hc'z⟩

/-- A nonempty incidence transports every binary composite exactly iff it covers the fine
carrier and no coarse middle is shared by two distinct fine middles. -/
theorem all_composites_iff_of_incident (hn : ∃ a x, C a x) :
    AllComposites C ↔ Organization.Grain.Covers C ∧
      ∀ (x : B) (a b : A), C a x → C b x → a = b := by
  constructor
  · intro h
    obtain ⟨p, u, hpu⟩ := hn
    constructor
    · intro b
      let L : A → A → Prop := fun _ v => v = b
      let R : A → A → Prop := fun v _ => v = b
      obtain ⟨y, ⟨_, m, _, hmy, hm⟩, _⟩ := (h L R u u).1
        ⟨p, p, hpu, hpu, b, rfl, rfl⟩
      change m = b at hm
      exact ⟨y, hm ▸ hmy⟩
    · intro x a b hax hbx
      let L : A → A → Prop := fun _ v => v = a
      let R : A → A → Prop := fun v _ => v = b
      obtain ⟨_, _, _, _, m, hma, hmb⟩ := (h L R x x).2
        ⟨x, ⟨a, a, hax, hax, rfl⟩, ⟨b, b, hbx, hbx, rfl⟩⟩
      exact (show m = a from hma).symm.trans hmb
  · rintro ⟨cover, uniqueFine⟩ R S x z
    refine ⟨transR_comp_le cover, ?_⟩
    rintro ⟨y, ⟨a, b, hax, hby, hr⟩, ⟨b', c, hb'y, hcz, hs⟩⟩
    have same := uniqueFine y b b' hby hb'y
    exact ⟨a, c, hax, hcz, b, hr, same.symm ▸ hs⟩

theorem all_composites_empty (hn : ¬ ∃ a x, C a x) : AllComposites C := by
  intro R S x z
  constructor
  · rintro ⟨a, _, hax, _⟩; exact False.elim (hn ⟨a, x, hax⟩)
  · rintro ⟨_, ⟨a, _, hax, _⟩, _⟩; exact False.elim (hn ⟨a, x, hax⟩)

/-- One fine point incident to both coarse points. Composition is uniformly exact although
transported fine identity relates the two distinct coarse points. -/
theorem seam_with_exact_composition :
    let C : Unit → Bool → Prop := fun _ _ => True
    AllComposites C ∧ transR C Eq false true ∧ (false : Bool) ≠ true := by
  intro C
  exact ⟨(all_composites_iff_of_incident C ⟨(), false, trivial⟩).2
    ⟨fun _ => ⟨false, trivial⟩, fun _ _ _ _ _ => Subsingleton.elim _ _⟩,
    ⟨(), (), trivial, trivial, rfl⟩, Bool.false_ne_true⟩

end Correspondence

section Occurrences
open Organization.Occurrence
variable {A B C U V : Type} (l : U → A × B) (r : V → B × C)

/-- For identified, composable occurrences one can decompose over the actual middle value.
The equivalence keeps both tokens, including parallel choices with the same three positions. -/
def spanFibreEquiv (a : A) (c : C) :
    fibre (spanEnds l r) (a,c) ≃ (Σ b : B, fibre l (a,b) × fibre r (b,c)) where
  toFun p := ⟨(l p.val.val.1).2,
    ⟨p.val.val.1, Prod.ext (congrArg (Prod.fst : A × C → A) p.property) rfl⟩,
    ⟨p.val.val.2, Prod.ext p.val.property.symm (congrArg (Prod.snd : A × C → C) p.property)⟩⟩
  invFun
    | ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩ =>
      ⟨⟨(i, j), (congrArg Prod.snd hi).trans (congrArg Prod.fst hj).symm⟩,
        Prod.ext (congrArg (Prod.fst : A × B → A) hi) (congrArg (Prod.snd : B × C → C) hj)⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hb : (l i).2 = b := congrArg Prod.snd hi
    subst b
    rfl

theorem span_fibre_card [Fintype U] [Fintype V] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (a : A) (c : C) :
    Fintype.card (fibre (spanEnds l r) (a,c)) =
      ∑ b : B, Fintype.card (fibre l (a,b)) * Fintype.card (fibre r (b,c)) := by
  rw [Fintype.card_congr (spanFibreEquiv l r a c), Fintype.card_sigma]
  simp only [Fintype.card_prod]

end Occurrences

section AllowedClasses
open Organization.Perspectives Cascade.PriorArt.Harel
variable {P D : Type} {Cl : P → Type} (cls : (p : P) → D → Cl p → Prop)
variable (allow : Set ((p : P) → Set (Cl p)))

/-- A class atom reports exactly the positive memberships of bearers whose signature is allowed. -/
theorem allowed_class_iff (p : P) (c : Cl p) (d : D) :
    SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d) ↔
      sig cls d ∈ allow ∧ cls p d c := by
  rw [setMeans_atom_iff_of_unpartitioned _ _ (fun y _ => allow_not_partitioned allow y)]
  constructor
  · rintro ⟨⟨a, _⟩, hr, hd⟩
    rcases rtg_from_acls allow hr with h | ⟨s, hs, h⟩
    · subst h; exact absurd hd (Set.notMem_empty d)
    · subst h
      have he : sig cls d = s.1 := hd
      refine ⟨he.symm ▸ s.2, ?_⟩
      change c ∈ sig cls d p
      rwa [he]
  · rintro ⟨ha, hc⟩
    let s : ASig allow := ⟨sig cls d, ha⟩
    exact ⟨⟨.cell s, rfl⟩, .single ⟨s, hc, rfl⟩, rfl⟩

/-- Agreeing on all class readouts only demands permission for positively classified bearers. -/
theorem class_agreement_iff :
    (∀ p c d, SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d)
      ↔ cls p d c) ↔
    ∀ d, (∃ p c, cls p d c) → sig cls d ∈ allow := by
  simp only [allowed_class_iff]
  constructor
  · rintro h d ⟨p, c, hc⟩
    exact ((h p c d).2 hc).1
  · intro h p c d
    exact ⟨And.right, fun hc => ⟨h d ⟨p, c, hc⟩, hc⟩⟩

end AllowedClasses

end OrganizationalAlgebraRecovery
