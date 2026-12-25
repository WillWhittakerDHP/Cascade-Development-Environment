import Organization.Perspectives
import Organization.Correspondence

/-!
# Composites along a correspondence and under an allowed set of classes

* `right_back_iff_all_left`: for one right factor `S`, the back condition `CBack C S` is necessary and sufficient for
  every coarse composite `R ; S` to lift, whatever the left factor `R`.  The other inclusion holds under covering
  (`Organization.Correspondence.transR_comp_le`).  For one given pair `R`, `S` the back condition is not necessary: at
  the seam it fails for equality while transport of `Eq ; Eq` is exact (`seam_eq_comp_exact`).  Along a map it always
  holds for equality (`back_eq`).
* `all_composites_iff_of_incident`: a nonempty correspondence transports all composites exactly iff it covers and
  no coarse element has two fine partners.  An empty one does so trivially (`all_composites_empty`).  Transport can be
  exact for all composites while transported identity relates two distinct coarse points
  (`seam_with_exact_composition`).
* `allowed_class_iff`, `class_agreement_iff`: what class atoms report when only some signatures are allowed.
-/

namespace Cascade.Organization.Correspondence.Composites

open Cascade.Relational _root_.Organization.Correspondence

section Correspondence
variable {A B : Type} (C : A → B → Prop)

def AllComposites : Prop :=
  ∀ (R S : A → A → Prop) x z,
    transR C (comp R S) x z ↔ comp (transR C R) (transR C S) x z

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

theorem seam_with_exact_composition :
    let C : Unit → Bool → Prop := fun _ _ => True
    AllComposites C ∧ transR C Eq false true ∧ (false : Bool) ≠ true := by
  intro C
  exact ⟨(all_composites_iff_of_incident C ⟨(), false, trivial⟩).2
    ⟨fun _ => ⟨false, trivial⟩, fun _ _ _ _ _ => Subsingleton.elim _ _⟩,
    ⟨(), (), trivial, trivial, rfl⟩, Bool.false_ne_true⟩

theorem seam_eq_comp_exact : ¬ CBack Seam.C (@Eq (Fin 3)) ∧ ∀ x z,
    transR Seam.C (comp Eq Eq) x z ↔ comp (transR Seam.C Eq) (transR Seam.C Eq) x z := by
  have h : ∀ x y, transR Seam.C Eq x y := fun _ _ => ⟨1, 1, .inr (.inl rfl), .inr (.inl rfl), rfl⟩
  exact ⟨Seam.seam_not_cback, fun x z => ⟨fun _ => ⟨x, h x x, h x z⟩,
    fun _ => ⟨1, 1, .inr (.inl rfl), .inr (.inl rfl), 1, rfl, rfl⟩⟩⟩

theorem back_eq {A B : Type} (f : A → B) : Back f (@Eq A) :=
  fun _ _ _ h e => ⟨_, h.trans (congrArg f e), rfl⟩

end Correspondence

section AllowedClasses
open _root_.Organization.Perspectives Cascade.PriorArt.Harel
variable {P D : Type} {Cl : P → Type} (cls : (p : P) → D → Cl p → Prop)
variable (allow : Set ((p : P) → Set (Cl p)))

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

end Cascade.Organization.Correspondence.Composites
