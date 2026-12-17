import Organization.Grain
import Organization.Redescription
import Form.LeafClaimWitness
import Form.Check
import Mathlib.Data.Finset.Card

/-! Retrospective comparison, 5 December 2026. The definitions and proofs below
are new. The November Same-Portion source is the motivation, not an import. -/

namespace SamePortionRecovery
open Organization.Grain

variable {F C : Type}

/-- A coarse label is supplied independently (for example by direct edges). -/
def coarseTest (R : F → C → Prop) (L : C → Prop) (P : F → Prop) : Prop :=
  ∃ c, coarsen R P c ∧ L c

/-- The ordinary fine answer uses a single leaf for the feature and landing. -/
def fineTest (L P : F → Prop) : Prop := ∃ f, P f ∧ L f

/-- Singleton features detect exactly which fine points the coarse landing test accepts. -/
theorem all_features_iff (R : F → C → Prop) (Lf : F → Prop) (Lc : C → Prop) :
    (∀ P, coarseTest R Lc P ↔ fineTest Lf P) ↔
      ∀ f, (∃ c, R f c ∧ Lc c) ↔ Lf f := by
  constructor
  · intro h f
    simpa [coarseTest, coarsen, fineTest] using h (fun g => g = f)
  · intro h P
    constructor
    · rintro ⟨c, ⟨f, hfc, hp⟩, hl⟩
      exact ⟨f, hp, (h f).1 ⟨c, hfc, hl⟩⟩
    · rintro ⟨f, hp, hl⟩
      obtain ⟨c, hfc, hc⟩ := (h f).2 hl
      exact ⟨c, ⟨f, hfc, hp⟩, hc⟩

/-- When landing itself is existentially aggregated along a function, its support
must be a union of entire fibres for every independently chosen feature to lift. -/
theorem projected_landing_iff (p : F → C) (L : F → Prop) :
    (∀ P, coarseTest (fun f c => p f = c) (coarsen (fun f c => p f = c) L) P ↔ fineTest L P) ↔
      ∀ f g, p f = p g → L g → L f := by
  rw [all_features_iff]
  constructor
  · intro h f g hfg hlg
    exact (h f).1 ⟨p f, rfl, g, hfg.symm, hlg⟩
  · intro h f
    constructor
    · rintro ⟨c, hfc, g, hgc, hlg⟩
      exact h f g (hfc.trans hgc.symm) hlg
    · intro hf
      exact ⟨p f, rfl, f, rfl, hf⟩

/-- With overlaps, retaining all touched landing cells can lose exactness even
when a different coarse label answers every fine feature test exactly. -/
theorem overlap_relabel :
    ∃ (R : Bool → Bool → Prop) (L D : Bool → Prop),
      (∀ P, coarseTest R D P ↔ fineTest L P) ∧
      ¬ (∀ P, coarseTest R (coarsen R L) P ↔ fineTest L P) := by
  refine ⟨fun f c => f = false ∨ c = true, (· = false), (· = false), ?_, ?_⟩
  · rw [all_features_iff]
    intro f
    simp
  · rw [all_features_iff]
    intro h
    exact Bool.noConfusion ((h true).1 ⟨true, Or.inr rfl, false, Or.inl rfl, rfl⟩)

/-- If only a lower count of feature-positive sites is known, every assignment
on a finite stock meets the landing support precisely above the nonlanding capacity. -/
theorem capacity_iff {α : Type} [DecidableEq α] (sites land : Finset α) (k : Nat) :
    (∀ feat : Finset α, feat ⊆ sites → k ≤ feat.card → ∃ f ∈ feat, f ∈ land) ↔
      (sites \ land).card < k := by
  classical
  constructor
  · intro h
    by_contra! hcap
    obtain ⟨f, hf, hl⟩ := h (sites \ land) Finset.sdiff_subset hcap
    exact (Finset.mem_sdiff.mp hf).2 hl
  · intro hcap feat hf hk
    by_contra! hn
    have sub : feat ⊆ sites \ land := by
      intro f hm
      exact Finset.mem_sdiff.mpr ⟨hf hm, hn f hm⟩
    exact (Nat.not_le_of_gt hcap) (hk.trans (Finset.card_le_card sub))

namespace PointSplit
open Form Form.Pres
/-- Coarse 1 is a settled point. Fine 3 is a closed whole of two settled points.
The two known edges concern the corresponding run at each grain. -/
def coarse : Pres := ⟨[0,1], [], [], [], [], [(0,1),(1,0)], [], []⟩
def fine : Pres := ⟨[0,3,1,2], [(1,3),(2,3)], [], [], [], [(0,3),(3,0)], [], []⟩

def project : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => n+1

def liftLeaf : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => n+3

theorem project_lift (x : Nat) : project (liftLeaf x) = x := by
  rcases x with _ | _ | x <;> rfl

def gFine (landing : Nat) : Comp :=
  ⟨[0,1,2], some, [(0,landing),(1,0)]⟩

def gCoarse : Comp := ⟨[0,1,1], some, [(0,1),(1,0)]⟩

def endpointImage (p : Nat → Nat) (e : Edge) : Edge := (p e.1, p e.2)

theorem split_graphs :
    coarse.wellDeclared = true ∧ fine.wellDeclared = true ∧
    coarse.Completes gCoarse ∧ fine.Completes (gFine 1) ∧ fine.Completes (gFine 2) ∧
    (gFine 1).leaves.map project = gCoarse.leaves ∧
    (gFine 2).leaves.map project = gCoarse.leaves ∧
    (gFine 1).E.map (endpointImage project) = gCoarse.E ∧
    (gFine 2).E.map (endpointImage project) = gCoarse.E := by
  refine ⟨by decide, by decide, (coarse.completesB_iff _).1 (by decide),
    (fine.completesB_iff _).1 (by decide), (fine.completesB_iff _).1 (by decide),
    rfl, rfl, rfl, rfl⟩

theorem route_fields_split :
    coarse.askAlts 8 100 [0] [0] 2 = .determined true ∧
    fine.askAlts 8 100 [0] [0] 2 = .underdetermined := by decide

/-- A source-level feature remains a separate reading of leaves. -/
def someFeatB (P : Pres) (G : Comp) (r : Nat) (w : Nat → Bool) :=
  G.leaves.any fun x => P.denB G r x && w x

def landsB (P : Pres) (G : Comp) (s r : Nat) (w : Nat → Bool) :=
  G.E.any fun e => P.denB G s e.1 && P.denB G r e.2 && w e.2

theorem same_coarse_opposite_fine :
    let w := fun x : Nat => x == 1
    landsB coarse gCoarse 0 1 w = true ∧
    someFeatB fine (gFine 1) 3 w = true ∧ someFeatB fine (gFine 2) 3 w = true ∧
    landsB fine (gFine 1) 0 3 (fun _ => true) = true ∧
    landsB fine (gFine 2) 0 3 (fun _ => true) = true ∧
    landsB fine (gFine 1) 0 3 w = true ∧ landsB fine (gFine 2) 0 3 w = false := by decide


/-- A family inquiry may impose an arbitrary condition on the complete vector
of existential supports, co-witness readings, and the direct attachment bit. -/
def supported (P : Pres) (G : Comp) (r : Nat) (w : Nat → Nat → Prop) (a : Nat) : Prop :=
  ∃ x ∈ G.leaves, P.den G r x ∧ w a x

def joint (P : Pres) (G : Comp) (s r : Nat) (w : Nat → Nat → Prop) (a : Nat) : Prop :=
  ∃ e ∈ G.E, P.den G s e.1 ∧ P.den G r e.2 ∧ w a e.2

abbrev Test := (Nat → Prop) → (Nat → Prop) → Prop → Prop

def profilePossible (P : Pres) (r : Nat) (oldCell : Bool) (T : Test) : Prop :=
  ∃ G w, P.Completes G ∧
    T (supported P G r w)
      (if oldCell then fun a => supported P G r w a ∧ P.Realizes G (0,r)
       else joint P G 0 r w) (P.Realizes G (0,r))

theorem coarse_joint_is_support {G : Comp} (hG : coarse.Completes G) (w : Nat → Nat → Prop) :
    joint coarse G 0 1 w = supported coarse G 1 w := by
  funext a
  apply propext
  constructor
  · rintro ⟨e, he, _, hr, hw⟩
    exact ⟨e.2, (hG.edges e he).2, hr, hw⟩
  · rintro ⟨x, hx, hr, hw⟩
    obtain ⟨e, he, hs, ht⟩ := hG.kn (0,1) (by decide)
    have ex := coarse.point_leaf (by decide) hG (by decide : coarse.isPoint 1 = true) hx hr
    have et := coarse.point_leaf (by decide) hG (by decide : coarse.isPoint 1 = true) (hG.edges e he).2 ht
    exact ⟨e, he, hs, ht, (et.trans ex.symm) ▸ hw⟩

theorem supported_const {P : Pres} {G : Comp} {r : Nat}
    (hG : P.Completes G) (hr : r ∈ P.refs) (hs : r ∉ P.unsettled) (b : Nat → Prop) :
    supported P G r (fun a _ => b a) = b := by
  funext a
  apply propext
  obtain ⟨x, hx, hd⟩ := hG.pres r hr hs
  exact ⟨fun ⟨_,_,_,h⟩ => h, fun h => ⟨x,hx,hd,h⟩⟩

theorem full_profile_fields (T : Test) :
    (profilePossible coarse 1 false T ↔ ∃ b : Nat → Prop, T b b True) ∧
    (profilePossible fine 3 true T ↔ ∃ b : Nat → Prop, T b b True) := by
  have ca {G : Comp} (hG : coarse.Completes G) : coarse.Realizes G (0,1) := hG.kn _ (by decide)
  have fa {G : Comp} (hG : fine.Completes G) : fine.Realizes G (0,3) := hG.kn _ (by decide)
  constructor
  · constructor
    · rintro ⟨G,w,hG,ht⟩
      exact ⟨_, by simpa [coarse_joint_is_support hG, ca hG] using ht⟩
    · rintro ⟨b,ht⟩
      have hG := split_graphs.2.2.1
      refine ⟨gCoarse,fun a _ => b a,hG,?_⟩
      simpa [coarse_joint_is_support hG, ca hG, supported_const hG (by decide : 1 ∈ coarse.refs)
        (by decide : 1 ∉ coarse.unsettled)] using ht
  · constructor
    · rintro ⟨G,w,hG,ht⟩
      exact ⟨_, by simpa [fa hG] using ht⟩
    · rintro ⟨b,ht⟩
      have hG := split_graphs.2.2.2.1
      refine ⟨gFine 1,fun a _ => b a,hG,?_⟩
      simpa [fa hG, supported_const hG (by decide : 3 ∈ fine.refs)
        (by decide : 3 ∉ fine.unsettled)] using ht

end PointSplit
end SamePortionRecovery
