import Form.Ops.Basic

/-!
# Form.Ops.Frame — presentations with the same declared tree

`SameTree` and `SameFrame` (same referents, containment and interiors; and the same scope), their invariants, the monotonicity of licensing, and `Realizes`: the shared infrastructure of every operation that keeps the declared tree.

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Operations that keep the declared tree

The remaining operations keep the declared referents, containment and interiors.  They are kept
apart by **what they change**:

* **evidence** (`known`, `excluded`, existence) — the new family is the old family intersected
  with the observed proposition, exactly (`observePresent_iff`, `observeAbsent_iff`,
  `establish_iff`, `attach_iff`).  Evidence never grants permission: an observation that no old
  completion realizes yields an empty family, i.e. an inconsistency report;
* **scope** (`possible`, `closedB`) — declaring or revising the permitted crossings
  (`declarePossible_sup`, `openBnd_sup` widen; `closeB_sub`, `withdrawPossible_sub` narrow);
* **normalization** (`normalize`) — recording existence already entailed by evidence: the family
  is unchanged (`normalize_iff`). -/

/-- Same declared referents, containment and interiors. -/
structure SameTree (P Q : Pres) : Prop where
  refs : Q.refs = P.refs
  parent : Q.parent = P.parent
  openI : Q.openI = P.openI

/-- Same declared referents, containment, interiors and existence status. -/
structure SameFrame (P Q : Pres) : Prop where
  refs : Q.refs = P.refs
  parent : Q.parent = P.parent
  openI : Q.openI = P.openI
  unsettled : Q.unsettled = P.unsettled

section Frame
variable {P Q : Pres}

theorem SameFrame.tree (h : SameFrame P Q) : SameTree P Q := ⟨h.refs, h.parent, h.openI⟩

theorem SameTree.ups (h : SameTree P Q) (o : Nat) : Q.ups o = P.ups o := by
  have hp : ∀ x, Q.parentOf x = P.parentOf x := fun x => by simp [Pres.parentOf, h.parent]
  show Q.upsF Q.refs.length o = P.upsF P.refs.length o
  rw [h.refs]; exact upsF_congr P Q _ o (fun x _ => hp x)

theorem SameTree.upsO (h : SameTree P Q) (o : Option Nat) : Q.upsO o = P.upsO o := by
  cases o <;> simp [Pres.upsO, h.ups]

theorem SameTree.den (h : SameTree P Q) (G : Comp) (x a : Nat) : Q.den G x a ↔ P.den G x a := by
  simp [Pres.den, h.ups]

theorem SameTree.isHolder (h : SameTree P Q) (x : Nat) : Q.isHolder x = P.isHolder x := by
  simp [Pres.isHolder, Pres.hasChild, h.refs, h.parent, h.openI]

theorem SameTree.isPoint (h : SameTree P Q) (x : Nat) : Q.isPoint x = P.isPoint x := by
  simp [Pres.isPoint, Pres.hasChild, h.refs, h.parent, h.openI]

theorem SameTree.struct (h : SameTree P Q) : Q.struct = P.struct := by
  have hp : ∀ x, Q.parentOf x = P.parentOf x := fun x => by simp [Pres.parentOf, h.parent]
  simp only [Pres.struct, h.refs, h.ups, hp]

theorem SameFrame.ups (h : SameFrame P Q) (o : Nat) : Q.ups o = P.ups o := h.tree.ups o
theorem SameFrame.upsO (h : SameFrame P Q) (o : Option Nat) : Q.upsO o = P.upsO o := h.tree.upsO o
theorem SameFrame.den (h : SameFrame P Q) (G : Comp) (x a : Nat) : Q.den G x a ↔ P.den G x a :=
  h.tree.den G x a
theorem SameFrame.isHolder (h : SameFrame P Q) (x : Nat) : Q.isHolder x = P.isHolder x :=
  h.tree.isHolder x
theorem SameFrame.isPoint (h : SameFrame P Q) (x : Nat) : Q.isPoint x = P.isPoint x :=
  h.tree.isPoint x

/-- **Monotonicity of licensing in the scope.**  More exclusions, more closure claims and fewer
authorizing declarations license less. -/
theorem lic_mono (h : SameTree P Q) (hx : ∀ e ∈ P.excluded, e ∈ Q.excluded)
    (hc : ∀ x ∈ P.closedB, x ∈ Q.closedB) (hp : ∀ d ∈ Q.possible, d ∈ P.possible)
    {oa oc : Option Nat} (hl : Q.lic oa oc = true) : P.lic oa oc = true := by
  rw [lic_iff] at hl ⊢
  simp only [h.upsO, h.ups] at hl
  obtain ⟨h1, h2⟩ := hl
  refine ⟨fun ⟨e, he, ha, hb⟩ => h1 ⟨e, hx e he, ha, hb⟩, fun x hxc => ?_⟩
  rcases h2 x (hc x hxc) with hs | ⟨d, hd, ha, hb, hs⟩
  · exact Or.inl hs
  · exact Or.inr ⟨d, hp d hd, ha, hb, hs⟩

/-- Same tree and same scope: the same licences. -/
theorem lic_congr (h : SameTree P Q) (hx : Q.excluded = P.excluded) (hc : Q.closedB = P.closedB)
    (hp : Q.possible = P.possible) (oa oc : Option Nat) : Q.lic oa oc = P.lic oa oc := by
  rw [Bool.eq_iff_iff]
  constructor
  · exact lic_mono h (by simp [hx]) (by simp [hc]) (by simp [hp])
  · exact lic_mono ⟨h.refs.symm, h.parent.symm, h.openI.symm⟩ (by simp [hx]) (by simp [hc])
      (by simp [hp])

/-- **Restriction criterion** for frame-preserving operations: fewer licences and the old known
connections still realized. -/
theorem sub_of_frame (h : SameFrame P Q)
    (hl : ∀ oa oc, (∀ o, oa = some o → o ∈ P.refs) → (∀ o, oc = some o → o ∈ P.refs) →
      Q.lic oa oc = true → P.lic oa oc = true)
    (hk : ∀ G, Q.Completes G → ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2)
    {G : Comp} (hG : Q.Completes G) : P.Completes G where
  edges := hG.edges
  own a ha o ho := by rw [← h.isHolder, ← h.isPoint]; exact hG.own a ha o ho
  pres x hx hm := by
    obtain ⟨a, ha, hd⟩ := hG.pres x (h.refs ▸ hx) (h.unsettled ▸ hm)
    exact ⟨a, ha, (h.den G x a).1 hd⟩
  lic e he := by
    obtain ⟨l1, l2⟩ := hG.edges e he
    refine hl _ _ (fun o ho => ?_) (fun o ho => ?_) (hG.lic e he)
    · rw [← h.refs]; exact mem_refs_of_isHolder _ (hG.own _ l1 o ho).1
    · rw [← h.refs]; exact mem_refs_of_isHolder _ (hG.own _ l2 o ho).1
  kn := hk G hG

theorem kn_of_frame (h : SameFrame P Q) (hk : ∀ e ∈ P.known, e ∈ Q.known) :
    ∀ G, Q.Completes G → ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
  intro G hG e he
  obtain ⟨f, hf, h1, h2⟩ := hG.kn e (hk e he)
  exact ⟨f, hf, (h.den G _ _).1 h1, (h.den G _ _).1 h2⟩

/-- **A completion of the same frame and scope** differs only in the evidence it must realize. -/
theorem completes_of_scope (h : SameFrame P Q) (hl : ∀ oa oc, Q.lic oa oc = P.lic oa oc)
    {G : Comp} (hG : P.Completes G)
    (hk : ∀ e ∈ Q.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2) : Q.Completes G where
  edges := hG.edges
  own a ha o ho := by rw [h.isHolder, h.isPoint]; exact hG.own a ha o ho
  pres x hx hm := by
    obtain ⟨a, ha, hd⟩ := hG.pres x (h.refs ▸ hx) (h.unsettled ▸ hm)
    exact ⟨a, ha, (h.den G x a).2 hd⟩
  lic e he := by rw [hl]; exact hG.lic e he
  kn e he := by
    obtain ⟨f, hf, h1, h2⟩ := hk e he
    exact ⟨f, hf, (h.den G _ _).2 h1, (h.den G _ _).2 h2⟩

end Frame

/-- The leaves of `x` are read off an owner's containment chain. -/
theorem den_iff_upsO (P : Pres) (G : Comp) (x a : Nat) : P.den G x a ↔ x ∈ P.upsO (G.owner a) := by
  unfold den upsO
  cases G.owner a <;> simp

/-- A completion **realizes** the referent-level connection `e`. -/
def Realizes (P : Pres) (G : Comp) (e : Edge) : Prop := ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2

end Pres
end Form
