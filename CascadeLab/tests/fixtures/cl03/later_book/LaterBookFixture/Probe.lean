import Cascade.Sufficiency
/-! SYNTHETIC later-assembly fixture for the CascadeLab directory (CL-03).  Not Book III mathematics: it only
exercises indexing of a separately identified, provisional namespace that reuses an N declaration. -/
namespace LaterBookFixture

/-- A restatement that reuses N's `suffOn_mono` directly (fixture). -/
theorem probe_restrict {M V A : Type} {Γ Γ' : Set M} {q : M → A} {α : M → V} {q' : V → A}
    (h : Γ' ⊆ Γ) (hs : Cascade.Sufficiency.SuffOn Γ q α q') : Cascade.Sufficiency.SuffOn Γ' q α q' :=
  Cascade.Sufficiency.suffOn_mono h hs

/-- A fixture definition with a deliberately similar name that does NOT use N's notion. -/
def SuffOnLike (n : Nat) : Prop := n = n

end LaterBookFixture
