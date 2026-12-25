import Organization.Redescription
import CascadeMemory.Reorganization.Refinement.Directional

/-!
# Coarsenings of presentations and refinements of organizations

An organization represents a completion of a presentation when its blobs name referents and the constituents of a blob
are the leaves that its referent denotes.  Along a coarsening, an organization of the coarsened completion whose blobs
name coarse referents then corresponds for constituency, on every bearer, to an organization of the fine completion, by
any renaming of blobs that keeps the referents named.  It need not give a refinement in that direction: a coarsening may
drop a referent that contains an old one, and `newBeneath` excludes such a referent.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph Form Form.Pres _root_.Organization.Redescription.Gen

/-- `O` represents the completion `G` of `P` when blob `X` names the referent `r X`: its constituents are the leaves of
`r X`. -/
def Represents (P : Pres) (G : Comp) (O : Org) (r : ℕ → ℕ) : Prop :=
  ∀ (X : Fin O.n) (a : ℕ), ConstituentOf O.H O.μ X a ↔ a ∈ Coarsening.leavesOf P G (r X)

theorem constituencyCorrespondence_of_coarsening {P Pc : Pres} (K : Coarsening P Pc) {G : Comp} (hG : P.Completes G)
    {O O' : Org} {r r' g : ℕ → ℕ} (hO : Represents Pc (K.coarsen G) O r) (hO' : Represents P G O' r')
    (hold : ∀ X, X < O.n → r X ∈ Pc.refs) (hr : ∀ X, X < O.n → g X < O'.n) (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (hg : ∀ X, X < O.n → r' (g X) = r X) (bs : ℕ → Prop) : ConstituencyCorrespondence O O' g bs := by
  intro X b _
  by_cases hX : X < O.n
  · have : ConstituentOf O'.H O'.μ ⟨g X, hr X hX⟩ b ↔ ConstituentOf O.H O.μ ⟨X, hX⟩ b := by
      rw [hO ⟨X, hX⟩, hO' ⟨g X, hr X hX⟩, hg X hX, K.leavesOf_coarsen hG (hold X hX)]
    exact ⟨fun ⟨_, h⟩ => ⟨hX, this.1 h⟩, fun ⟨_, h⟩ => ⟨hr X hX, this.2 h⟩⟩
  · exact ⟨fun ⟨h, _⟩ => absurd h (not_lt.2 (hout X (not_lt.1 hX))), fun ⟨h, _⟩ => absurd h hX⟩

theorem coarsening_not_refines : ∃ (P Pc : Pres) (K : Coarsening P Pc) (G : Comp) (O O' : Org) (r r' : ℕ → ℕ),
    P.Completes G ∧ Represents Pc (K.coarsen G) O r ∧ Represents P G O' r' ∧ (∀ X, X < O.n → r X ∈ Pc.refs) ∧
      ∀ g, (∀ X, X < O.n → r' (g X) = r X) → ¬ Refines O O' g := by
  let P : Pres := ⟨[1, 2], [(1, 2)], [1], [], [], [], [], []⟩
  let Pc : Pres := ⟨[1], [], [1], [], [], [], [], []⟩
  let O : Org := ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩
  let O' : Org := ⟨2, FinHigraph.mk' 2 [[], [0]] [] [], fun x => if x.val = 0 then [0] else []⟩
  have hc : O.H.acyclicCheck = true := by decide
  have hc' : O'.H.acyclicCheck = true := by decide
  have hu : ∀ x ∈ P.refs, x ∈ P.ups 1 := by decide
  refine ⟨P, Pc, .ofCheck id (by decide), ⟨[0], fun _ => some 1, []⟩, O, O', fun _ => 1, fun X => X + 1,
    ⟨by simp, by simp; decide, fun x hx _ => ⟨0, by simp, 1, rfl, hu x hx⟩, by simp, by simp [P]⟩, ?_,
      ?_, by simp [Pc], ?_⟩
  · intro X a
    rw [← O.mem_constSet hc]
    have h : ∀ X, O.constSet X = [0] := by decide
    have h1 : 1 ∈ Pc.ups 1 := by decide
    simp [h, Coarsening.leavesOf, Coarsening.coarsen, Coarsening.ofCheck, Pres.den, h1]
  · intro X a
    rw [← O'.mem_constSet hc']
    have h : ∀ X, O'.constSet X = [0] := by decide
    have h1 : ∀ X : Fin 2, X.val + 1 ∈ P.ups 1 := by decide
    simp [h, Coarsening.leavesOf, Pres.den, h1 X]
  · intro g hg hR
    have h0 : g 0 = 0 := by simpa using hg 0 Nat.one_pos
    obtain ⟨X, _, h⟩ := hR.newBeneath ⟨1, by decide⟩ fun X => by
      have : X.val = 0 := by have := X.2; simp only [O] at this; omega
      rw [this, h0]; decide
    obtain ⟨y, hy, _⟩ := Relation.TransGen.head'_iff.1 h
    have : gF g hR.range X = ⟨0, by decide⟩ := Fin.ext (by simp [gF, h0])
    rw [this] at hy
    exact List.ne_nil_of_mem hy (by decide)

end Cascade.Reorganization.Refinement
