import CascadeMemory.Organization.Redescription.MultiSection
import Organization.Redescription.WithoutSection

/-!
# The bipartite split and the bipartite double cover

Coarse: one open, settled holder `2`, the presentation `Form.Pres.OneHolder.P`.  Fine `Pf`: `2`
becomes a closed whole of two open parts `5`, `6` (existence unsettled), with the exclusions `(5,5)`
and `(6,6)`: no connection runs inside a part, and only connections across the parts are licensed at `2`'s
leaves.

* `K` is a coarsening.
* It has a `MultiSection` that chooses both `5` and `6` for `2` (`multiSection`), so it is jointly conservative
  (`jointConservative`).  It has none with one holder for each coarse one (`Several.no_single` of
  `SplitIntoTwoParts.lean` with no further referents), and so no section (`MultiSection.ofSection`).
* The *bipartite double cover* of a structure (`cover`) has the leaves `2a` and `2a+1` for each leaf `a` and the
  connections `(2a, 2c+1)` and `(2a+1, 2c)` for each connection `(a,c)`.  It answers every route question as the
  structure does, for any presentation (`ans_cover`).
* `Gtri` is a coarse completion with a triangle inside `2` (`Gtri_completes`).
-/

namespace Cascade.Organization.Redescription.BipartiteSplit
open _root_.Form _root_.Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint
open Cascade.Agreement
open _root_.Organization.Redescription (cmap)

/-! The redescription on referents, `5, 6 ↦ 2`, is `Organization.Redescription.cmap`. -/

/-- Fine: `2` is a closed whole of the open parts `5`, `6`; no connection inside a part. -/
def Pf : Pres := ⟨[2, 5, 6], [(5, 2), (6, 2)], [5, 6], [], [5, 6], [], [], [(5, 5), (6, 6)]⟩

theorem wd : OneHolder.P.wellDeclared = true ∧ Pf.wellDeclared = «true» := by decide

def K : Coarsening Pf OneHolder.P := Coarsening.ofCheck cmap (by decide)

/-! ## The bipartite double cover -/

/-- The bipartite double cover of a structure (owners read at `b / 2`). -/
def cover (G : Comp) : Comp :=
  ⟨G.leaves.flatMap (fun a => [2 * a, 2 * a + 1]), fun b => G.owner (b / 2),
    G.E.flatMap (fun e => [(2 * e.1, 2 * e.2 + 1), (2 * e.1 + 1, 2 * e.2)])⟩

theorem mem_cover_leaves {G : Comp} {b : Nat} : b ∈ (cover G).leaves ↔ b / 2 ∈ G.leaves := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h | h⟩ <;> (subst h; rwa [show _ / 2 = a by omega])
  · intro h
    refine ⟨b / 2, h, ?_⟩
    omega

theorem cover_edges {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) :
    ∀ f ∈ (cover G).E, f.1 ∈ (cover G).leaves ∧ f.2 ∈ (cover G).leaves := by
  intro f hf
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h <;>
    exact ⟨mem_cover_leaves.2 (by rw [show _ / 2 = e.1 by omega]; exact (hE e he).1),
      mem_cover_leaves.2 (by rw [show _ / 2 = e.2 by omega]; exact (hE e he).2)⟩

theorem cover_proj {G : Comp} {f : Edge} (hf : f ∈ (cover G).E) : (f.1 / 2, f.2 / 2) ∈ G.E := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h
  · show (2 * e.1 / 2, (2 * e.2 + 1) / 2) ∈ G.E
    rw [show 2 * e.1 / 2 = e.1 by omega, show (2 * e.2 + 1) / 2 = e.2 by omega]; exact he
  · show ((2 * e.1 + 1) / 2, 2 * e.2 / 2) ∈ G.E
    rw [show 2 * e.2 / 2 = e.2 by omega, show (2 * e.1 + 1) / 2 = e.1 by omega]; exact he

theorem walk_lift {G : Comp} : ∀ {k a c : Nat}, Walk G.E k a c →
    ∀ i, i < 2 → ∃ j, j < 2 ∧ Walk (cover G).E k (2 * a + i) (2 * c + j) := by
  intro k a c w
  induction w with
  | nil a => intro i hi; exact ⟨i, hi, .nil _⟩
  | @cons k a m c he _ ih =>
    intro i hi
    obtain ⟨j, hj, w'⟩ := ih (1 - i) (by omega)
    refine ⟨j, hj, .cons ?_ w'⟩
    simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨(a, m), he, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · left; simp
    · right; simp

theorem ans_cover (P : Pres) (G : Comp) (S T : List Nat) (ℓ : Nat) :
    P.Ans (cover G) S T ℓ ↔ P.Ans G S T ℓ := by
  refine ans_iff_of_walk_lift P (· / 2) (fun e he => cover_proj he) (fun _ _ => ⟨rfl, rfl⟩) (fun k a c _ w => ?_) S T ℓ
  obtain ⟨j, hj, w'⟩ := walk_lift w 0 (by omega)
  exact ⟨2 * a + 0, 2 * c + j, by omega, by omega, w'⟩

/-! ## Joint conservativity -/

theorem multiSection : MultiSection K (fun _ => [5, 6]) [] := by decide

theorem jointConservative : JointConservative K := multiSection.jointConservative

/-! ## A triangle -/

/-- A coarse triangle inside `2`. -/
def Gtri : Comp :=
  ⟨[1, 2, 3], fun a => if a = 1 ∨ a = 2 ∨ a = 3 then some 2 else none, [(1, 2), (2, 3), (3, 1)]⟩

theorem Gtri_completes : OneHolder.P.Completes Gtri :=
  (OneHolder.P.completesB_iff Gtri).1 (by decide)

end Cascade.Organization.Redescription.BipartiteSplit
