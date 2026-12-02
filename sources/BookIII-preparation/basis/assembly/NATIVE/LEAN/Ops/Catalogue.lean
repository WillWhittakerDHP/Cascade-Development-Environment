import Ops.Direct

/-!
# Ops.Catalogue — a minimal interface for edge operations, their composition, and two countermodels

This module gives a common interface to the *edge* operations only; heterogeneous operations
(endpoint regions, plans, request folding) keep their own types and are not forced into one type.
The `id` field of an operation is a label only.

* `LinkQ` — the bounded-route question an edge operation must preserve in one interpretation.
* `EdgeOp` — an operation on a supplied edge list with an explicit premise on the interpretation
  and its preservation contract.  `settleOp` (context settlement) and `coneOp` (route cone) are
  instances, each proved from its own theorem (`Reduce.gwalk_ctx_iff`, `Reduce.gwalk_cone_iff`).
* `EdgeOp.seq` — sequential composition: the second operation runs **on the output of the
  first** (the cone is recomputed on the settled graph; no certificate is reused), premises
  conjoin.
* `unionRoute_refuted` — a countermodel: deleting `A → C` because the union graph
  has an alternative `A → B → C` changes the answer when `A → B` needs `g` and `B → C` needs `¬g`.
* `boundedRoute_refuted` — deleting the shortcut of the ungated triangle changes the one-step
  route answer.  Static transitive reduction preserves unbounded reachability only.
-/

namespace Ops
open Cascade Prep Reduce

/-- The bounded route question: some walk of `1 … ℓ` edges, all gates holding in `W`, from a
source blob to a target blob. -/
def LinkQ (W : World) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) : Prop :=
  ∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ GWalk W n es k a z

/-- An edge operation with its premise and preservation contract. -/
structure EdgeOp where
  id : String
  run : Input → (n ℓ : Nat) → List (Fin n) → List (Fin n) → List GEdge → List GEdge
  Premise : Input → World → Prop
  preserves : ∀ (I : Input) (W : World), Premise I W → ∀ n ℓ (S T : List (Fin n)) (es : List GEdge),
    LinkQ W n ℓ S T (run I n ℓ S T es) ↔ LinkQ W n ℓ S T es

/-- Context settlement (`Reduce.ctxEdges`): delete the edges whose gate the admitted literals
settle false, and ungate those they settle true. -/
def settleOp : EdgeOp where
  id := "settle by context"
  run I _ _ _ _ es := ctxEdges (known I) es
  Premise I W := Admissible I W
  preserves I W hW n ℓ S T es := by
    unfold LinkQ
    simp only [gwalk_ctx_iff (known_sound hW)]

/-- The route cone (`Reduce.cone`) between the endpoint lists. -/
def coneOp : EdgeOp where
  id := "route cone"
  run _ n ℓ S T es := cone n es S T ℓ
  Premise _ _ := True
  preserves I W _ n ℓ S T es := by
    unfold LinkQ
    constructor
    · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
      exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_cone_iff ha hz h2).mp hw⟩
    · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
      exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_cone_iff ha hz h2).mpr hw⟩

/-- **Sequential composition.** -/
def EdgeOp.seq (o₁ o₂ : EdgeOp) : EdgeOp where
  id := o₁.id ++ " ; " ++ o₂.id
  run I n ℓ S T es := o₂.run I n ℓ S T (o₁.run I n ℓ S T es)
  Premise I W := o₁.Premise I W ∧ o₂.Premise I W
  preserves I W h n ℓ S T es :=
    (o₂.preserves I W h.2 n ℓ S T _).trans (o₁.preserves I W h.1 n ℓ S T es)

/-- The composition the certified path uses: settle, then the cone **of the settled graph**. -/
def settleThenCone : EdgeOp := settleOp.seq coneOp

/-- The cone preserves the bounded gated route relation for its own endpoint lists, in every world. -/
theorem coneOp_preserves (I : Input) (W : World) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    LinkQ W n ℓ S T (coneOp.run I n ℓ S T es) ↔ LinkQ W n ℓ S T es :=
  coneOp.preserves I W trivial n ℓ S T es

/-- The composed operation preserves it in every admissible world. -/
theorem settleThenCone_preserves {I : Input} {W : World} (hW : Admissible I W) (n ℓ : Nat)
    (S T : List (Fin n)) (es : List GEdge) :
    LinkQ W n ℓ S T (settleThenCone.run I n ℓ S T es) ↔ LinkQ W n ℓ S T es :=
  settleThenCone.preserves I W ⟨hW, trivial⟩ n ℓ S T es

/-! ## Two edge deletions that do not preserve bounded routes (kernel-checked countermodels) -/

/-- Triangle blobs: A = 1, B = 2, C = 3 (of 4). -/
def tA : Fin 4 := ⟨1, by decide⟩
def tC : Fin 4 := ⟨3, by decide⟩

def gG : Gate := .attr 0 0 true

/-- AB under `g`, BC under `¬g`, AC always. -/
def triGated : List GEdge := [⟨1, 2, gG⟩, ⟨2, 3, .not gG⟩, ⟨1, 3, .always⟩]
def triGatedNoAC : List GEdge := [⟨1, 2, gG⟩, ⟨2, 3, .not gG⟩]

/-- A world in which the gate description refers. -/
def wTri : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩

theorem triGatedNoAC_no_route (W : World) : ¬ LinkQ W 4 2 [tA] [tC] triGatedNoAC := by
  rintro ⟨a, ha, z, hz, k, hk1, hk2, hw⟩
  simp only [List.mem_singleton] at ha hz
  subst ha hz
  cases hw with
  | cons e he hs hd hg hw' =>
    simp only [triGatedNoAC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · -- first edge A → B under g
      cases hw' with
      | nil => simp [tC] at hd
      | cons e2 he2 hs2 hd2 hg2 hw2 =>
        simp only [triGatedNoAC, List.mem_cons, List.not_mem_nil, or_false] at he2
        rcases he2 with rfl | rfl
        · simp at hs2 hd; omega
        · exact hg2 hg
    · simp [tA] at hs

theorem triGated_route : LinkQ wTri 4 2 [tA] [tC] triGated :=
  ⟨tA, by simp, tC, by simp, 1, le_refl _, by decide,
    GWalk.cons ⟨1, 3, .always⟩ (by simp [triGated]) rfl rfl trivial (GWalk.nil _)⟩

/-- The union graph (gates ignored) has the alternative route `A → B → C`. -/
theorem triGated_union_alternative :
    UWalk 4 triGatedNoAC 2 tA tC :=
  UWalk.cons ⟨1, 2, gG⟩ (by simp [triGatedNoAC]) rfl (show (2 : Nat) = (⟨2, by decide⟩ : Fin 4).val from rfl)
    (UWalk.cons ⟨2, 3, .not gG⟩ (by simp [triGatedNoAC]) rfl rfl (UWalk.nil _))

/-- **Countermodel: union-graph redundant-route removal.**  The shortcut has an alternative in the
union graph, yet removing it changes the bounded-route answer in an interpretation. -/
theorem unionRoute_refuted :
    UWalk 4 triGatedNoAC 2 tA tC ∧ LinkQ wTri 4 2 [tA] [tC] triGated ∧
      ¬ LinkQ wTri 4 2 [tA] [tC] triGatedNoAC :=
  ⟨triGated_union_alternative, triGated_route, triGatedNoAC_no_route wTri⟩

def triStatic : List GEdge := [⟨1, 2, .always⟩, ⟨2, 3, .always⟩, ⟨1, 3, .always⟩]
def triStaticNoAC : List GEdge := [⟨1, 2, .always⟩, ⟨2, 3, .always⟩]

theorem triStaticNoAC_no_step (W : World) : ¬ LinkQ W 4 1 [tA] [tC] triStaticNoAC := by
  rintro ⟨a, ha, z, hz, k, hk1, hk2, hw⟩
  simp only [List.mem_singleton] at ha hz
  subst ha hz
  have hk : k = 1 := by omega
  subst hk
  cases hw with
  | cons e he hs hd _ hw' =>
    cases hw'
    simp only [triStaticNoAC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [tC] at hd
    · simp [tA] at hs

/-- **Countermodel at bounded routes: static shortcut removal.**  With every gate `always`, the
shortcut is redundant for reachability (`l = 2`), and essential for one-step routes (`l = 1`). -/
theorem boundedRoute_refuted :
    LinkQ wTri 4 2 [tA] [tC] triStaticNoAC ∧ LinkQ wTri 4 1 [tA] [tC] triStatic ∧
      ¬ LinkQ wTri 4 1 [tA] [tC] triStaticNoAC := by
  refine ⟨⟨tA, by simp, tC, by simp, 2, by decide, le_refl _, ?_⟩,
    ⟨tA, by simp, tC, by simp, 1, le_refl _, le_refl _,
      GWalk.cons ⟨1, 3, .always⟩ (by simp [triStatic]) rfl rfl trivial (GWalk.nil _)⟩,
    triStaticNoAC_no_step wTri⟩
  exact GWalk.cons (m := ⟨2, by decide⟩) ⟨1, 2, .always⟩ (by simp [triStaticNoAC]) rfl rfl trivial
    (GWalk.cons ⟨2, 3, .always⟩ (by simp [triStaticNoAC]) rfl rfl trivial (GWalk.nil _))

end Ops
