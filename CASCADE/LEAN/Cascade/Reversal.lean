import Mathlib.Data.List.Find
import Combined.Provenance
import Ops.Direct
import Inquiry.Revision
import Inquiry.Countermodels
import Prep.Prepare
import Reduce.Prepare
import Prep.DescentOrder

/-!
# Cascade.Reversal — reversing every edge and exchanging the endpoints

`backSet` *is* `fwdSet` on the reversed edge list (`backSet_eq_fwdSet_rev`); the counted bitmap
closures agree including their counted work (`backBM_eq_fwdBM_rev`); the route cone commutes with
reversal, as lists (`cone_rev`, the companion of `Combined.tcone_rev`) and as a counted procedure at
identical work (`coneBMC_rev`); the gated route relation has the relational converse `linkQ_rev`.
The converse is a different question, not physical bidirectionality (`linkQ_not_symmetric`), and
duality is not inversion (`fwdSet_not_injective`).  At request level a link supply has the converse
`linkSem_rev`, but the transposed supply is refused by admission (`transpose_refused`): converse
questions are served by swapping the request's arguments.
-/

namespace Cascade.Reversal
open Cascade Prep Reduce Ops Prep.Descent

section Reverse

/-- **Backward reachability is forward reachability on the reversed edges** (as lists). -/
theorem backSet_eq_fwdSet_rev (n : Nat) (es : List GEdge) (T : List (Fin n)) :
    ∀ k, backSet n es T k = fwdSet n (es.map GEdge.rev) T k
  | 0 => rfl
  | k + 1 => by
    simp only [backSet, fwdSet]
    rw [← backSet_eq_fwdSet_rev n es T k]
    simp only [List.any_map, Function.comp_def, GEdge.rev]

/-- And conversely. -/
theorem fwdSet_eq_backSet_rev (n : Nat) (es : List GEdge) (S : List (Fin n)) (k : Nat) :
    fwdSet n es S k = backSet n (es.map GEdge.rev) S k := by
  rw [backSet_eq_fwdSet_rev, Combined.map_rev_rev]

/-- Reachability is not an inverse: two edge lists with the same forward set. -/
theorem fwdSet_not_injective :
    fwdSet 2 [] [0] 1 = fwdSet 2 [Combined.ge 1 0] [0] 1 ∧ ([] : List GEdge) ≠ [Combined.ge 1 0] := by
  decide

/-- **The route cone `C` commutes with reversal** (as lists): reversing every edge and
exchanging sources with targets.  Companion of `Combined.tcone_rev`. -/
theorem cone_rev (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    (cone n es S T ℓ).map GEdge.rev = cone n (es.map GEdge.rev) T S ℓ := by
  unfold cone
  simp only
  rw [← backSet_eq_fwdSet_rev, ← fwdSet_eq_backSet_rev, List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [inCone, Function.comp_def, GEdge.rev, Bool.and_comm]

/-- Gated walks reverse. -/
theorem gwalk_snoc {W : World} {n : Nat} {es : List GEdge} {e : GEdge} (he : e ∈ es) {z : Fin n}
    (hd : e.dst = z.val) (hg : e.gate.Holds W) : ∀ {k : Nat} {a m : Fin n}, GWalk W n es k a m →
    e.src = m.val → GWalk W n es (k + 1) a z := by
  intro k a m h
  induction h with
  | nil a => intro hs; exact GWalk.cons e he hs hd hg (GWalk.nil z)
  | cons e' he' hs' hd' hg' _ ih => intro hs; exact GWalk.cons e' he' hs' hd' hg' (ih hs)

theorem gwalk_rev {W : World} {n : Nat} {es : List GEdge} :
    ∀ {k : Nat} {a b : Fin n}, GWalk W n es k a b → GWalk W n (es.map GEdge.rev) k b a := by
  intro k a b h
  induction h with
  | nil a => exact GWalk.nil a
  | cons e he hs hd hg _ ih =>
    exact gwalk_snoc (e := e.rev) (List.mem_map.mpr ⟨e, he, rfl⟩) hs hg ih hd

theorem gwalk_rev_iff {W : World} {n : Nat} {es : List GEdge} {k : Nat} {a b : Fin n} :
    GWalk W n (es.map GEdge.rev) k b a ↔ GWalk W n es k a b := by
  constructor
  · intro h; have := gwalk_rev h; rwa [Combined.map_rev_rev] at this
  · exact gwalk_rev

/-- **Relational converse of the bounded gated route question**, in every interpretation. -/
theorem linkQ_rev (W : World) (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) :
    LinkQ W n ℓ T S (es.map GEdge.rev) ↔ LinkQ W n ℓ S T es := by
  unfold LinkQ
  constructor
  · rintro ⟨z, hz, a, ha, k, h1, h2, hw⟩; exact ⟨a, ha, z, hz, k, h1, h2, gwalk_rev_iff.mp hw⟩
  · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩; exact ⟨z, hz, a, ha, k, h1, h2, gwalk_rev_iff.mpr hw⟩

/-- **The converse is a different question.**  Swapping the endpoints without
reversing the edges changes the answer (one ungated edge `0 → 1`, bound 1, every world). -/
theorem linkQ_not_symmetric (W : World) :
    LinkQ W 2 1 [0] [1] [Combined.ge 0 1] ∧ ¬ LinkQ W 2 1 [1] [0] [Combined.ge 0 1] := by
  refine ⟨⟨0, by simp, 1, by simp, 1, le_refl _, le_refl _,
    GWalk.cons (Combined.ge 0 1) (by simp) rfl rfl trivial (GWalk.nil _)⟩, ?_⟩
  rintro ⟨a, ha, z, hz, k, hk1, hk2, hw⟩
  simp only [List.mem_singleton] at ha hz
  subst ha hz
  cases hw with
  | cons e he hs _ _ _ =>
    simp only [List.mem_singleton] at he
    subst he
    simp [Combined.ge] at hs

/-! ### The counted closures: the backward closure is the forward closure on reversed edges,
with the same counted work -/

theorem foldlC_map {α β γ : Type} (f : β → α → Costed β) (g : γ → α) :
    ∀ (b : β) (l : List γ), Costed.foldlC f b (l.map g) = Costed.foldlC (fun b c => f b (g c)) b l
  | b, [] => rfl
  | b, c :: l => by
    simp only [List.map_cons, Costed.foldlC]
    rw [foldlC_map f g _ l]

theorem stepC_map {α γ : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool) (g : γ → α)
    (es : List γ) (F : BM) :
    stepC n src dst on (es.map g) F = stepC n (src ∘ g) (dst ∘ g) (on ∘ g) es F := by
  simp only [stepC, foldlC_map]
  rfl

theorem accStep_map {α γ : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool) (g : γ → α)
    (es : List γ) : accStep n src dst on (es.map g) = accStep n (src ∘ g) (dst ∘ g) (on ∘ g) es := by
  funext p
  simp only [accStep, stepC_map]

theorem closureC_map {α γ : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool) (g : γ → α)
    (es : List γ) (k : Nat) (S : BM) :
    closureC n src dst on (es.map g) k S = closureC n (src ∘ g) (dst ∘ g) (on ∘ g) es k S := by
  simp only [closureC, reachWithinC, accStep_map]

/-- **Counted directional duality**: the backward bitmap closure *is* the forward bitmap closure
of the reversed edge list — same bitmap, same counted work. -/
theorem backBM_eq_fwdBM_rev (n : Nat) (es : List GEdge) (k : Nat) (T : BM) :
    backBM n es k T = fwdBM n (es.map GEdge.rev) k T := by
  unfold backBM fwdBM
  rw [closureC_map]
  rfl

theorem fwdBM_eq_backBM_rev (n : Nat) (es : List GEdge) (k : Nat) (S : BM) :
    fwdBM n es k S = backBM n (es.map GEdge.rev) k S := by
  rw [backBM_eq_fwdBM_rev, Combined.map_rev_rev]

theorem filterC_map {α γ : Type} (p : α → Costed Bool) (g : γ → α) :
    ∀ l : List γ, Costed.filterC p (l.map g) =
      ⟨(Costed.filterC (fun c => p (g c)) l).val.map g, (Costed.filterC (fun c => p (g c)) l).work⟩
  | [] => rfl
  | c :: l => by
    simp only [List.map_cons, Costed.filterC]
    rw [filterC_map p g l]
    split <;> simp_all

/-- **The counted route cone `coneBMC` commutes with reversal at identical counted work.** -/
theorem coneBMC_rev (n : Nat) (es : List GEdge) (S T : BM) (ℓ : Nat) :
    coneBMC n (es.map GEdge.rev) T S ℓ =
      ⟨(coneBMC n es S T ℓ).val.map GEdge.rev, (coneBMC n es S T ℓ).work⟩ := by
  simp only [coneBMC]
  rw [← backBM_eq_fwdBM_rev, ← fwdBM_eq_backBM_rev, filterC_map]
  have e : (fun c : GEdge => (⟨bget (backBM n es (ℓ - 1) T).val (GEdge.rev c).src &&
      bget (fwdBM n es (ℓ - 1) S).val (GEdge.rev c).dst, 2⟩ : Costed Bool)) =
      fun e => ⟨bget (fwdBM n es (ℓ - 1) S).val e.src && bget (backBM n es (ℓ - 1) T).val e.dst, 2⟩ := by
    funext c; simp only [GEdge.rev, Bool.and_comm]
  rw [e]
  congr 1
  simp only
  omega

end Reverse


/-- The admitted-edge filter commutes with reversal (both descent rules are symmetric). -/
theorem edgesOf_rev (O : Org) (dm : Descent) (edges : List GEdge) :
    dm.edgesOf O (edges.map GEdge.rev) = (dm.edgesOf O edges).map GEdge.rev := by
  unfold Descent.edgesOf
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  cases dm with
  | all => rfl
  | atomic =>
    simp only [Function.comp_def, Descent.edgeOK, GEdge.rev]
    cases toFin? O.n e.src <;> cases toFin? O.n e.dst <;> simp [Bool.and_comm]

/-- **Request-level relational converse of a link supply**: the link of the reversed edges,
asked from `y` to `x`, means the original link from `x` to `y` (same bound, same descent). -/
theorem linkSem_rev (edges : List GEdge) (ℓ : Nat) (dm : Descent) (I : Input) (W : World) (x y : Nat) :
    LinkSem (edges.map GEdge.rev) ℓ dm I W y x ↔ LinkSem edges ℓ dm I W x y := by
  unfold LinkSem
  rw [edgesOf_rev]
  constructor
  · rintro ⟨c, b, hc, hb, z, a, hz, ha, hzc, hab, k, h1, h2, hw⟩
    exact ⟨b, c, hb, hc, a, z, ha, hz, hab, hzc, k, h1, h2, gwalk_rev_iff.mp hw⟩
  · rintro ⟨b, c, hb, hc, a, z, ha, hz, hab, hzc, k, h1, h2, hw⟩
    exact ⟨c, b, hc, hb, z, a, hz, ha, hzc, hab, k, h1, h2, gwalk_rev_iff.mpr hw⟩

/-- The same organization with one directed organization edge `0 → 2`. -/
def H4 : Cascade.FinHigraph 3 := ⟨fun x => if x.val = 0 then [1] else [], fun _ _ => 0, [(⟨0, by decide⟩, ⟨2, by decide⟩)]⟩
def O4 : Org := ⟨3, H4, fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []⟩
def I4 : Input := ⟨2, [[some 0], [some 1]], O4, [], [], [], []⟩

/-- **The transposed supply is semantically the converse but is refused by admission**: the
organization's edges are directed, so the reversed edge is `edgeNotInOrg`.  Converse questions
are served by swapping the request's arguments (`linkSem_rev`), not by a transposed supply. -/
theorem transpose_refused :
    Supply.problems I4 7 (.link eWhole 1 .all) = [] ∧
      Supply.problems I4 7 (.link (eWhole.map GEdge.rev) 1 .all) = [.edgeNotInOrg 7 2 0] := by
  decide

end Cascade.Reversal
