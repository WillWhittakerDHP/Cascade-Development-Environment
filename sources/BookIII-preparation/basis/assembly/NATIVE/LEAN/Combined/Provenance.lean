import Combined.Question

/-!
# Combined.Provenance — which retained views survive a change of evidence

Two retained objects must be distinguished:

* the **raw structural view** `T(E)` — original edges, original gates;
* a **context-specialised view** `T(settle K E)` — edges deleted or ungated by the settlement
  premises `K`.

Proved here:

* `raw_view_any_context` — from the raw view, **any** context `K'` gives the same result as
  recomputing from the source: `T(settle K' (T E)) = T(settle K' E)`.
* `specialised_view_refine` — a **sufficient incremental condition** for the specialised view:
  if `K'` refines `K` (every literal value `K` settles, `K'` settles the same way), then
  `T(settle K' (T(settle K E))) = T(settle K' E)`.  Evidence strengthening is safe
  (`refines_strengthen`).
* `revision_deletes_needed_edge` — **revision** (`g` false → `g` true) is not: the view specialised to
  `g` false is empty, recomputation from the source under `g` true keeps two edges, and *no*
  per-edge map of the specialised view can recover them.
* `retraction_needs_erased_gate` — **retraction** (`g` true → no premise) is not safe either, even though no
  edge is deleted: in the world `W0`, where `g` fails, the view specialised to `g` true (its gate
  erased) has a bounded route and the source has none.
* `refines_fail_*` — both failing changes violate the refinement premise (it is not vacuous).

Provenance contract that suffices: keep the base edge list with original gates (or the raw
`T(E)`), the question `(n, S, T, ℓ)` and the settlement premises `K` used.  Reuse a specialised
view only under refinement; otherwise recompute from the stored base.
-/

namespace Combined
open Cascade Prep Reduce Ops

/-! ## Raw view -/

theorem raw_view_any_context {n : Nat} (K' : List Lit) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    tcone n (ctxEdges K' (tcone n es S T ℓ)) S T ℓ = tcone n (ctxEdges K' es) S T ℓ :=
  tcone_settle_absorb K' es S T ℓ

/-! ## Refinement of settlement premises -/

/-- `K'` settles every literal value that `K` settles, the same way. -/
def Refines (K K' : List Lit) : Prop :=
  ∀ a d v b, litVal K a d v = some b → litVal K' a d v = some b

theorem and3_mono {x y x' y' : Option Bool} {b : Bool}
    (hx : ∀ c, x = some c → x' = some c) (hy : ∀ c, y = some c → y' = some c)
    (h : and3 x y = some b) : and3 x' y' = some b := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    simp only [and3, reduceCtorEq, Option.some.injEq] at h <;>
    first
    | (subst h; rw [hx _ rfl]; rfl)
    | (subst h; rw [hy _ rfl]; cases x' <;> (try rfl) <;> rename_i c <;> cases c <;> rfl)
    | (subst h; rw [hx _ rfl, hy _ rfl]; rfl)
    | skip

theorem or3_mono {x y x' y' : Option Bool} {b : Bool}
    (hx : ∀ c, x = some c → x' = some c) (hy : ∀ c, y = some c → y' = some c)
    (h : or3 x y = some b) : or3 x' y' = some b := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    simp only [or3, reduceCtorEq, Option.some.injEq] at h <;>
    first
    | (subst h; rw [hx _ rfl]; rfl)
    | (subst h; rw [hy _ rfl]; cases x' <;> (try rfl) <;> rename_i c <;> cases c <;> rfl)
    | (subst h; rw [hx _ rfl, hy _ rfl]; rfl)
    | skip

theorem gEval3_mono {K K' : List Lit} (hR : Refines K K') :
    ∀ (g : Gate) (b : Bool), gEval3 K g = some b → gEval3 K' g = some b
  | .always, b, h => h
  | .attr a d v, b, h => hR a d v b h
  | .not g, b, h => by
    simp only [gEval3] at h ⊢
    cases hg : gEval3 K g with
    | none => rw [hg] at h; cases h
    | some c => rw [hg] at h; rw [gEval3_mono hR g c hg]; exact h
  | .and g k, b, h => by
    simp only [gEval3] at h ⊢
    exact and3_mono (gEval3_mono hR g) (gEval3_mono hR k) h
  | .or g k, b, h => by
    simp only [gEval3] at h ⊢
    exact or3_mono (gEval3_mono hR g) (gEval3_mono hR k) h

theorem ctxEdge_refine {K K' : List Lit} (hR : Refines K K') (e : GEdge) :
    (ctxEdge K e).bind (ctxEdge K') = ctxEdge K' e := by
  unfold ctxEdge
  cases h : gEval3 K e.gate with
  | none => rfl
  | some b =>
    rw [gEval3_mono hR e.gate b h]
    cases b <;> simp [gEval3]

theorem ctxEdges_refine {K K' : List Lit} (hR : Refines K K') (es : List GEdge) :
    ctxEdges K' (ctxEdges K es) = ctxEdges K' es := by
  unfold ctxEdges
  rw [List.filterMap_filterMap]
  exact List.filterMap_congr (fun e _ => ctxEdge_refine hR e)

/-- **Sufficient incremental condition**: a view specialised to `K` may be reused under `K'`
when `K'` refines `K`. -/
theorem specialised_view_refine {n : Nat} {K K' : List Lit} (hR : Refines K K') (es : List GEdge)
    (S T : List (Fin n)) (ℓ : Nat) :
    tcone n (ctxEdges K' (tcone n (ctxEdges K es) S T ℓ)) S T ℓ = tcone n (ctxEdges K' es) S T ℓ := by
  rw [tcone_settle_absorb, ctxEdges_refine hR]

/-! ## Counterexamples for revision and retraction -/

def kTrue : List Lit := [⟨0, 0, true, true⟩]

/-- **Revision deletes what is needed later.** -/
theorem revision_deletes_needed_edge :
    tcone 3 (ctxEdges kFalse settleChain) [0] [2] 2 = [] ∧
    tcone 3 (ctxEdges kTrue settleChain) [0] [2] 2 = [ge 0 1, ge 1 2] ∧
    ∀ d : GEdge → Option GEdge,
      tcone 3 ((tcone 3 (ctxEdges kFalse settleChain) [0] [2] 2).filterMap d) [0] [2] 2 = [] := by
  refine ⟨by decide, by decide, fun d => ?_⟩
  rw [show tcone 3 (ctxEdges kFalse settleChain) [0] [2] 2 = [] by decide]
  rfl

theorem linkQ_tcone_iff {W : World} {n ℓ : Nat} {S T : List (Fin n)} {es : List GEdge} :
    LinkQ W n ℓ S T (tcone n es S T ℓ) ↔ LinkQ W n ℓ S T es := by
  unfold LinkQ
  constructor
  · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
    exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_tcone_iff ha hz h2).mp hw⟩
  · rintro ⟨a, ha, z, hz, k, h1, h2, hw⟩
    exact ⟨a, ha, z, hz, k, h1, h2, (gwalk_tcone_iff ha hz h2).mpr hw⟩

/-- The world where nothing is referred to: every attribute gate fails. -/
def W0 : World := ⟨fun _ => none, fun _ => false, fun _ _ => false⟩

theorem not_linkQ_settleChain : ¬ LinkQ W0 3 2 [0] [2] settleChain := by
  rintro ⟨a, ha, z, hz, k, hk1, hk2, hw⟩
  simp only [List.mem_singleton] at ha hz
  subst ha; subst hz
  cases hw with
  | cons e he hs hd hg _ =>
    simp only [settleChain, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [gG', Gate.Holds, W0] at hg
    · simp [ge] at hs

/-- **Retraction needs the erased gate.** -/
theorem retraction_needs_erased_gate :
    tcone 3 (ctxEdges kTrue settleChain) [0] [2] 2 = [ge 0 1, ge 1 2] ∧
    ctxEdges [] settleChain = settleChain ∧
    LinkQ W0 3 2 [0] [2] (tcone 3 (ctxEdges [] (tcone 3 (ctxEdges kTrue settleChain) [0] [2] 2)) [0] [2] 2) ∧
    ¬ LinkQ W0 3 2 [0] [2] (tcone 3 (ctxEdges [] settleChain) [0] [2] 2) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [show tcone 3 (ctxEdges [] (tcone 3 (ctxEdges kTrue settleChain) [0] [2] 2)) [0] [2] 2 =
      [ge 0 1, ge 1 2] by decide]
    exact ⟨0, by simp, 2, by simp, 2, by omega, le_refl _,
      GWalk.cons (m := 1) (ge 0 1) (by simp [ge]) rfl rfl trivial
        (GWalk.cons (ge 1 2) (by simp [ge]) rfl rfl trivial (GWalk.nil _))⟩
  · rw [show ctxEdges [] settleChain = settleChain by decide]
    intro h
    exact not_linkQ_settleChain (linkQ_tcone_iff.mp h)

theorem refines_fail_revision : ¬ Refines kFalse kTrue := by
  intro h
  have := h 0 0 true false (by decide)
  revert this; decide

theorem refines_fail_retraction : ¬ Refines kTrue [] := by
  intro h
  have := h 0 0 true true (by decide)
  revert this; decide

/-- Strengthening is a refinement: adding a literal to a consistent context. -/
theorem refines_strengthen : Refines [] kTrue := by
  intro a d v b h
  simp [litVal] at h

end Combined
