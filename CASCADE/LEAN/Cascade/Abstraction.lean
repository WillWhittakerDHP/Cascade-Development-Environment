import Cascade.Listed
import Cascade.Decomposition
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Cascade.Abstraction — views, products of local families, zoom, and hub coupling

Four distinctions about answering a question through a coarser description:

1. **A sufficient view exists semantically** when `q = q' ∘ α` on the family; then the verdict
   of `q` equals the verdict of `q'` on the image family (`eval_view`).
2. **The view must be applied to the joint family.**  The product of the marginals of a
   correlated family is not that family and can lose a determined answer
   (`marginals_not_sufficient`).  A question about one factor of a product family keeps its local
   verdict only when the other factor is nonempty; an empty factor leaves no admissible
   situation, never a certain answer (`local_needs_global_guard`).
3. **Zooming a graph** along a map of its nodes (the quotient relation `zoomRel`) is sound for
   non-reachability (`zoom_sound_unreachable`), exact for reachability when every fibre is
   internally connected (`zoom_exact`), and can invent passage otherwise (`zoom_spurious_path`).
   A view that is sufficient for the current family need not remain sufficient after an update
   (`one_shot_not_update_stable`), and a zoom that is exact for unbounded reachability can still
   shorten walks (`zoom_bounded_false_path`).
   A proposition that differs between two observationally equal situations is not a function of
   the observations (`nonidentifiable`).
4. **Hub coupling.**  For a star — one hub value compatible with one value per leaf — the possible
   hub values are computed exactly by checking each leaf separately, without enumerating the
   joint family (`mem_hubPossible`, `star_consistent_iff`), at cost `|hubs| · Σ |leaf lists|`.
-/

namespace Cascade.Abstraction
open Cascade.Listed
open Cascade.Decomposition (lprod)

variable {W V A : Type} [DecidableEq A]

/-- A view `α` is sufficient for `q` on the family if `q = q' ∘ α` there. -/
def Sufficient (ws : List W) (q : W → A) (α : W → V) (q' : V → A) : Prop :=
  ∀ w ∈ ws, q w = q' (α w)

/-- **View theorem.**  A sufficient view gives the same guarded verdict on the image family. -/
theorem eval_view {ws : List W} {q : W → A} {α : W → V} {q' : V → A}
    (h : Sufficient ws q α q') : eval ws q = eval (ws.map α) q' := by
  rw [eval_map]
  exact eval_congr_question (fun w hw => h w hw)

/-- The product of the two marginals of a family of pairs. -/
def marginals (ws : List (Bool × Bool)) : List (Bool × Bool) :=
  (ws.map Prod.fst).dedup.flatMap (fun a => (ws.map Prod.snd).dedup.map (fun b => (a, b)))

/-- **Correlation.**  The joint family answers "are the two coordinates equal?" definitely; the
product of its marginals does not. -/
theorem marginals_not_sufficient :
    eval [(false, false), (true, true)] (fun p : Bool × Bool => p.1 == p.2) = .determined true ∧
    (∃ l, eval (marginals [(false, false), (true, true)]) (fun p => p.1 == p.2) =
      .underdetermined l) := by
  refine ⟨by decide, ?_⟩
  rw [eval_underdetermined_iff]; decide

theorem mem_lprod_fst {X Y : Type} {xs : List X} {ys : List Y} (h : ys ≠ []) (x : X) :
    x ∈ (lprod xs ys).map Prod.fst ↔ x ∈ xs := by
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ys h
  simp only [lprod, List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨a', ha', b', -, he⟩, rfl⟩; cases he; exact ha'
  · intro hx; exact ⟨x, y0, ⟨x, hx, y0, hy0, rfl⟩, rfl⟩

/-- **The global guard.**  A question about the first factor of a product family has the local
verdict *only if* the other factor is nonempty; otherwise there is no admissible situation. -/
theorem local_needs_global_guard {X Y : Type} (xs : List X) (ys : List Y) (q : X → A) :
    (ys = [] → eval (lprod xs ys) (q ∘ Prod.fst) = .noAdmissible) ∧
    (ys ≠ [] → (∀ a, eval (lprod xs ys) (q ∘ Prod.fst) = .determined a ↔
        eval xs q = .determined a) ∧
      (∀ a, a ∈ answers (lprod xs ys) (q ∘ Prod.fst) ↔ a ∈ answers xs q)) := by
  refine ⟨fun h => ?_, fun h => ⟨fun a => ?_, fun a => ?_⟩⟩
  · subst h; rw [eval_noAdmissible_iff]; simp [lprod]
  · rw [← eval_map]; exact determined_congr (mem_lprod_fst h) q a
  · rw [← answers_map, mem_answers, mem_answers]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (mem_lprod_fst h x).mp hx, e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, (mem_lprod_fst h x).mpr hx, e⟩⟩

/-! ## Zoom as a quotient of a relation -/

section Zoom
variable {N M : Type} (E : N → N → Prop) (f : N → M)

/-- Edges of the zoomed (quotient) graph: an edge between summaries iff some member edge. -/
def zoomRel (u v : M) : Prop := ∃ a b, f a = u ∧ f b = v ∧ E a b

/-- Every original path maps to a zoomed path. -/
theorem zoom_path {a b : N} (h : Relation.ReflTransGen E a b) :
    Relation.ReflTransGen (zoomRel E f) (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨_, _, rfl, rfl, hbc⟩

/-- **One-sided soundness.**  If the zoomed view says "unreachable", so does the original: a
coarse view never produces a false definite negative. -/
theorem zoom_sound_unreachable {a b : N}
    (h : ¬ Relation.ReflTransGen (zoomRel E f) (f a) (f b)) : ¬ Relation.ReflTransGen E a b :=
  fun h' => h (zoom_path E f h')

/-- **Exactness condition.**  If the members of every fibre are mutually reachable inside the
original graph, zoomed reachability lifts to original reachability. -/
theorem zoom_exact (hconn : ∀ u v, f u = f v → Relation.ReflTransGen E u v) {a b : N}
    (h : Relation.ReflTransGen (zoomRel E f) (f a) (f b)) : Relation.ReflTransGen E a b := by
  have lift : ∀ y', Relation.ReflTransGen (zoomRel E f) (f a) y' →
      ∃ y, f y = y' ∧ Relation.ReflTransGen E a y := by
    intro y' hy
    induction hy with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
      obtain ⟨y, hy, hay⟩ := ih
      obtain ⟨u, v, hu, hv, huv⟩ := hst
      exact ⟨v, hv, (hay.trans (hconn y u (hy.trans hu.symm))).tail huv⟩
  obtain ⟨y, hy, hay⟩ := lift _ h
  exact hay.trans (hconn y b hy)

/-- Nodes: 0 outside (in), 1 sink, 2 ceiling, 3 outside (out), 4 air.  Edges 0→1 and 2→3 only.
Zooming {1, 2} into one room summary invents a passage 0 ⇝ 3. -/
def Eroom (a b : Fin 5) : Prop := (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
def fRoom (a : Fin 5) : Fin 5 := if a = 2 then 1 else a

theorem room_unreachable : ¬ Relation.ReflTransGen Eroom 0 3 := by
  have inv : ∀ y, Relation.ReflTransGen Eroom 0 y → y = 0 ∨ y = 1 := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hst ih =>
      rcases ih with rfl | rfl <;> rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all
  intro h; rcases inv 3 h with h3 | h3 <;> exact absurd h3 (by decide)

/-- **Zoom can invent passage.** -/
theorem zoom_spurious_path :
    Relation.ReflTransGen (zoomRel Eroom fRoom) (fRoom 0) (fRoom 3) ∧
    ¬ Relation.ReflTransGen Eroom 0 3 := by
  refine ⟨?_, room_unreachable⟩
  refine Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single ⟨0, 1, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    ⟨2, 3, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- With a shared intermediary inside the room (sink ⇄ air ⇄ ceiling) the fibre is internally
connected, so the same zoom is exact for reachability. -/
def EroomAir (a b : Fin 5) : Prop :=
  Eroom a b ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4)
def fRoomAir (a : Fin 5) : Fin 5 := if a = 2 ∨ a = 4 then 1 else a

theorem roomAir_fibres_connected :
    ∀ u v, fRoomAir u = fRoomAir v → Relation.ReflTransGen EroomAir u v := by
  have s14 : Relation.ReflTransGen EroomAir 1 4 := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have s41 : Relation.ReflTransGen EroomAir 4 1 := .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have s42 : Relation.ReflTransGen EroomAir 4 2 :=
    .single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have s24 : Relation.ReflTransGen EroomAir 2 4 :=
    .single (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  intro u v h
  fin_cases u <;> fin_cases v <;> simp [fRoomAir] at h <;>
    first
    | exact Relation.ReflTransGen.refl
    | exact s14 | exact s41 | exact s42 | exact s24
    | exact s14.trans s42 | exact s24.trans s41

theorem roomAir_exact_reach : Relation.ReflTransGen EroomAir 0 3 :=
  zoom_exact EroomAir fRoomAir roomAir_fibres_connected
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.single
      ⟨0, 1, rfl, rfl, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩) ⟨2, 3, rfl, rfl, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩)

end Zoom

/-! ## One-shot views and bounded reachability -/

/-- **A view sufficient now need not stay sufficient after an update.**  `α6` identifies
situations 1 and 2.  On the current family `[1, 3]` the question factors through `α6`; after
evidence removes situation 1 and admits situation 2, the view gives the wrong verdict, because
`q6` does not factor through `α6` on all situations. -/
def q6 : Fin 4 → Bool := fun w => w == 1 || w == 3
def α6 : Fin 4 → Fin 4 := fun w => if w = 2 then 1 else w

theorem one_shot_not_update_stable :
    eval [1, 3] q6 = .determined true ∧
    (∃ l, eval [2, 3] q6 = .underdetermined l) ∧
    ([1, 3].map α6 = [2, 3].map α6) ∧
    ¬ ∃ q' : Fin 4 → Bool, ∀ w, q6 w = q' (α6 w) := by
  refine ⟨by decide, by rw [eval_underdetermined_iff]; decide, by decide, ?_⟩
  rintro ⟨q', h⟩
  have h1 := h 1; have h2 := h 2
  simp only [q6, α6] at h1 h2
  have : q' 1 = true := by simpa using h1.symm
  have : q' 1 = false := by simpa using h2.symm
  simp_all

/-- Bounded reachability on `Fin 5` (Boolean, decidable). -/
def reachB (E : Fin 5 → Fin 5 → Bool) : ℕ → Fin 5 → Fin 5 → Bool
  | 0, a, b => a == b
  | k + 1, a, b => reachB E k a b || (List.finRange 5).any (fun c => reachB E k a c && E c b)

def EairB (a b : Fin 5) : Bool :=
  (a == 0 && b == 1) || (a == 2 && b == 3) || (a == 1 && b == 4) || (a == 4 && b == 1) ||
  (a == 4 && b == 2) || (a == 2 && b == 4)
def fAir (a : Fin 5) : Fin 5 := if a = 2 ∨ a = 4 then 1 else a
def zoomAirB (u v : Fin 5) : Bool :=
  (List.finRange 5).any fun a => (List.finRange 5).any fun b => fAir a == u && fAir b == v && EairB a b

/-- **Zoom shortens walks.**  Even when fibres are internally connected — so `zoom_exact` makes
*unbounded* reachability exact — the zoom reports reach within 2 where the original needs 4.
Bounded questions need distance-labelled summaries. -/
theorem zoom_bounded_false_path :
    reachB zoomAirB 2 (fAir 0) (fAir 3) = true ∧ reachB EairB 2 0 3 = false ∧
    reachB EairB 4 0 3 = true := by decide

/-! ## Hub (star) coupling -/

section Hub
variable {C : Type} (c : C → C → Bool)

/-- Joint admissibility for a hub value `h` and one value per leaf. -/
def HubJoint (h : C) (leaves : List (List C)) (ls : List C) : Prop :=
  List.Forall₂ (fun l L => l ∈ L ∧ c h l = true) ls leaves

/-- A hub value is possible iff every leaf has a compatible value. -/
def hubPossible (hubs : List C) (leaves : List (List C)) : List C :=
  hubs.filter (fun h => leaves.all (fun L => L.any (c h)))

theorem all_any_iff (h : C) : ∀ leaves : List (List C),
    leaves.all (fun L => L.any (c h)) = true ↔ ∃ ls, HubJoint c h leaves ls
  | [] => by simp [HubJoint]
  | L :: Ls => by
    simp only [List.all_cons, Bool.and_eq_true, List.any_eq_true, all_any_iff h Ls, HubJoint]
    constructor
    · rintro ⟨⟨l, hl, hc⟩, ls, hls⟩; exact ⟨l :: ls, List.Forall₂.cons ⟨hl, hc⟩ hls⟩
    · rintro ⟨ls, hls⟩
      cases hls with
      | cons h1 h2 => exact ⟨⟨_, h1.1, h1.2⟩, _, h2⟩

/-- **Hub exactness.** -/
theorem mem_hubPossible (hubs : List C) (leaves : List (List C)) (h : C) :
    h ∈ hubPossible c hubs leaves ↔ h ∈ hubs ∧ ∃ ls, HubJoint c h leaves ls := by
  simp only [hubPossible, List.mem_filter]
  rw [all_any_iff]

/-- Global consistency of the star is nonemptiness of `hubPossible`. -/
theorem star_consistent_iff (hubs : List C) (leaves : List (List C)) :
    hubPossible c hubs leaves ≠ [] ↔ ∃ h ∈ hubs, ∃ ls, HubJoint c h leaves ls := by
  constructor
  · intro hne
    obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨h, ((mem_hubPossible c _ _ h).mp hh).1, ((mem_hubPossible c _ _ h).mp hh).2⟩
  · rintro ⟨h, hh, ls, hls⟩ e
    have := (mem_hubPossible c hubs leaves h).mpr ⟨hh, ls, hls⟩
    rw [e] at this; simp at this

/-- Cost model of `hubPossible`: compatibility tests ≤ |hubs| · Σ |leaf lists|. -/
def hubCost (hubs : List C) (leaves : List (List C)) : ℕ :=
  hubs.length * (leaves.map List.length).sum

end Hub

/-! ## Observational non-identifiability -/

/-- If two situations agree on every observation but disagree on a proposition, no function of
the observations computes the proposition on both.  (This is not an undecidability theorem.) -/
theorem nonidentifiable {W O : Type} (obs : W → O) (p : W → Bool) {w₁ w₂ : W}
    (hobs : obs w₁ = obs w₂) (hp : p w₁ ≠ p w₂) :
    ¬ ∃ f : O → Bool, f (obs w₁) = p w₁ ∧ f (obs w₂) = p w₂ := by
  rintro ⟨f, h1, h2⟩
  rw [hobs] at h1
  exact hp (h1.symm.trans h2)

end Cascade.Abstraction
