import CascadeMemory.Standin.HiddenRoutes.ShortestWalks
import Combined.Op

/-!
# Removing edges without changing a route answer

Removing a set `D` of edges from every completion of a consistent stand-in leaves the answer of a bounded route question
the same in each of them exactly when each simple route `W` of the upper graph has a replacement, within the bound and
avoiding all of `D`, among `W` and the known edges (`remove_iff`).  For one unknown edge, this condition fails exactly
when its presence decides the answer in some completion (`pivotal_iff`).

Routes here ignore gates (`ULinkQ`), so these results decide the answers when all edges are ungated
(`ulinkQ_iff_linkQ`).  With gates they do not: a replacement walk that ignores gates can hold in no single world, and
removing the edge then changes the answer in some world (`Ops.unionRoute_refuted`).

The replacement must avoid the whole of `D`: two edges can each be removable, and not both (`removals_not_joint`).  In a
consistent stand-in, a relevant edge may change no answer (`relevant_removable`).
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes.ExactCap

open Prep

variable {n : ℕ}

theorem VWalk.edges {es : List GEdge} {a z : Fin n} {vs : List (Fin n)} (w : VWalk n es a vs z) :
    ∃ W : List GEdge, W.length = vs.length ∧ (∀ e ∈ W, e ∈ es) ∧ VWalk n W a vs z := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, .nil a⟩
  | cons e he hs hd _ ih =>
    obtain ⟨W, hl, hW, w⟩ := ih
    exact ⟨e :: W, by simp [hl], by simpa [he] using hW, .cons e (by simp) hs hd (w.mono fun f hf => by simp [hf])⟩

end Cascade.Standin.HiddenRoutes.ExactCap

namespace Cascade.Standin.EdgeRemoval

open Cascade.Standin Prep Reduce Combined HiddenRoutes.ExactCap

variable {n ℓ : ℕ} {S T : List (Fin n)}

/-- `W` lists the edges of a route of length `1..ℓ` from `S` to `T` that meets no slot twice, except that it may end
where it starts. -/
def SimpleRoute (n ℓ : ℕ) (S T : List (Fin n)) (W : List GEdge) : Prop :=
  ∃ V, RouteSlots n ℓ S T W V ∧ V.tail.Nodup ∧ V.dropLast.Nodup ∧ W.length + 1 = V.length

theorem exists_simpleRoute {es : List GEdge} (h : ULinkQ n ℓ S T es) :
    ∃ W, SimpleRoute n ℓ S T W ∧ ∀ e ∈ W, e ∈ es := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.1 h
  obtain ⟨_, ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩, -, hs⟩ := hV.exists_simple
  obtain ⟨W, hW, hes, w⟩ := w.edges
  refine ⟨W, ⟨a :: vs, ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩, ?_, ?_, by simp [hW]⟩, hes⟩
  · exact hs.elim (·.tail) (·.1)
  · rcases hs with hs | ⟨hs, hc⟩
    · exact hs.sublist (List.dropLast_sublist _)
    · have h0 := List.ne_nil_of_length_pos h1
      rw [List.getLast?_cons_of_ne_nil h0, List.head?_cons, List.getLast?_eq_some_getLast h0, Option.some.injEq] at hc
      rw [List.dropLast_cons_of_ne_nil h0, List.nodup_cons, hc]
      rw [List.tail_cons, ← List.dropLast_append_getLast h0, List.nodup_append] at hs
      exact ⟨fun h => hs.2.2 _ h _ (by simp) rfl, hs.1⟩

theorem remove_iff {p : Standin n} (hok : p.loOK = true) (D : List GEdge) :
    (∀ c ∈ p.Γ, (ULinkQ n ℓ S T (c.2.filter (· ∉ D)) ↔ ULinkQ n ℓ S T c.2)) ↔
      ∀ W, SimpleRoute n ℓ S T W → (∀ e ∈ W, e ∈ p.hiN) → ULinkQ n ℓ S T ((p.known ++ W).filter (· ∉ D)) := by
  constructor
  · rintro h W ⟨V, hV, -⟩ hW
    obtain ⟨P, hP⟩ := (edges_family p (p.known ++ W)).2 ⟨hok, fun e he => by simp [he], fun e he =>
      (List.mem_append.1 he).elim (known_sub_hiN p hok e) (hW e)⟩
    exact (h _ hP).2 (ulinkQ_mono (fun e he => by simp [he]) (ulinkQ_iff_routeSlots.2 ⟨V, hV⟩))
  · refine fun h c hc => ⟨ulinkQ_mono fun e he => (List.mem_filter.1 he).1, fun hq => ?_⟩
    obtain ⟨-, hkn, hhi⟩ := (edges_family p c.2).1 ⟨c.1, hc⟩
    obtain ⟨W, hW, hs⟩ := exists_simpleRoute hq
    refine ulinkQ_mono (fun e he => ?_) (h W hW fun e he => hhi e (hs e he))
    simp only [List.mem_filter, List.mem_append] at he ⊢
    exact ⟨he.1.elim (hkn e) (hs e), he.2⟩

theorem pivotal_iff {p : Standin n} (hok : p.loOK = true) {e : GEdge} (he : e ∉ p.known) :
    (∃ c ∈ p.Γ, ∃ c' ∈ p.Γ, (∀ f ≠ e, f ∈ c.2 ↔ f ∈ c'.2) ∧ ULinkQ n ℓ S T c.2 ∧ ¬ ULinkQ n ℓ S T c'.2) ↔
      ∃ W, SimpleRoute n ℓ S T W ∧ (∀ f ∈ W, f ∈ p.hiN) ∧
        ¬ ULinkQ n ℓ S T ((p.known ++ W).filter (· ∉ [e])) := by
  have h := not_congr (remove_iff (S := S) (T := T) (ℓ := ℓ) hok [e])
  push Not at h
  rw [← h]
  constructor
  · rintro ⟨c, hc, c', -, hf, hq, hq'⟩
    refine ⟨c, hc, .inr ⟨fun hr => hq' (ulinkQ_mono (fun f hf' => ?_) hr), hq⟩⟩
    simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq] at hf'
    exact (hf f hf'.2).1 hf'.1
  · rintro ⟨c, hc, ⟨hr, hq⟩ | ⟨hr, hq⟩⟩
    · exact (hq (ulinkQ_mono (fun f hf => (List.mem_filter.1 hf).1) hr)).elim
    obtain ⟨hlo, hkn, hhi⟩ := (edges_family p c.2).1 ⟨c.1, hc⟩
    obtain ⟨P, hP⟩ := (edges_family p (c.2.filter (· ∉ [e]))).2 ⟨hlo, fun f hf => List.mem_filter.2 ⟨hkn f hf, by
      simpa using fun h : f = e => he (h ▸ hf)⟩, fun f hf => hhi f (List.mem_filter.1 hf).1⟩
    exact ⟨c, hc, _, hP, fun f hf => by simp [hf], hq, hr⟩

theorem removals_not_joint : ∃ es : List GEdge,
    (∀ e ∈ [ge 0 1, ge 0 2], ULinkQ 4 2 [0] [3] (es.filter (· ∉ [e]))) ∧
      ULinkQ 4 2 [0] [3] es ∧ ¬ ULinkQ 4 2 [0] [3] (es.filter (· ∉ [ge 0 1, ge 0 2])) := by
  refine ⟨[ge 0 1, ge 1 3, ge 0 2, ge 2 3], ?_⟩
  simp only [← routeB_iff]
  decide

theorem relevant_removable : ∃ p : Standin 3, p.loOK = true ∧ ge 0 1 ∈ p.relevant [0] [2] 2 ∧
    ∀ c ∈ p.Γ, ULinkQ 3 2 [0] [2] c.2 ∧ ULinkQ 3 2 [0] [2] (c.2.filter (· ∉ [ge 0 1])) := by
  refine ⟨⟨[0, 2], [], [0, 1, 2], [], [ge 0 2, ge 1 2], [ge 0 1], []⟩, by decide, by decide, fun c hc => ?_⟩
  have h : ULinkQ 3 2 [0] [2] [ge 0 2] := routeB_iff.1 (by decide)
  have hk : ge 0 2 ∈ c.2 := hc.2.2.1 _ (by simp)
  exact ⟨ulinkQ_mono (by simpa using hk) h, ulinkQ_mono (by simp [hk]; decide) h⟩

end Cascade.Standin.EdgeRemoval
