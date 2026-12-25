import CascadeMemory.Standin.HiddenRoutes.EdgeCap
import CascadeMemory.Standin.HiddenRoutes.ExactCapExamples

/-!
# Covers and forks as families of route questions

`k` of the sets `C j` cover iff one completion with at most `k` hidden slots answers yes to one question per point, of
length at most 2 and from one source (`exists_cover_iff`).

Under a cap on unknown edges, too, answers that are possible one by one need not be possible together, even with the cap
`ℓ` that leaves each possible answer in place (`EdgeFork.not_shared`).
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes.ExactCap

open Cascade.Standin Prep

/-! ## Set cover -/

section
variable {s m : ℕ} (C : Fin s → Finset (Fin m))

/-- The slot of a set, after the source `0`. -/
def setSlot (j : Fin s) : Fin (1 + s + m) := ⟨1 + j, by omega⟩

/-- The slot of a point, after the sets. -/
def pointSlot (x : Fin m) : Fin (1 + s + m) := ⟨1 + s + x, by omega⟩

/-- The source and the points are present, the sets of unknown existence; possible edges lead from the source to each
set and from each set to its points. -/
def coverStandin : Standin (1 + s + m) :=
  { ports := ⟨0, by omega⟩ :: (List.finRange m).map pointSlot, named := []
    presentLo := ⟨0, by omega⟩ :: (List.finRange m).map pointSlot, maybe := (List.finRange s).map setSlot
    known := [], excluded := []
    possible := (List.finRange s).flatMap fun j : Fin s =>
      ⟨0, 1 + j, .always⟩ :: ((List.finRange m).filter (· ∈ C j)).map fun x => ⟨1 + j, 1 + s + x, .always⟩ }

theorem exists_cover_iff (k : ℕ) :
    (∃ B : Finset (Fin s), B.card ≤ k ∧ ∀ x, ∃ j ∈ B, x ∈ C j) ↔
      ∃ c ∈ capped (coverStandin C) (Finset.univ.image setSlot) k,
        ∀ x, ULinkQ (1 + s + m) 2 [⟨0, by omega⟩] [pointSlot x] c.2 := by
  have hinj : Function.Injective (setSlot (s := s) (m := m)) := fun i j h => by
    simpa [setSlot, Fin.ext_iff] using h
  constructor
  · rintro ⟨B, hB, hcov⟩
    refine ⟨slotCompletion (coverStandin C) (B.toList.map setSlot),
      ⟨slotCompletion_mem _ rfl fun u hu => ?_, ?_⟩, fun x => ?_⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
    · refine (Finset.card_le_card (t := B.image setSlot) fun u hu => ?_).trans (Finset.card_image_le.trans hB)
      simp [minSlots, coverStandin, setSlot, pointSlot, Fin.ext_iff] at hu ⊢
      obtain ⟨(h | ⟨a, h⟩) | h, ⟨b, h'⟩⟩ := hu
      all_goals omega
    · obtain ⟨j, hj, hx⟩ := hcov x
      have h0 : (⟨0, by omega⟩ : Fin (1 + s + m)) ∈ (coverStandin C).upSlots := by simp [coverStandin, upSlots]
      have h1 : setSlot j ∈ (coverStandin C).upSlots := by simp [coverStandin, upSlots]
      have h2 : pointSlot x ∈ (coverStandin C).upSlots := by simp [coverStandin, upSlots]
      refine RouteSlots.lift (V := [⟨0, by omega⟩, setSlot j, pointSlot x]) ⟨_, by simp, _, by simp, _, rfl, by simp,
        by simp, .cons ⟨0, 1 + j, .always⟩ ?_ rfl rfl (.cons ⟨1 + j, 1 + s + x, .always⟩ ?_ rfl rfl (.nil _))⟩ ?_
      · refine List.mem_filter.2 ⟨?_, (edgeOK_iff _ _).2 ⟨edge_on h0 h1 rfl rfl, by simp [coverStandin]⟩⟩
        simp [coverStandin]
      · refine List.mem_filter.2 ⟨?_, (edgeOK_iff _ _).2 ⟨edge_on h1 h2 rfl rfl, by simp [coverStandin]⟩⟩
        simp [coverStandin]; exact ⟨j, ⟨x, hx, rfl⟩, rfl⟩
      · simp [minSlots, coverStandin, hj, hinj.eq_iff]
  · rintro ⟨c, ⟨hc, hk⟩, hq⟩
    refine ⟨Finset.univ.filter (setSlot · ∈ c.1), ?_, fun x => ?_⟩
    · refine le_trans ?_ hk
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card fun u hu => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
        simpa using hj
    · obtain ⟨V, -, ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩, hs⟩ := route_extract _ hc (hq x)
      have hE {e : GEdge} (he : e ∈ (coverStandin C).hiN) :
          ∃ j : Fin s, (e.src = 0 ∧ e.dst = 1 + j) ∨ ∃ x ∈ C j, e.src = 1 + j ∧ e.dst = 1 + s + x := by
        have := (List.mem_filter.1 he).1
        simp [coverStandin] at this
        obtain ⟨j, rfl | ⟨x, hx, rfl⟩⟩ := this
        exacts [⟨j, .inl ⟨rfl, rfl⟩⟩, ⟨j, .inr ⟨x, hx, rfl, rfl⟩⟩]
      obtain rfl := List.mem_singleton.1 ha
      have hz := congrArg Fin.val (List.mem_singleton.1 hz)
      simp only [pointSlot] at hz
      cases w with
      | nil => simp at h1
      | cons e he hs' hd w =>
        obtain ⟨j, ⟨h3, h4⟩ | ⟨y, -, h3, h4⟩⟩ := hE he
        swap
        · simp at hs'; omega
        cases w with
        | nil => omega
        | cons e' he' hs'' hd' w =>
          cases w with
          | cons => simp at h2
          | nil =>
            obtain ⟨j', ⟨h5, h6⟩ | ⟨y, hy, h5, h6⟩⟩ := hE he'
            · omega
            obtain rfl : y = x := Fin.ext (by omega)
            obtain rfl : j' = j := Fin.ext (by omega)
            refine ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hs _ ?_⟩, hy⟩
            simp [setSlot, Fin.ext_iff]; omega

end

namespace Examples.EdgeFork

/-- Three present slots and the possible edges `0 → 1` and `0 → 2`. -/
def p : Standin 3 :=
  { ports := [0, 1, 2], named := [], presentLo := [0, 1, 2], maybe := [], known := [],
    possible := [ge 0 1, ge 0 2], excluded := [] }

theorem not_shared :
    (∃ c ∈ edgeCapped p 1, ULinkQ 3 1 [0] [1] c.2) ∧ (∃ c ∈ edgeCapped p 1, ULinkQ 3 1 [0] [2] c.2) ∧
      ¬ ∃ c ∈ edgeCapped p 1, ULinkQ 3 1 [0] [1] c.2 ∧ ULinkQ 3 1 [0] [2] c.2 := by
  have one (e : GEdge) (he : e ∈ p.hiN) : ([0, 1, 2], [e]) ∈ edgeCapped p 1 := by
    have : e = ge 0 1 ∨ e = ge 0 2 := by simpa [p] using (List.mem_filter.1 he).1
    rcases this with rfl | rfl <;>
      exact ⟨by simp only [Standin.Γ, Set.mem_ofPred_eq]; decide, by decide⟩
  refine ⟨⟨_, one (ge 0 1) (by decide), routeB_iff.1 (by decide)⟩, ⟨_, one (ge 0 2) (by decide),
    routeB_iff.1 (by decide)⟩, ?_⟩
  rintro ⟨c, ⟨hc, hk⟩, h1, h2⟩
  have hhi := ((edges_family p c.2).1 ⟨c.1, hc⟩).2.2
  have mem (e e' : GEdge) (h : ∀ f ∈ p.hiN, f = e ∨ f = e') {T : List (Fin 3)} (hT : routeB 3 [e'] [0] T 1 = false)
      (hq : ULinkQ 3 1 [0] T c.2) : e ∈ c.2 := by
    by_contra he
    refine routeB_false_iff.1 hT (ulinkQ_mono (fun f hf => ?_) hq)
    exact List.mem_singleton.2 ((h f (hhi f hf)).resolve_left fun h' => he (h' ▸ hf))
  have hsub : ({ge 0 1, ge 0 2} : Finset GEdge) ⊆ c.2.toFinset \ p.known.toFinset := by
    have a := mem (ge 0 1) (ge 0 2) (by decide) (by decide) h1
    have b := mem (ge 0 2) (ge 0 1) (by decide) (by decide) h2
    simp [Finset.insert_subset_iff, a, b, p]
  exact absurd ((Finset.card_le_card hsub).trans hk) (by decide)

end Examples.EdgeFork

end Cascade.Standin.HiddenRoutes.ExactCap
