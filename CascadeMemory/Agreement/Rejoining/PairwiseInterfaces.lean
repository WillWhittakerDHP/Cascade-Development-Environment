import Mathlib

/-!
# Gluing readings through declared interfaces

Readings `v i` are compared through interfaces: `a` joins the readings `src a` and `tgt a` by maps `p a` and `q a`
that agree on the admissible conditions.  For a nonempty family of readings, every locally attainable family whose
images agree at each interface is realized iff two conditions hold (`glue_iff_carrier_and_free`).  The carrier
condition, in the place of the join dependency, asks that each tuple of attainable readings matching at every interface
be read off one admissible condition.  The free condition asks that each reading allowed by such a family extend to a
matching tuple of allowed readings.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.PairwiseInterfaces

variable {X ι A : Type} {L : ι → Type} {M : A → Type} {src tgt : A → ι}

theorem glue_iff_carrier_and_free [Nonempty ι] (S : Set X) (v : ∀ i, X → L i) (p : ∀ a, L (src a) → M a)
    (q : ∀ a, L (tgt a) → M a) (hv : ∀ a, ∀ s ∈ S, p a (v _ s) = q a (v _ s)) :
    let Compatible := fun e : ∀ i, Set (L i) => (∀ i, e i ⊆ v i '' S) ∧ ∀ a, p a '' e (src a) = q a '' e (tgt a)
    let Matching := fun g : ∀ i, L i => ∀ a, p a (g (src a)) = q a (g (tgt a))
    (∀ e, Compatible e → ∃ G ⊆ S, ∀ i, v i '' G = e i) ↔
      (∀ g, (∀ i, g i ∈ v i '' S) → Matching g → ∃ s ∈ S, ∀ i, v i s = g i) ∧
        ∀ e, Compatible e → ∀ k, ∀ x ∈ e k, ∃ g, Matching g ∧ g k = x ∧ ∀ i, g i ∈ e i := by
  intro Compatible Matching
  refine ⟨fun h => ⟨fun g hg hm => ?_, fun e he k x hx => ?_⟩, fun ⟨hC, hF⟩ e he => ?_⟩
  · obtain ⟨G, hGS, hG⟩ := h (fun i => {g i}) ⟨fun i => by simpa using hg i, fun a => by simp [hm a]⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨s, hs, -⟩ := (hG i).superset rfl
    exact ⟨s, hGS hs, fun j => (hG j).subset ⟨s, hs, rfl⟩⟩
  · obtain ⟨G, hGS, hG⟩ := h e he
    obtain ⟨s, hs, rfl⟩ := (hG k).superset hx
    exact ⟨fun i => v i s, fun a => hv a s (hGS hs), rfl, fun i => (hG i).subset ⟨s, hs, rfl⟩⟩
  · refine ⟨{s ∈ S | ∀ i, v i s ∈ e i}, fun s hs => hs.1, fun k => Set.Subset.antisymm ?_ fun x hx => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hs.2 k
    · obtain ⟨g, hm, rfl, hg⟩ := hF e he k x hx
      obtain ⟨s, hs, hsg⟩ := hC g (fun i => he.1 i (hg i)) hm
      exact ⟨s, ⟨hs, fun i => hsg i ▸ hg i⟩, hsg k⟩

end Cascade.Agreement.Rejoining.PairwiseInterfaces
