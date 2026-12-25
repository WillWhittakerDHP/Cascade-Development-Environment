import CascadeMemory.DutyAssignment.Designation.Advance
import CascadeMemory.Inquiry.Menus.CoarsestPartitions
import CascadeMemory.Inquiry.Menus.SufficientPartitions

/-!
# The least information for designating a carrier in advance

A refinement of the information is judged on the successes alone, the histories in `L ∩ G`.  For finitely many
successes, each carried by some route, there is a coarsest refinement that permits a clearing designation iff any two
routes that carry a common success have, in its fibre of `info`, a route carrying all that either carries
(`exists_coarsest_clearingRefinement_iff`).  For any number of successes, each carried by some route,
there is one iff each success `x` has a route that carries every success which has the same `info` as `x` and shares
some route with it
(`exists_coarsest_clearingRefinement_iff_sharing`).
With three successes, one route carrying the first two and one the last
two, there is none (`no_coarsest_clearingRefinement`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Designation

open Inquiry.Menus

variable {H I R : Type*}

/-- `s` refines `info` on the successes and some designation that is told the block of `s` clears. -/
def ClearingRefinement (info : H → I) (duty : R → Set H) (L G : Set H) (s : Setoid ↥(L ∩ G)) : Prop :=
  s ≤ Setoid.ker (info ∘ Subtype.val) ∧
    ∃ δ, Clears (Quotient.mk s) (fun r => Subtype.val ⁻¹' duty r) Set.univ Set.univ δ

theorem clearingRefinement_iff {info : H → I} {duty : R → Set H} {L G : Set H} {s : Setoid ↥(L ∩ G)} :
    ClearingRefinement info duty L G s ↔
      SufficientPartitions.Sufficient (fun p : I × R => {h : ↥(L ∩ G) | info h = p.1 ∧ ↑h ∈ duty p.2}) s := by
  rw [ClearingRefinement, exists_clearing_designation_iff]
  constructor
  · rintro ⟨hs, h⟩ x
    obtain ⟨r, hr⟩ := h (Quotient.mk s x)
    exact ⟨(info x, r), fun y hy => ⟨(hs hy).symm, hr y ⟨trivial, trivial⟩ (Quotient.sound (s.symm hy))⟩⟩
  · refine fun h => ⟨fun x y hxy => ?_, fun i => ?_⟩
    · obtain ⟨p, hp⟩ := h x
      exact (hp (s.refl x)).1.trans (hp hxy).1.symm
    · obtain ⟨x, rfl⟩ := i.exists_rep
      obtain ⟨p, hp⟩ := h x
      exact ⟨p.2, fun y _ hy => (hp (s.symm (Quotient.exact hy))).2⟩

theorem exists_coarsest_clearingRefinement_iff_sharing {info : H → I} {duty : R → Set H} {L G : Set H}
    (hc : ∀ h ∈ L ∩ G, ∃ r, h ∈ duty r) :
    (∃ s, IsGreatest {s | ClearingRefinement info duty L G s} s) ↔
      ∀ x ∈ L ∩ G, ∃ r, ∀ y ∈ L ∩ G, info y = info x → (∃ r', x ∈ duty r' ∧ y ∈ duty r') → y ∈ duty r := by
  simp only [clearingRefinement_iff]
  refine (SufficientPartitions.exists_coarsest_iff_offers_sharing fun x => ?_).trans ?_
  · obtain ⟨r, hr⟩ := hc x x.2
    exact ⟨(info x, r), rfl, hr⟩
  constructor
  · intro h x hx
    obtain ⟨p, hp⟩ := h ⟨x, hx⟩
    exact ⟨p.2, fun y hy e ⟨r', h1, h2⟩ => (hp (a := ⟨y, hy⟩) ⟨(info x, r'), ⟨rfl, h1⟩, e, h2⟩).2⟩
  · rintro h ⟨x, hx⟩
    obtain ⟨r, hr⟩ := h x hx
    refine ⟨(info x, r), ?_⟩
    rintro y ⟨⟨i, r'⟩, ⟨rfl, h1⟩, e, h2⟩
    exact ⟨e, hr y y.2 e ⟨r', h1, h2⟩⟩

theorem exists_coarsest_clearingRefinement_iff {info : H → I} {duty : R → Set H} {L G : Set H}
    [Finite ↥(L ∩ G)] (hc : ∀ h ∈ L ∩ G, ∃ r, h ∈ duty r) :
    (∃ s, IsGreatest {s | ClearingRefinement info duty L G s} s) ↔
      ∀ r r', ∀ h ∈ L ∩ G, h ∈ duty r → h ∈ duty r' →
        ∃ r'', ∀ h' ∈ L ∩ G, info h' = info h → h' ∈ duty r ∪ duty r' → h' ∈ duty r'' := by
  simp only [clearingRefinement_iff]
  refine (SufficientPartitions.exists_coarsest_iff _ fun h => ?_).trans ?_
  · obtain ⟨r, hr⟩ := hc h h.2
    exact ⟨(info h, r), rfl, hr⟩
  constructor
  · intro h r r' x hx hr hr'
    obtain ⟨p, hp⟩ := h (info x, r) (info x, r') ⟨⟨x, hx⟩, ⟨rfl, hr⟩, rfl, hr'⟩
    exact ⟨p.2, fun y hy hi hd => (hp (a := ⟨y, hy⟩) (hd.imp (⟨hi, ·⟩) (⟨hi, ·⟩))).2⟩
  · rintro h ⟨_, r⟩ ⟨_, r'⟩ ⟨⟨x, hx⟩, ⟨rfl, hr⟩, ⟨rfl, hr'⟩⟩
    obtain ⟨r'', h''⟩ := h r r' x hx hr hr'
    refine ⟨(info x, r''), fun y hy => ?_⟩
    have hi : info y = info x := hy.elim (·.1) (·.1)
    exact ⟨hi, h'' y y.2 hi (hy.imp (·.2) (·.2))⟩

theorem no_coarsest_clearingRefinement :
    ¬ ∃ s, IsGreatest {s | ClearingRefinement (fun _ : Fin 3 => ())
      (fun r : Bool => if r then {0, 1} else {1, 2}) Set.univ Set.univ s} s := by
  rw [exists_coarsest_clearingRefinement_iff fun h _ => ?_]
  · intro h
    obtain ⟨r, hr⟩ := h true false 1 (by simp) (by simp) (by simp)
    have h0 := hr 0 (by simp) rfl (by simp)
    have h2 := hr 2 (by simp) rfl (by simp)
    cases r <;> simp at h0 h2
  · fin_cases h
    exacts [⟨true, by simp⟩, ⟨true, by simp⟩, ⟨false, by simp⟩]

end Cascade.DutyAssignment.Designation
