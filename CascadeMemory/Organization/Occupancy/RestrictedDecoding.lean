import CascadeMemory.Organization.Occupancy.DatedLogs
import CascadeMemory.Organization.Occupancy.Replacement
import CascadeMemory.Organization.Occupancy.DateAndTimeCorrections
import Cascade.Observation

/-!
# Logs with few admitted dates, observers who see part of the world, and eviction

* For one replacement with distinct occupants, two act times have the same target at every admitted date iff
  no admitted date separates them; only equal act times have the same target iff the admitted dates meet every
  interval `(t, t']`, `t < t'` (`sameTarget_repl_iff`, `sameTarget_repl_eq_iff`), as they do when every date
  is admitted.
* A decoder that sees only `o w` recovers the targets iff `o` resolves each target and the record recovers
  them for a decoder that sees `w` (`exists_dec_observed_iff`, for a nonempty type of constituents).
* Evicting replacements later than `t` leave the occupancy at `t` alone (`foldl_evictHist_of_later`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.DatedLogs

open DatedResolution
open Cascade.Observation (Resolves)

section Dates

variable {T K : Type} [LinearOrder T]

theorem sameTarget_repl_iff (a b : K) (hab : a ≠ b) (D : Set T) (t t' : T) :
    SameTarget D (replHist a b) ((), t) ((), t') ↔ Disjoint D (Set.Ioc (min t t') (max t t')) := by
  simp only [SameTarget, target, replHist, Attribution.repl_time_eq_iff a b hab, Set.disjoint_left]

theorem sameTarget_repl_eq_iff (a b : K) (hab : a ≠ b) (D : Set T) :
    (∀ t t', SameTarget D (replHist a b) ((), t) ((), t') ↔ t = t') ↔
      ∀ t t', t < t' → (D ∩ Set.Ioc t t').Nonempty := by
  simp only [sameTarget_repl_iff a b hab, ← Set.not_disjoint_iff_nonempty_inter]
  refine ⟨fun h t t' hlt hd => hlt.ne ((h t t').1 ?_), fun h t t' => ⟨fun hd => ?_, ?_⟩⟩
  · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · by_contra hne
    exact h _ _ (min_lt_max.2 hne) hd
  · rintro rfl
    simp

end Dates

theorem exists_dec_observed_iff {W T R K O ι M : Type} [Nonempty K] (U : Set W) (h : W → T → R → K)
    (L : ι → R × T) (o : W → O) (enc : ι → M) :
    (∃ dec : M → O → K, ∀ i, ∀ w ∈ U, dec (enc i) (o w) = target h (L i) w) ↔
      (∀ i, Resolves U o (target h (L i))) ∧ Recovers U h L enc := by
  constructor
  · rintro ⟨dec, hd⟩
    exact ⟨fun i w hw w' hw' e => by rw [← hd i w hw, ← hd i w' hw', e], fun m w => dec m (o w), hd⟩
  · rintro ⟨ho, hr⟩
    have : Resolves {p : ι × W | p.2 ∈ U} (fun p => (enc p.1, o p.2)) fun p => target h (L p.1) p.2 := by
      rintro ⟨i, w⟩ hw ⟨j, w'⟩ hw' e
      obtain ⟨e, e'⟩ := Prod.mk.inj e
      exact (recovers_kernel U h L enc hr i j e w hw).trans (ho j w hw w' hw' e')
    obtain ⟨g, hg⟩ := Cascade.Observation.resolves_iff_factor.1 this
    exact ⟨fun m x => g (m, x), fun i w hw => (hg (i, w) hw).symm⟩

section Eviction

variable {W T R K : Type} [LinearOrder T] [DecidableEq R] [DecidableEq K]

/-- An evicting replacement: from time `s` on, `k` fills `r` and every other role that held `k` is empty
(`none`).  Earlier times are untouched. -/
def evictHist (h : W → T → R → Option K) (r : R) (k : K) (s : T) : W → T → R → Option K :=
  fun w t => if s ≤ t then Replacement.Evicting.evictOcc (h w t) r k else h w t

theorem foldl_evictHist_of_later (t : T) (evs : List (R × K × T)) (hevs : ∀ e ∈ evs, t < e.2.2)
    (h : W → T → R → Option K) (w : W) :
    evs.foldl (fun h e => evictHist h e.1 e.2.1 e.2.2) h w t = h w t := by
  induction evs generalizing h with
  | nil => rfl
  | cons e evs ih =>
    rw [List.foldl_cons, ih (fun e he => hevs e (List.mem_cons_of_mem _ he))]
    simp [evictHist, hevs e List.mem_cons_self]

end Eviction

end Cascade.Organization.Occupancy.DatedLogs
