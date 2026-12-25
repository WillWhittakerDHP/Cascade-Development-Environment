import CascadeMemory.Organization.Occupancy.DatedLogs
import CascadeMemory.Organization.Occupancy.MixedWords

/-!
# Dated words: acts and corrected installation dates in one model

A world is an initial configuration with a word of dated letters; the installs of the word are its schedule and
the role repairs its acts.  Correcting the date of a replacement moves an install letter, so it changes the word.
Any dated letters can be put in chronological order with the installs of each date kept in their given order
(`exists_chronological`); that order matters, since of two installs in one role on one date the later in the word
decides the occupant.

When the word is chronological, each role repair acts on the occupant that the dated history `datedHist` puts in
its role at its date (`targetTrace_eq_datedHist`).  So a constituent recorded for a logged act is wrong in a
world iff that history puts another constituent there (`logged_target_wrong_iff`).  A role with a single install
has the single-replacement history `repl` (`datedHist_eq_repl`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.DatedLogs

open Replacement (Config)
open TargetTraces DatedResolution
open Attribution (repl)

variable {T R K V : Type} [LinearOrder T] [DecidableEq R] [DecidableEq K]

/-- The word is in order of date, and an install comes before the other letters of its date. -/
def Chronological (w : List (T × Letter R K V)) : Prop :=
  w.Pairwise fun a b => a.1 ≤ b.1 ∧ ∀ r k, b.2 = .ins r k → b.1 ≤ a.1 → ∃ r' k', a.2 = .ins r' k'

/-- The occupant of `r` at `t` in the world `(σ, w)`: the last constituent installed there by a letter dated at
most `t`, in the order of the word, and the initial occupant if there is none. -/
def datedHist : Config R K V × List (T × Letter R K V) → T → R → K :=
  fun x t => occAfter ((x.2.filter (·.1 ≤ t)).map Prod.snd) x.1.occ

omit [DecidableEq R] [DecidableEq K] in
theorem exists_chronological (w : List (T × Letter R K V)) : ∃ w', w'.Perm w ∧ Chronological w' ∧
    ∀ (d : T) (l : List (T × Letter R K V)), (∀ a ∈ l, a.1 = d ∧ ∃ r k, a.2 = .ins r k) →
      l.Sublist w → l.Sublist w' := by
  classical
  let q : T × Letter R K V → T ×ₗ Bool := fun a => toLex (a.1, !decide (∃ r k, a.2 = .ins r k))
  have ht : ∀ a b c, decide (q a ≤ q b) → decide (q b ≤ q c) → decide (q a ≤ q c) :=
    fun a b c => by simpa using le_trans
  have hl : ∀ a b, decide (q a ≤ q b) || decide (q b ≤ q a) := fun a b => by simpa using le_total _ _
  refine ⟨w.mergeSort fun a b => decide (q a ≤ q b), List.mergeSort_perm _ _, ?_, fun d l h hs =>
    List.sublist_mergeSort ht hl (List.pairwise_of_forall_mem_list fun a ha b hb => ?_) hs⟩
  swap
  · simp [q, h a ha, h b hb]
  refine (List.pairwise_mergeSort ht hl w).imp fun {a b} h => ?_
  simp only [q, decide_eq_true_eq, Prod.Lex.toLex_le_toLex] at h
  refine ⟨h.elim le_of_lt fun h => h.1.le, fun r k hb hba => ?_⟩
  simpa [hb, Bool.le_iff_imp] using (h.resolve_left (not_lt.2 hba)).2

theorem targetTrace_eq_datedHist {σ : Config R K V} {w : List (T × Letter R K V)} (hw : Chronological w)
    {i : ℕ} {t : T} {r : R} {v : V} (hi : w[i]? = some (t, .role r v)) :
    (targetTrace (w.map Prod.snd) σ)[i]? = some (some (datedHist (σ, w) t r)) := by
  rw [role_target_eq _ σ i r v (by simp [hi])]
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hi
  have hs : w = w.take i ++ (t, .role r v) :: w.drop (i + 1) := by
    rw [← he, List.cons_getElem_drop_succ, List.take_append_drop]
  rw [Chronological, hs, List.pairwise_append] at hw
  obtain ⟨-, h₂, h₁⟩ := hw
  have e₁ : (w.take i).filter (·.1 ≤ t) = w.take i :=
    List.filter_eq_self.2 fun a ha => by simpa using (h₁ a ha _ List.mem_cons_self).1
  have e₂ : r ∈ U (((w.drop (i + 1)).filter (·.1 ≤ t)).map Prod.snd) := by
    intro k hk
    obtain ⟨b, hb, hbk⟩ := List.mem_map.1 hk
    obtain ⟨hb, hbt⟩ := List.mem_filter.1 hb
    obtain ⟨_, _, h⟩ := ((List.pairwise_cons.1 h₂).1 b hb).2 r k hbk (by simpa using hbt)
    cases h
  have e₃ : datedHist (σ, w) t r = occAfter ((w.take i).map Prod.snd) σ.occ r := by
    conv_lhs => rw [datedHist, hs]
    rw [List.filter_append, e₁, List.filter_cons_of_pos (by simp), List.map_append, occAfter_append]
    exact occAfter_of_mem_U _ _ r fun k hk => e₂ k (by simpa using hk)
  rw [e₃, opHist, List.map_take]

theorem logged_target_wrong_iff {σ : Config R K V} {w : List (T × Letter R K V)} (hw : Chronological w)
    {t : T} {r : R} {v : V} (ha : (t, Letter.role r v) ∈ w) (k : K) :
    (∃ i : ℕ, w[i]? = some (t, .role r v) ∧ (targetTrace (w.map Prod.snd) σ)[i]? ≠ some (some k)) ↔
      datedHist (σ, w) t r ≠ k := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  constructor
  · rintro ⟨j, hj, h⟩
    simpa [targetTrace_eq_datedHist hw hj] using h
  · exact fun h => ⟨i, hi, by simpa [targetTrace_eq_datedHist hw hi] using h⟩

theorem datedHist_eq_repl (σ : Config R K V) {w : List (T × Letter R K V)} {d : T} {r : R} {b : K}
    (hb : (d, Letter.ins r b) ∈ w) (h : ∀ d' k, (d', Letter.ins r k) ∈ w → d' = d ∧ k = b) (t : T) :
    datedHist (σ, w) t r = repl (σ.occ r) b d t := by
  have key : ∀ (u : List (Letter R K V)) (o : R → K), Letter.ins r b ∈ u → (∀ k, Letter.ins r k ∈ u → k = b) →
      occAfter u o r = b := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro o hb h
      by_cases hu : Letter.ins r b ∈ u
      · exact ih _ hu fun k hk => h k (List.mem_cons_of_mem _ hk)
      · obtain rfl : Letter.ins r b = a := (List.mem_cons.1 hb).resolve_right hu
        have hU : r ∈ U u := fun k hk => hu (h k (List.mem_cons_of_mem _ hk) ▸ hk)
        simp [occAfter, Letter.actOcc, occAfter_of_mem_U u _ r hU]
  unfold repl datedHist
  split_ifs with ht
  · refine occAfter_of_mem_U _ _ r fun k hk => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, exists_eq_right] at hk
    obtain ⟨d', hk, hd⟩ := hk
    exact absurd ht (not_lt.2 ((h d' k hk).1 ▸ hd))
  · refine key _ _ ?_ fun k hk => ?_
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hb, by simpa using ht⟩, rfl⟩
    · obtain ⟨⟨d', _⟩, hk, rfl⟩ := List.mem_map.1 hk
      exact (h d' k (List.mem_filter.1 hk).1).2

end Cascade.Organization.Occupancy.DatedLogs
