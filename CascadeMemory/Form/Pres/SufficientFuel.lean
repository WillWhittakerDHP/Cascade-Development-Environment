import Form.Ops
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Enough fuel and budget for the alternatives

Resolving an attachment to a closed whole moves it to a declared part, one step further down a containment that ends.
So for a well-declared presentation the splitting ends, and `askAlts` refuses no question once its fuel and budget are
large enough (`exists_fuel_budget`).  It then determines an answer exactly when the presentation has a completion and
all its completions give that answer, unless it reports the question or one of the alternatives as unsupported
(`exists_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P Q : Pres} {S T : List ℕ} {ℓ : ℕ}

theorem length_ups_le (P : Pres) (o : ℕ) : (P.ups o).length ≤ P.refs.length + 1 := by
  suffices ∀ k o, (P.upsF k o).length ≤ k + 1 from this _ _
  intro k
  induction k with
  | zero => simp [upsF]
  | succ k ih =>
    intro o
    cases h : P.parentOf o with
    | none => simp [upsF, h]
    | some w => simpa [upsF, h] using ih w

theorem length_ups_child (ht : P.term = true) {c w : ℕ} (hc : c ∈ P.children w) :
    (P.ups c).length = (P.ups w).length + 1 := by
  obtain ⟨hc, hw⟩ := mem_children.1 hc
  have hcc := List.all_eq_true.1 ht c hc
  unfold ups
  obtain ⟨k, hk⟩ : ∃ k, P.refs.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_mem hc)).symm⟩
  rw [hk] at hcc ⊢
  simp only [termB, hw] at hcc
  rw [P.upsF_stable k w hcc (k + 1) (by omega)]
  simp [upsF, hw]

/-- When the containment ends, an upper bound on the number of steps down it that the known connections can still take.
-/
def slack (P : Pres) : ℕ :=
  (P.known.map fun e => (P.refs.length + 1 - (P.ups e.1).length) + (P.refs.length + 1 - (P.ups e.2).length)).sum

theorem slack_lt (ht : P.term = true) {L : List Pres} (h : P.splitStep = some L) : ∀ Q ∈ L, slack Q < slack P := by
  have key {c w : ℕ} (hc : c ∈ P.children w) :
      P.refs.length + 1 - (P.ups c).length < P.refs.length + 1 - (P.ups w).length := by
    have := length_ups_child ht hc
    have := length_ups_le P c
    omega
  have sum {Q : Pres} {e e' : Edge} (he : e ∈ P.known) (hQ : SameFrame P Q) (hk : Q.known = P.known.erase e ++ [e'])
      (hlt : (P.refs.length + 1 - (P.ups e'.1).length) + (P.refs.length + 1 - (P.ups e'.2).length) <
        (P.refs.length + 1 - (P.ups e.1).length) + (P.refs.length + 1 - (P.ups e.2).length)) : slack Q < slack P := by
    simp only [slack, hQ.refs, hQ.tree.ups, hk, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_singleton]
    rw [← List.sum_map_erase _ he, add_comm]
    exact Nat.add_lt_add_right hlt _
  unfold splitStep at h
  intro Q hQ
  split at h
  · next e he =>
    cases h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hQ
    exact sum (e' := (e.1, c)) (List.mem_of_find?_eq_some he) (frame_attach ..) rfl (Nat.add_lt_add_left (key hc) _)
  · split at h
    · next e he =>
      cases h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hQ
      exact sum (e' := (c, e.2)) (List.mem_of_find?_eq_some he) (frame_attachS ..) rfl (Nat.add_lt_add_right (key hc) _)
    · cases h

theorem term_frame (h : SameFrame P Q) : Q.term = P.term := by
  have hb : ∀ k o, Q.termB k o = P.termB k o := fun k => by
    induction k with
    | zero => simp [termB, parentOf, h.parent]
    | succ k ih => simp [termB, parentOf, h.parent, ih]
  simp [term, hb, h.refs]

theorem exists_budget (S T : List ℕ) (ℓ : ℕ) (P : Pres) (ht : P.term = true) :
    ∃ B, ∀ k > slack P, ∀ b, ∃ t, walkB S T ℓ k (b + B) P = some (t, b) := by
  induction hm : slack P using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  subst hm
  cases hL : P.splitStep with
  | none => exact ⟨1, fun k _ b => ⟨tallyOf (P.ask S T ℓ), by cases k <;> simp only [walkB, hL]⟩⟩
  | some L =>
    have hlt := slack_lt ht hL
    choose! B hB using fun Q (hQ : Q ∈ L) => ih _ (hlt Q hQ) Q ((term_frame (splitStep_frame hL Q hQ)).trans ht) rfl
    refine ⟨(L.map B).sum + 1, fun k hk b => ?_⟩
    have fold (k : ℕ) (hk : ∀ Q ∈ L, slack Q < k) : ∀ M ⊆ L, ∀ t₀, ∃ t,
        M.foldl (stepW (walkB S T ℓ k)) (some (t₀, b + (M.map B).sum)) = some (t, b) := by
      intro M
      induction M with
      | nil => exact fun _ t₀ => ⟨t₀, rfl⟩
      | cons Q M ihM =>
        intro hM t₀
        obtain ⟨t, h⟩ := hB Q (hM List.mem_cons_self) k (hk Q (hM List.mem_cons_self)) (b + (M.map B).sum)
        obtain ⟨t', h'⟩ := ihM (fun _ h => hM (List.mem_cons_of_mem _ h)) (t₀.join t)
        refine ⟨t', ?_⟩
        rw [List.foldl_cons, List.map_cons, List.sum_cons, add_comm (B Q), ← add_assoc, stepW, h]
        exact h'
    obtain _ | k := k
    · exact absurd hk (Nat.not_lt_zero _)
    · obtain ⟨t, h⟩ := fold k (fun Q hQ => (hlt Q hQ).trans_le (Nat.le_of_lt_succ hk)) L
        (List.Subset.refl _) Tally.empty
      exact ⟨t, by rw [← add_assoc]; simpa only [walkB, hL] using h⟩

theorem exists_fuel_budget (hw : P.wellDeclared = true) (S T : List ℕ) (ℓ : ℕ) :
    ∃ k₀ b₀, ∀ k ≥ k₀, ∀ b ≥ b₀, ∀ c, P.askAlts k b S T ℓ ≠ .refused c := by
  obtain ⟨B, hB⟩ := exists_budget S T ℓ P (P.wellDeclared_term hw)
  refine ⟨slack P + 1, B, fun k hk b hb c h => ?_⟩
  obtain ⟨t, ht⟩ := hB k hk (b - B)
  rw [Nat.sub_add_cancel hb] at ht
  have := (askAlts_core h (by simp)).2
  rw [askAltsCore, ht] at this
  exact Tally.toOut_ne_refused _ _ this

theorem exists_determined_iff (hw : P.wellDeclared = true) (S T : List ℕ) (ℓ : ℕ) :
    ∃ k₀ b₀, ∀ k ≥ k₀, ∀ b ≥ b₀, (∀ why, P.askAlts k b S T ℓ ≠ .unsupported why) → ∀ v : Bool,
      (P.askAlts k b S T ℓ = .determined v ↔
        (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → (P.Ans G S T ℓ ↔ v = true)) := by
  obtain ⟨k₀, b₀, h⟩ := exists_fuel_budget hw S T ℓ
  refine ⟨k₀, b₀, fun k hk b hb hs v => ⟨askAlts_determined, fun ⟨⟨G, hG⟩, hv⟩ => ?_⟩⟩
  cases ho : P.askAlts k b S T ℓ with
  | refused c => exact (h k hk b hb c ho).elim
  | unsupported why => exact (hs why ho).elim
  | noAdmissible => exact (askAlts_noAdmissible ho ⟨G, hG⟩).elim
  | underdetermined =>
    obtain ⟨⟨G₁, h₁, ha⟩, G₂, h₂, hn⟩ := askAlts_underdetermined ho
    exact (hn ((hv G₂ h₂).2 ((hv G₁ h₁).1 ha))).elim
  | determined u =>
    have := ((askAlts_determined ho).2 G hG).symm.trans (hv G hG)
    exact congrArg _ (Bool.eq_iff_iff.2 this)

end Cascade.Form.Pres
