import CascadeMemory.Inquiry.Schema.Residual

/-!
# Completing, needed and contributing for schemas that are not maps

Beside what `s` already tells, a schema `P` is read as the schema `beside s P` of pairs.  It is completing when
`Rel.AllResolve` holds of `beside s P`, a condition on each cell of `s` (`allResolve_beside_iff_cells`), and needed
(`RNeeded`) when moreover `s` alone does not resolve the question.  For maps this is `Needed` (`rneeded_graph_iff`),
and for total `P`, with some outcome, it is to be needed through every selection (`rneeded_iff_selections`).  With `s`
constant, and some outcome feasible unless there are no situations, needed is resolving and reducing on a nonempty
family (`rneeded_iff`).

Contributing has three readings.

* Some outcome is possible in one member of a confused pair and not in the other (`RContributes`), exactly when the
  schema splits the question on some subfamily where `s` is constant (`rcontributes_iff_someSplit`).
* Every selection contributes.  This implies the first when there is some outcome (`rcontributes_of_selections`).
* Some confused pair has no outcome in common, exactly when the schema is needed on some subfamily
  (`separates_iff_rneeded`).  For a total schema this implies the second (`selections_of_separates`).

Neither implication reverses.  Two situations that predict the outcomes `0, 1` and `1, 2` satisfy the first reading
only (`contributes_not_needed`), and three situations that each predict the two outcomes other than their own satisfy
the second and not the third (`selections_not_separate`).

With `s` the truth of a formula `φ`, completing asks that the inputs conditioned on `φ` and on its negation both
resolve, contributing that the schema contributes on one of them, and needed that both resolve and one still has two
possible answers (`beside_formula_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Bridge.Residual

open Cascade.Observation (Resolves)
open Cascade.Family.Expansion.Refinement (Confused)
open Cascade.Inquiry.Schema.OutcomeCells (cell)

variable {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {P : M → C → Prop}

/-- The schema that reports the value of `s` with an outcome of `P`. -/
def beside (s : M → B) (P : M → C → Prop) (m : M) (bc : B × C) : Prop := s m = bc.1 ∧ P m bc.2

/-- `s` does not resolve `q`, and with the schema `P` beside it every outcome does. -/
def RNeeded (Γ : Set M) (s : M → B) (q : M → A) (P : M → C → Prop) : Prop :=
  ¬ Resolves Γ s q ∧ Rel.AllResolve (· ∈ Γ) (beside s P) q

theorem allResolve_beside_iff_confused :
    Rel.AllResolve (· ∈ Γ) (beside s P) q ↔ ∀ x y, Confused Γ s q x y → ∀ c, P x c → ¬ P y c := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩ c hc hc'
    exact hq (h (s y, c) _ _ ⟨x, hx, rfl, hs, hc⟩ ⟨y, hy, rfl, rfl, hc'⟩)
  · rintro h ⟨b, c⟩ _ _ ⟨x, hx, rfl, hs, hc⟩ ⟨y, hy, rfl, hs', hc'⟩
    exact by_contra fun hq => h x y ⟨hx, hy, hs.trans hs'.symm, hq⟩ c hc hc'

theorem allResolve_beside_iff_cells :
    Rel.AllResolve (· ∈ Γ) (beside s P) q ↔ ∀ b, Rel.AllResolve (· ∈ cell Γ s b) P q := by
  constructor
  · rintro h b c _ _ ⟨x, hx, rfl, hc⟩ ⟨y, hy, rfl, hc'⟩
    exact h (b, c) _ _ ⟨x, hx.1, rfl, hx.2, hc⟩ ⟨y, hy.1, rfl, hy.2, hc'⟩
  · rintro h ⟨b, c⟩ _ _ ⟨x, hx, rfl, hs, hc⟩ ⟨y, hy, rfl, hs', hc'⟩
    exact h b c _ _ ⟨x, ⟨hx, hs⟩, rfl, hc⟩ ⟨y, ⟨hy, hs'⟩, rfl, hc'⟩

theorem rneeded_graph_iff {o : M → C} : RNeeded Γ s q (graph o) ↔ Needed Γ s q o :=
  and_congr_right fun _ => allResolve_beside_iff_cells.trans resolves_pair_iff_allResolve_cells.symm

theorem rneeded_iff_selections [Nonempty C] (ht : ∀ m ∈ Γ, ∃ c, P m c) :
    RNeeded Γ s q P ↔ ∀ o, Rel.Selection (· ∈ Γ) P o → Needed Γ s q o := by
  classical
  constructor
  · rintro ⟨h, hr⟩ o ho
    exact ⟨h, fun x hx y hy he => hr (s y, o y) _ _ ⟨x, hx, rfl, congrArg Prod.fst he,
        congrArg Prod.snd he ▸ ho x hx (ht x hx)⟩
      ⟨y, hy, rfl, rfl, ho y hy (ht y hy)⟩⟩
  · intro h
    choose! o ho using ht
    refine ⟨(h o fun m hm _ => ho m hm).1, ?_⟩
    rintro ⟨b, c⟩ _ _ ⟨x, hx, rfl, hs, hc⟩ ⟨y, hy, rfl, hs', hc'⟩
    refine (h (fun m => if m = x ∨ m = y then c else o m) fun m hm _ => ?_).2 x hx y hy (by simp [hs.trans hs'.symm])
    dsimp only
    split_ifs with e
    · rcases e with rfl | rfl <;> assumption
    · exact ho m hm

theorem rneeded_iff (hs : Resolves Γ (fun _ => ()) s) (hf : Γ.Nonempty → ∃ c, Rel.Feasible (· ∈ Γ) P c) :
    RNeeded Γ s q P ↔ Rel.AllResolve (· ∈ Γ) P q ∧ Rel.AllReduce (· ∈ Γ) P q ∧ Γ.Nonempty := by
  have e : Rel.AllResolve (· ∈ Γ) (beside s P) q ↔ Rel.AllResolve (· ∈ Γ) P q := by
    constructor
    · rintro h c _ _ ⟨x, hx, rfl, hc⟩ ⟨y, hy, rfl, hc'⟩
      exact h (s y, c) _ _ ⟨x, hx, rfl, hs x hx y hy rfl, hc⟩ ⟨y, hy, rfl, rfl, hc'⟩
    · rintro h ⟨b, c⟩ _ _ ⟨x, hx, rfl, _, hc⟩ ⟨y, hy, rfl, _, hc'⟩
      exact h c _ _ ⟨x, hx, rfl, hc⟩ ⟨y, hy, rfl, hc'⟩
  rw [RNeeded, e, not_resolves_const_iff hs]
  constructor
  · rintro ⟨⟨a, a', ha, ha', hne⟩, hr⟩
    exact ⟨hr, Rel.allReduce_of_allResolve hr ha ha' hne, ha.imp fun _ => And.left⟩
  · rintro ⟨hr, hred, hn⟩
    exact ⟨Rel.two_answers_of_allReduce hred (hf hn), hr⟩

theorem rcontributes_iff_someSplit :
    RContributes Γ s q P ↔ ∃ Δ ⊆ Γ, Resolves Δ (fun _ => ()) s ∧ Rel.SomeSplit (· ∈ Δ) P q := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, c, hc, hc'⟩
    refine ⟨{x, y}, Set.pair_subset hx hy, by simp [Resolves, hs], c, ⟨x, by simp, hc⟩, q y, ⟨y, by simp, rfl⟩, ?_⟩
    rintro ⟨z, rfl | rfl, e, hz⟩
    exacts [hq e, hc' hz]
  · rintro ⟨Δ, hΔ, hs, h⟩
    obtain ⟨x, y, ⟨hx, hy, h1⟩, h2⟩ := rcontributes_of_someSplit hs h
    exact ⟨x, y, ⟨hΔ hx, hΔ hy, h1⟩, h2⟩

theorem separates_iff_rneeded :
    (∃ x y, Confused Γ s q x y ∧ ∀ c, P x c → ¬ P y c) ↔ ∃ Δ ⊆ Γ, RNeeded Δ s q P := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, h⟩
    refine ⟨{x, y}, Set.pair_subset hx hy, fun hr => hq (hr x (by simp) y (by simp) hs), ?_⟩
    rw [allResolve_beside_iff_confused]
    rintro _ _ ⟨rfl | rfl, rfl | rfl, _, hne⟩ c hc hc'
    exacts [hne rfl, h c hc hc', h c hc' hc, hne rfl]
  · rintro ⟨Δ, hΔ, h, hr⟩
    simp only [Resolves, not_forall] at h
    obtain ⟨x, hx, y, hy, hs, hq⟩ := h
    exact ⟨x, y, ⟨hΔ hx, hΔ hy, hs, hq⟩, allResolve_beside_iff_confused.1 hr x y ⟨hx, hy, hs, hq⟩⟩

theorem rcontributes_of_selections [Nonempty C] (h : ∀ o, Rel.Selection (· ∈ Γ) P o → Contributes Γ s q o) :
    RContributes Γ s q P := by
  obtain ⟨x, y, hc, hne⟩ := h (fun m => Classical.epsilon (P m)) fun _ _ => Classical.epsilon_spec
  by_contra hn
  refine hne (congrArg Classical.epsilon (funext fun c => propext ⟨fun hx => ?_, fun hy => ?_⟩))
  · exact by_contra fun hy => hn ⟨x, y, hc, c, hx, hy⟩
  · exact by_contra fun hx => hn ⟨y, x, ⟨hc.2.1, hc.1, hc.2.2.1.symm, hc.2.2.2.symm⟩, c, hy, hx⟩

theorem selections_of_separates (ht : ∀ m ∈ Γ, ∃ c, P m c) (h : ∃ x y, Confused Γ s q x y ∧ ∀ c, P x c → ¬ P y c)
    {o : M → C} (ho : Rel.Selection (· ∈ Γ) P o) : Contributes Γ s q o := by
  obtain ⟨x, y, hc, hn⟩ := h
  exact ⟨x, y, hc, fun e => hn _ (ho x hc.1 (ht x hc.1)) (e ▸ ho y hc.2.1 (ht y hc.2.1))⟩

theorem contributes_not_needed :
    let P : Bool → Fin 3 → Prop := fun m c => c ≠ if m then 0 else 2
    RContributes Set.univ (fun _ => ()) id P ∧ (¬ ∃ Δ ⊆ Set.univ, RNeeded Δ (fun _ => ()) id P) ∧
      Rel.Selection (· ∈ Set.univ) P (fun _ => 1) ∧
        ¬ Contributes Set.univ (fun _ => ()) id (fun _ : Bool => (1 : Fin 3)) := by
  intro P
  rw [← separates_iff_rneeded]
  exact ⟨⟨false, true, by simp [Confused], 0, by decide⟩, fun ⟨x, y, _, h⟩ =>
    h 1 (by cases x <;> decide) (by cases y <;> decide), fun m _ _ => by cases m <;> decide, fun ⟨_, _, _, h⟩ => h rfl⟩

theorem selections_not_separate :
    let P : Fin 3 → Fin 3 → Prop := fun m c => c ≠ m
    (∀ o, Rel.Selection (· ∈ Set.univ) P o → Contributes Set.univ (fun _ => ()) id o) ∧
      ¬ ∃ x y, Confused Set.univ (fun _ => ()) id x y ∧ ∀ c, P x c → ¬ P y c := by
  refine ⟨fun o ho => ?_, by rintro ⟨x, y, -, h⟩; revert x y; decide⟩
  have hs : ∀ m, o m ≠ m := fun m => ho m trivial ⟨m + 1, by revert m; decide⟩
  by_contra h
  have e : ∀ x y, o x = o y := fun x y => by_contra fun hn =>
        h ⟨x, y, ⟨trivial, trivial, rfl, fun e => hn (congrArg o e)⟩, hn⟩
  exact hs (o 0) (e _ _)

open Cascade _root_.Inquiry in
theorem beside_formula_iff (I : Input) (φ : Fml) (q : Question) (m : Obs) :
    let Γ := {W | Admissible I W}
    let s := fun W => fsem I W I.laws [] φ
    let resolve := ∀ ψ ∈ [φ, .not φ], ∀ o a a', Field (cond I ψ) q m a o → Field (cond I ψ) q m a' o → a = a'
    (Rel.AllResolve (· ∈ Γ) (beside s (m.Predicts I)) (answerOf I q) ↔ resolve) ∧
    (RContributes Γ s (answerOf I q) (m.Predicts I) ↔
      ∃ ψ ∈ [φ, .not φ], RContributes {W | Admissible (cond I ψ) W} (fun _ => ()) (answerOf I q) (m.Predicts I)) ∧
    (RNeeded Γ s (answerOf I q) (m.Predicts I) ↔
      resolve ∧ ∃ ψ ∈ [φ, .not φ], ∃ a a', PossibleAns (cond I ψ) q a ∧ PossibleAns (cond I ψ) q a' ∧ a ≠ a') := by
  intro Γ s resolve
  have hc : ∀ W W', s W = s W' ↔ ∃ ψ ∈ [φ, .not φ], fsem I W I.laws [] ψ ∧ fsem I W' I.laws [] ψ := fun W W' => by
    simp only [s, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, fsem, eq_iff_iff]
    tauto
  have hr : Rel.AllResolve (· ∈ Γ) (beside s (m.Predicts I)) (answerOf I q) ↔ resolve := by
    simp only [allResolve_beside_iff_confused, resolve, field_cond_iff]
    constructor
    · rintro h ψ hψ o _ _ ⟨W, ⟨hW, h1⟩, rfl, hp⟩ ⟨W', ⟨hW', h2⟩, rfl, hp'⟩
      exact by_contra fun hq => h W W' ⟨hW, hW', (hc _ _).2 ⟨ψ, hψ, h1, h2⟩, hq⟩ o hp hp'
    · rintro h W W' ⟨hW, hW', hs, hq⟩ o hp hp'
      obtain ⟨ψ, hψ, h1, h2⟩ := (hc _ _).1 hs
      exact hq (h ψ hψ o _ _ ⟨W, ⟨hW, h1⟩, rfl, hp⟩ ⟨W', ⟨hW', h2⟩, rfl, hp'⟩)
  refine ⟨hr, ?_, ?_⟩
  · simp only [RContributes, Confused, Set.mem_ofPred_eq, admissible_cond_iff, Γ]
    constructor
    · rintro ⟨W, W', ⟨hW, hW', hs, hq⟩, h⟩
      obtain ⟨ψ, hψ, h1, h2⟩ := (hc _ _).1 hs
      exact ⟨ψ, hψ, W, W', ⟨⟨hW, h1⟩, ⟨hW', h2⟩, trivial, hq⟩, h⟩
    · rintro ⟨ψ, hψ, W, W', ⟨⟨hW, h1⟩, ⟨hW', h2⟩, _, hq⟩, h⟩
      exact ⟨W, W', ⟨hW, hW', (hc _ _).2 ⟨ψ, hψ, h1, h2⟩, hq⟩, h⟩
  · rw [RNeeded, hr, and_comm]
    refine and_congr_right fun _ => ?_
    simp only [Resolves, not_forall, possibleAns_cond_iff, Γ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W, hW, W', hW', hs, hq⟩
      obtain ⟨ψ, hψ, h1, h2⟩ := (hc _ _).1 hs
      exact ⟨ψ, hψ, _, _, ⟨W, hW, h1, rfl⟩, ⟨W', hW', h2, rfl⟩, hq⟩
    · rintro ⟨ψ, hψ, _, _, ⟨W, hW, h1, rfl⟩, ⟨W', hW', h2, rfl⟩, hq⟩
      exact ⟨W, hW, W', hW', (hc _ _).2 ⟨ψ, hψ, h1, h2⟩, hq⟩

end Cascade.Inquiry.Schema.Bridge.Residual
