import Mathlib

/-!
# Answer fields of a supplied ranking of explanations

Explanations `E`, a supplied ranking `κ : E → ℕ∞` (`⊤` = infeasible) and a declared question `q : E → α`. The *field* of
`q` is the set of answers given by the minimal-cost feasible explanations.

The field of `q` is read from the least cost of each answer, its fibre minimum (`mem_field_iff`), so rankings with the
same fibre minima have the same field, whatever their explanations (`field_eq_of_projCost_eq`). A revision that adds a
penalty on a further question `r` needs more: the joint fibre minima of `(q, r)` suffice (`projCost_add_comp`,
`field_add_eq_of_joint`), those of `q` do not (`Examples.ThreeValveRuns.projection_not_sufficient`), unless the penalty
is a function of the answer to `q` (`projCost_add_comp_self`).

An explanation is best under some ranking with a given feasible set iff it is in that set (`exists_mem_best_iff`). So
over all these rankings the fields of `q` together give the answers of the feasible explanations, and a property holds
of every best explanation iff it holds of every feasible one. Two rankings can each settle a question while their pooled
field leaves it open (`robust_not_settled`).
-/

namespace Cascade.RankedRuns.Field

open Set

section Fields

variable {E E' α β γ : Type*}

/-- Explanations of finite cost. -/
def Feasible (κ : E → ℕ∞) : Set E := {e | κ e < ⊤}

/-- Feasible explanations of minimal cost. When every explanation has rank `⊤`, `Best` is empty, where
`RankedRuns.best` keeps every run. The two agree when something is feasible (`best_eq_minimisers_iff`, in
`BestAnswers`). -/
def Best (κ : E → ℕ∞) : Set E := {e | e ∈ Feasible κ ∧ ∀ e', κ e ≤ κ e'}

/-- The answers to `q` given by the best explanations. -/
def field (κ : E → ℕ∞) (q : E → α) : Set α := q '' Best κ

/-- The question `q` is settled with answer `a`. -/
def Settled (κ : E → ℕ∞) (q : E → α) (a : α) : Prop := field κ q = {a}

/-- Cheapest explanation giving answer `a` (`⊤` if none): the min-marginal of the ranking, not a marginal probability.
-/
noncomputable def projCost (κ : E → ℕ∞) (q : E → α) (a : α) : ℕ∞ := ⨅ (e) (_ : q e = a), κ e

lemma best_subset_feasible (κ : E → ℕ∞) : Best κ ⊆ Feasible κ := fun _ h => h.1

lemma mem_field_iff_exists {κ : E → ℕ∞} {q : E → α} {a : α} :
    a ∈ field κ q ↔ ∃ e, q e = a ∧ κ e < ⊤ ∧ ∀ e', κ e ≤ κ e' := by
  constructor
  · rintro ⟨e, ⟨hf, hm⟩, rfl⟩; exact ⟨e, rfl, hf, hm⟩
  · rintro ⟨e, rfl, hf, hm⟩; exact ⟨e, ⟨hf, hm⟩, rfl⟩

lemma projCost_le_of {κ : E → ℕ∞} {q : E → α} {a : α} {e : E} (he : q e = a) :
    projCost κ q a ≤ κ e := iInf₂_le e he

lemma projCost_le {κ : E → ℕ∞} {q : E → α} (e : E) : projCost κ q (q e) ≤ κ e :=
  projCost_le_of rfl

lemma le_projCost {κ : E → ℕ∞} {q : E → α} {a : α} {c : ℕ∞} (h : ∀ e, q e = a → c ≤ κ e) :
    c ≤ projCost κ q a := le_iInf₂ h

lemma exists_eq_projCost {κ : E → ℕ∞} {q : E → α} {a : α} (h : projCost κ q a < ⊤) :
    ∃ e, q e = a ∧ κ e = projCost κ q a := by
  by_cases hex : ∃ e, q e = a
  · obtain ⟨e₀, he₀⟩ := hex
    have hne : (κ '' {e | q e = a}).Nonempty := ⟨κ e₀, e₀, he₀, rfl⟩
    obtain ⟨e, he, hk⟩ := csInf_mem hne
    have hs : sInf (κ '' {e | q e = a}) = projCost κ q a := by rw [sInf_image]; rfl
    exact ⟨e, he, hk.trans hs⟩
  · simp only [not_exists] at hex
    exact absurd (top_le_iff.1 (le_projCost fun e he => (hex e he).elim)) h.ne

lemma projCost_eq_of {κ : E → ℕ∞} {q : E → α} {a : α} {c : ℕ∞}
    (h₁ : ∃ e, q e = a ∧ κ e = c) (h₂ : ∀ e, q e = a → c ≤ κ e) : projCost κ q a = c := by
  obtain ⟨e, he, hk⟩ := h₁
  exact le_antisymm (hk ▸ projCost_le_of he) (le_projCost h₂)

theorem mem_field_iff {κ : E → ℕ∞} {q : E → α} {a : α} :
    a ∈ field κ q ↔ projCost κ q a < ⊤ ∧ ∀ b, projCost κ q a ≤ projCost κ q b := by
  constructor
  · rintro ⟨e, ⟨hf, hm⟩, rfl⟩
    exact ⟨(projCost_le e).trans_lt hf,
      fun b => (projCost_le e).trans (le_projCost fun e' _ => hm e')⟩
  · rintro ⟨hfin, hle⟩
    obtain ⟨e, he, hk⟩ := exists_eq_projCost hfin
    refine ⟨e, ⟨(show κ e < ⊤ by rw [hk]; exact hfin), fun e' => ?_⟩, he⟩
    rw [hk]
    exact (hle (q e')).trans (projCost_le e')

theorem best_nonempty_iff (κ : E → ℕ∞) : (Best κ).Nonempty ↔ (Feasible κ).Nonempty := by
  refine ⟨fun h => h.mono (best_subset_feasible κ), fun ⟨f, hf⟩ => ?_⟩
  have hmem : () ∈ field κ (fun _ => ()) :=
    mem_field_iff.2 ⟨(projCost_le f).trans_lt hf, fun _ => le_rfl⟩
  obtain ⟨e, he, -⟩ := hmem
  exact ⟨e, he⟩

theorem settled_iff {κ : E → ℕ∞} {q : E → α} {a : α} :
    Settled κ q a ↔ projCost κ q a < ⊤ ∧ ∀ b, b ≠ a → projCost κ q a < projCost κ q b := by
  unfold Settled
  constructor
  · intro h
    have ha : a ∈ field κ q := h ▸ rfl
    obtain ⟨hfin, hle⟩ := mem_field_iff.1 ha
    refine ⟨hfin, fun b hb => lt_of_not_ge fun hba => hb ?_⟩
    have : b ∈ field κ q :=
      mem_field_iff.2 ⟨hba.trans_lt hfin, fun c => hba.trans (hle c)⟩
    rw [h] at this; exact this
  · rintro ⟨hfin, hlt⟩
    ext b
    constructor
    · intro hb
      by_contra hne
      obtain ⟨-, hle⟩ := mem_field_iff.1 hb
      exact absurd (hle a) (not_le.2 (hlt b hne))
    · rintro rfl
      refine mem_field_iff.2 ⟨hfin, fun c => ?_⟩
      by_cases hc : c = b
      · rw [hc]
      · exact (hlt c hc).le

theorem field_eq_of_projCost_eq {κ : E → ℕ∞} {q : E → α} {κ' : E' → ℕ∞} {q' : E' → α}
    (h : projCost κ q = projCost κ' q') : field κ q = field κ' q' := by
  ext a; rw [mem_field_iff, mem_field_iff, h]

theorem field_comp (κ : E → ℕ∞) (q : E → α) (g : α → β) :
    field κ (g ∘ q) = g '' field κ q := by
  unfold field; rw [image_comp]

theorem Settled.comp {κ : E → ℕ∞} {q : E → α} {a : α} (h : Settled κ q a) (g : α → β) :
    Settled κ (g ∘ q) (g a) := by
  unfold Settled at *; rw [field_comp, h, image_singleton]

theorem projCost_comp (κ : E → ℕ∞) (p : E → α) (g : α → β) :
    projCost κ (g ∘ p) = projCost (projCost κ p) g := by
  funext b
  apply le_antisymm
  · exact le_projCost fun x hx => le_projCost fun e he =>
      projCost_le_of (by simp [Function.comp, he, hx])
  · exact le_projCost fun e he =>
      (projCost_le_of (κ := projCost κ p) (q := g) (e := p e) he).trans (projCost_le e)

theorem field_comp_eq_of_projCost_eq {κ : E → ℕ∞} {p : E → α} {κ' : E' → ℕ∞} {p' : E' → α}
    (h : projCost κ p = projCost κ' p') (g : α → β) : field κ (g ∘ p) = field κ' (g ∘ p') :=
  field_eq_of_projCost_eq (by rw [projCost_comp, projCost_comp, h])

theorem projCost_add_comp (κ : E → ℕ∞) (ρ : β → ℕ∞) (r : E → β) (q : E → α) (a : α) :
    projCost (κ + ρ ∘ r) q a = ⨅ b, projCost κ (fun e => (q e, r e)) (a, b) + ρ b := by
  apply le_antisymm
  · refine le_iInf fun b => ?_
    by_cases h : projCost κ (fun e => (q e, r e)) (a, b) < ⊤
    · obtain ⟨e, he, hk⟩ := exists_eq_projCost h
      obtain ⟨ha, hb⟩ := Prod.mk.inj he
      calc projCost (κ + ρ ∘ r) q a ≤ (κ + ρ ∘ r) e := projCost_le_of ha
        _ = _ := by simp only [Pi.add_apply, Function.comp, hk, hb]
    · rw [top_le_iff.1 (not_lt.1 h), top_add]; exact le_top
  · refine le_projCost fun e he => iInf_le_of_le (r e) ?_
    have h1 : projCost κ (fun e => (q e, r e)) (a, r e) ≤ κ e :=
      projCost_le_of (κ := κ) (q := fun e => (q e, r e)) (e := e) (by rw [he])
    exact add_le_add h1 le_rfl

theorem projCost_add_comp_self (κ : E → ℕ∞) (ρ : α → ℕ∞) (q : E → α) :
    projCost (κ + ρ ∘ q) q = projCost κ q + ρ := by
  funext a
  apply le_antisymm
  · by_cases h : projCost κ q a < ⊤
    · obtain ⟨e, he, hk⟩ := exists_eq_projCost h
      calc projCost (κ + ρ ∘ q) q a ≤ (κ + ρ ∘ q) e := projCost_le_of he
        _ = _ := by simp only [Pi.add_apply, Function.comp, hk, he]
    · rw [Pi.add_apply, top_le_iff.1 (not_lt.1 h), top_add]; exact le_top
  · exact le_projCost fun e he => by
      subst he
      exact show projCost κ q (q e) + ρ (q e) ≤ κ e + ρ (q e) from
        add_le_add (projCost_le e) le_rfl

theorem field_add_eq_of_joint {κ₁ κ₂ : E → ℕ∞} {q : E → α} {r : E → β}
    (h : projCost κ₁ (fun e => (q e, r e)) = projCost κ₂ (fun e => (q e, r e)))
    (ρ : β → ℕ∞) : field (κ₁ + ρ ∘ r) q = field (κ₂ + ρ ∘ r) q := by
  refine field_eq_of_projCost_eq (funext fun a => ?_)
  rw [projCost_add_comp, projCost_add_comp, h]

end Fields

/-! ## The fibre minima of a question are not sufficient for revision -/

namespace Examples.ThreeValveRuns

/-- Runs `(h₀, h½, h₁)` of a valve (`true` = open). Cost: change cost `d` per changing step,
earlier report 'open at t0' rejected at `eψ`, later report 'shut at t1' rejected at `eφ`. -/
def cost (d eψ eφ : ℕ∞) (h : Bool × Bool × Bool) : ℕ∞ :=
  (if h.1 = h.2.1 then 0 else d) + (if h.2.1 = h.2.2 then 0 else d) +
    (if h.1 = true then 0 else eψ) + (if h.2.2 = false then 0 else eφ)

/-- Change cheap (1), both reports cost 2 to reject: 'changed' is cheapest. -/
def κ₁ : Bool × Bool × Bool → ℕ∞ := ThreeValveRuns.cost 1 2 2
/-- Change dear (3), earlier report cheap to reject (1): 'earlier report wrong' is cheapest. -/
def κ₂ : Bool × Bool × Bool → ℕ∞ := ThreeValveRuns.cost 3 1 2
/-- A third report, 'open at t½', rejected at cost 2. -/
def π : Bool × Bool × Bool → ℕ∞ := fun h => if h.2.1 = true then 0 else 2
/-- The present (t1) state. -/
def present (h : Bool × Bool × Bool) : Bool := h.2.2

theorem projection_not_sufficient :
    projCost κ₁ present = projCost κ₂ present ∧
    Settled κ₁ present false ∧ Settled κ₂ present false ∧
    Best κ₁ = {(true, true, false), (true, false, false)} ∧
    Best κ₂ = {(false, false, false)} ∧
    Settled (κ₁ + π) present false ∧ Settled (κ₂ + π) present true := by
  have hp : ∀ b : Bool, projCost κ₁ present b = projCost κ₂ present b := by
    intro b
    cases b
    · rw [projCost_eq_of (c := 1) (by decide) (by decide),
        projCost_eq_of (c := 1) (by decide) (by decide)]
    · rw [projCost_eq_of (c := 2) (by decide) (by decide),
        projCost_eq_of (c := 2) (by decide) (by decide)]
  refine ⟨funext hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (unfold Settled; ext b; rw [mem_field_iff_exists]; simp only [mem_singleton_iff];
        revert b; decide)
    | (ext e; simp only [Best, Feasible, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff];
        revert e; decide)

end Examples.ThreeValveRuns

/-! ## All rankings with a given feasible set -/

section Forced

variable {E α : Type*}

open Classical in
/-- A ranking with feasible set `F` that makes `e` uniquely cheapest. -/
noncomputable def pick (F : Set E) (e : E) : E → ℕ∞ :=
  fun x => if x = e then 0 else if x ∈ F then 1 else ⊤

lemma feasible_pick {F : Set E} {e : E} (he : e ∈ F) : Feasible (pick F e) = F := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [Feasible, pick, he]
  · by_cases hxF : x ∈ F <;> simp [Feasible, pick, hx, hxF]

lemma mem_best_pick (F : Set E) (e : E) : e ∈ Best (pick F e) :=
  ⟨by simp [Feasible, pick], fun _ => by simp [pick]⟩

theorem exists_mem_best_iff (F : Set E) (e : E) : (∃ θ : E → ℕ∞, Feasible θ = F ∧ e ∈ Best θ) ↔ e ∈ F :=
  ⟨by rintro ⟨θ, rfl, h⟩; exact h.1, fun h => ⟨pick F e, feasible_pick h, mem_best_pick F e⟩⟩

/-- Answers given by some ranking in `Θ`: the union (`Sufficiency.PointDetermination.ext`) of the fields of the
rankings in `Θ`. -/
def robustField (Θ : Set (E → ℕ∞)) (q : E → α) : Set α := ⋃ θ ∈ Θ, field θ q

/-- Two rankings on `Bool`, each settling the question `id`, with opposite answers. -/
def θT : Bool → ℕ∞ := fun b => if b then 0 else 1
def θF : Bool → ℕ∞ := fun b => if b then 1 else 0

theorem robust_not_settled :
    Settled θT id true ∧ Settled θF id false ∧ robustField {θT, θF} id = univ := by
  have h1 : Settled θT id true := by
    unfold Settled; ext b; rw [mem_field_iff_exists]; simp only [mem_singleton_iff]
    revert b; decide
  have h2 : Settled θF id false := by
    unfold Settled; ext b; rw [mem_field_iff_exists]; simp only [mem_singleton_iff]
    revert b; decide
  refine ⟨h1, h2, ?_⟩
  unfold robustField
  rw [biUnion_insert, biUnion_singleton]
  unfold Settled at h1 h2
  rw [h1, h2]
  ext b; cases b <;> simp

end Forced

end Cascade.RankedRuns.Field
