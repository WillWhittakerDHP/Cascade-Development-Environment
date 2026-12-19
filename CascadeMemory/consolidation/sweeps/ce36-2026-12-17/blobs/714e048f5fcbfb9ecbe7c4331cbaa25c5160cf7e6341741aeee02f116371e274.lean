import Cascade.Language.Sandwich
import Form.OpenGlue.Extremal

/-! CT-02 critic-1 (jury reading): route transfer along homomorphisms of completion
interpretations, against adopted 1.0.1. Which edge-closure hypotheses are needed. -/

namespace CT02.RouteTransfer
open Cascade.Language Cascade.Language.Completions Form

section General
variable {P : Pres} {G : Comp}

/-- The probe's `sat_walkTo`, reproved here against 1.0.1 (edge closure only). -/
theorem sat_walkTo' (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (T : List ℕ) :
    ∀ (k v : ℕ) (ρ : Assign ℕ) (a : ℕ), ρ v = some a →
      (sat (compInterp P G) ρ (walkTo T k v) ↔
        ∃ c, Walk G.E k a c ∧ c ∈ G.leaves ∧ ∃ y ∈ T, P.den G y c)
  | 0, v, ρ, a, hv => by
    rw [walkTo, sat_anyDen hv]
    constructor
    · rintro ⟨hl, h⟩; exact ⟨a, .nil a, hl, h⟩
    · rintro ⟨c, w, hl, h⟩; cases w; exact ⟨hl, h⟩
  | k + 1, v, ρ, a, hv => by
    rw [walkTo, sat]
    constructor
    · rintro ⟨b, hb, ⟨es, hes, he⟩, hw⟩
      have h1 : (Function.update ρ (v + 1) (some b)) v = some a := by
        rw [Function.update_of_ne (by omega)]; exact hv
      simp only [Term.evalList, Term.eval, h1, Function.update_self] at hes
      cases hes
      obtain ⟨c, w, hl, hT⟩ := (sat_walkTo' hG T k (v + 1) _ b (by simp)).1 hw
      exact ⟨c, .cons he w, hl, hT⟩
    · rintro ⟨c, w, hl, hT⟩
      cases w with
      | cons he w =>
        rename_i m
        have hm := (hG _ he).2
        have h1 : (Function.update ρ (v + 1) (some m)) v = some a := by
          rw [Function.update_of_ne (by omega)]; exact hv
        refine ⟨m, hm, ⟨[a, m], by simp only [Term.evalList, Term.eval, h1, Function.update_self], he⟩, ?_⟩
        exact (sat_walkTo' hG T k (v + 1) _ m (by simp)).2 ⟨c, w, hl, hT⟩

/-- Satisfaction to answer needs no edge closure. -/
theorem walkTo_mp (T : List ℕ) :
    ∀ (k v : ℕ) (ρ : Assign ℕ) (a : ℕ), ρ v = some a →
      sat (compInterp P G) ρ (walkTo T k v) → ∃ c, Walk G.E k a c ∧ ∃ y ∈ T, P.den G y c
  | 0, v, ρ, a, hv => by
    rw [walkTo, sat_anyDen hv]
    rintro ⟨_, h⟩; exact ⟨a, .nil a, h⟩
  | k + 1, v, ρ, a, hv => by
    rw [walkTo, sat]
    rintro ⟨b, _, ⟨es, hes, he⟩, hw⟩
    have h1 : (Function.update ρ (v + 1) (some b)) v = some a := by
      rw [Function.update_of_ne (by omega)]; exact hv
    simp only [Term.evalList, Term.eval, h1, Function.update_self] at hes
    cases hes
    obtain ⟨c, w, hT⟩ := walkTo_mp T k (v + 1) _ b (by simp) hw
    exact ⟨c, .cons he w, hT⟩

/-- **(A) reproduced against 1.0.1**: the probe's `ans_iff_sat_of_edges`. -/
theorem ans_iff_sat_of_edges' (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    (S T : List ℕ) (ℓ : ℕ) :
    P.Ans G S T ℓ ↔ sat (compInterp P G) Assign.empty (routeFml S T ℓ) := by
  rw [routeFml, sat_bigOr]
  unfold Pres.Ans RouteP
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, h1, h2, w⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have ha : a ∈ G.leaves := by
      obtain ⟨m, hm⟩ := w.src_mem; exact (hG _ hm).1
    have hc : c ∈ G.leaves := by
      obtain ⟨m, hm⟩ := w.dst_mem; exact (hG _ hm).2
    refine ⟨i, List.mem_range.2 (by omega), a, ha, ?_, ?_⟩
    · exact (sat_anyDen (a := a) (by simp) S).2 ⟨ha, x, hx, hdx⟩
    · exact (sat_walkTo' hG T (i + 1) 0 _ a (by simp)).2 ⟨c, w, hc, y, hy, hdy⟩
  · rintro ⟨i, hi, a, ha, hS, hW⟩
    obtain ⟨-, x, hx, hdx⟩ := (sat_anyDen (a := a) (by simp) S).1 hS
    obtain ⟨c, w, -, y, hy, hdy⟩ := (sat_walkTo' hG T (i + 1) 0 _ a (by simp)).1 hW
    exact ⟨a, c, i + 1, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, by omega, by
      have := List.mem_range.1 hi; omega, w⟩

/-- The reverse direction holds on every structure, edge-closed or not. -/
theorem ans_of_sat {S T : List ℕ} {ℓ : ℕ}
    (h : sat (compInterp P G) Assign.empty (routeFml S T ℓ)) : P.Ans G S T ℓ := by
  rw [routeFml, sat_bigOr] at h
  obtain ⟨i, hi, a, _, hS, hW⟩ := h
  obtain ⟨-, x, hx, hdx⟩ := (sat_anyDen (a := a) (by simp) S).1 hS
  obtain ⟨c, w, y, hy, hdy⟩ := walkTo_mp T (i + 1) 0 _ a (by simp) hW
  exact ⟨a, c, i + 1, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, by omega, by
    have := List.mem_range.1 hi; omega, w⟩

/-- **`ans_of_hom` without the target's edge closure** (the probe's `hB` does no work). -/
theorem ans_of_hom_src {A B : Comp} (f : Hom (compInterp P A) (compInterp P B))
    (hA : ∀ e ∈ A.E, e.1 ∈ A.leaves ∧ e.2 ∈ A.leaves) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans A S T ℓ) : P.Ans B S T ℓ :=
  ans_of_sat (f.sentence_of_posEx (routeFml_posEx S T ℓ) ((ans_iff_sat_of_edges' hA S T ℓ).1 h))

/-! ### (C) htop from any completion -/
example (hG : P.Completes G) : P.Completes P.top := by
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨G, hG⟩; exact P.top_completes h1 h2

end General

/-! ### The source's edge closure is needed -/
namespace NeedSrc
def P : Pres := ⟨[1], [], [], [], [], [], [], []⟩
/-- No leaves; an edge on the unlisted vertex `1`, owned by `1`. -/
def A : Comp := ⟨[], fun a => if a = 1 then some 1 else none, [(1, 1)]⟩
/-- One unowned leaf with a loop. -/
def B : Comp := ⟨[0], fun _ => none, [(0, 0)]⟩

def f : Hom (compInterp P A) (compInterp P B) where
  toFun _ := 0
  dom _ a ha := by simp [compInterp, A] at ha
  const _ _ h := by cases h
  holds r es h := by
    match r, es, h with
    | .edge, [a, b], h => simp [compInterp, compHolds, B]
    | .den x, [a], ⟨ha, _⟩ => simp [A] at ha

theorem A_yes : P.Ans A [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, by decide⟩, ⟨1, by simp, 1, rfl, by decide⟩, by omega, le_refl 1,
    .cons (m := 1) (by simp [A]) (.nil 1)⟩

theorem B_no : ¬ P.Ans B [1] [1] 1 := by
  rintro ⟨a, _, _, ⟨_, _, o, ho, _⟩, -⟩
  simp [B] at ho

theorem B_edges : ∀ e ∈ B.E, e.1 ∈ B.leaves ∧ e.2 ∈ B.leaves := by decide
/-- **Witness**: a homomorphism into an edge-closed structure, a route at the source, none at the
target: the source's edge closure cannot be dropped. -/
theorem need_src : P.Ans A [1] [1] 1 ∧ ¬ P.Ans B [1] [1] 1 ∧
    (∀ e ∈ B.E, e.1 ∈ B.leaves ∧ e.2 ∈ B.leaves) := ⟨A_yes, B_no, B_edges⟩
end NeedSrc

/-! ### (D) WholeAttached, against 1.0.1 (bottom transfer by the adopted hr-free lemma) -/
namespace WholeAttached
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [], [(1, 1)], [], []⟩
def G : Comp := ⟨[2, 3], fun a => if a = 2 then some 2 else if a = 3 then some 3 else none, [(2, 3)]⟩
theorem struct : P.struct = true := by decide
theorem not_resolved : P.resolved = false := by decide
theorem G_completes : P.Completes G := (P.completesB_iff G).1 (by decide)
theorem bot_not_completes : ¬ P.Completes P.bot := fun h => by
  have := (P.completesB_iff P.bot).2 h; revert this; decide
theorem bot_yes : P.Ans P.bot [1] [1] 1 := (P.ans_bot_iff _ _ _).2 (by decide)
theorem transfer : P.Ans G [1] [1] 1 := ans_of_ans_bot_struct struct G_completes bot_yes
theorem transfer_of_hom : P.Ans G [1] [1] 1 :=
  ans_of_hom_src (botHom struct G_completes) P.bot_edges bot_yes
end WholeAttached

/-! ### Without resolution the bottom transfers but does not decide `no`
(Form.Pres.Open.Unresolved: determined yes, the bottom answers no). -/
open Form.Pres.Open.Unresolved in
theorem unresolved_bot_not_exact :
    Form.Pres.Open.Unresolved.R.struct = true ∧
    (∀ G, R.Completes G → R.Ans G [1] [2, 3] 4) ∧ ¬ R.Ans R.bot [1] [2, 3] 4 :=
  ⟨by decide, determined_yes_or, fun h => absurd ((R.ans_bot_iff _ _ _).1 h) (by decide)⟩

#print axioms ans_of_hom_src
#print axioms NeedSrc.need_src
#print axioms WholeAttached.transfer_of_hom
#print axioms unresolved_bot_not_exact

end CT02.RouteTransfer
