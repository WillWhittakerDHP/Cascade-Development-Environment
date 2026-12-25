import Cascade.Language.Sandwich
import Form.OpenGlue.Extremal

/-!
# Route transfer along homomorphisms of completion interpretations

* The route formula holds in the interpretation of a structure iff the structure answers the route question yes, when
  its connections run between its leaves (`ans_iff_sat_of_edges'`).  From satisfaction to the answer nothing is needed
  (`ans_of_sat`).
* Routes transfer along a homomorphism whose source has this property, whatever the target (`ans_of_hom_src`), and the
  property cannot be dropped at the source (`Examples.SourceEdgeNeeded.need_src`).
* `Cascade.Language.Completions.ans_of_ans_bot_struct` needs containment to be sound but not the presentation to be
  resolved, nor the bottom to be a completion (`Examples.WholeAttached`).  Without resolution, though, the bottom does
  not decide no: every completion can answer yes while the bottom answers no (`unresolved_bot_not_exact`).
-/

namespace Cascade.Form.Pres.RouteTransfer
open Cascade.Language Cascade.Language.Completions _root_.Form

section General
variable {P : Pres} {G : Comp}

theorem walkTo_mp (T : List ℕ) :
    ∀ (k v : ℕ) (ρ : Assign ℕ) (a : ℕ), ρ v = some a →
      sat (compInterp P G) ρ (walkTo T k v) → ∃ c, Walk G.E k a c ∧ c ∈ G.leaves ∧ ∃ y ∈ T, P.den G y c
  | 0, v, ρ, a, hv => by
    rw [walkTo, sat_anyDen hv]
    exact fun h => ⟨a, .nil a, h⟩
  | k + 1, v, ρ, a, hv => by
    rw [walkTo, sat]
    rintro ⟨b, _, ⟨es, hes, he⟩, hw⟩
    have h1 : (Function.update ρ (v + 1) (some b)) v = some a := by
      rw [Function.update_of_ne (by omega)]; exact hv
    simp only [Term.evalList, Term.eval, h1, Function.update_self] at hes
    cases hes
    obtain ⟨c, w, hT⟩ := walkTo_mp T k (v + 1) _ b (by simp) hw
    exact ⟨c, .cons he w, hT⟩

theorem ans_of_sat {S T : List ℕ} {ℓ : ℕ}
    (h : sat (compInterp P G) Assign.empty (routeFml S T ℓ)) : P.Ans G S T ℓ := by
  rw [routeFml, sat_bigOr] at h
  obtain ⟨i, hi, a, _, hS, hW⟩ := h
  obtain ⟨-, x, hx, hdx⟩ := (sat_anyDen (a := a) (by simp) S).1 hS
  obtain ⟨c, w, -, y, hy, hdy⟩ := walkTo_mp T (i + 1) 0 _ a (by simp) hW
  exact ⟨a, c, i + 1, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, by omega, by
    have := List.mem_range.1 hi; omega, w⟩

theorem sat_walkTo_of_walk (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (T : List ℕ) :
    ∀ {k v : ℕ} {ρ : Assign ℕ} {a c : ℕ}, ρ v = some a → Walk G.E k a c → c ∈ G.leaves → (∃ y ∈ T, P.den G y c) →
      sat (compInterp P G) ρ (walkTo T k v)
  | 0, v, ρ, a, _, hv, .nil _, hl, h => by rw [walkTo, sat_anyDen hv]; exact ⟨hl, h⟩
  | k + 1, v, ρ, a, _, hv, .cons (m := m) he w, hl, h => by
    rw [walkTo, sat]
    have h1 : (Function.update ρ (v + 1) (some m)) v = some a := by
      rw [Function.update_of_ne (by omega)]; exact hv
    exact ⟨m, (hG _ he).2, ⟨[a, m], by simp only [Term.evalList, Term.eval, h1, Function.update_self], he⟩,
      sat_walkTo_of_walk hG T (by simp) w hl h⟩

theorem ans_iff_sat_of_edges' (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    (S T : List ℕ) (ℓ : ℕ) :
    P.Ans G S T ℓ ↔ sat (compInterp P G) Assign.empty (routeFml S T ℓ) := by
  refine ⟨?_, ans_of_sat⟩
  rintro ⟨a, c, k, ⟨x, hx, hdx⟩, hT, h1, h2, w⟩
  rw [routeFml, sat_bigOr]
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have ha : a ∈ G.leaves := by
    obtain ⟨m, hm⟩ := w.src_mem; exact (hG _ hm).1
  have hc : c ∈ G.leaves := by
    obtain ⟨m, hm⟩ := w.dst_mem; exact (hG _ hm).2
  exact ⟨i, List.mem_range.2 (by omega), a, ha, (sat_anyDen (a := a) (by simp) S).2 ⟨ha, x, hx, hdx⟩,
    sat_walkTo_of_walk hG T (by simp) w hc hT⟩

theorem ans_of_hom_src {A B : Comp} (f : Hom (compInterp P A) (compInterp P B))
    (hA : ∀ e ∈ A.E, e.1 ∈ A.leaves ∧ e.2 ∈ A.leaves) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans A S T ℓ) : P.Ans B S T ℓ :=
  ans_of_sat (f.sentence_of_posEx (routeFml_posEx S T ℓ) ((ans_iff_sat_of_edges' hA S T ℓ).1 h))

end General

/-! ### The source's connections must run between its leaves -/
namespace Examples.SourceEdgeNeeded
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
theorem need_src : P.Ans A [1] [1] 1 ∧ ¬ P.Ans B [1] [1] 1 ∧
    (∀ e ∈ B.E, e.1 ∈ B.leaves ∧ e.2 ∈ B.leaves) := ⟨A_yes, B_no, B_edges⟩
end Examples.SourceEdgeNeeded

/-! ### Transfer from a bottom that is not a completion: a known connection attached to a closed whole -/
namespace Examples.WholeAttached
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [], [(1, 1)], [], []⟩
def G : Comp := ⟨[2, 3], fun a => if a = 2 then some 2 else if a = 3 then some 3 else none, [(2, 3)]⟩
theorem struct : P.struct = true := by decide
theorem not_resolved : P.resolved = false := by decide
theorem G_completes : P.Completes WholeAttached.G := (P.completesB_iff WholeAttached.G).1 (by decide)
theorem bot_not_completes : ¬ P.Completes P.bot := fun h => by
  have := (P.completesB_iff P.bot).2 h; revert this; decide
theorem bot_yes : P.Ans P.bot [1] [1] 1 := (P.ans_bot_iff _ _ _).2 (by decide)
theorem transfer : P.Ans WholeAttached.G [1] [1] 1 := ans_of_ans_bot_struct struct G_completes bot_yes
end Examples.WholeAttached

/-! ### Without resolution the bottom does not decide no -/
open Form.Pres.Open.Unresolved in
theorem unresolved_bot_not_exact :
    Form.Pres.Open.Unresolved.R.struct = true ∧
    (∀ G, R.Completes G → R.Ans G [1] [2, 3] 4) ∧ ¬ R.Ans R.bot [1] [2, 3] 4 :=
  ⟨by decide, determined_yes_or, fun h => absurd ((R.ans_bot_iff _ _ _).1 h) (by decide)⟩

end Cascade.Form.Pres.RouteTransfer
