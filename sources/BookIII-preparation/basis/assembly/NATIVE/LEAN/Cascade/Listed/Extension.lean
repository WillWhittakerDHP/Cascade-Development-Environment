import Cascade.Listed

/-!
# Cascade.Listed.Extension — adding vocabulary to a listed family, and when old answers survive

An *expansion* interprets new vocabulary in every situation of a base family: each base
situation `w` is replaced by the pairs `(w, x)` with `x ∈ I w`.  The *reduct* forgets the new
vocabulary.  Old questions are asked of the expanded family through the reduct.

* **Expansion is conservative** for every old question — same determined answers, same possible
  answers, same emptiness — *provided every base situation has at least one expansion*
  (`conservative_expansion`).
* The premise is necessary: a *total* new name over a situation with no bearers has no
  expansion, and an open old question becomes determined (`empty_expansion_not_conservative`).
  A *partial* name (which may fail to denote) always has an expansion
  (`partial_name_conservative`).
* A **law** that restricts the expanded family may legitimately change old answers
  (`law_changes_old_answer`): conservativity is a property to prove, not a consequence of only
  adding vocabulary.

`Contract` bundles what an extension must supply: an interpretation of the new vocabulary, its
admissibility law, a question, an evaluator with a soundness proof against the semantic
evaluator, a cost function, and a declared conservativity status with its proof obligation.
(The pattern — one base signature, one
expansion, a satisfaction condition holding definitionally — is modelled on, but is not, an
institution in the sense of Goguen and Burstall.)
-/

namespace Cascade.Listed

variable {W X A : Type} [DecidableEq A]

/-- Expansion of a base family by per-situation interpretations of new vocabulary. -/
def expand (F : List W) (I : W → List X) : List (W × X) := F.flatMap (fun w => (I w).map (w, ·))

/-- Reduct to the old vocabulary. -/
def reduct : W × X → W := Prod.fst

omit [DecidableEq A] in
theorem mem_reduct_expand {F : List W} {I : W → List X} (hI : ∀ w ∈ F, I w ≠ []) (w : W) :
    w ∈ (expand F I).map reduct ↔ w ∈ F := by
  simp only [expand, reduct, List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨w', hw', x, -, he⟩, rfl⟩; cases he; exact hw'
  · intro hw
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hI w hw)
    exact ⟨w, x, ⟨w, hw, x, hx, rfl⟩, rfl⟩

/-- **Conservativity of expansion.**  If every base situation admits an interpretation of the
new vocabulary, old questions keep their determined answers, their possible answers and their
emptiness verdict. -/
theorem conservative_expansion {F : List W} {I : W → List X} (hI : ∀ w ∈ F, I w ≠ [])
    (q : W → A) :
    (∀ a, eval (expand F I) (q ∘ reduct) = .determined a ↔ eval F q = .determined a) ∧
    (∀ a, a ∈ answers (expand F I) (q ∘ reduct) ↔ a ∈ answers F q) ∧
    (eval (expand F I) (q ∘ reduct) = .noAdmissible ↔ eval F q = .noAdmissible) := by
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [← eval_map]; exact determined_congr (mem_reduct_expand hI) q a
  · rw [← answers_map, mem_answers, mem_answers]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (mem_reduct_expand hI x).mp hx, e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, (mem_reduct_expand hI x).mpr hx, e⟩⟩
  · rw [eval_noAdmissible_iff, eval_noAdmissible_iff]
    constructor
    · intro h; by_contra hne
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil F hne
      have := (mem_reduct_expand hI w).mpr hw
      rw [h] at this; simp at this
    · intro h; simp [h, expand]

/-- Base situations for the examples: the size of the bearer domain, and one old Boolean fact. -/
abbrev BWorld := ℕ × Bool

/-- A *total* new name must denote a bearer: its interpretations are the bearers of the world. -/
def totalName (w : BWorld) : List ℕ := List.range w.1

/-- **The premise is needed.**  The situation `(0, false)` has no bearer, hence no interpretation
of a total name; the expansion turns an open old question into a determined one. -/
theorem empty_expansion_not_conservative :
    (∃ l, eval [((0 : ℕ), false), (1, true)] (fun w : BWorld => w.2) = .underdetermined l) ∧
    eval ([((0 : ℕ), false), (1, true)].flatMap
      (fun w : BWorld => (totalName w).map (fun _ => w))) (fun w => w.2) = .determined true := by
  refine ⟨⟨[false, true], by decide⟩, by decide⟩

/-- A *partial* new name (which may fail to denote) always has the `none` interpretation, so the
expansion is conservative. -/
theorem partial_name_conservative (F : List BWorld) (q : BWorld → A) :
    ∀ a, eval (expand F (fun w => none :: (totalName w).map some)) (q ∘ reduct) = .determined a ↔
      eval F q = .determined a :=
  (conservative_expansion (fun _ _ => List.cons_ne_nil _ _) q).1

/-- An abstract two-valued kind (no physical reading). -/
inductive Kind | kindA | kindB
  deriving DecidableEq, Repr

/-- **A law may change an old answer.**  New symbol: a kind, interpreted as `kindA`.  The law
"`kindA` implies the old fact" restricts the expanded family and settles an old question that
was open. -/
theorem law_changes_old_answer :
    let F : List BWorld := [(1, true), (1, false)]
    let I : BWorld → List Kind := fun _ => [.kindA]
    let law : BWorld × Kind → Bool := fun p => p.2 != .kindA || p.1.2
    (∃ l, eval (expand F I) ((fun w : BWorld => w.2) ∘ reduct) = .underdetermined l) ∧
    eval ((expand F I).filter law) ((fun w : BWorld => w.2) ∘ reduct) = .determined true := by
  refine ⟨⟨[true, false], by decide⟩, by decide⟩

/-- What an extension must supply.  Its admissible family over `F` is
`(expand F interp).filter law`. -/
structure Contract (W : Type) (A : Type) [DecidableEq A] where
  X : Type
  interp : W → List X
  law : W × X → Bool
  query : W × X → A
  evaluator : List W → Outcome A
  sound : ∀ F, (evaluator F).Sound ((expand F interp).filter law) query
  cost : List W → ℕ
  /-- Declared conservativity: `true` obliges a proof that no base situation is lost. -/
  conservative : Bool
  conservative_ok : conservative = true → ∀ w, ((interp w).filter (fun x => law (w, x))) ≠ []

/-- Generic sound evaluator: run the semantics on the expanded family (exact but enumerative). -/
def enumEvaluator (interp : W → List X) (law : W × X → Bool) (q : W × X → A) (F : List W) :
    Outcome A := .verdict (eval ((expand F interp).filter law) q)

theorem enumEvaluator_sound (interp : W → List X) (law : W × X → Bool) (q : W × X → A)
    (F : List W) : (enumEvaluator interp law q F).Sound ((expand F interp).filter law) q := rfl

end Cascade.Listed
