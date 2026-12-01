import Cascade.Language.Preservation
import Form.Pres

/-!
# Cascade.Language.Routes — route questions over completions are positive existential questions

A complete leaf structure of a presentation is read as an interpretation of the **completion
signature**: one sort of leaves, a binary symbol `edge` and, for every declared referent `x`, a unary
symbol `den x` ("this leaf belongs to `x`").  The bounded route question `Form.Pres.Ans G S T ℓ` —
some leaf of a referent in `S` reaches some leaf of a referent in `T` in `1 … ℓ` connections — is the
satisfaction of one **positive existential** sentence `routeFml S T ℓ` in that interpretation
(`ans_iff_sat`, for completions).

Two consequences connect the presentation sandwich to the general language:

* the map of every completion into the top completion (`Form.Pres.toTop`) is a homomorphism of
  interpretations (`toTopHom`), so a route in any completion is a route in the top
  (`ans_top_of_hom`) by preservation of positive existential sentences
  (`Cascade.Language.Hom.sentence_of_posEx`); together with the top being a completion this gives
  possibility of `yes` by one evaluation (`possYes_iff_of_hom`) — the upper half of the sandwich as
  an instance of extremal decision;
* every transport of completions that is a homomorphism of these interpretations preserves route
  answers, and a homomorphic equivalence preserves them both ways (`ans_iff_of_homEquiv`).

The lower half of the sandwich (`Form.Pres.possNo_iff`) is derived the same way in
`Cascade.Language.Sandwich`, where the map of the bottom completion into every completion is a
homomorphism of these interpretations (`Cascade.Language.Completions.botHom`).
-/

namespace Cascade.Language.Completions
open Form

/-- The sort of the completion signature. -/
inductive CSort where
  | leaf
  deriving DecidableEq, Repr

/-- The symbols of the completion signature. -/
inductive CRel where
  | edge
  | den (x : ℕ)
  deriving DecidableEq, Repr

def CRel.arity : CRel → List CSort
  | .edge => [.leaf, .leaf]
  | .den _ => [.leaf]

/-- **The completion signature.** -/
abbrev compSig : Signature := ⟨CSort, CRel, CRel.arity⟩

/-- What the completion symbols hold of. -/
def compHolds (P : Pres) (G : Comp) : CRel → List ℕ → Prop
  | .edge, [a, b] => (a, b) ∈ G.E
  | .den x, [a] => a ∈ G.leaves ∧ P.den G x a
  | _, _ => False

/-- **A complete structure as an interpretation** of the completion signature. -/
def compInterp (P : Pres) (G : Comp) : Interp compSig ℕ where
  dom _ := {a | a ∈ G.leaves}
  const _ := none
  holds := compHolds P G

/-- "The leaf bound to `v` belongs to some referent of `xs`." -/
def anyDen (xs : List ℕ) (v : ℕ) : Formula compSig :=
  xs.foldr (fun x φ => .or (.rel (CRel.den x) [.var v]) φ) .ff

/-- "From the leaf bound to `v` a walk of exactly `k` connections reaches a leaf of a referent
of `T`." -/
def walkTo (T : List ℕ) : ℕ → ℕ → Formula compSig
  | 0, v => anyDen T v
  | k + 1, v => .ex (v + 1) CSort.leaf (.and (.rel CRel.edge [.var v, .var (v + 1)]) (walkTo T k (v + 1)))

/-- A finite disjunction. -/
def bigOr {α : Type} (f : α → Formula compSig) (xs : List α) : Formula compSig :=
  xs.foldr (fun i φ => .or (f i) φ) .ff

/-- **The route question as a sentence.** -/
def routeFml (S T : List ℕ) (ℓ : ℕ) : Formula compSig :=
  bigOr (fun i => .ex 0 CSort.leaf (.and (anyDen S 0) (walkTo T (i + 1) 0))) (List.range ℓ)

section
variable {P : Pres} {G : Comp}

theorem sat_bigOr {α : Type} {I : Interp compSig ℕ} {ρ : Assign ℕ} (f : α → Formula compSig) :
    ∀ xs : List α, sat I ρ (bigOr f xs) ↔ ∃ i ∈ xs, sat I ρ (f i)
  | [] => by simp [bigOr, sat]
  | i :: xs => by
    have ih := sat_bigOr (I := I) (ρ := ρ) f xs
    simp only [bigOr, List.foldr_cons] at ih ⊢
    rw [sat, ih]; simp

theorem sat_anyDen {ρ : Assign ℕ} {v a : ℕ} (hv : ρ v = some a) :
    ∀ xs : List ℕ, sat (compInterp P G) ρ (anyDen xs v) ↔ a ∈ G.leaves ∧ ∃ x ∈ xs, P.den G x a
  | [] => by simp [anyDen, sat]
  | x :: xs => by
    simp only [anyDen, List.foldr_cons]
    rw [sat]
    have := sat_anyDen hv xs
    simp only [anyDen] at this
    rw [this]
    simp only [sat, Term.evalList, Term.eval, hv, Option.some.injEq, exists_eq_left', List.mem_cons]
    constructor
    · rintro (⟨hl, hd⟩ | ⟨hl, y, hy, hd⟩)
      · exact ⟨hl, x, Or.inl rfl, hd⟩
      · exact ⟨hl, y, Or.inr hy, hd⟩
    · rintro ⟨hl, y, rfl | hy, hd⟩
      · exact Or.inl ⟨hl, hd⟩
      · exact Or.inr ⟨hl, y, hy, hd⟩

theorem sat_walkTo (hG : P.Completes G) (T : List ℕ) :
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
    have hv' : Function.update ρ (v + 1) (some 0) v = some a := by
      rw [Function.update_of_ne (by omega)]; exact hv
    constructor
    · rintro ⟨b, hb, ⟨es, hes, he⟩, hw⟩
      have h1 : (Function.update ρ (v + 1) (some b)) v = some a := by
        rw [Function.update_of_ne (by omega)]; exact hv
      simp only [Term.evalList, Term.eval, h1, Function.update_self] at hes
      cases hes
      obtain ⟨c, w, hl, hT⟩ := (sat_walkTo hG T k (v + 1) _ b (by simp)).1 hw
      exact ⟨c, .cons he w, hl, hT⟩
    · rintro ⟨c, w, hl, hT⟩
      cases w with
      | cons he w =>
        rename_i m
        have hm := (hG.edges _ he).2
        have h1 : (Function.update ρ (v + 1) (some m)) v = some a := by
          rw [Function.update_of_ne (by omega)]; exact hv
        refine ⟨m, hm, ⟨[a, m], by simp only [Term.evalList, Term.eval, h1, Function.update_self], he⟩, ?_⟩
        exact (sat_walkTo hG T k (v + 1) _ m (by simp)).2 ⟨c, w, hl, hT⟩

/-- **Route questions are satisfaction of the route sentence** (on completions). -/
theorem ans_iff_sat (hG : P.Completes G) (S T : List ℕ) (ℓ : ℕ) :
    P.Ans G S T ℓ ↔ sat (compInterp P G) Assign.empty (routeFml S T ℓ) := by
  rw [routeFml, sat_bigOr]
  unfold Pres.Ans RouteP
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, h1, h2, w⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have ha : a ∈ G.leaves := by
      obtain ⟨m, hm⟩ := w.src_mem; exact (hG.edges _ hm).1
    have hc : c ∈ G.leaves := by
      obtain ⟨m, hm⟩ := w.dst_mem; exact (hG.edges _ hm).2
    refine ⟨i, List.mem_range.2 (by omega), a, ha, ?_, ?_⟩
    · exact (sat_anyDen (a := a) (by simp) S).2 ⟨ha, x, hx, hdx⟩
    · exact (sat_walkTo hG T (i + 1) 0 _ a (by simp)).2 ⟨c, w, hc, y, hy, hdy⟩
  · rintro ⟨i, hi, a, ha, hS, hW⟩
    obtain ⟨-, x, hx, hdx⟩ := (sat_anyDen (a := a) (by simp) S).1 hS
    obtain ⟨c, w, -, y, hy, hdy⟩ := (sat_walkTo hG T (i + 1) 0 _ a (by simp)).1 hW
    exact ⟨a, c, i + 1, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, by omega, by
      have := List.mem_range.1 hi; omega, w⟩

theorem anyDen_posEx (xs : List ℕ) (v : ℕ) : (anyDen xs v).PosEx := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial, ih⟩

theorem walkTo_posEx (T : List ℕ) : ∀ k v, (walkTo T k v).PosEx
  | 0, v => anyDen_posEx T v
  | k + 1, v => ⟨trivial, walkTo_posEx T k (v + 1)⟩

/-- **The route sentence is positive existential.** -/
theorem routeFml_posEx (S T : List ℕ) (ℓ : ℕ) : (routeFml S T ℓ).PosEx := by
  unfold routeFml bigOr
  induction List.range ℓ with
  | nil => trivial
  | cons i xs ih => exact ⟨⟨anyDen_posEx S 0, walkTo_posEx T (i + 1) 0⟩, ih⟩

/-- **Homomorphically equivalent completions answer every route question alike.** -/
theorem ans_iff_of_homEquiv {G' : Comp} (hG : P.Completes G) (hG' : P.Completes G')
    (h : HomEquiv (compInterp P G) (compInterp P G')) (S T : List ℕ) (ℓ : ℕ) :
    P.Ans G S T ℓ ↔ P.Ans G' S T ℓ := by
  rw [ans_iff_sat hG, ans_iff_sat hG']
  exact posEx_sat_iff_of_homEquiv h (routeFml_posEx S T ℓ)

/-- **The map into the top completion is a homomorphism of interpretations.** -/
def toTopHom (hG : P.Completes G) : Hom (compInterp P G) (compInterp P P.top) where
  toFun := P.toTop G
  dom _ a ha := (P.toTop_spec hG ha).1
  const _ _ h := by cases h
  holds r es h := by
    match r, es, h with
    | .edge, [a, b], h => exact P.toTop_edge hG (e := (a, b)) h
    | .den x, [a], ⟨ha, hd⟩ => exact ⟨(P.toTop_spec hG ha).1, P.toTop_den hG ha hd⟩

/-- A route in any completion is a route in the top: preservation of the positive existential route
sentence along `toTopHom` (the statement of `Form.Pres.ans_top`). -/
theorem ans_top_of_hom (hG : P.Completes G) (htop : P.Completes P.top) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  rw [ans_iff_sat htop]
  exact (toTopHom hG).sentence_of_posEx (routeFml_posEx S T ℓ) ((ans_iff_sat hG S T ℓ).1 h)

end

/-- **Possible yes by one evaluation at the top**, derived from preservation: over the completions of a
presentation that has one, `yes` is possible for a route question iff the route sentence holds in
the top completion. -/
theorem possYes_iff_of_hom (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true)
    (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔ sat (compInterp P P.top) Assign.empty (routeFml S T ℓ) := by
  have htop := P.top_completes h1 h2
  rw [← ans_iff_sat htop]
  exact ⟨fun ⟨G, hG, h⟩ => ans_top_of_hom hG htop h, fun h => ⟨_, htop, h⟩⟩

end Cascade.Language.Completions
