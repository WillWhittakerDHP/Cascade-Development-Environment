import Form.Check
import Form.Ops
import Cascade.Verdict
import Mathlib.Data.List.Sections
import Mathlib.Data.List.Sublists

/-!
# Form.Witness — exact answers to Boolean questions over open completion families

## What this module decides

`Form.Pres.ask` decides one positive route question by two extremal searches, and only on
*resolved* presentations; `viabNoGiven` decides a positive/negative combination only where the
extremal completions happen to witness it.  This module decides **every Boolean combination** of
route and existence atoms — together with free propositional atoms (attribute values, modeled type
membership, slot instances) — over the completion family of **any well-declared presentation**,
exactly, with an explicit finite search bound.  Three constructions do the work.

1. **Exact one-shot preparation** (`resolveAlts`).  Every known connection is realized in a
   completion by a licensed connection between two holders below its endpoints, and every settled
   referent has a leaf owned by a holder below it.  Choosing those holders for every known
   connection and every settled referent that lacks a settled holder gives finitely many
   alternatives whose completion families **cover the presentation's family exactly**
   (`resolveAlts_exact`).  Each alternative is `resolved` (`resolveAlts_resolved`).  No existence
   evidence is invented: an alternative only names which holder realizes what every completion
   already realizes.  The number of alternatives is the product of the choice counts
   (`resolveAlts_length`).
2. **Canonical witnesses** (`canon`).  For a resolved alternative, the bottom completion plus one
   fresh walk per positive atom, following the owners of an actual walk, is itself a completion
   (`canon_completes`) and maps homomorphically into the completion it was read from
   (`canon_hom`).  Positive atoms therefore hold in it by construction, and every atom false in
   the completion it was read from is false in it.  This is the small-model property that extremal
   searches lack (`satLitsR_iff`).
3. **Fixed and free atoms** (`possibleR`).  On a resolved alternative an atom true in the bottom is
   true everywhere and an atom false in the top is false everywhere; only the remaining atoms are
   enumerated.

`sat P φ` decides "some completion and some valuation satisfy `φ`" (`sat_iff`), and `askQ`
returns the three-valued verdict of a polar question with a presupposition, using the core's own
`Cascade.Poss` / `Cascade.Verdict` (`askQ_eq`).  On every well-declared presentation and every
question naming only declared referents the result is a verdict: there is no `unsupported`
branch (`askQ_isSome`).  A question naming an undeclared number is malformed (`none`): an
undeclared number is an anonymous leaf, not something a question can name.  Unlike `ask`,
`askQ` does not presuppose that route endpoints exist: a route atom is false in a completion in
which an endpoint has no leaf, and a question that presupposes existence says so in `pre`.

## Scope

Atoms are bounded positive-length route questions between declared referents, existence of a
referent, and free Boolean atoms.  The search is exponential in the number of positive structural
atoms and in their bounds; the sizes of the enumerations are stated in `Form.Progress`
(`assignments_length`, `shapeCombos_length`, `shapesOf_route_length_le`, `shapesOf_ex_length_le`,
`ext_length_le`).  No polynomial bound is claimed.
-/

namespace Form

/-! ## Atoms, valuations and formulas -/

/-- An atom of a question: a bounded route between declared referents, existence of a referent,
or a free Boolean (an attribute value, a modeled type membership, a numbered proposition). -/
inductive Atom where
  | route (S T : List Nat) (ℓ : Nat)
  | ex (x : Nat)
  | attr (a b : Nat)
  | mem (b : Nat) (t : String)
  | prop (k : Nat)
  /-- copy `copy` of the instance of domain slot `name` at referent arguments `args` (a free
  Boolean: used by the adequacy analysis, `Form.Adequacy`) -/
  | slot (name : String) (args : List Nat) (copy : Nat)
  deriving DecidableEq, Repr

/-- Structural atoms are read in the completion; the others in the valuation. -/
def Atom.structural : Atom → Bool
  | .route .. => true
  | .ex _ => true
  | _ => false

/-- Values of the free Boolean atoms in one situation. -/
structure Val where
  attr : Nat → Nat → Bool
  mem : Nat → String → Bool
  prop : Nat → Bool
  slot : String → List Nat → Nat → Bool

namespace Pres

/-- `x` exists in `G`: it has a leaf. -/
def Exists (P : Pres) (G : Comp) (x : Nat) : Prop := ∃ a ∈ G.leaves, P.den G x a

/-- What an atom means in one situation `(G, v)`. -/
def AHolds (P : Pres) (G : Comp) (v : Val) : Atom → Prop
  | .route S T ℓ => P.Ans G S T ℓ
  | .ex x => P.Exists G x
  | .attr a b => v.attr a b = true
  | .mem b t => v.mem b t = true
  | .prop k => v.prop k = true
  | .slot n args c => v.slot n args c = true

theorem AHolds_tree {P Q : Pres} (h : SameTree P Q) (G : Comp) (v : Val) (a : Atom) :
    Q.AHolds G v a ↔ P.AHolds G v a := by
  cases a <;> simp only [AHolds, Ans, Exists, h.den]

open Classical in
/-- The truth value of an atom in one situation (classical; used only in statements). -/
noncomputable def truth (P : Pres) (G : Comp) (v : Val) (a : Atom) : Bool := decide (P.AHolds G v a)

theorem truth_iff {P : Pres} {G : Comp} {v : Val} {a : Atom} : P.truth G v a = true ↔ P.AHolds G v a := by
  simp [truth]

end Pres

/-- Boolean combinations of atoms. -/
inductive Lf where
  | tt
  | ff
  | atom (a : Atom)
  | not (p : Lf)
  | and (p q : Lf)
  | or (p q : Lf)
  deriving DecidableEq, Repr

namespace Lf

/-- Declarative meaning in one situation. -/
def holds (P : Pres) (G : Comp) (v : Val) : Lf → Prop
  | tt => True
  | ff => False
  | atom a => P.AHolds G v a
  | not p => ¬ holds P G v p
  | and p q => holds P G v p ∧ holds P G v q
  | or p q => holds P G v p ∨ holds P G v q

/-- Propositional evaluation under an assignment of atoms. -/
def eval (τ : Atom → Bool) : Lf → Bool
  | tt => true
  | ff => false
  | atom a => τ a
  | not p => !eval τ p
  | and p q => eval τ p && eval τ q
  | or p q => eval τ p || eval τ q

def atoms : Lf → List Atom
  | tt => []
  | ff => []
  | atom a => [a]
  | not p => atoms p
  | and p q => atoms p ++ atoms q
  | or p q => atoms p ++ atoms q

def imp (p q : Lf) : Lf := or (not p) q

def conj : List Lf → Lf
  | [] => tt
  | p :: ps => and p (conj ps)

def disj : List Lf → Lf
  | [] => ff
  | p :: ps => or p (disj ps)

theorem eval_congr {τ τ' : Atom → Bool} : ∀ φ : Lf, (∀ a ∈ φ.atoms, τ a = τ' a) → φ.eval τ = φ.eval τ'
  | tt, _ => rfl
  | ff, _ => rfl
  | atom a, h => h a (by simp [atoms])
  | not p, h => by simp only [eval]; rw [eval_congr p (fun a ha => h a (by simpa [atoms] using ha))]
  | and p q, h => by
    simp only [eval]
    rw [eval_congr p (fun a ha => h a (by simp [atoms, ha])),
      eval_congr q (fun a ha => h a (by simp [atoms, ha]))]
  | or p q, h => by
    simp only [eval]
    rw [eval_congr p (fun a ha => h a (by simp [atoms, ha])),
      eval_congr q (fun a ha => h a (by simp [atoms, ha]))]

theorem holds_iff_eval (P : Pres) (G : Comp) (v : Val) :
    ∀ φ : Lf, φ.holds P G v ↔ φ.eval (P.truth G v) = true
  | tt => by simp [holds, eval]
  | ff => by simp [holds, eval]
  | atom a => by simp [holds, eval, Pres.truth_iff]
  | not p => by simp [holds, eval, holds_iff_eval P G v p]
  | and p q => by simp [holds, eval, holds_iff_eval P G v p, holds_iff_eval P G v q]
  | or p q => by simp [holds, eval, holds_iff_eval P G v p, holds_iff_eval P G v q]

theorem holds_tree {P Q : Pres} (h : Pres.SameTree P Q) (G : Comp) (v : Val) :
    ∀ φ : Lf, φ.holds Q G v ↔ φ.holds P G v
  | tt => Iff.rfl
  | ff => Iff.rfl
  | atom a => Pres.AHolds_tree h G v a
  | not p => by simp only [holds, holds_tree h G v p]
  | and p q => by simp only [holds, holds_tree h G v p, holds_tree h G v q]
  | or p q => by simp only [holds, holds_tree h G v p, holds_tree h G v q]

theorem holds_conj {P : Pres} {G : Comp} {v : Val} :
    ∀ ps : List Lf, (conj ps).holds P G v ↔ ∀ p ∈ ps, p.holds P G v
  | [] => by simp [conj, holds]
  | p :: ps => by simp [conj, holds, holds_conj ps]

theorem holds_disj {P : Pres} {G : Comp} {v : Val} :
    ∀ ps : List Lf, (disj ps).holds P G v ↔ ∃ p ∈ ps, p.holds P G v
  | [] => by simp [disj, holds]
  | p :: ps => by simp [disj, holds, holds_disj ps]

theorem holds_imp {P : Pres} {G : Comp} {v : Val} {p q : Lf} :
    (imp p q).holds P G v ↔ (p.holds P G v → q.holds P G v) := by
  simp only [imp, holds]; tauto

end Lf

namespace Pres
variable (P : Pres)

/-! ## 1. Exact one-shot preparation -/

/-- The holders below `x`: holders `h` with `x` among `h` and its declared wholes. -/
def holdersBelow (x : Nat) : List Nat := P.holders.filter (fun h => decide (x ∈ P.ups h))

theorem mem_holdersBelow {x h : Nat} : h ∈ P.holdersBelow x ↔ P.isHolder h = true ∧ x ∈ P.ups h := by
  simp only [holdersBelow, List.mem_filter, P.mem_holders, decide_eq_true_eq]

/-- A known connection already attached to two holders by a licensed connection. -/
def attachedB (e : Edge) : Bool := P.isHolder e.1 && P.isHolder e.2 && P.lic (some e.1) (some e.2)

/-- The exact choices for how a known connection is realized: itself, if already attached;
otherwise every licensed pair of holders below its endpoints. -/
def kChoices (e : Edge) : List Edge :=
  if P.attachedB e then [e]
  else (P.holdersBelow e.1).flatMap (fun h =>
    ((P.holdersBelow e.2).filter (fun h' => P.lic (some h) (some h'))).map (fun h' => (h, h')))

theorem kChoices_spec {e k : Edge} (hk : k ∈ P.kChoices e) :
    P.isHolder k.1 = true ∧ P.isHolder k.2 = true ∧ e.1 ∈ P.ups k.1 ∧ e.2 ∈ P.ups k.2 ∧
      P.lic (some k.1) (some k.2) = true := by
  unfold kChoices at hk
  split at hk
  · rename_i ha
    simp only [List.mem_singleton] at hk; subst hk
    simp only [attachedB, Bool.and_eq_true] at ha
    exact ⟨ha.1.1, ha.1.2, P.self_mem_ups _, P.self_mem_ups _, ha.2⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, mem_holdersBelow] at hk
    obtain ⟨h, ⟨hh, hx⟩, h', ⟨⟨hh', hy⟩, hl⟩, rfl⟩ := hk
    exact ⟨hh, hh', hx, hy, hl⟩

/-- Some settled holder lies below `x`. -/
def settledBelow (x : Nat) : Bool :=
  P.holders.any (fun h => !decide (h ∈ P.unsettled) && decide (x ∈ P.ups h))

/-- Settled referents with no settled holder below: their existence is a genuine disjunction over
the holders below them. -/
def lacking : List Nat := P.refs.filter (fun x => !decide (x ∈ P.unsettled) && !P.settledBelow x)

/-- The alternative for one choice: known connections replaced by the chosen holder pairs; the
chosen holders recorded as existing. -/
def withChoice (ks : List Edge) (gs : List Nat) : Pres :=
  { P with known := ks,
           unsettled := P.unsettled.filter (fun x =>
             !(ks.any (fun k => k.1 == x || k.2 == x)) && !decide (x ∈ gs)) }

/-- **The exact alternatives** (one-shot, no fuel). -/
def resolveAlts : List Pres :=
  (P.known.map P.kChoices).sections.flatMap (fun ks =>
    (P.lacking.map P.holdersBelow).sections.map (fun gs => P.withChoice ks gs))

theorem tree_withChoice (ks : List Edge) (gs : List Nat) : SameTree P (P.withChoice ks gs) :=
  ⟨rfl, rfl, rfl⟩

theorem lic_withChoice (ks : List Edge) (gs : List Nat) (oa oc : Option Nat) :
    (P.withChoice ks gs).lic oa oc = P.lic oa oc :=
  lic_congr (P.tree_withChoice ks gs) rfl rfl rfl oa oc

theorem mem_unsettled_withChoice {ks : List Edge} {gs : List Nat} {x : Nat} :
    x ∈ (P.withChoice ks gs).unsettled ↔
      x ∈ P.unsettled ∧ (∀ k ∈ ks, k.1 ≠ x ∧ k.2 ≠ x) ∧ x ∉ gs := by
  simp only [withChoice, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or, decide_eq_false_iff_not]

theorem mem_resolveAlts {A : Pres} :
    A ∈ P.resolveAlts ↔ ∃ ks gs, List.Forall₂ (fun k e => k ∈ P.kChoices e) ks P.known ∧
      List.Forall₂ (fun g x => g ∈ P.holdersBelow x) gs P.lacking ∧ A = P.withChoice ks gs := by
  simp only [resolveAlts, List.mem_flatMap, List.mem_map, List.mem_sections,
    List.forall₂_map_right_iff]
  constructor
  · rintro ⟨ks, hks, gs, hgs, rfl⟩; exact ⟨ks, gs, hks, hgs, rfl⟩
  · rintro ⟨ks, gs, hks, hgs, rfl⟩; exact ⟨ks, hks, gs, hgs, rfl⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => fun _ h => absurd h (List.not_mem_nil)
  | _, _, .cons hab h => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_right h b hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil => fun _ h => absurd h (List.not_mem_nil)
  | _, _, .cons hab h => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_left h a ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_map_self {α β : Type} {R : β → α → Prop} (f : α → β) :
    ∀ (l : List α), (∀ a ∈ l, R (f a) a) → List.Forall₂ R (l.map f) l
  | [], _ => .nil
  | a :: l, h => .cons (h a (List.mem_cons_self ..)) (forall₂_map_self f l (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Every alternative has the same declared tree. -/
theorem resolveAlts_tree {A : Pres} (hA : A ∈ P.resolveAlts) : SameTree P A := by
  obtain ⟨ks, gs, -, -, rfl⟩ := (P.mem_resolveAlts).1 hA; exact P.tree_withChoice ks gs

/-- **Every alternative is resolved.** -/
theorem resolveAlts_resolved {A : Pres} (hA : A ∈ P.resolveAlts) : A.resolved = true := by
  obtain ⟨ks, gs, hks, hgs, rfl⟩ := (P.mem_resolveAlts).1 hA
  have ht := P.tree_withChoice ks gs
  have hk : ∀ k ∈ ks, P.isHolder k.1 = true ∧ P.isHolder k.2 = true ∧
      P.lic (some k.1) (some k.2) = true := by
    intro k hk
    obtain ⟨e, -, hke⟩ := forall₂_left hks k hk
    obtain ⟨h1, h2, -, -, h5⟩ := P.kChoices_spec hke
    exact ⟨h1, h2, h5⟩
  have hg : ∀ g ∈ gs, P.isHolder g = true := by
    intro g hg
    obtain ⟨x, -, hgx⟩ := forall₂_left hgs g hg
    exact ((P.mem_holdersBelow).1 hgx).1
  simp only [resolved, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨fun k hk' => ?_, fun x hx => ?_⟩
  · change k ∈ ks at hk'
    obtain ⟨h1, h2, h3⟩ := hk k hk'
    refine ⟨⟨⟨⟨by rw [ht.isHolder]; exact h1, by rw [ht.isHolder]; exact h2⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hm; exact ((P.mem_unsettled_withChoice).1 hm).2.1 k hk' |>.1 rfl
    · intro hm; exact ((P.mem_unsettled_withChoice).1 hm).2.1 k hk' |>.2 rfl
    · rw [P.lic_withChoice]; exact h3
  · change x ∈ P.refs at hx
    by_cases hxu : x ∈ (P.withChoice ks gs).unsettled
    · exact Or.inl hxu
    · right
      -- the witness holder
      have key : ∃ h, P.isHolder h = true ∧ h ∉ (P.withChoice ks gs).unsettled ∧ x ∈ P.ups h := by
        by_cases hxP : x ∈ P.unsettled
        · -- `x` was removed: it is a chosen endpoint or a chosen holder, hence a holder itself
          have hm := (P.mem_unsettled_withChoice (ks := ks) (gs := gs) (x := x))
          have : ¬ ((∀ k ∈ ks, k.1 ≠ x ∧ k.2 ≠ x) ∧ x ∉ gs) := fun h => hxu (hm.2 ⟨hxP, h⟩)
          by_cases hgx : x ∈ gs
          · exact ⟨x, hg x hgx, hxu, P.self_mem_ups x⟩
          · have : ∃ k ∈ ks, k.1 = x ∨ k.2 = x := by
              by_contra hn; simp only [not_exists, not_and, not_or] at hn
              exact this ⟨fun k hk => hn k hk, hgx⟩
            obtain ⟨k, hk', h⟩ := this
            rcases h with rfl | rfl
            · exact ⟨k.1, (hk k hk').1, hxu, P.self_mem_ups _⟩
            · exact ⟨k.2, (hk k hk').2.1, hxu, P.self_mem_ups _⟩
        · by_cases hsb : P.settledBelow x = true
          · simp only [settledBelow, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq] at hsb
            obtain ⟨h, hh, hu, hxh⟩ := hsb
            exact ⟨h, (P.mem_holders).1 hh, fun hm => hu ((P.mem_unsettled_withChoice).1 hm).1, hxh⟩
          · have hl : x ∈ P.lacking := by
              simp only [lacking, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not]
              exact ⟨hx, hxP, by simpa using hsb⟩
            obtain ⟨g, hgm, hgx⟩ := forall₂_right hgs x hl
            obtain ⟨hgh, hxg⟩ := (P.mem_holdersBelow).1 hgx
            exact ⟨g, hgh, fun hm => ((P.mem_unsettled_withChoice).1 hm).2.2 hgm, hxg⟩
      obtain ⟨h, hh, hu, hxh⟩ := key
      refine ⟨h, ?_, hu, by rw [ht.ups]; exact hxh⟩
      rw [(P.withChoice ks gs).mem_holders, ht.isHolder]; exact hh

/-- **The alternatives cover the family exactly.** -/
theorem resolveAlts_exact (hs : P.struct = true) (G : Comp) :
    P.Completes G ↔ ∃ A ∈ P.resolveAlts, A.Completes G := by
  constructor
  · intro hG
    -- realize every known connection by holders
    have hkc : ∀ e ∈ P.known, ∃ k, k ∈ P.kChoices e ∧ P.Realizes G k ∧ P.Exists G k.1 ∧ P.Exists G k.2 := by
      intro e he
      obtain ⟨f, hf, ⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩ := hG.kn e he
      obtain ⟨l1, l2⟩ := hG.edges f hf
      have hh1 := (hG.own _ l1 o1 ho1).1
      have hh2 := (hG.own _ l2 o2 ho2).1
      have hl : P.lic (some o1) (some o2) = true := by have := hG.lic f hf; rwa [ho1, ho2] at this
      by_cases ha : P.attachedB e = true
      · refine ⟨e, by simp [kChoices, ha], ⟨f, hf, ⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩,
          ⟨f.1, l1, o1, ho1, h1⟩, ⟨f.2, l2, o2, ho2, h2⟩⟩
      · refine ⟨(o1, o2), ?_, ⟨f, hf, ⟨o1, ho1, P.self_mem_ups _⟩, ⟨o2, ho2, P.self_mem_ups _⟩⟩,
          ⟨f.1, l1, o1, ho1, P.self_mem_ups _⟩, ⟨f.2, l2, o2, ho2, P.self_mem_ups _⟩⟩
        simp only [kChoices, Bool.not_eq_true] at ha ⊢
        simp only [ha, Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_map,
          List.mem_filter, mem_holdersBelow]
        exact ⟨o1, ⟨hh1, h1⟩, o2, ⟨⟨hh2, h2⟩, hl⟩, rfl⟩
    choose! kc hkc using hkc
    have hgc : ∀ x ∈ P.lacking, ∃ g, g ∈ P.holdersBelow x ∧ P.Exists G g := by
      intro x hx
      simp only [lacking, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hx
      obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x hx.1 hx.2.1
      exact ⟨o, (P.mem_holdersBelow).2 ⟨(hG.own a ha o ho).1, hxo⟩, a, ha, o, ho, P.self_mem_ups _⟩
    choose! gc hgc using hgc
    refine ⟨P.withChoice (P.known.map kc) (P.lacking.map gc), (P.mem_resolveAlts).2
      ⟨_, _, forall₂_map_self kc _ (fun e he => (hkc e he).1),
        forall₂_map_self gc _ (fun x hx => (hgc x hx).1), rfl⟩, ?_⟩
    have ht := P.tree_withChoice (P.known.map kc) (P.lacking.map gc)
    refine ⟨hG.edges, fun a ha o ho => by rw [ht.isHolder, ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hyu => ?_, fun e he => by rw [P.lic_withChoice]; exact hG.lic e he, fun k hk => ?_⟩
    · have hyr : y ∈ P.refs := hy
      by_cases hyP : y ∈ P.unsettled
      · have hm := (P.mem_unsettled_withChoice (ks := P.known.map kc) (gs := P.lacking.map gc) (x := y))
        have : ¬ ((∀ k ∈ P.known.map kc, k.1 ≠ y ∧ k.2 ≠ y) ∧ y ∉ P.lacking.map gc) :=
          fun h => hyu (hm.2 ⟨hyP, h⟩)
        by_cases hgy : y ∈ P.lacking.map gc
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hgy
          obtain ⟨a, ha, hd⟩ := (hgc x hx).2
          exact ⟨a, ha, (ht.den G _ a).2 hd⟩
        · have : ∃ k ∈ P.known.map kc, k.1 = y ∨ k.2 = y := by
            by_contra hn; simp only [not_exists, not_and, not_or] at hn; exact this ⟨fun k hk => hn k hk, hgy⟩
          obtain ⟨k, hk, hky⟩ := this
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
          obtain ⟨-, -, ⟨a, ha, hd⟩, ⟨b, hb, hd'⟩⟩ := hkc e he
          rcases hky with rfl | rfl
          · exact ⟨a, ha, (ht.den G _ a).2 hd⟩
          · exact ⟨b, hb, (ht.den G _ b).2 hd'⟩
      · obtain ⟨a, ha, hd⟩ := hG.pres y hyr hyP
        exact ⟨a, ha, (ht.den G y a).2 hd⟩
    · change k ∈ P.known.map kc at hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
      obtain ⟨-, ⟨f, hf, h1, h2⟩, -, -⟩ := hkc e he
      exact ⟨f, hf, (ht.den G _ _).2 h1, (ht.den G _ _).2 h2⟩
  · rintro ⟨A, hA, hG⟩
    obtain ⟨ks, gs, hks, hgs, rfl⟩ := (P.mem_resolveAlts).1 hA
    have ht := P.tree_withChoice ks gs
    refine ⟨hG.edges, fun a ha o ho => by rw [← ht.isHolder, ← ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hyu => ?_, fun e he => by rw [← P.lic_withChoice ks gs]; exact hG.lic e he,
      fun e he => ?_⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres y hy (fun hm => hyu ((P.mem_unsettled_withChoice).1 hm).1)
      exact ⟨a, ha, (ht.den G y a).1 hd⟩
    · obtain ⟨k, hk, hke⟩ := forall₂_right hks e he
      obtain ⟨-, -, hx, hy, -⟩ := P.kChoices_spec hke
      obtain ⟨f, hf, ⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩ := hG.kn k hk
      obtain ⟨l1, l2⟩ := hG.edges f hf
      have r1 : o1 ∈ P.refs := P.mem_refs_of_isHolder (by
        have := (hG.own _ l1 o1 ho1).1; rwa [ht.isHolder] at this)
      have r2 : o2 ∈ P.refs := P.mem_refs_of_isHolder (by
        have := (hG.own _ l2 o2 ho2).1; rwa [ht.isHolder] at this)
      rw [ht.ups] at h1 h2
      exact ⟨f, hf, ⟨o1, ho1, (P.struct_up hs r1 h1).2.1 _ hx⟩, ⟨o2, ho2, (P.struct_up hs r2 h2).2.1 _ hy⟩⟩

theorem resolveAlts_struct {A : Pres} (hA : A ∈ P.resolveAlts) : A.struct = P.struct :=
  (P.resolveAlts_tree hA).struct

theorem sum_replicate_nat (n k : Nat) : (List.replicate n k).sum = n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem length_sections {α : Type} : ∀ L : List (List α), (List.sections L).length = (L.map List.length).prod
  | [] => rfl
  | l :: L => by
    rw [List.sections, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.map_cons, List.prod_cons, length_sections L]
    rw [sum_replicate_nat, Nat.mul_comm]


/-- **The number of alternatives** is the product of the choice counts (a finite measure fixed by
the input; no fuel). -/
theorem resolveAlts_length : P.resolveAlts.length =
    (P.known.map (fun e => (P.kChoices e).length)).prod *
      (P.lacking.map (fun x => (P.holdersBelow x).length)).prod := by
  simp only [resolveAlts, List.length_flatMap, List.length_map, List.map_const', length_sections,
    List.map_map]
  rw [sum_replicate_nat]
  rfl

/-! ## 2. The bottom maps into every completion (the map of `bot_ans`, exposed) -/

theorem bot_hom (hs : P.struct = true) {G : Comp} (hG : P.Completes G) :
    ∃ f : Nat → Nat, (∀ a, a < P.base → f a = a) ∧ (∀ e ∈ P.botE, (f e.1, f e.2) ∈ G.E) ∧
      (∀ a ∈ P.botLeaves, f a ∈ G.leaves ∧ ∀ z, P.den P.bot z a → P.den G z (f a)) := by
  have hg : ∀ i, ∃ g : Edge, i < P.known.length →
      g ∈ G.E ∧ P.den G (P.kE i).1 g.1 ∧ P.den G (P.kE i).2 g.2 := by
    intro i
    by_cases hi : i < P.known.length
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn _ (P.kE_mem hi); exact ⟨f, fun _ => ⟨hf, h1, h2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose g hg using hg
  have hc : ∀ h, ∃ c : Nat, h ∈ P.coreHolders → c ∈ G.leaves ∧ P.den G h c := by
    intro h
    by_cases hh : h ∈ P.coreHolders
    · obtain ⟨hH, hm⟩ := (P.mem_coreHolders).1 hh
      obtain ⟨a, ha, hd⟩ := hG.pres h (P.mem_refs_of_isHolder hH) hm
      exact ⟨a, fun _ => ⟨ha, hd⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose c hc using hc
  let f : Nat → Nat := fun a =>
    if a < P.base then a
    else if a < P.base + 2 * P.known.length then
      (if (a - P.base) % 2 = 0 then (g ((a - P.base) / 2)).1 else (g ((a - P.base) / 2)).2)
    else c (a - P.base - 2 * P.known.length)
  have fsrc : ∀ i < P.known.length, f (P.srcLeaf i) = (g i).1 := by
    intro i hi
    obtain ⟨hgE, hd1, _⟩ := hg i hi
    unfold srcLeaf
    split
    · rename_i hp
      have hlt := P.point_lt_base hp
      simp only [f, hlt, ite_true]
      exact (P.point_leaf hs hG hp (hG.edges _ hgE).1 hd1).symm
    · have h1 : ¬ P.base + 2 * i < P.base := by omega
      have h2 : P.base + 2 * i < P.base + 2 * P.known.length := by omega
      have h3 : (P.base + 2 * i - P.base) % 2 = 0 := by omega
      have h4 : (P.base + 2 * i - P.base) / 2 = i := by omega
      simp only [f, h1, h2, h3, h4, ite_false, ite_true]
  have fdst : ∀ i < P.known.length, f (P.dstLeaf i) = (g i).2 := by
    intro i hi
    obtain ⟨hgE, _, hd2⟩ := hg i hi
    unfold dstLeaf
    split
    · rename_i hp
      have hlt := P.point_lt_base hp
      simp only [f, hlt, ite_true]
      exact (P.point_leaf hs hG hp (hG.edges _ hgE).2 hd2).symm
    · have h1 : ¬ P.base + 2 * i + 1 < P.base := by omega
      have h2 : P.base + 2 * i + 1 < P.base + 2 * P.known.length := by omega
      have h3 : ¬ (P.base + 2 * i + 1 - P.base) % 2 = 0 := by omega
      have h4 : (P.base + 2 * i + 1 - P.base) / 2 = i := by omega
      simp only [f, h1, h2, h3, h4, ite_false, ite_true]
  have fcore : ∀ h ∈ P.coreHolders, f (P.core h) = c h := by
    intro h hh
    obtain ⟨hcl, hcd⟩ := hc h hh
    unfold core
    split
    · rename_i hp
      simp only [f, P.point_lt_base hp, ite_true]
      exact (P.point_leaf hs hG hp hcl hcd).symm
    · have h1 : ¬ P.base + 2 * P.known.length + h < P.base := by omega
      have h2 : ¬ P.base + 2 * P.known.length + h < P.base + 2 * P.known.length := by omega
      have h3 : P.base + 2 * P.known.length + h - P.base - 2 * P.known.length = h := by omega
      simp only [f, h1, h2, h3, ite_false]
  refine ⟨f, fun a ha => by simp [f, ha], ?_, ?_⟩
  · intro e he
    simp only [botE, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only
    rw [fsrc i hi, fdst i hi]; exact (hg i hi).1
  · intro a ha
    refine ⟨?_, fun z hd => ?_⟩
    · rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
      · rw [fsrc i hi]; exact (hG.edges _ (hg i hi).1).1
      · rw [fdst i hi]; exact (hG.edges _ (hg i hi).1).2
      · rw [fcore h hh]; exact (hc h hh).1
    · obtain ⟨o, ho, hzo⟩ := hd
      change P.botOwner a = some o at ho
      rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
      · rw [P.botOwner_src hi, Option.some.injEq] at ho; subst ho
        obtain ⟨hgE, hd1, _⟩ := hg i hi
        rw [fsrc i hi]; exact P.den_up hs hG (hG.edges _ hgE).1 hd1 hzo
      · rw [P.botOwner_dst hi, Option.some.injEq] at ho; subst ho
        obtain ⟨hgE, _, hd2⟩ := hg i hi
        rw [fdst i hi]; exact P.den_up hs hG (hG.edges _ hgE).2 hd2 hzo
      · rw [P.botOwner_core hh, Option.some.injEq] at ho; subst ho
        obtain ⟨hcl, hcd⟩ := hc h hh
        rw [fcore h hh]; exact P.den_up hs hG hcl hcd hzo

/-! ## 3. Canonical witnesses: the bottom plus fresh walks -/

/-- A piece: the owners along one fresh walk (`none` = an undeclared exterior leaf). -/
abbrev Piece := List (Option Nat)

/-- Fresh leaves are numbered from here, above every leaf of the bottom completion. -/
def freshBase : Nat := P.base + 2 * P.known.length + P.hub

/-- The stride of the fresh numbering: larger than every piece. -/
def stride (σ : List Piece) : Nat := (σ.map List.length).foldr max 0 + 1

/-- The owner at position `j` of piece `i`. -/
def posOf (σ : List Piece) (i j : Nat) : Option Nat := (σ.getD i []).getD j none

/-- The leaf at position `j` of piece `i`: a point is its own leaf; otherwise a fresh leaf. -/
def pLeaf (M i j : Nat) : Option Nat → Nat
  | some p => if P.isPoint p then p else P.freshBase + i * M + j
  | none => P.freshBase + i * M + j

def pieceLeaves (σ : List Piece) : List Nat :=
  (List.range σ.length).flatMap (fun i =>
    (List.range (σ.getD i []).length).map (fun j => P.pLeaf (stride σ) i j (posOf σ i j)))

def pieceEdges (σ : List Piece) : List Edge :=
  (List.range σ.length).flatMap (fun i =>
    (List.range ((σ.getD i []).length - 1)).map (fun j =>
      (P.pLeaf (stride σ) i j (posOf σ i j), P.pLeaf (stride σ) i (j + 1) (posOf σ i (j + 1)))))

def cOwner (σ : List Piece) (a : Nat) : Option Nat :=
  if a < P.freshBase then P.botOwner a
  else posOf σ ((a - P.freshBase) / stride σ) ((a - P.freshBase) % stride σ)

/-- **The canonical witness** of a resolved presentation for the pieces `σ`. -/
def canon (σ : List Piece) : Comp :=
  ⟨P.botLeaves ++ P.pieceLeaves σ, P.cOwner σ, P.botE ++ P.pieceEdges σ⟩

theorem getD_out {α : Type} {l : List α} {i : Nat} {d : α} (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_in {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem len_le_foldr_max : ∀ (L : List Nat) (n : Nat), n ∈ L → n ≤ L.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | m :: L, n, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (len_le_foldr_max L n h) (le_max_right _ _)

theorem lt_stride {σ : List Piece} {i j : Nat} (hj : j < (σ.getD i []).length) : j < stride σ := by
  unfold stride
  have hi : i < σ.length := by
    by_contra h; rw [getD_out (by omega)] at hj; simp at hj
  have hm : (σ.getD i []).length ∈ σ.map List.length := by
    rw [getD_in hi]; exact List.mem_map_of_mem (List.getElem_mem hi)
  have := len_le_foldr_max _ _ hm
  omega

theorem hub_pos : 0 < P.hub := by unfold hub; omega

theorem hub_lt_freshBase : P.hub < P.freshBase := by unfold freshBase base; omega

theorem base_lt_freshBase : P.base < P.freshBase := by
  have := P.hub_pos; unfold freshBase; omega

theorem refs_lt_freshBase {x : Nat} (hx : x ∈ P.refs) : x < P.freshBase :=
  lt_trans (P.lt_hub hx) P.hub_lt_freshBase

theorem botLeaves_lt {a : Nat} (ha : a ∈ P.botLeaves) : a < P.freshBase := by
  have hb : P.hub < P.base := by unfold base; omega
  rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
  · unfold srcLeaf; split
    · rename_i hp; exact lt_trans (P.point_lt_base hp) P.base_lt_freshBase
    · unfold freshBase; omega
  · unfold dstLeaf; split
    · rename_i hp; exact lt_trans (P.point_lt_base hp) P.base_lt_freshBase
    · unfold freshBase; omega
  · unfold core; split
    · rename_i hp; exact lt_trans (P.point_lt_base hp) P.base_lt_freshBase
    · have := P.lt_hub (P.mem_refs_of_isHolder ((P.mem_coreHolders).1 hh).1)
      unfold freshBase; omega

theorem cOwner_low {σ : List Piece} {a : Nat} (ha : a < P.freshBase) : P.cOwner σ a = P.botOwner a := by
  simp [cOwner, ha]

theorem cOwner_fresh {σ : List Piece} {i j : Nat} (hj : j < (σ.getD i []).length) :
    P.cOwner σ (P.freshBase + i * stride σ + j) = posOf σ i j := by
  have hM := lt_stride hj
  have h1 : ¬ P.freshBase + i * stride σ + j < P.freshBase := by omega
  have h2 : P.freshBase + i * stride σ + j - P.freshBase = j + stride σ * i := by
    rw [Nat.mul_comm]; omega
  simp only [cOwner, h1, ite_false, h2]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hM, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]

/-- Valid pieces: every owner is a holder or the exterior, and consecutive owners are licensed. -/
def ValidPieces (σ : List Piece) : Prop :=
  (∀ i j h, posOf σ i j = some h → j < (σ.getD i []).length → P.isHolder h = true) ∧
  (∀ i j, j + 1 < (σ.getD i []).length → P.lic (posOf σ i j) (posOf σ i (j + 1)) = true)

theorem cOwner_pLeaf {σ : List Piece} (hv : P.ValidPieces σ) {i j : Nat} (hj : j < (σ.getD i []).length) :
    P.cOwner σ (P.pLeaf (stride σ) i j (posOf σ i j)) = posOf σ i j := by
  cases ho : posOf σ i j with
  | none => simp only [pLeaf]; rw [P.cOwner_fresh hj, ho]
  | some p =>
    simp only [pLeaf]
    split
    · rename_i hp
      have hpr : p ∈ P.refs := P.mem_refs_of_isHolder (hv.1 i j p ho hj)
      rw [P.cOwner_low (P.refs_lt_freshBase hpr)]
      have : p < P.base := P.point_lt_base hp
      simp [botOwner, this, hp]
    · rw [P.cOwner_fresh hj, ho]

theorem mem_pieceLeaves {σ : List Piece} {a : Nat} :
    a ∈ P.pieceLeaves σ ↔ ∃ i j, j < (σ.getD i []).length ∧ a = P.pLeaf (stride σ) i j (posOf σ i j) := by
  simp only [pieceLeaves, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, -, j, hj, rfl⟩; exact ⟨i, j, hj, rfl⟩
  · rintro ⟨i, j, hj, rfl⟩
    have hi : i < σ.length := by
      by_contra h; rw [getD_out (by omega)] at hj; simp at hj
    exact ⟨i, hi, j, hj, rfl⟩

theorem mem_pieceEdges {σ : List Piece} {e : Edge} :
    e ∈ P.pieceEdges σ ↔ ∃ i j, j + 1 < (σ.getD i []).length ∧
      e = (P.pLeaf (stride σ) i j (posOf σ i j), P.pLeaf (stride σ) i (j + 1) (posOf σ i (j + 1))) := by
  simp only [pieceEdges, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, -, j, hj, rfl⟩; exact ⟨i, j, by omega, rfl⟩
  · rintro ⟨i, j, hj, rfl⟩
    have hi : i < σ.length := by
      by_contra h; rw [getD_out (by omega)] at hj; simp at hj
    exact ⟨i, hi, j, by omega, rfl⟩

theorem den_canon_low {σ : List Piece} {x a : Nat} (ha : a < P.freshBase) :
    P.den (P.canon σ) x a ↔ P.den P.bot x a := by
  simp only [den, canon, bot, P.cOwner_low ha]

/-- **A canonical witness of valid pieces is a completion** (resolved presentations). -/
theorem canon_completes (hr : P.resolved = true) {σ : List Piece} (hv : P.ValidPieces σ) :
    P.Completes (P.canon σ) := by
  have hb := P.bot_completes hr
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hm => ?_, fun e he => ?_, fun e he => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2⟩ := hb.edges e he
      exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
    · obtain ⟨i, j, hj, rfl⟩ := (P.mem_pieceEdges).1 he
      exact ⟨List.mem_append_right _ ((P.mem_pieceLeaves).2 ⟨i, j, by omega, rfl⟩),
        List.mem_append_right _ ((P.mem_pieceLeaves).2 ⟨i, j + 1, hj, rfl⟩)⟩
  · rcases List.mem_append.1 ha with ha | ha
    · change P.cOwner σ a = some o at ho
      rw [P.cOwner_low (P.botLeaves_lt ha)] at ho
      exact hb.own a ha o ho
    · obtain ⟨i, j, hj, rfl⟩ := (P.mem_pieceLeaves).1 ha
      change P.cOwner σ _ = some o at ho
      rw [P.cOwner_pLeaf hv hj] at ho
      refine ⟨hv.1 i j o ho hj, fun hp => ?_⟩
      simp [pLeaf, ho, hp]
  · obtain ⟨a, ha, hd⟩ := hb.pres x hx hm
    exact ⟨a, List.mem_append_left _ ha, (P.den_canon_low (P.botLeaves_lt ha)).2 hd⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2⟩ := hb.edges e he
      change P.lic (P.cOwner σ e.1) (P.cOwner σ e.2) = true
      rw [P.cOwner_low (P.botLeaves_lt h1), P.cOwner_low (P.botLeaves_lt h2)]
      exact hb.lic e he
    · obtain ⟨i, j, hj, rfl⟩ := (P.mem_pieceEdges).1 he
      change P.lic (P.cOwner σ _) (P.cOwner σ _) = true
      rw [P.cOwner_pLeaf hv (by omega), P.cOwner_pLeaf hv hj]
      exact hv.2 i j hj
  · obtain ⟨f, hf, h1, h2⟩ := hb.kn e he
    obtain ⟨l1, l2⟩ := hb.edges f hf
    exact ⟨f, List.mem_append_left _ hf, (P.den_canon_low (P.botLeaves_lt l1)).2 h1,
      (P.den_canon_low (P.botLeaves_lt l2)).2 h2⟩

/-- Walks of pieces, read in a completion `G`: leaves with the pieces' owners, joined by
connections of `G`. -/
def WalksFor (G : Comp) (σ : List Piece) (ws : List (List Nat)) : Prop :=
  (∀ i j, j < (σ.getD i []).length → (ws.getD i []).getD j 0 ∈ G.leaves ∧
      G.owner ((ws.getD i []).getD j 0) = posOf σ i j) ∧
  (∀ i j, j + 1 < (σ.getD i []).length →
      ((ws.getD i []).getD j 0, (ws.getD i []).getD (j + 1) 0) ∈ G.E)

/-- **The canonical witness maps into the completion it was read from**, preserving connections,
leaves and denotation. -/
theorem canon_hom (hs : P.struct = true) (hr : P.resolved = true) {G : Comp} (hG : P.Completes G)
    {σ : List Piece} (hv : P.ValidPieces σ) {ws : List (List Nat)} (hw : WalksFor G σ ws) :
    ∃ h : Nat → Nat, (∀ e ∈ (P.canon σ).E, (h e.1, h e.2) ∈ G.E) ∧
      (∀ a ∈ (P.canon σ).leaves, h a ∈ G.leaves ∧ ∀ z, P.den (P.canon σ) z a → P.den G z (h a)) := by
  obtain ⟨f, fid, fE, fL⟩ := P.bot_hom hs hG
  let h : Nat → Nat := fun a =>
    if a < P.freshBase then f a
    else (ws.getD ((a - P.freshBase) / stride σ) []).getD ((a - P.freshBase) % stride σ) 0
  have hpiece : ∀ i j, j < (σ.getD i []).length →
      h (P.pLeaf (stride σ) i j (posOf σ i j)) = (ws.getD i []).getD j 0 := by
    intro i j hj
    have hM := lt_stride hj
    have dec : ∀ a, a = P.freshBase + i * stride σ + j →
        h a = (ws.getD i []).getD j 0 := by
      rintro a rfl
      have h1 : ¬ P.freshBase + i * stride σ + j < P.freshBase := by omega
      have h2 : P.freshBase + i * stride σ + j - P.freshBase = j + stride σ * i := by
        rw [Nat.mul_comm]; omega
      simp only [h, h1, ite_false, h2]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hM, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]
    cases ho : posOf σ i j with
    | none => exact dec _ (by simp [pLeaf])
    | some p =>
      simp only [pLeaf]
      split
      · rename_i hp
        have hpr : p ∈ P.refs := P.mem_refs_of_isHolder (hv.1 i j p ho hj)
        have hpb : p < P.base := P.point_lt_base hp
        simp only [h, P.refs_lt_freshBase hpr, ite_true, fid p hpb]
        obtain ⟨hl, hown⟩ := hw.1 i j hj
        rw [ho] at hown
        exact ((hG.own _ hl p hown).2 hp).symm
      · exact dec _ rfl
  refine ⟨h, fun e he => ?_, fun a ha => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨l1, l2⟩ := (P.bot_completes hr).edges e he
      have e1 : h e.1 = f e.1 := by simp [h, P.botLeaves_lt l1]
      have e2 : h e.2 = f e.2 := by simp [h, P.botLeaves_lt l2]
      rw [e1, e2]; exact fE e he
    · obtain ⟨i, j, hj, rfl⟩ := (P.mem_pieceEdges).1 he
      simp only
      rw [hpiece i j (by omega), hpiece i (j + 1) hj]
      exact hw.2 i j hj
  · rcases List.mem_append.1 ha with ha | ha
    · have e1 : h a = f a := by simp [h, P.botLeaves_lt ha]
      rw [e1]
      exact ⟨(fL a ha).1, fun z hz => (fL a ha).2 z ((P.den_canon_low (P.botLeaves_lt ha)).1 hz)⟩
    · obtain ⟨i, j, hj, rfl⟩ := (P.mem_pieceLeaves).1 ha
      rw [hpiece i j hj]
      obtain ⟨hl, hown⟩ := hw.1 i j hj
      refine ⟨hl, fun z ⟨o, ho, hzo⟩ => ⟨o, ?_, hzo⟩⟩
      change P.cOwner σ _ = some o at ho
      rw [P.cOwner_pLeaf hv hj] at ho
      rw [hown, ho]


/-! ## 4. The witness search on a resolved presentation -/

/-- Structural atoms, read in one complete structure. -/
def SHolds (G : Comp) : Atom → Prop
  | .route S T ℓ => P.Ans G S T ℓ
  | .ex x => P.Exists G x
  | _ => False

theorem AHolds_structural {G : Comp} {v : Val} {a : Atom} (h : a.structural = true) :
    P.AHolds G v a ↔ P.SHolds G a := by
  cases a <;> simp_all [Atom.structural, AHolds, SHolds]

/-- Executable existence test in one given structure. -/
def existsB (G : Comp) (x : Nat) : Bool := G.leaves.any (fun a => P.denB G x a)

theorem existsB_iff {G : Comp} {x : Nat} : P.existsB G x = true ↔ P.Exists G x := by
  simp [existsB, Exists, P.denB_iff]

/-- Executable structural atom test in one given structure. -/
def sAtomB (G : Comp) : Atom → Bool
  | .route S T ℓ => P.ansB G S T ℓ
  | .ex x => P.existsB G x
  | _ => false

theorem sAtomB_iff {G : Comp} (hG : P.Completes G) (a : Atom) : P.sAtomB G a = true ↔ P.SHolds G a := by
  cases a <;> simp [sAtomB, SHolds, P.ansB_iff hG, P.existsB_iff]

/-- The owners a piece may use: holders and the exterior. -/
def alpha : List (Option Nat) := P.holders.map some ++ [none]

/-- Licensed owner sequences of `k` further steps from `o`. -/
def ext : Nat → Option Nat → List Piece
  | 0, o => [[o]]
  | k + 1, o => (P.alpha.filter (fun o' => P.lic o o')).flatMap (fun o' => (ext k o').map (o :: ·))

theorem ext_spec : ∀ (k : Nat) (o : Option Nat) (l : Piece), l ∈ P.ext k o →
    l.length = k + 1 ∧ l.getD 0 none = o
  | 0, o, l, h => by simp only [ext, List.mem_singleton] at h; subst h; simp
  | k + 1, o, l, h => by
    simp only [ext, List.mem_flatMap, List.mem_filter, List.mem_map] at h
    obtain ⟨o', -, l', hl', rfl⟩ := h
    have := ext_spec k o' l' hl'
    simp [this.1]

theorem mem_ext : ∀ (k : Nat) (o : Option Nat) (l : Piece), l.length = k + 1 → l.getD 0 none = o →
    (∀ j, 1 ≤ j → j ≤ k → l.getD j none ∈ P.alpha) →
    (∀ j, j < k → P.lic (l.getD j none) (l.getD (j + 1) none) = true) → l ∈ P.ext k o
  | 0, o, l, hl, h0, _, _ => by
    match l, hl with
    | [a], _ => simp only [List.getD_cons_zero] at h0; subst h0; simp [ext]
  | k + 1, o, l, hl, h0, ha, hlic => by
    match l, hl with
    | a :: b :: l', hl' =>
      simp only [List.getD_cons_zero] at h0; subst h0
      simp only [ext, List.mem_flatMap, List.mem_filter, List.mem_map]
      refine ⟨b, ⟨by simpa using ha 1 (le_refl _) (by omega),
        by simpa using hlic 0 (by omega)⟩, b :: l', ?_, rfl⟩
      refine mem_ext k b (b :: l') (by simp at hl' ⊢; omega) rfl (fun j hj1 hjk => ?_) (fun j hj => ?_)
      · have := ha (j + 1) (by omega) (by omega); simpa using this
      · have := hlic (j + 1) (by omega); simpa using this

/-- The last owner of a piece lies below some referent of `T`. -/
def lastBelow (T : List Nat) (l : Piece) : Bool :=
  match l.getLast? with
  | some (some h) => T.any (fun y => decide (y ∈ P.ups h))
  | _ => false

/-- **The shapes enumerated for a positive atom**: for a route, every licensed owner sequence of
`1 … ℓ` steps from a holder below a source to a holder below a target; for existence, one holder
below the referent. -/
def shapesOf : Atom → List Piece
  | .route S T ℓ =>
    (P.holders.filter (fun h => S.any (fun x => decide (x ∈ P.ups h)))).flatMap (fun h =>
      (List.range ℓ).flatMap (fun k => (P.ext (k + 1) (some h)).filter (P.lastBelow T)))
  | .ex x => (P.holdersBelow x).map (fun h => [some h])
  | _ => [[]]

/-- **The witness search**: some combination of shapes for the positive atoms yields a canonical
witness that is a completion and satisfies every literal. -/
def satLitsR (pos neg : List Atom) : Bool :=
  (pos.map P.shapesOf).sections.any (fun σ =>
    P.completesB (P.canon σ) && pos.all (P.sAtomB (P.canon σ)) &&
      neg.all (fun a => !P.sAtomB (P.canon σ) a))

/-- A walk, read as a list of leaves. -/
theorem walk_list {E : List Edge} : ∀ {k a b : Nat}, Walk E k a b →
    ∃ w : List Nat, w.length = k + 1 ∧ w.getD 0 0 = a ∧ w.getD k 0 = b ∧
      ∀ j, j < k → (w.getD j 0, w.getD (j + 1) 0) ∈ E
  | _, _, _, .nil a => ⟨[a], rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | _, _, _, .cons (a := a) (k := k) he w => by
    obtain ⟨l, hl, h0, hk, hE⟩ := walk_list w
    refine ⟨a :: l, by simp [hl], rfl, by simpa using hk, fun j hj => ?_⟩
    cases j with
    | zero => show (a, l.getD 0 0) ∈ E; rw [h0]; exact he
    | succ j => simpa using hE j (by omega)

theorem walk_leaves {G : Comp} (hG : P.Completes G) {k : Nat} (hk : 1 ≤ k) {w : List Nat}
    (hE : ∀ j, j < k → (w.getD j 0, w.getD (j + 1) 0) ∈ G.E) :
    ∀ j, j ≤ k → w.getD j 0 ∈ G.leaves := by
  intro j hj
  by_cases hjk : j < k
  · exact (hG.edges _ (hE j hjk)).1
  · obtain rfl : j = k := by omega
    have := (hG.edges _ (hE (j - 1) (by omega))).2
    simpa [show j - 1 + 1 = j by omega] using this

theorem getD_map_lt {α β : Type} {f : α → β} {l : List α} {j : Nat} {d : α} {d' : β}
    (h : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  rw [getD_in (by simpa using h), getD_in h]; simp

/-- **Extraction**: a positive atom true in a completion yields an enumerated shape and a walk
of leaves of that completion with exactly the shape's owners. -/
theorem extract {G : Comp} (hG : P.Completes G) {a : Atom} (ha : a.structural = true) (h : P.SHolds G a) :
    ∃ (pc : Piece) (w : List Nat), pc ∈ P.shapesOf a ∧ w.length = pc.length ∧
      (∀ j, j < pc.length → w.getD j 0 ∈ G.leaves ∧ G.owner (w.getD j 0) = pc.getD j none) ∧
      (∀ j, j + 1 < pc.length → (w.getD j 0, w.getD (j + 1) 0) ∈ G.E) := by
  cases a with
  | route S T ℓ =>
    obtain ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, wk⟩ := h
    obtain ⟨w, hl, h0, hk, hE⟩ := walk_list wk
    have hlv := P.walk_leaves hG h1 hE
    refine ⟨w.map G.owner, w, ?_, by simp, fun j hj => ?_, fun j hj => ?_⟩
    · have hoH : P.isHolder o = true := (hG.own a (by rw [← h0]; exact hlv 0 (by omega)) o ho).1
      simp only [shapesOf, List.mem_flatMap, List.mem_filter, List.mem_range, P.mem_holders]
      refine ⟨o, ⟨hoH, by simpa using ⟨x, hx, hxo⟩⟩, k - 1, by omega, ?_, ?_⟩
      · rw [show k - 1 + 1 = k by omega]
        refine P.mem_ext k (some o) _ (by simp [hl]) ?_ (fun j hj1 hjk => ?_) (fun j hj => ?_)
        · rw [getD_map_lt (by omega), h0, ho]
        · rw [getD_map_lt (by omega)]
          cases hw : G.owner (w.getD j 0) with
          | none => simp [alpha]
          | some q =>
            have := (hG.own _ (hlv j hjk) q hw).1
            simp [alpha, P.mem_holders, this]
        · rw [getD_map_lt (by omega), getD_map_lt (by omega)]
          exact hG.lic _ (hE j hj)
      · simp only [lastBelow]
        have : (w.map G.owner).getLast? = some (some o') := by
          rw [List.getLast?_eq_getElem?]
          simp only [List.length_map, hl, Nat.add_sub_cancel, List.getElem?_map]
          rw [List.getElem?_eq_getElem (by omega)]
          simp only [Option.map_some, Option.some.injEq]
          rw [← getD_in (d := 0) (by omega), hk, ho']
        rw [this]; simpa using ⟨y, hy, hyo⟩
    · simp only [List.length_map] at hj
      refine ⟨hlv j (by omega), ?_⟩
      rw [getD_map_lt hj]
    · simp only [List.length_map] at hj
      exact hE j (by omega)
  | ex x =>
    obtain ⟨a, ha, o, ho, hxo⟩ := h
    refine ⟨[some o], [a], ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [shapesOf, List.mem_map, P.mem_holdersBelow]
      exact ⟨o, ⟨(hG.own a ha o ho).1, hxo⟩, rfl⟩
    · simp at hj; subst hj; simp [ha, ho]
    · simp at hj
  | attr _ _ => simp [Atom.structural] at ha
  | mem _ _ => simp [Atom.structural] at ha
  | prop _ => simp [Atom.structural] at ha
  | slot _ _ _ => simp [Atom.structural] at ha

/-- A piece of a canonical witness is a walk in it. -/
theorem piece_walk {σ : List Piece} {i : Nat} :
    ∀ j, j < (σ.getD i []).length →
      Walk (P.canon σ).E j (P.pLeaf (stride σ) i 0 (posOf σ i 0)) (P.pLeaf (stride σ) i j (posOf σ i j))
  | 0, _ => .nil _
  | j + 1, hj => by
    refine (piece_walk j (by omega)).snoc ?_
    exact List.mem_append_right _ ((P.mem_pieceEdges).2 ⟨i, j, hj, rfl⟩)

/-- **An enumerated shape holds in its canonical witness.** -/
theorem canon_realizes (hr : P.resolved = true) {σ : List Piece} (hv : P.ValidPieces σ) {i : Nat}
    {a : Atom} (hs : σ.getD i [] ∈ P.shapesOf a) (ha : a.structural = true) :
    P.SHolds (P.canon σ) a := by
  have hc := P.canon_completes hr hv
  cases a with
  | route S T ℓ =>
    simp only [shapesOf, List.mem_flatMap, List.mem_filter, List.mem_range, P.mem_holders] at hs
    obtain ⟨h, ⟨hh, hS⟩, k, hk, hext, hlast⟩ := hs
    obtain ⟨hlen, hhead⟩ := P.ext_spec (k + 1) (some h) _ hext
    simp only [List.any_eq_true, decide_eq_true_eq] at hS
    obtain ⟨x, hx, hxh⟩ := hS
    simp only [lastBelow] at hlast
    have hlast' : (σ.getD i []).getLast? = some (posOf σ i (k + 1)) := by
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
      unfold posOf
      exact congrArg some (getD_in (by omega)).symm
    rw [hlast'] at hlast
    split at hlast
    · rename_i h' hpos
      simp only [Option.some.injEq] at hpos
      simp only [List.any_eq_true, decide_eq_true_eq] at hlast
      obtain ⟨y, hy, hyh⟩ := hlast
      refine ⟨_, _, k + 1, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩, by omega, by omega, P.piece_walk (i := i) (k + 1) (by omega)⟩
      · refine ⟨h, ?_, hxh⟩
        change P.cOwner σ _ = some h
        rw [P.cOwner_pLeaf hv (by omega)]; exact hhead
      · refine ⟨h', ?_, hyh⟩
        change P.cOwner σ _ = some h'
        rw [P.cOwner_pLeaf hv (by omega)]; exact hpos
    · simp at hlast
  | ex x =>
    simp only [shapesOf, List.mem_map, P.mem_holdersBelow] at hs
    obtain ⟨h, ⟨hh, hxh⟩, hpc⟩ := hs
    have hlen : 0 < (σ.getD i []).length := by rw [← hpc]; simp
    have hpos : posOf σ i 0 = some h := by unfold posOf; rw [← hpc]; rfl
    refine ⟨P.pLeaf (stride σ) i 0 (posOf σ i 0),
      List.mem_append_right _ ((P.mem_pieceLeaves).2 ⟨i, 0, hlen, rfl⟩), h, ?_, hxh⟩
    change P.cOwner σ _ = some h
    rw [P.cOwner_pLeaf hv hlen]; exact hpos
  | attr _ _ => simp [Atom.structural] at ha
  | mem _ _ => simp [Atom.structural] at ha
  | prop _ => simp [Atom.structural] at ha
  | slot _ _ _ => simp [Atom.structural] at ha

/-- Structural atoms true in a structure that maps into `G` are true in `G`. -/
theorem SHolds_hom {G H : Comp} (hH : P.Completes H) {h : Nat → Nat}
    (hE : ∀ e ∈ H.E, (h e.1, h e.2) ∈ G.E)
    (hL : ∀ a ∈ H.leaves, h a ∈ G.leaves ∧ ∀ z, P.den H z a → P.den G z (h a))
    {a : Atom} (ha : P.SHolds H a) : P.SHolds G a := by
  cases a with
  | route S T ℓ =>
    change P.Ans H S T ℓ at ha
    change P.Ans G S T ℓ
    unfold Ans at ha ⊢
    rw [P.RouteP_leaves hH] at ha
    exact RouteP.map h hE (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨x, hx, (hL b hb).2 x hd⟩)
      (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨x, hx, (hL b hb).2 x hd⟩) ha
  | ex x =>
    obtain ⟨b, hb, hd⟩ := ha
    exact ⟨h b, (hL b hb).1, (hL b hb).2 x hd⟩
  | attr _ _ => exact ha.elim
  | mem _ _ => exact ha.elim
  | prop _ => exact ha.elim
  | slot _ _ _ => exact ha.elim

/-- **The witness search is exact** on resolved presentations: literals over structural atoms are
jointly satisfiable in some completion iff the search finds a canonical witness. -/
theorem satLitsR_iff (hs : P.struct = true) (hr : P.resolved = true) {pos neg : List Atom}
    (hpos : ∀ a ∈ pos, a.structural = true) :
    P.satLitsR pos neg = true ↔
      ∃ G, P.Completes G ∧ (∀ a ∈ pos, P.SHolds G a) ∧ (∀ a ∈ neg, ¬ P.SHolds G a) := by
  constructor
  · intro h
    simp only [satLitsR, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨σ, -, ⟨⟨hc, hp⟩, hn⟩⟩ := h
    have hC := (P.completesB_iff _).1 hc
    refine ⟨_, hC, fun a ha => (P.sAtomB_iff hC a).1 (hp a ha), fun a ha h' => ?_⟩
    have := (P.sAtomB_iff hC a).2 h'
    rw [hn a ha] at this; cases this
  · rintro ⟨G, hG, hp, hn⟩
    have hex : ∀ a ∈ pos, ∃ (pc : Piece) (w : List Nat), pc ∈ P.shapesOf a ∧ w.length = pc.length ∧
        (∀ j, j < pc.length → w.getD j 0 ∈ G.leaves ∧ G.owner (w.getD j 0) = pc.getD j none) ∧
        (∀ j, j + 1 < pc.length → (w.getD j 0, w.getD (j + 1) 0) ∈ G.E) :=
      fun a ha => P.extract hG (hpos a ha) (hp a ha)
    choose! pcOf wOf hpw using hex
    let σ : List Piece := pos.map pcOf
    let ws : List (List Nat) := pos.map wOf
    have hσ : ∀ i, i < pos.length → σ.getD i [] = pcOf (pos.getD i (.ex 0)) ∧
        ws.getD i [] = wOf (pos.getD i (.ex 0)) ∧ pos.getD i (.ex 0) ∈ pos := by
      intro i hi
      refine ⟨getD_map_lt hi, getD_map_lt hi, ?_⟩
      rw [getD_in hi]; exact List.getElem_mem hi
    have hσout : ∀ i, pos.length ≤ i → σ.getD i [] = [] := by
      intro i hi; exact getD_out (by simp [σ]; omega)
    have hv : P.ValidPieces σ := by
      refine ⟨fun i j h ho hj => ?_, fun i j hj => ?_⟩
      · by_cases hi : i < pos.length
        · obtain ⟨e1, e2, hm⟩ := hσ i hi
          rw [e1] at hj
          obtain ⟨-, -, hjw, -⟩ := hpw _ hm
          obtain ⟨hl, hown⟩ := hjw j hj
          simp only [posOf, e1] at ho
          rw [← hown] at ho
          exact (hG.own _ hl h ho).1
        · rw [hσout i (by omega)] at hj; simp at hj
      · by_cases hi : i < pos.length
        · obtain ⟨e1, e2, hm⟩ := hσ i hi
          rw [e1] at hj
          obtain ⟨-, -, hjw, hjE⟩ := hpw _ hm
          simp only [posOf, e1]
          rw [← (hjw j (by omega)).2, ← (hjw (j + 1) hj).2]
          exact hG.lic _ (hjE j hj)
        · rw [hσout i (by omega)] at hj; simp at hj
    have hw : WalksFor G σ ws := by
      refine ⟨fun i j hj => ?_, fun i j hj => ?_⟩
      · by_cases hi : i < pos.length
        · obtain ⟨e1, e2, hm⟩ := hσ i hi
          rw [e1] at hj
          rw [e2, posOf, e1]
          exact (hpw _ hm).2.2.1 j hj
        · rw [hσout i (by omega)] at hj; simp at hj
      · by_cases hi : i < pos.length
        · obtain ⟨e1, e2, hm⟩ := hσ i hi
          rw [e1] at hj
          rw [e2]
          exact (hpw _ hm).2.2.2 j hj
        · rw [hσout i (by omega)] at hj; simp at hj
    have hC := P.canon_completes hr hv
    obtain ⟨hmap, hE, hL⟩ := P.canon_hom hs hr hG hv hw
    simp only [satLitsR, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨σ, ?_, ⟨⟨(P.completesB_iff _).2 hC, fun a ha => ?_⟩, fun a ha => ?_⟩⟩
    · rw [List.mem_sections]
      exact List.forall₂_map_right_iff.2 (forall₂_map_self pcOf pos (fun a ha => (hpw a ha).1))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hgi : pos.getD i (.ex 0) = pos[i] := getD_in hi
      obtain ⟨e1, -, -⟩ := hσ i hi
      refine (P.sAtomB_iff hC _).2 (P.canon_realizes hr hv (i := i) ?_ (hpos _ ha))
      rw [e1, hgi]; exact (hpw _ ha).1
    · cases hb : P.sAtomB (P.canon σ) a
      · rfl
      · exact absurd (P.SHolds_hom hC hE hL ((P.sAtomB_iff hC a).1 hb)) (hn a ha)


/-! ## 5. Fixed and free atoms; the exact procedure on resolved presentations -/

/-- An atom whose value is the same in every completion of a resolved presentation: true in the
bottom (hence everywhere), or false in the top (hence nowhere).  `none` for atoms that may vary
and for free Boolean atoms. -/
def fixedB (a : Atom) : Option Bool :=
  if !a.structural then none
  else if P.sAtomB P.bot a then some true
  else if !P.sAtomB P.top a then some false
  else none

theorem fixedB_sound (hs : P.struct = true) (hr : P.resolved = true) {G : Comp} (hG : P.Completes G)
    (v : Val) {a : Atom} {b : Bool} (h : P.fixedB a = some b) : P.truth G v a = b := by
  unfold fixedB at h
  split at h; · cases h
  rename_i hst
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hst
  have hbot := P.bot_completes hr
  have htop : P.Completes P.top := by
    obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨G, hG⟩; exact P.top_completes h1 h2
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h; subst h
    rw [Pres.truth_iff, P.AHolds_structural hst]
    have hb' := (P.sAtomB_iff hbot a).1 hb
    obtain ⟨f, -, fE, fL⟩ := P.bot_hom hs hG
    exact P.SHolds_hom hbot fE (fun x hx => fL x hx) hb'
  · split at h
    · rename_i _ ht
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.not_eq_true'] at ht
      rw [Bool.eq_false_iff]
      intro htr
      rw [Pres.truth_iff, P.AHolds_structural hst] at htr
      have : P.SHolds P.top a := by
        cases a with
        | route S T ℓ => exact P.ans_top hG htr
        | ex x =>
          obtain ⟨b, hb, hd⟩ := htr
          exact ⟨P.toTop G b, (P.toTop_spec hG hb).1, P.toTop_den hG hb hd⟩
        | attr _ _ => exact htr.elim
        | mem _ _ => exact htr.elim
        | prop _ => exact htr.elim
        | slot _ _ _ => exact htr.elim
      rw [(P.sAtomB_iff htop a).2 this] at ht; cases ht
    · cases h

/-- The value of an atom under an assignment of the free atoms `tr` (true exactly for the free
atoms listed). -/
def assign (tr : List Atom) (a : Atom) : Bool := (P.fixedB a).getD (decide (a ∈ tr))

/-- **The exact procedure on a resolved presentation**: enumerate assignments of the free atoms
of `φ`; keep those that satisfy `φ` propositionally and whose structural literals have a
canonical witness. -/
def possibleR (φ : Lf) : Bool :=
  let free := φ.atoms.dedup.filter (fun a => (P.fixedB a).isNone)
  free.sublists.any (fun tr =>
    φ.eval (P.assign tr) &&
      P.satLitsR (tr.filter Atom.structural)
        (free.filter (fun a => a.structural && !decide (a ∈ tr))))

/-- The valuation that makes exactly the listed free Boolean atoms true. -/
def valOf (tr : List Atom) : Val :=
  ⟨fun a b => decide (Atom.attr a b ∈ tr), fun b t => decide (Atom.mem b t ∈ tr),
   fun k => decide (Atom.prop k ∈ tr), fun n args c => decide (Atom.slot n args c ∈ tr)⟩

theorem truth_valOf {G : Comp} {tr : List Atom} {a : Atom} (h : a.structural = false) :
    P.truth G (valOf tr) a = decide (a ∈ tr) := by
  cases a <;> simp_all [Atom.structural, Pres.truth, AHolds, valOf]

theorem possibleR_iff (hs : P.struct = true) (hr : P.resolved = true) (φ : Lf) :
    P.possibleR φ = true ↔ ∃ G v, P.Completes G ∧ φ.holds P G v := by
  constructor
  · intro h
    simp only [possibleR, List.any_eq_true, List.mem_sublists, Bool.and_eq_true] at h
    obtain ⟨tr, hsub, hev, hsat⟩ := h
    obtain ⟨G, hG, hp, hn⟩ := (P.satLitsR_iff hs hr (fun a ha => (List.mem_filter.1 ha).2)).1 hsat
    refine ⟨G, valOf tr, hG, (Lf.holds_iff_eval P G _ φ).2 ?_⟩
    rw [← hev]
    refine Lf.eval_congr φ (fun a ha => ?_)
    unfold assign
    cases hf : P.fixedB a with
    | some b => simp only [Option.getD_some]; exact P.fixedB_sound hs hr hG _ hf
    | none =>
      simp only [Option.getD_none]
      have hfree : a ∈ φ.atoms.dedup.filter (fun a => (P.fixedB a).isNone) := by
        simp [List.mem_filter, List.mem_dedup, ha, hf]
      cases hst : a.structural
      · exact P.truth_valOf hst
      · by_cases hin : a ∈ tr
        · simp only [hin, decide_true]
          rw [Pres.truth_iff, P.AHolds_structural hst]
          exact hp a (List.mem_filter.2 ⟨hin, hst⟩)
        · simp only [hin, decide_false]
          rw [Bool.eq_false_iff]; intro ht
          rw [Pres.truth_iff, P.AHolds_structural hst] at ht
          exact hn a (List.mem_filter.2 ⟨hfree, by simp [hst, hin]⟩) ht
  · rintro ⟨G, v, hG, hφ⟩
    let free := φ.atoms.dedup.filter (fun a => (P.fixedB a).isNone)
    let tr := free.filter (fun a => P.truth G v a)
    simp only [possibleR, List.any_eq_true, List.mem_sublists, Bool.and_eq_true]
    refine ⟨tr, List.filter_sublist, ?_, ?_⟩
    · rw [(Lf.holds_iff_eval P G v φ).1 hφ |>.symm]
      refine Lf.eval_congr φ (fun a ha => ?_)
      unfold assign
      cases hf : P.fixedB a with
      | some b => simp only [Option.getD_some]; exact (P.fixedB_sound hs hr hG v hf).symm
      | none =>
        simp only [Option.getD_none, tr, free, List.mem_filter, List.mem_dedup, ha, hf,
          Option.isNone_none, and_self, true_and]
        simp
    · refine (P.satLitsR_iff hs hr (fun a ha => (List.mem_filter.1 ha).2)).2 ⟨G, hG, fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨hin, hst⟩ := List.mem_filter.1 ha
        have := (List.mem_filter.1 hin).2
        rw [← P.AHolds_structural (v := v) hst, ← Pres.truth_iff]; simpa using this
      · obtain ⟨hin, hc⟩ := List.mem_filter.1 ha
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        intro hh
        apply hc.2
        refine List.mem_filter.2 ⟨hin, ?_⟩
        rw [← P.AHolds_structural (v := v) hc.1, ← Pres.truth_iff] at hh
        simpa using hh

/-! ## 6. The exact procedure on any presentation of sound structure -/

/-- **Is `φ` satisfiable over the family?**  Exact one-shot preparation, then the exact procedure
on each alternative. -/
def sat (φ : Lf) : Bool := P.resolveAlts.any (fun A => A.possibleR φ)

/-- **`sat` is exact**: it holds iff some completion and some valuation satisfy `φ`. -/
theorem sat_iff (hs : P.struct = true) (φ : Lf) :
    P.sat φ = true ↔ ∃ G v, P.Completes G ∧ φ.holds P G v := by
  simp only [sat, List.any_eq_true]
  constructor
  · rintro ⟨A, hA, h⟩
    have hsA : A.struct = true := by rw [P.resolveAlts_struct hA]; exact hs
    obtain ⟨G, v, hG, hφ⟩ := (A.possibleR_iff hsA (P.resolveAlts_resolved hA) φ).1 h
    exact ⟨G, v, (P.resolveAlts_exact hs G).2 ⟨A, hA, hG⟩,
      (Lf.holds_tree (P.resolveAlts_tree hA) G v φ).1 hφ⟩
  · rintro ⟨G, v, hG, hφ⟩
    obtain ⟨A, hA, hAG⟩ := (P.resolveAlts_exact hs G).1 hG
    have hsA : A.struct = true := by rw [P.resolveAlts_struct hA]; exact hs
    exact ⟨A, hA, (A.possibleR_iff hsA (P.resolveAlts_resolved hA) φ).2
      ⟨G, v, hAG, (Lf.holds_tree (P.resolveAlts_tree hA) G v φ).2 hφ⟩⟩

/-! ## 7. Polar questions with a presupposition, answered with the core's verdicts -/

open Classical in
/-- The answer of a polar question `⟨pre, body⟩` in one situation (as `Cascade.Reference.answerOfA`). -/
noncomputable def qAns (G : Comp) (v : Val) (pre body : Lf) : Cascade.Ans :=
  if pre.holds P G v then (if body.holds P G v then .yes else .no) else .inapplicable

/-- `a` is a possible answer: some situation of the family gives it. -/
def QPossible (pre body : Lf) (a : Cascade.Ans) : Prop :=
  ∃ G v, P.Completes G ∧ P.qAns G v pre body = a

open Classical in
/-- **The declarative verdict** (defined from the family, never from a procedure). -/
noncomputable def qVerdict (pre body : Lf) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (P.QPossible pre body .yes), decide (P.QPossible pre body .no),
    decide (P.QPossible pre body .inapplicable)⟩

/-- The referents an atom names. -/
def _root_.Form.Atom.names : Atom → List Nat
  | .route S T _ => S ++ T
  | .ex x => [x]
  | .attr _ b => [b]
  | .mem b _ => [b]
  | .prop _ => []
  | .slot _ args _ => args

/-- A formula names only declared referents. -/
def namesDeclared (φ : Lf) : Bool := φ.atoms.all (fun a => a.names.all (fun x => decide (x ∈ P.refs)))

/-- **The exact procedure for polar questions.**  Declines only malformed declarations and
questions naming undeclared referents. -/
def askQ (pre body : Lf) : Option Cascade.Verdict :=
  if P.wellDeclared && P.namesDeclared pre && P.namesDeclared body then
    some (Cascade.Verdict.ofPoss ⟨P.sat (pre.and body), P.sat (pre.and body.not),
      P.sat pre.not⟩)
  else none

theorem qPossible_yes (pre body : Lf) :
    P.QPossible pre body .yes ↔ ∃ G v, P.Completes G ∧ (pre.and body).holds P G v := by
  unfold QPossible qAns
  constructor
  · rintro ⟨G, v, hG, h⟩
    refine ⟨G, v, hG, ?_⟩
    split at h
    · split at h
      · exact ⟨by assumption, by assumption⟩
      · cases h
    · cases h
  · rintro ⟨G, v, hG, h1, h2⟩; exact ⟨G, v, hG, by simp [h1, h2]⟩

theorem qPossible_no (pre body : Lf) :
    P.QPossible pre body .no ↔ ∃ G v, P.Completes G ∧ (pre.and body.not).holds P G v := by
  unfold QPossible qAns
  constructor
  · rintro ⟨G, v, hG, h⟩
    refine ⟨G, v, hG, ?_⟩
    split at h
    · split at h
      · cases h
      · exact ⟨by assumption, by assumption⟩
    · cases h
  · rintro ⟨G, v, hG, h1, h2⟩; exact ⟨G, v, hG, by simp [h1, Lf.holds] at h2 ⊢; simp [h2]⟩

theorem qPossible_inap (pre body : Lf) :
    P.QPossible pre body .inapplicable ↔ ∃ G v, P.Completes G ∧ pre.not.holds P G v := by
  unfold QPossible qAns
  constructor
  · rintro ⟨G, v, hG, h⟩
    refine ⟨G, v, hG, ?_⟩
    split at h
    · split at h <;> cases h
    · assumption
  · rintro ⟨G, v, hG, h⟩; exact ⟨G, v, hG, by simp only [Lf.holds] at h; simp [h]⟩

open Classical in
theorem qPoss_has (pre body : Lf) (b : Cascade.Ans) :
    (Cascade.Poss.mk (decide (P.QPossible pre body .yes)) (decide (P.QPossible pre body .no))
      (decide (P.QPossible pre body .inapplicable))).has b = true ↔ P.QPossible pre body b := by
  cases b <;> simp [Cascade.Poss.has]

open Classical in
/-- **`askQ` is exact**: on well-declared presentations it returns the declarative verdict. -/
theorem askQ_eq (hw : P.wellDeclared = true) {pre body : Lf} (hp : P.namesDeclared pre = true)
    (hb : P.namesDeclared body = true) :
    P.askQ pre body = some (P.qVerdict pre body) := by
  have hs := P.wellDeclared_struct hw
  simp only [askQ, hw, hp, hb, Bool.and_self, ite_true, qVerdict, Option.some.injEq]
  congr 2
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, P.sat_iff hs, P.qPossible_yes]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, P.sat_iff hs, P.qPossible_no]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, P.sat_iff hs, P.qPossible_inap]

/-- **No unsupported branch**: on a well-declared presentation every question naming declared
referents receives a verdict. -/
theorem askQ_isSome (hw : P.wellDeclared = true) {pre body : Lf} (hp : P.namesDeclared pre = true)
    (hb : P.namesDeclared body = true) : (P.askQ pre body).isSome = true := by
  rw [P.askQ_eq hw hp hb]; rfl

/-- The default valuation (used only to read a situation's answer). -/
def val0 : Val := ⟨fun _ _ => false, fun _ _ => false, fun _ => false, fun _ _ _ => false⟩

/-- The empty-family verdict means exactly: no completion. -/
theorem qVerdict_noAdmissible_iff (pre body : Lf) :
    P.qVerdict pre body = .noAdmissible ↔ ¬ ∃ G, P.Completes G := by
  rw [qVerdict, Cascade.Verdict.ofPoss_noAdmissible_iff]
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨G, hG⟩
    cases e : P.qAns G val0 pre body
    · exact h1 ⟨G, val0, hG, e⟩
    · exact h2 ⟨G, val0, hG, e⟩
    · exact h3 ⟨G, val0, hG, e⟩
  · intro hn
    exact ⟨fun ⟨G, _, hG, _⟩ => hn ⟨G, hG⟩, fun ⟨G, _, hG, _⟩ => hn ⟨G, hG⟩,
      fun ⟨G, _, hG, _⟩ => hn ⟨G, hG⟩⟩

/-- A determined verdict means exactly: the family is nonempty and every situation gives the
answer. -/
theorem qVerdict_determined_iff (pre body : Lf) (a : Cascade.Ans) :
    P.qVerdict pre body = .determined a ↔
      (∃ G, P.Completes G) ∧ ∀ G v, P.Completes G → P.qAns G v pre body = a := by
  rw [qVerdict, Cascade.Verdict.ofPoss_determined_iff]
  constructor
  · intro h
    obtain ⟨G, v, hG, _⟩ := (P.qPoss_has pre body a).1 ((h a).2 rfl)
    exact ⟨⟨G, hG⟩, fun G' v' hG' => (h _).1 ((P.qPoss_has pre body _).2 ⟨G', v', hG', rfl⟩)⟩
  · rintro ⟨⟨G0, hG0⟩, hall⟩ b
    rw [P.qPoss_has pre body b]
    constructor
    · rintro ⟨G, v, hG, rfl⟩; exact hall G v hG
    · rintro rfl; exact ⟨G0, val0, hG0, hall G0 val0 hG0⟩

end Pres
end Form
