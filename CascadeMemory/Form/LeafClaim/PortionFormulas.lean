import Form.Witness
import Form.Identity
import CascadeMemory.Form.Pres.HolderLeaves

/-!
# Formulas about portions

Formulas about one portion (`LF`) and claims that quantify over the portions of a referent (`QF`), read in a completion
with a feature valuation of its leaves, the answer field of such a claim under a premise (`qField`), and the one-holder
example.

A projection of the leaves of one completion onto those of another that respects the named referents and the features
carries every claim, if the two agree on the route answers or the claim has no route atom, and if they agree on incoming
connections or the claim has no incidence atom (`Projection.holds`).  So an extra, unconnected copy of a portion does
not change a claim without route and incidence atoms (`OneHolder.dup_invariant`), nor one without incidence atoms if no
connection of the completion uses the new number (`Counterexamples.dup_invariant_routes`), nor any claim if the
completion has no connections (`OneHolder.dup_invariant_edgeless`).  "Every portion of `2` receives a connection from
`2`" has an incidence atom, and it is lost when a connected portion is copied without its connections
(`OneHolder.dup_not_invariant`).
-/

namespace Cascade.Form.LeafClaim.PortionFormulas
abbrev LVal := Nat → Nat → Bool
end Cascade.Form.LeafClaim.PortionFormulas

namespace Cascade.Form.LeafClaim.PortionFormulas
open _root_.Form _root_.Form.Pres Cascade.Form.LeafClaim.PortionFormulas

/-- One-portion formulas, evaluated at one leaf: a declared point or an anonymous leaf of an open holder.  A declared
whole enters through `under` and `inFrom`. -/
inductive _root_.Cascade.Form.LeafClaim.PortionFormulas.LF where
  | tt
  | ff
  | feat (a : Nat)
  | under (y : Nat)
  | inFrom (s : Nat)
  | not (p : LF)
  | and (p q : LF)
  | or (p q : LF)
  deriving DecidableEq, Repr

end Cascade.Form.LeafClaim.PortionFormulas
namespace Cascade.Form.LeafClaim.PortionFormulas.LF
open _root_.Form _root_.Form.Pres Cascade.Form.LeafClaim.PortionFormulas

/-- Meaning at portion `ℓ` of situation `(G, w)`. -/
def holds (P : Pres) (G : Comp) (w : LVal) (ℓ : Nat) : LF → Prop
  | tt => True
  | ff => False
  | feat a => w a ℓ = true
  | under y => P.den G y ℓ
  | inFrom s => ∃ f ∈ G.E, P.den G s f.1 ∧ f.2 = ℓ
  | not p => ¬ holds P G w ℓ p
  | and p q => holds P G w ℓ p ∧ holds P G w ℓ q
  | or p q => holds P G w ℓ p ∨ holds P G w ℓ q

/-- No incidence atom: the formula reads features and placement only. -/
def edgeFree : LF → Bool
  | inFrom _ => false
  | not p => edgeFree p
  | and p q => edgeFree p && edgeFree q
  | or p q => edgeFree p && edgeFree q
  | _ => true

/-- The holders a formula names. -/
def names : LF → List Nat
  | under y => [y]
  | inFrom s => [s]
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end Cascade.Form.LeafClaim.PortionFormulas.LF
namespace Cascade.Form.LeafClaim.PortionFormulas
open _root_.Form _root_.Form.Pres Cascade.Form.LeafClaim.PortionFormulas

/-- Claims that quantify over the portions of a referent. -/
inductive _root_.Cascade.Form.LeafClaim.PortionFormulas.QF where
  | tt
  | ff
  | route (S T : List Nat) (ℓ : Nat)
  | ex (x : Nat)
  | exs (x : Nat) (ψ : LF)
  | alls (x : Nat) (ψ : LF)
  | not (p : QF)
  | and (p q : QF)
  | or (p q : QF)
  deriving DecidableEq, Repr

end Cascade.Form.LeafClaim.PortionFormulas
namespace Cascade.Form.LeafClaim.PortionFormulas.QF
open _root_.Form _root_.Form.Pres Cascade.Form.LeafClaim.PortionFormulas

/-- Truth of a claim in the situation `(G, w)`. -/
def holds (P : Pres) (G : Comp) (w : LVal) : QF → Prop
  | tt => True
  | ff => False
  | route S T ℓ => P.Ans G S T ℓ
  | ex x => P.Exists G x
  | exs x ψ => ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ ψ.holds P G w ℓ
  | alls x ψ => ∀ ℓ ∈ G.leaves, P.den G x ℓ → ψ.holds P G w ℓ
  | not p => ¬ holds P G w p
  | and p q => holds P G w p ∧ holds P G w q
  | or p q => holds P G w p ∨ holds P G w q

/-- Every local formula of the claim is incidence-free. -/
def edgeFree : QF → Bool
  | exs _ ψ => ψ.edgeFree
  | alls _ ψ => ψ.edgeFree
  | not p => edgeFree p
  | and p q => edgeFree p && edgeFree q
  | or p q => edgeFree p && edgeFree q
  | _ => true

/-- No route atom. -/
def routeFree : QF → Bool
  | route .. => false
  | not p => routeFree p
  | and p q => routeFree p && routeFree q
  | or p q => routeFree p && routeFree q
  | _ => true

/-- The holders a claim names. -/
def names : QF → List Nat
  | route S T _ => S ++ T
  | ex x => [x]
  | exs x ψ => x :: ψ.names
  | alls x ψ => x :: ψ.names
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end Cascade.Form.LeafClaim.PortionFormulas.QF

namespace Cascade.Form.LeafClaim.PortionFormulas
open _root_.Form _root_.Form.Pres

/-! ## Projections of leaves -/

section

/-- `p` maps the leaves of `H` onto those of `G` and respects the leaves of the referents in `V`. -/
structure Projection (P Pc : Pres) (V : List ℕ) (H G : Comp) (p : ℕ → ℕ) : Prop where
  into : ∀ b ∈ H.leaves, p b ∈ G.leaves
  onto : ∀ a ∈ G.leaves, ∃ b ∈ H.leaves, p b = a
  den : ∀ x ∈ V, ∀ b ∈ H.leaves, P.den H x b ↔ Pc.den G x (p b)

variable {P Pc : Pres} {V : List ℕ} {H G : Comp} {p : ℕ → ℕ}

/-- Each leaf `b` of `H` receives connections from the same referents in `V` as `p b` does in `G`. -/
def Incoming (P Pc : Pres) (V : List ℕ) (H G : Comp) (p : ℕ → ℕ) : Prop :=
  ∀ s ∈ V, ∀ b ∈ H.leaves, (∃ f ∈ H.E, P.den H s f.1 ∧ f.2 = b) ↔ ∃ f ∈ G.E, Pc.den G s f.1 ∧ f.2 = p b

theorem Projection.lf (C : Projection P Pc V H G p) {w w' : LVal} (hw : ∀ a, ∀ b ∈ H.leaves, w' a b = w a (p b))
    {b : ℕ} (hb : b ∈ H.leaves) : ∀ t : LF, (t.edgeFree = true ∨ Incoming P Pc V H G p) → (∀ x ∈ t.names, x ∈ V) →
      (t.holds P H w' b ↔ t.holds Pc G w (p b))
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .feat a, _, _ => by simp [LF.holds, hw a b hb]
  | .under x, _, hn => C.den x (hn x (by simp [LF.names])) b hb
  | .inFrom x, hi, hn => (hi.resolve_left (by simp [LF.edgeFree])) x (hn x (by simp [LF.names])) b hb
  | .not s, hi, hn => not_congr (C.lf hw hb s hi hn)
  | .and s t, hi, hn => by
    simp only [LF.edgeFree, Bool.and_eq_true, LF.names, List.mem_append] at hi hn
    exact and_congr (C.lf hw hb s (hi.imp_left (·.1)) fun x h => hn x (.inl h))
      (C.lf hw hb t (hi.imp_left (·.2)) fun x h => hn x (.inr h))
  | .or s t, hi, hn => by
    simp only [LF.edgeFree, Bool.and_eq_true, LF.names, List.mem_append] at hi hn
    exact or_congr (C.lf hw hb s (hi.imp_left (·.1)) fun x h => hn x (.inl h))
      (C.lf hw hb t (hi.imp_left (·.2)) fun x h => hn x (.inr h))

theorem Projection.holds (C : Projection P Pc V H G p) {w w' : LVal}
    (hw : ∀ a, ∀ b ∈ H.leaves, w' a b = w a (p b)) : ∀ t : QF,
    (t.routeFree = true ∨ ∀ S T n, (∀ x ∈ S, x ∈ V) → (∀ x ∈ T, x ∈ V) → (P.Ans H S T n ↔ Pc.Ans G S T n)) →
    (t.edgeFree = true ∨ Incoming P Pc V H G p) → (∀ x ∈ t.names, x ∈ V) → (t.holds P H w' ↔ t.holds Pc G w)
  | .tt, _, _, _ | .ff, _, _, _ => Iff.rfl
  | .route S T n, hr, _, hn => (hr.resolve_left (by simp [QF.routeFree])) S T n
      (fun x h => hn x (by simp [QF.names, h])) fun x h => hn x (by simp [QF.names, h])
  | .ex x, _, _, hn => by
    have hx := hn x (by simp [QF.names])
    exact ⟨fun ⟨b, hb, hd⟩ => ⟨_, C.into b hb, (C.den x hx b hb).1 hd⟩, fun ⟨a, ha, hd⟩ => by
      obtain ⟨b, hb, rfl⟩ := C.onto a ha; exact ⟨b, hb, (C.den x hx b hb).2 hd⟩⟩
  | .exs x t, _, hi, hn => by
    have hx := hn x (by simp [QF.names])
    have ht := fun b hb => C.lf hw (b := b) hb t hi fun y h => hn y (by simp [QF.names, h])
    exact ⟨fun ⟨b, hb, hd, h⟩ => ⟨_, C.into b hb, (C.den x hx b hb).1 hd, (ht b hb).1 h⟩, fun ⟨a, ha, hd, h⟩ => by
      obtain ⟨b, hb, rfl⟩ := C.onto a ha; exact ⟨b, hb, (C.den x hx b hb).2 hd, (ht b hb).2 h⟩⟩
  | .alls x t, _, hi, hn => by
    have hx := hn x (by simp [QF.names])
    have ht := fun b hb => C.lf hw (b := b) hb t hi fun y h => hn y (by simp [QF.names, h])
    exact ⟨fun h a ha hd => by
      obtain ⟨b, hb, rfl⟩ := C.onto a ha; exact (ht b hb).1 (h b hb ((C.den x hx b hb).2 hd)),
      fun h b hb hd => (ht b hb).2 (h _ (C.into b hb) ((C.den x hx b hb).1 hd))⟩
  | .not s, hr, hi, hn => not_congr (C.holds hw s hr hi hn)
  | .and s t, hr, hi, hn => by
    simp only [QF.edgeFree, QF.routeFree, Bool.and_eq_true, QF.names, List.mem_append] at hr hi hn
    exact and_congr (C.holds hw s (hr.imp_left (·.1)) (hi.imp_left (·.1)) fun x h => hn x (.inl h))
      (C.holds hw t (hr.imp_left (·.2)) (hi.imp_left (·.2)) fun x h => hn x (.inr h))
  | .or s t, hr, hi, hn => by
    simp only [QF.edgeFree, QF.routeFree, Bool.and_eq_true, QF.names, List.mem_append] at hr hi hn
    exact or_congr (C.holds hw s (hr.imp_left (·.1)) (hi.imp_left (·.1)) fun x h => hn x (.inl h))
      (C.holds hw t (hr.imp_left (·.2)) (hi.imp_left (·.2)) fun x h => hn x (.inr h))

end

/-- The answers to `ψ` over the completions and valuations in which `φ` holds. -/
def qField (P : Pres) (φ ψ : QF) : Set Bool :=
  {b | ∃ G w, P.Completes G ∧ φ.holds P G w ∧ (ψ.holds P G w ↔ b = true)}

end Cascade.Form.LeafClaim.PortionFormulas

namespace Cascade.Form.LeafClaim.PortionFormulas.OneHolder
open _root_.Form _root_.Form.Pres PortionFormulas

def Gr : Comp := ⟨[100], fun a => if a = 100 then some 2 else none, []⟩
/-- `100` leaks only. -/
def wr2 : LVal := fun a ℓ => a == 30 && ℓ == 100

theorem Gr_completes : OneHolder.P.Completes Gr := (OneHolder.P.completesB_iff _).1 (by decide)

theorem oneHolder_ups (h : Nat) : OneHolder.P.ups h = [h] := rfl

/-- Add `ℓ'` with the owner of the portion `ℓ` and no connections; `dupW` gives it the features of `ℓ`. -/
def dupC (G : Comp) (ℓ ℓ' : Nat) : Comp :=
  Cascade.Form.Pres.addLeaves G [ℓ'] (G.owner ℓ)

def dupW (w : LVal) (ℓ ℓ' : Nat) : LVal := fun a b => if b = ℓ' then w a ℓ else w a b

section Dup
variable {P : Pres} {G : Comp} {w : LVal} {ℓ ℓ' : Nat}

theorem dupC_leaves : (dupC G ℓ ℓ').leaves = ℓ' :: G.leaves := rfl

theorem dup_den_old {x b : Nat} (hb : b ≠ ℓ') : P.den (dupC G ℓ ℓ') x b ↔ P.den G x b := by
  simp [den, dupC, Cascade.Form.Pres.addLeaves, hb]

theorem dup_den_new {x : Nat} : P.den (dupC G ℓ ℓ') x ℓ' ↔ P.den G x ℓ := by
  simp [den, dupC, Cascade.Form.Pres.addLeaves]

theorem dup_projection (V : List ℕ) (hℓ : ℓ ∈ G.leaves) (hℓ' : ℓ' ∉ G.leaves) :
    Projection P P V (dupC G ℓ ℓ') G fun b => if b = ℓ' then ℓ else b := by
  have ne : ∀ b ∈ G.leaves, b ≠ ℓ' := fun b hb e => hℓ' (e ▸ hb)
  refine ⟨fun b hb => ?_, fun a ha => ⟨a, List.mem_cons_of_mem _ ha, if_neg (ne a ha)⟩, fun x _ b _ => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · simpa using hℓ
    · simpa [ne b hb] using hb
  · by_cases e : b = ℓ'
    · subst e; simpa using dup_den_new
    · simpa [e] using dup_den_old e

theorem dupW_eq (a b : ℕ) : dupW w ℓ ℓ' a b = w a (if b = ℓ' then ℓ else b) := by
  unfold dupW; split <;> rfl

theorem dup_invariant (hℓ : ℓ ∈ G.leaves) (hℓ' : ℓ' ∉ G.leaves) (χ : QF) (he : χ.edgeFree = true)
    (hr : χ.routeFree = true) : χ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ↔ χ.holds P G w :=
  (dup_projection χ.names hℓ hℓ').holds (w := w) (fun a b _ => dupW_eq a b) χ (.inl hr) (.inl he) fun _ h => h

theorem dup_routes (hE : ∀ e ∈ G.E, e.1 ≠ ℓ' ∧ e.2 ≠ ℓ') (S T : List ℕ) (k : ℕ) :
    P.Ans (dupC G ℓ ℓ') S T k ↔ P.Ans G S T k :=
  P.ans_congr (G := dupC G ℓ ℓ') (H := G) rfl (fun e he => by
    simp [dupC, Cascade.Form.Pres.addLeaves, (hE e he).1, (hE e he).2]) S T k

theorem dup_invariant_edgeless (hℓ : ℓ ∈ G.leaves) (hℓ' : ℓ' ∉ G.leaves) (hE : G.E = []) (χ : QF) :
    χ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ↔ χ.holds P G w :=
  (dup_projection χ.names hℓ hℓ').holds (w := w) (fun a b _ => dupW_eq a b) χ
    (.inr fun S T k _ _ => dup_routes (by simp [hE]) S T k)
    (.inr fun s _ b _ => by simp [dupC, Cascade.Form.Pres.addLeaves, hE]) fun _ h => h

end Dup

/-- At most one portion of `x` carries `a`. -/
def AtMostOne (P : Pres) (G : Comp) (w : LVal) (x a : Nat) : Prop :=
  ∀ ℓ ∈ G.leaves, ∀ ℓ'' ∈ G.leaves, P.den G x ℓ → P.den G x ℓ'' → w a ℓ = true → w a ℓ'' = true → ℓ = ℓ''

theorem Gr2_completes : OneHolder.P.Completes (dupC Gr 100 101) := (OneHolder.P.completesB_iff _).1 (by decide)

theorem dup_not_invariant (w : LVal) : OneHolder.P.Completes (dupC OneHolder.G₁ 7 8) ∧
    (QF.alls 2 (.inFrom 2)).holds OneHolder.P OneHolder.G₁ w ∧
    ¬ (QF.alls 2 (.inFrom 2)).holds OneHolder.P (dupC OneHolder.G₁ 7 8) (dupW w 7 8) := by
  refine ⟨(OneHolder.P.completesB_iff _).1 (by decide), ?_, ?_⟩ <;>
    simp only [QF.holds, LF.holds, ← denB_iff] <;> decide

end Cascade.Form.LeafClaim.PortionFormulas.OneHolder

open Form Form.Pres Cascade.Form.LeafClaim.PortionFormulas Cascade.Form.LeafClaim.PortionFormulas.OneHolder
open Cascade.Form.LeafClaim.PortionFormulas (LVal)

namespace Cascade.Form.LeafClaim.PortionFormulas.Counterexamples

theorem dup_invariant_routes {P : Pres} {G : Comp} {w : LVal} {ℓ ℓ' : Nat} (hℓ : ℓ ∈ G.leaves)
    (hℓ' : ℓ' ∉ G.leaves) (hE : ∀ e ∈ G.E, e.1 ≠ ℓ' ∧ e.2 ≠ ℓ') (χ : QF)
    (he : χ.edgeFree = true) : χ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ↔ χ.holds P G w :=
  (dup_projection χ.names hℓ hℓ').holds (w := w) (fun a b _ => dupW_eq a b) χ
    (.inr fun S T k _ _ => dup_routes hE S T k) (.inl he) fun _ h => h

end Cascade.Form.LeafClaim.PortionFormulas.Counterexamples
