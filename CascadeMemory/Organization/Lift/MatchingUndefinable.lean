import CascadeMemory.Language.Preservation.ElementKinds
import CascadeMemory.Organization.Lift.Visibility
import Organization.Language.Incidence
import Mathlib.Data.Fintype.Sigma

/-!
# The matching lift is not first-order definable

Where the member relation relates every member of the first whole to every member of the second, the matching lift says
that the two wholes have equally many members.  No first-order formula with equality over membership and the member
relation says this on all finite structures (`matchLift_not_definable`), so no inclusion between terms of the relational
calculus does (`matchLift_not_inclusion`).  Formulas in the variables `X` do not tell apart two such structures whose
wholes have at least `|X|` members (`backForth_block`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.MatchingUndefinable

open Cascade.Language Visibility Function
open _root_.Organization.Language (wholes)

inductive Srt | part | whole

inductive Sym | inc | rel

/-- Sorts for participants and wholes, membership, and the member relation. -/
def sig : Signature := ⟨Srt, Sym, fun | .inc => [.part, .whole] | .rel => [.part, .part]⟩

def interp {P W : Type} (S : IncRel P W) : Interp sig (P ⊕ W) where
  dom | .part => Set.range .inl | .whole => Set.range .inr
  const _ := none
  holds
    | .inc, [.inl p, .inr w] => S.inc p w
    | .rel, [.inl p, .inl q] => S.R p q
    | _, _ => False

/-- Two disjoint wholes `false` and `true` with `t false` and `t true` members, every member of the first related to
every member of the second. -/
def block (t : Bool → ℕ) : IncRel (Σ s, Fin (t s)) Bool := ⟨fun p w => p.1 = w, fun p q => p.1 = false ∧ q.1 = true⟩

theorem matchLift_block (t : Bool → ℕ) : (block t).matchLift false true ↔ t false = t true := by
  let e (w : Bool) : (block t).contents w ≃ Fin (t w) := Equiv.sigmaSubtype w
  constructor
  · rintro ⟨f, hf, -⟩
    exact Fin.equiv_iff_eq.1 ⟨(e false).symm.trans ((Equiv.ofBijective f hf).trans (e true))⟩
  · intro h
    exact ⟨(e false).trans ((finCongr h).trans (e true).symm), Equiv.bijective _, fun a =>
      ⟨a.2, ((finCongr h).trans (e true).symm (e false a)).2⟩⟩

section Kinds

variable {t t' : Bool → ℕ}

/-- The whole an element is, or belongs to. -/
def kind : (Σ s, Fin (t s)) ⊕ Bool → Bool ⊕ Bool := Sum.map Sigma.fst id

theorem dom_iff {s : Srt} {e : (Σ s, Fin (t s)) ⊕ Bool} {e' : (Σ s, Fin (t' s)) ⊕ Bool} (h : kind e' = kind e) :
    e ∈ (interp (block t)).dom s ↔ e' ∈ (interp (block t')).dom s := by
  rcases s <;> rcases e with _ | _ <;> rcases e' with _ | _ <;> simp_all [interp, kind]

theorem holds_kind {t : Bool → ℕ} (r : Sym) (es : List ((Σ s, Fin (t s)) ⊕ Bool)) :
    (interp (block t)).holds r es ↔
      (interp ⟨fun s w => s = w, fun s s' => s = false ∧ s' = true⟩ : Interp sig (Bool ⊕ Bool)).holds r
        (es.map kind) := by
  rcases r <;> rcases es with _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> exact Iff.rfl

theorem min_encard_kind {X : Set ℕ} (hX : X.Finite) {t : Bool → ℕ} (ht : ∀ b, X.ncard ≤ t b) (j : Bool ⊕ Bool) :
    min X.encard ((kind (t := t)) ⁻¹' {j}).encard = j.elim (fun _ => X.encard) fun _ => min X.encard 1 := by
  rcases j with b | b
  · refine min_eq_left ?_
    have : Set.range (fun i : Fin (t b) => (Sum.inl ⟨b, i⟩ : (Σ s, Fin (t s)) ⊕ Bool)) ⊆ kind ⁻¹' {.inl b} := by
      rintro _ ⟨i, rfl⟩; rfl
    refine le_trans ?_ (Set.encard_le_encard this)
    rw [← Set.image_univ, Function.Injective.encard_image (fun i j h => by simpa using h), Set.encard_univ,
      ← hX.cast_ncard_eq]
    simpa using ht b
  · have : (kind (t := t)) ⁻¹' {.inr b} = {.inr b} := by ext (_ | _) <;> simp [kind]
    rw [this, Set.encard_singleton]; rfl

theorem backForth_block {X : Set ℕ} (hX : X.Finite) {t t' : Bool → ℕ} (ht : ∀ b, X.ncard ≤ t b)
    (ht' : ∀ b, X.ncard ≤ t' b) : BackForth X Set.univ Set.univ Set.univ (interp (block t)) (interp (block t'))
      (SameKinds X kind kind) :=
  backForth_sameKinds (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => dom_iff h.symm)
    (fun r es es' h => (holds_kind r es).trans (by rw [h]; exact (holds_kind r es').symm)) hX
    fun j => (min_encard_kind hX ht j).trans (min_encard_kind hX ht' j).symm

end Kinds

theorem matchLift_not_definable (φ : Formula sig) : ¬ ∀ (P : Type) [Finite P] (S : IncRel P Bool),
    (∀ p q, S.R p q ↔ S.inc p false ∧ S.inc q true) →
      (sat (interp S) (wholes false true) φ ↔ S.matchLift false true) := by
  intro h
  obtain ⟨X, hX, hφ⟩ := φ.exists_finite_within
  let t' : Bool → ℕ := fun b => if b then X.ncard + 1 else X.ncard
  have bf := backForth_block hX (t := fun _ => X.ncard) (t' := t') (fun _ => le_rfl)
    fun b => by cases b <;> simp [t']
  have s : SameKinds X (kind (t := fun _ => X.ncard)) (kind (t := t')) (wholes false true) (wholes false true) :=
    ⟨fun x _ => by unfold wholes; split_ifs <;> rfl, fun x _ y _ => by unfold wholes; split_ifs <;> simp⟩
  have key : sat (interp (block fun _ => X.ncard)) (wholes false true) φ ↔
      sat (interp (block t')) (wholes false true) φ :=
    ⟨bf.carries s φ ⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, hφ⟩, fun hs => by_contra fun hn =>
      bf.carries s (.not φ) ⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, hφ⟩ hn hs⟩
  rw [h _ _ fun _ _ => Iff.rfl, h _ _ fun _ _ => Iff.rfl, matchLift_block, matchLift_block] at key
  simp [t'] at key

/-- Terms of the relational calculus on the participants: the member relation, the two wholes as subsets of the
identity, identity, the total relation, composition, converse and intersection. -/
inductive RelTerm | rel | whole (w : Bool) | one | top | comp (a b : RelTerm) | conv (a : RelTerm) | inf (a b : RelTerm)

namespace RelTerm

def eval {P : Type} (S : IncRel P Bool) : RelTerm → P → P → Prop
  | rel => S.R
  | whole w => fun p q => p = q ∧ S.inc p w
  | one => Eq
  | top => fun _ _ => True
  | comp a b => _root_.Organization.Lift.comp (a.eval S) (b.eval S)
  | conv a => _root_.Organization.Lift.conv (a.eval S)
  | inf a b => fun p q => a.eval S p q ∧ b.eval S p q

def toFormula : RelTerm → ℕ → ℕ → Formula sig
  | rel, x, y => .rel .rel [.var x, .var y]
  | whole w, x, y => .and (.eq (.var x) (.var y)) (.rel .inc [.var x, .var (if w then 1 else 0)])
  | one, x, y => .eq (.var x) (.var y)
  | top, _, _ => .tt
  | comp a b, x, y => .ex (x + y) .part (.and (a.toFormula x (x + y)) (b.toFormula (x + y) y))
  | conv a, x, y => a.toFormula y x
  | inf a b, x, y => .and (a.toFormula x y) (b.toFormula x y)

theorem sat_toFormula {P : Type} (S : IncRel P Bool) (a : RelTerm) : ∀ (ρ : Assign (P ⊕ Bool)) (x y : ℕ) (p q : P),
    2 ≤ x → 2 ≤ y → ρ 0 = some (.inr false) → ρ 1 = some (.inr true) → ρ x = some (.inl p) → ρ y = some (.inl q) →
      (sat (interp S) ρ (a.toFormula x y) ↔ a.eval S p q) := by
  induction a with
  | rel => intro ρ x y p q _ _ _ _ hx hy; simp [toFormula, eval, sat, Term.evalList, Term.eval, hx, hy, interp]
  | whole w =>
    intro ρ x y p q _ _ h0 h1 hx hy
    cases w <;> simp [toFormula, eval, sat, Term.evalList, Term.eval, hx, hy, h0, h1, interp, eq_comm]
  | one => intro ρ x y p q _ _ _ _ hx hy; simp [toFormula, eval, sat, Term.eval, hx, hy, eq_comm]
  | top => intros; exact Iff.rfl
  | comp a b iha ihb =>
    intro ρ x y p q h2 h2' h0 h1 hx hy
    have key (r : P) := and_congr
      (iha (update ρ (x + y) (some (.inl r))) x (x + y) p r h2 (by omega) (by rw [update_of_ne (by omega), h0])
        (by rw [update_of_ne (by omega), h1]) (by rw [update_of_ne (by omega), hx]) (update_self ..))
      (ihb (update ρ (x + y) (some (.inl r))) (x + y) y r q (by omega) h2' (by rw [update_of_ne (by omega), h0])
        (by rw [update_of_ne (by omega), h1]) (update_self ..) (by rw [update_of_ne (by omega), hy]))
    exact ⟨fun ⟨_, ⟨r, rfl⟩, h⟩ => ⟨r, (key r).1 h⟩, fun ⟨r, h⟩ => ⟨_, ⟨r, rfl⟩, (key r).2 h⟩⟩
  | conv a ih => intro ρ x y p q h2 h2' h0 h1 hx hy; exact ih ρ y x q p h2' h2 h0 h1 hy hx
  | inf a b iha ihb =>
    intro ρ x y p q h2 h2' h0 h1 hx hy
    exact and_congr (iha ρ x y p q h2 h2' h0 h1 hx hy) (ihb ρ x y p q h2 h2' h0 h1 hx hy)

end RelTerm

theorem matchLift_not_inclusion (a b : RelTerm) : ¬ ∀ (P : Type) [Finite P] (S : IncRel P Bool),
    (∀ p q, S.R p q ↔ S.inc p false ∧ S.inc q true) →
      ((∀ p q, a.eval S p q → b.eval S p q) ↔ S.matchLift false true) := by
  intro h
  refine matchLift_not_definable (.all 2 .part (.all 3 .part (.or (.not (a.toFormula 2 3)) (b.toFormula 2 3)))) ?_
  intro P _ S hS
  rw [← h P S hS]
  have key (c : RelTerm) (p q : P) := c.sat_toFormula S
    (update (update (wholes false true) 2 (some (.inl p))) 3 (some (.inl q))) 2 3 p q le_rfl (by decide) rfl rfl rfl rfl
  exact ⟨fun h p q ha => (h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩).elim (fun hn => absurd ((key a p q).2 ha) hn) (key b p q).1,
    by rintro h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact or_iff_not_imp_left.2 fun ha =>
      (key b p q).2 (h p q ((key a p q).1 (not_not.1 ha)))⟩

end Cascade.Organization.Lift.MatchingUndefinable
