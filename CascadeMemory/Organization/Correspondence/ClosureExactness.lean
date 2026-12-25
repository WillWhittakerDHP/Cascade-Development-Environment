import CascadeMemory.Organization.Correspondence.ClosureLaw
import CascadeMemory.Organization.Correspondence.CoParticipation
import Organization.Correspondence
import Cascade.Abstraction

open Cascade.Organization.Correspondence.ClosureLaw (Rc tc_transR_of_tc)


/-!
# Limits of closure exactness along a correspondence

* `tc_le_iff`, `exch_iff_comp`: if `S ⊆ T ⊆ TransGen S`, then `TransGen S ⊆ T` iff `T ; S ⊆ T`, and the exchange of
  the closure law says that a transported step after the transported closure stays in it.  Together these give
  `ClosureLaw.transR_tc_exact_iff_of_tgt`.
* `Examples.RcStrict`: without covering, exactness for the restriction `Rc C R` to participating targets is strictly
  stronger than closure exactness for `R`.
* `Examples.NonVacuous.witness`: there are nonempty coarse routes, and all of them lift, although two co-participants
  are not connected.
* `Examples.NotCBack`: the back condition `CBack` is not necessary for closure exactness, even over a covering.
-/

namespace Cascade.Organization.Correspondence.ClosureExactness
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence ClosureLaw
open CoParticipation (LeftF RightF)

/-! ## Closure below a relation, and the exchange as a composite -/

section Generic
variable {α : Type}

theorem tc_le_iff {S T : α → α → Prop} (hST : ∀ a b, S a b → T a b)
    (hTS : ∀ a b, T a b → Relation.TransGen S a b) :
    (∀ a b, Relation.TransGen S a b → T a b) ↔ (∀ a c, comp T S a c → T a c) := by
  constructor
  · rintro h a c ⟨b, hT, hS⟩; exact h a c ((hTS a b hT).tail hS)
  · intro h a b hab
    induction hab with
    | single s => exact hST _ _ s
    | tail _ s ih => exact h _ _ ⟨_, ih, s⟩

variable {A B : Type} {C : A → B → Prop}

theorem exch_iff_comp {X R : A → A → Prop} {Y : B → B → Prop} :
    ExchangeVia (LeftF C X) (ShareW C) (RightF C R) Y ↔
      ∀ x z, comp (transR C X) (transR C R) x z → Y x z := by
  constructor
  · rintro h x z ⟨y, ⟨a, b, hx, hb, hab⟩, ⟨b', c, hb', hz, r⟩⟩
    exact h x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
  · rintro h x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
    exact h x z ⟨y, ⟨a, b, hx, hb, hab⟩, ⟨b', c, hb', hz, r⟩⟩

/-- `ClosureLaw.transR_tc_exact_iff_of_tgt` from `tc_le_iff` and `exch_iff_comp`. -/
example {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (LeftF C (Relation.TransGen R)) (ShareW C) (RightF C R)
        (transR C (Relation.TransGen R)) := by
  rw [exch_iff_comp]
  exact tc_le_iff (fun _ _ ⟨a, c, ha, hc, r⟩ => ⟨a, c, ha, hc, .single r⟩)
    (fun _ _ ⟨a, c, ha, hc, r⟩ => tc_transR_of_tc hR r ha hc)

end Generic

/-! ## The `Rc` exactness is strictly stronger than plain exactness (no covering) -/

namespace Examples.RcStrict

/-! The fine and coarse points and the correspondence `C` are those of
`ClosureLaw.Examples.NonCoveringCorrespondence` (`m` participates nowhere); the fine steps `R` differ. -/
open Examples.NonCoveringCorrespondence (Fine Coarse C)
open Examples.NonCoveringCorrespondence.Fine Examples.NonCoveringCorrespondence.Coarse

/-- `a → b`, `b' → c`, and a detour `a → m → c` through the non-participant `m`. -/
def R (p q : Fine) : Prop :=
  (p = a ∧ q = b) ∨ (p = b' ∧ q = c) ∨ (p = a ∧ q = m) ∨ (p = m ∧ q = c)

theorem step {p q : Coarse} : transR C R p q → (p = x ∧ q = y) ∨ (p = y ∧ q = z) := by
  rintro ⟨u, v, hu, hv, r⟩
  simp only [C, R] at hu hv r
  rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem tc {p q : Coarse} (h : Relation.TransGen (transR C R) p q) :
    (p = x ∧ q = y) ∨ (p = y ∧ q = z) ∨ (p = x ∧ q = z) := by
  induction h with
  | single h => rcases step h with h | h <;> simp [h]
  | tail _ h ih =>
    rcases step h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
    · rcases ih with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · simp
      · exact absurd h (by decide)
      · exact absurd h (by decide)

theorem plain_exact :
    ∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen R) p q := by
  intro p q h
  rcases tc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, Examples.NonCoveringCorrespondence.Fine.b, by simp [C], by simp [C], .single (by simp [R])⟩
  · exact ⟨b', c, by simp [C], by simp [C], .single (by simp [R])⟩
  · exact ⟨a, c, by simp [C], by simp [C],
      Relation.TransGen.tail (b := m) (.single (by simp [R])) (by simp [R])⟩

theorem reach_a {p q : Fine} (h : Relation.TransGen (Rc C R) p q) (hp : p = a) : q = b := by
  induction h with
  | single r =>
    subst hp; obtain ⟨r, w, hw⟩ := r
    simp only [R, C] at r hw; rcases r with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> simp_all
  | tail _ r ih =>
    subst ih; obtain ⟨r, -⟩ := r; simp [R] at r

theorem restrict_fails :
    ¬ ∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen (Rc C R)) p q := by
  intro h
  have hxz : Relation.TransGen (transR C R) x z :=
    .tail (b := y) (.single ⟨a, Examples.NonCoveringCorrespondence.Fine.b, by simp [C], by simp [C], by simp [R]⟩)
      ⟨b', c, by simp [C], by simp [C], by simp [R]⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h x z hxz
  have hu' : u = a := by simp only [C] at hu; rcases hu with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp_all
  have hv' : v = c := by simp only [C] at hv; rcases hv with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ <;> simp_all
  subst hv'
  exact absurd (reach_a huv hu') (by decide)

end Examples.RcStrict

/-! ## A non-vacuous witness that `TransGen` lifting does not need connectivity -/

namespace Examples.NonVacuous

inductive Fine | u | u' | v deriving DecidableEq
inductive Coarse | x | y deriving DecidableEq
open Fine Coarse

def C (p : Fine) (q : Coarse) : Prop := (p = u ∧ q = x) ∨ (p = u' ∧ q = x) ∨ (p = v ∧ q = y)
def E (p q : Fine) : Prop := (p = u ∧ q = v) ∨ (p = u' ∧ q = v)

theorem e_tgt {p q : Fine} (h : Relation.TransGen E p q) : q = v := by
  cases h with
  | single h => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  | tail _ h => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h

theorem step_xy {p q : Coarse} (h : transR C E p q) : p = x ∧ q = y := by
  obtain ⟨s, t, hs, ht, e⟩ := h
  simp only [E, C] at e hs ht
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem tc_xy {p q : Coarse} (h : Relation.TransGen (transR C E) p q) : p = x ∧ q = y := by
  induction h with
  | single h => exact step_xy h
  | tail _ h ih => exact ⟨ih.1, (step_xy h).2⟩

theorem witness :
    Relation.TransGen (transR C E) x y ∧
    (∀ a b p q, C a p → C b q → Relation.TransGen (transR C E) p q → Relation.TransGen E a b) ∧
    ShareW C u u' ∧ ¬ Relation.ReflTransGen E u u' := by
  refine ⟨.single ⟨u, v, by simp [C], by simp [C], by simp [E]⟩, ?_, ⟨x, by simp [C], by simp [C]⟩, ?_⟩
  · intro a b p q ha hb h
    obtain ⟨hp, hq⟩ := tc_xy h
    subst hp hq
    simp only [C] at ha hb
    have hb' : b = v := by rcases hb with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> simp_all
    subst hb'
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
    · exact .single (by simp [E])
    · exact .single (by simp [E])
    · exact absurd h (by decide)
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · exact absurd h (by decide)
    · exact absurd (e_tgt h) (by decide)

end Examples.NonVacuous

/-! ## `CBack` is not necessary for closure exactness, even over a covering -/

namespace Examples.NotCBack

inductive Fine | a | b | b' | c deriving DecidableEq
/-! The coarse type is the three-point `ClosureLaw.Examples.NonCoveringCorrespondence.Coarse`; the fine type has no
non-participant. -/
open Examples.NonCoveringCorrespondence (Coarse)
open Fine Examples.NonCoveringCorrespondence.Coarse

def C (p : Fine) (q : Coarse) : Prop :=
  (p = a ∧ q = x) ∨ (p = b ∧ q = y) ∨ (p = b' ∧ q = y) ∨ (p = c ∧ q = z)
def R (p q : Fine) : Prop := (p = a ∧ q = b) ∨ (p = b' ∧ q = c) ∨ (p = a ∧ q = c)

theorem covers : Organization.Grain.Covers C := by
  intro p; cases p
  · exact ⟨x, by simp [C]⟩
  · exact ⟨y, by simp [C]⟩
  · exact ⟨y, by simp [C]⟩
  · exact ⟨z, by simp [C]⟩

theorem step {p q : Coarse} : transR C R p q →
    (p = x ∧ q = y) ∨ (p = y ∧ q = z) ∨ (p = x ∧ q = z) := by
  rintro ⟨u, v, hu, hv, r⟩
  simp only [C, R] at hu hv r
  rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem exact :
    ∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen R) p q := by
  intro p q h
  have key : (p = x ∧ q = y) ∨ (p = y ∧ q = z) ∨ (p = x ∧ q = z) := by
    induction h with
    | single h => exact step h
    | tail _ h ih =>
      rcases step h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
      · rcases ih with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · simp
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rcases ih with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, b, by simp [C], by simp [C], .single (by simp [R])⟩
  · exact ⟨b', c, by simp [C], by simp [C], .single (by simp [R])⟩
  · exact ⟨a, c, by simp [C], by simp [C], .single (by simp [R])⟩

theorem not_cback : ¬ CBack C R := by
  intro h
  obtain ⟨c', r, hc'⟩ := h b b' c z ⟨y, by simp [C], by simp [C]⟩ (by simp [R]) (by simp [C])
  simp [R] at r

end Examples.NotCBack

end Cascade.Organization.Correspondence.ClosureExactness
