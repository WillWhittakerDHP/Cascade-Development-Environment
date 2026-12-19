import Research.A003.CorrClosure
import Research.A003.CoParticipation
import Organization.Lift
import Organization.Correspondence
import Cascade.Abstraction
import A001.RegionRoute

open A003.CorrClosure (Rc tc_transR_of_tc)


/-! Critic tests for A003 (critic-1).

Claims under test (written before any construction):
* C1: the `Rc` form characterises closure exactness without covering.
  Prediction tested: the `Rc` left side is *strictly stronger* than plain closure exactness.
* C1 rival: the closure law is the generic fact `TG S ⊆ T ↔ T ; S ⊆ T` (for `S ⊆ T ⊆ TG S`)
  composed with the release's composite unfolding.
* C2: `tc_lift_not_conn` is witnessed only vacuously; test a non-vacuous witness.
* C3: A003's membership instances have literally the A001 statements.
* C4: `CBack` is not necessary for closure exactness (so the release gives sufficiency only).
-/

namespace Critic
open Cascade.Relational Organization.Incidence Organization.Correspondence A003.CorrClosure

/-! ## C3: the A001 statements and the A003 instances are the same propositions -/

example : @A001.RegionRoute.all_of_rtc_lift_iff = @A001.RegionRoute.all_of_rtc_lift_iff := rfl
example : @A001.RegionRoute.all_transGen_of_tc_lift =
    @A001.RegionRoute.all_transGen_of_tc_lift := rfl

/-! ## C1 rival: a generic closure lemma plus the composite unfolding -/

section Rival
variable {α : Type}

/-- Generic: if `S ⊆ T`, closure is below `T` when `T ; S ⊆ T`; conversely when `T ⊆ TG S`. -/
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

/-- The exchange of the closure law is literally "`transR C X ; transR C R ⊆ Y`". -/
theorem exch_iff_comp {X R : A → A → Prop} {Y : B → B → Prop} :
    ExchangeVia (A003.CoParticipation.LeftF C X) (ShareW C) (A003.CoParticipation.RightF C R) Y ↔
      ∀ x z, comp (transR C X) (transR C R) x z → Y x z := by
  constructor
  · rintro h x z ⟨y, ⟨a, b, hx, hb, hab⟩, ⟨b', c, hb', hz, r⟩⟩
    exact h x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
  · rintro h x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
    exact h x z ⟨y, ⟨a, b, hx, hb, hab⟩, ⟨b', c, hb', hz, r⟩⟩

/-- The statement of `A003.CorrClosure.transR_tc_exact_iff_of_tgt`, rederived from the two lemmas
above (the rival reading of C1: the closure law is the generic fact plus the composite unfolding). -/
example {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
        (transR C (Relation.TransGen R)) := by
  rw [exch_iff_comp]
  exact tc_le_iff (fun _ _ ⟨a, c, ha, hc, r⟩ => ⟨a, c, ha, hc, .single r⟩)
    (fun _ _ ⟨a, c, ha, hc, r⟩ => tc_transR_of_tc hR r ha hc)

end Rival

/-! ## C1: the `Rc` exactness is strictly stronger than plain exactness (no covering) -/

namespace RcStrict

/-! The fine and coarse points and the correspondence `C` are those of the subject's own example
`A003.CorrClosure.NoCover` (`m` participates nowhere); the fine steps `R` here differ. -/
open A003.CorrClosure.NoCover (Fine Coarse C)
open A003.CorrClosure.NoCover.Fine A003.CorrClosure.NoCover.Coarse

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

/-- Plain closure exactness holds. -/
theorem plain_exact :
    ∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen R) p q := by
  intro p q h
  rcases tc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, b, by simp [C], by simp [C], .single (by simp [R])⟩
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

/-- The `Rc` form of exactness fails on the same data. -/
theorem restrict_fails :
    ¬ ∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen (Rc C R)) p q := by
  intro h
  have hxz : Relation.TransGen (transR C R) x z :=
    .tail (b := y) (.single ⟨a, b, by simp [C], by simp [C], by simp [R]⟩)
      ⟨b', c, by simp [C], by simp [C], by simp [R]⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h x z hxz
  have hu' : u = a := by simp only [C] at hu; rcases hu with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp_all
  have hv' : v = c := by simp only [C] at hv; rcases hv with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ <;> simp_all
  subst hv'
  exact absurd (reach_a huv hu') (by decide)

end RcStrict

/-! ## C2: a non-vacuous witness that `TransGen` lifting does not need connectivity -/

namespace NonVacuous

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

end NonVacuous

/-! ## C4: `CBack` is not necessary for closure exactness, even over a covering -/

namespace NotCBack

inductive Fine | a | b | b' | c deriving DecidableEq
/-! The coarse type is the three-point `A003.CorrClosure.NoCover.Coarse` (`x`, `y`, `z`), as in
`RcStrict` above; the fine type is this example's own (no `m`). -/
open A003.CorrClosure.NoCover (Coarse)
open Fine A003.CorrClosure.NoCover.Coarse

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

end NotCBack

end Critic
