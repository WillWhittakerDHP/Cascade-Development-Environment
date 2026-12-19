import Organization.Lift
import Cascade.Abstraction

/-!
# Critic review of A001 (critic-1)

C1: the TransGen strengthening that makes Book II's `tc_of_tc_lift` (not just Book I's `zoom_exact`)
a corollary of one every-pair theorem.

C2: the separating notion for twins.  `All` and `Cov` are invariant under any *strict surjective*
participant map (adding twins in the strict sense, where the twin's relation to itself and to its
original is also copied); under a *lax* twin (relations to the old participants copied, the twin's
self-relation not) `Cov` survives but `All` fails.
-/

namespace CriticA001
open Organization.Lift

/-! ## C1 -/
section C1
variable {X : Type} {𝒱 : Set (Set X)} {R : X → X → Prop}

/-- Every-pair, *TransGen* strength, no membership premise on `U`. -/
theorem all_tc_of_tc_lift (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.TransGen R a c) U W := by
  induction h with
  | @single W' h =>
    obtain ⟨hU, hW', b, hb, c', hc', hr⟩ := h
    intro a ha c hc
    exact Relation.TransGen.trans_left
      (Relation.TransGen.trans_right (hconn U hU a ha b hb) (.single hr)) (hconn W' hW' c' hc' c hc)
  | @tail V W' _ hVW ih =>
    obtain ⟨hV, hW', b, hb, c', hc', hr⟩ := hVW
    intro a ha c hc
    obtain ⟨v, hv⟩ : V.Nonempty := ⟨b, hb⟩
    exact Relation.TransGen.trans_left
      (Relation.TransGen.trans_left (ih a ha b hb) (.single hr)) (hconn W' hW' c' hc' c hc)

/-- The ends of a TransGen region route are inhabited. -/
theorem ends_nonempty {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    U.Nonempty ∧ W.Nonempty := by
  constructor
  · obtain ⟨c, ⟨-, -, a, ha, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h; exact ⟨a, ha⟩
  · obtain ⟨c, -, ⟨-, -, -, -, b, hb, -⟩⟩ := Relation.TransGen.tail'_iff.1 h; exact ⟨b, hb⟩

/-- **Book II's `tc_of_tc_lift`, recovered exactly** from the every-pair theorem. -/
theorem tc_of_tc_lift_derived (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    ∃ a ∈ U, ∃ c ∈ W, Relation.TransGen R a c := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := ends_nonempty h
  exact ⟨a, ha, c, hc, all_tc_of_tc_lift hconn h a ha c hc⟩

example : @tc_of_tc_lift_derived = @Organization.Lift.tc_of_tc_lift := rfl
end C1

/-! ## C2: twins -/
section C2
variable {P P' W : Type}

/-- A strict participant map: incidence and relation are pulled back exactly. -/
theorem all_pullback_iff (g : P' → P) (hg : Function.Surjective g) (R : P → P → Prop)
    (U V : Set P) :
    All (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ All R U V := by
  constructor
  · intro h a ha b hb
    obtain ⟨a', rfl⟩ := hg a; obtain ⟨b', rfl⟩ := hg b
    exact h a' ha b' hb
  · intro h a ha b hb; exact h _ ha _ hb

theorem cov_pullback_iff (g : P' → P) (hg : Function.Surjective g) (R : P → P → Prop)
    (U V : Set P) :
    Cov (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ Cov R U V := by
  constructor
  · intro h a ha
    obtain ⟨a', rfl⟩ := hg a
    obtain ⟨b', hb', r⟩ := h a' ha
    exact ⟨g b', hb', r⟩
  · intro h a ha
    obtain ⟨b, hb, r⟩ := h _ ha
    obtain ⟨b', rfl⟩ := hg b
    exact ⟨b', hb, r⟩

/-- **Lax twin breaks `All`**: one participant `false` with `R false false`; the twin `true` copies
every relation to and from the old participant (`R true false`, `R false true`) but not a
self-loop.  `All` on the one whole fails; `Cov` survives. -/
theorem lax_twin :
    All (fun (_ _ : Unit) => True) Set.univ Set.univ ∧
    (let R' : Bool → Bool → Prop := fun x y => ¬ (x = true ∧ y = true)
     -- copies of the old facts
     (R' true false ↔ True) ∧ (R' false true ↔ True) ∧ R' false false ∧
     ¬ All R' Set.univ Set.univ ∧ Cov R' Set.univ Set.univ) := by
  refine ⟨fun _ _ _ _ => trivial, by simp, by simp, by simp, ?_, ?_⟩
  · intro h; exact h true trivial true trivial ⟨rfl, rfl⟩
  · intro a _; exact ⟨false, trivial, by simp⟩

/-- The A001 `Twin.twin` is a strict twin: `fold` pulls the small structure's facts back exactly. -/
def inc3 (p : Fin 3) (w : Fin 2) : Prop := (w = 0 ∧ (p = 0 ∨ p = 1)) ∨ (w = 1 ∧ p = 2)
def inc2 (p : Fin 3) (w : Fin 2) : Prop := (w = 0 ∧ p = 0) ∨ (w = 1 ∧ p = 2)
def fold (p : Fin 3) : Fin 3 := if p = 1 then 0 else p
theorem twin_strict :
    (∀ p w, inc3 p w ↔ inc2 (fold p) w) ∧
    (∀ p q, ((p = 0 ∨ p = 1) ∧ q = 2) ↔ (fold p = 0 ∧ fold q = 2)) ∧
    ¬ Function.Surjective fold := by
  refine ⟨by unfold inc3 inc2 fold; decide, by unfold fold; decide, ?_⟩
  intro h; obtain ⟨p, hp⟩ := h 1; revert p hp; unfold fold; decide
end C2

end CriticA001
