import Cascade.Relational
import Organization.Incidence
import Organization.Lift

/-!
# Composing facts about wholes as an exchange of middles

Let `I b n` say that the middle element `b` lies in the whole `n`.  Two facts "some member to some member" that meet at
a whole join their ends through two middle elements sharing that whole.  That they compose at every
whole is `Cascade.Relational.ExchangeVia` for `Organization.Incidence.ShareW I`.  When the wholes are the
fibres of a map, sharing is the kernel of the map (`Cascade.Organization.Correspondence.ClosureLaw.shareW_graph`) and
this is middle exchange; when they overlap, sharing need not be the kernel of any map
(`Cascade.Organization.Correspondence.CoParticipation.Examples.SeamZones.seam_shareW_not_trans`).  For one region and
one pair of end wholes it is middle exchange for the constant map.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift

open Relational _root_.Organization.Incidence
open _root_.Organization.Lift hiding comp

variable {A B C ν : Type} {R : A → B → Prop} {S : B → C → Prop}

theorem exists_whole_iff {I : B → ν → Prop} {U : Set A} {W : Set C} :
    (∃ n, Ex R U (fib I n) ∧ Ex S (fib I n) W) ↔ Ex (comp (comp R (ShareW I)) S) U W :=
  ⟨fun ⟨n, ⟨a, ha, b, hb, hR⟩, b', hb', c, hc, hS⟩ => ⟨a, ha, c, hc, b', ⟨b, hR, n, hb, hb'⟩, hS⟩,
    fun ⟨a, ha, c, hc, b', ⟨b, hR, n, hb, hb'⟩, hS⟩ => ⟨n, ⟨a, ha, b, hb, hR⟩, b', hb', c, hc, hS⟩⟩

theorem wholes_compose_iff_exchangeVia {I : B → ν → Prop} :
    (∀ U W n, Ex R U (fib I n) → Ex S (fib I n) W → Ex (comp R S) U W) ↔ ExchangeVia R (ShareW I) S (comp R S) := by
  constructor
  · intro h a c hac
    obtain ⟨n, h1, h2⟩ := (exists_whole_iff (U := {a}) (W := {c})).2 ⟨a, rfl, c, rfl, hac⟩
    obtain ⟨_, rfl, _, rfl, h⟩ := h {a} {c} n h1 h2
    exact h
  · intro h U W n h1 h2
    obtain ⟨a, ha, c, hc, hac⟩ := exists_whole_iff.1 ⟨n, h1, h2⟩
    exact ⟨a, ha, c, hc, h a c hac⟩

theorem middleExchange_region_iff {U : Set A} {V : Set B} {W : Set C} :
    MiddleExchange (fun (_ : Unit) b => b ∈ V ∧ ∃ a ∈ U, R a b) (fun _ => ())
        (fun b (_ : Unit) => b ∈ V ∧ ∃ c ∈ W, S b c) ↔
      (Ex R U V → Ex S V W → Ex (compVia R S V) U W) := by
  constructor
  · rintro h ⟨a, ha, b, hb, hR⟩ ⟨b', hb', c, hc, hS⟩
    obtain ⟨m, ⟨hm, a, ha, hR⟩, -, c, hc, hS⟩ := h () () ⟨(), ⟨b, ⟨hb, a, ha, hR⟩, rfl⟩, b', rfl, hb', c, hc, hS⟩
    exact ⟨a, ha, c, hc, m, hm, hR, hS⟩
  · rintro h _ _ ⟨_, ⟨b, ⟨hb, a, ha, hR⟩, -⟩, b', -, hb', c, hc, hS⟩
    obtain ⟨a, ha, c, hc, m, hm, hR, hS⟩ := h ⟨a, ha, b, hb, hR⟩ ⟨b', hb', c, hc, hS⟩
    exact ⟨m, ⟨hm, a, ha, hR⟩, hm, c, hc, hS⟩

end Cascade.Organization.Lift
