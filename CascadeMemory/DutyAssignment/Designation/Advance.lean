import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Common

/-!
# Designating the carrier in advance, under information

Histories `H`; `info : H → I` is what is known when the designation is due; routes `R`, each with a duty `duty r : Set
H` ("route `r` delivers").  A designation `δ : I → R` imposes the duty of the designated route: `h ∈ duty (δ (info
h))`.

* `designation_sufficient`: if every route's duty is sufficient for `G` within `L`, so is every designation.
* `exists_clearing_designation_iff`: a designation clearing `G` (every success in `L` has its designated route's duty
  met) exists iff in each fibre of `info` some single route's duty contains every success of `L` in that fibre.
* `exists_clearing_afterwards_iff`: choosing the carrier afterwards (`δ' : H → R`), with some route existing, a
  clearing choice exists iff every success in `L` has some carrier.

`Examples.OrService` has histories `I × Bool × Bool`, routes `A` and `B`, and the service that some route delivers.
Choosing afterwards always clears it (`or_afterwards_clears`).  In `Examples.AdvanceDesignationWitness` the information
does not say which route delivers: every success has a carrier (`every_success_has_carrier`) and no designation in
advance clears the service (`no_clearing_designation`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Designation

variable {H I R : Type*}

/-- The designation `δ` clears `G` within `L`: every success in `L` meets its designated duty. -/
def Clears (info : H → I) (duty : R → Set H) (L G : Set H) (δ : I → R) : Prop :=
  ∀ h ∈ L ∩ G, h ∈ duty (δ (info h))

/-- The designation `δ` is sufficient within `L`: meeting the designated duty guarantees `G`. -/
def Sufficient (info : H → I) (duty : R → Set H) (L G : Set H) (δ : I → R) : Prop :=
  ∀ h ∈ L, h ∈ duty (δ (info h)) → h ∈ G

theorem designation_sufficient (info : H → I) (duty : R → Set H) (L G : Set H)
    (hR : ∀ r, ∀ h ∈ L, h ∈ duty r → h ∈ G) (δ : I → R) : Sufficient info duty L G δ :=
  fun h hL hd => hR _ h hL hd

theorem exists_clearing_designation_iff (info : H → I) (duty : R → Set H) (L G : Set H) :
    (∃ δ : I → R, Clears info duty L G δ) ↔
      ∀ i, ∃ r, ∀ h ∈ L ∩ G, info h = i → h ∈ duty r := by
  constructor
  · rintro ⟨δ, hδ⟩ i
    exact ⟨δ i, fun h hh hi => hi ▸ hδ h hh⟩
  · intro hex
    choose δ hδ using hex
    exact ⟨δ, fun h hh => hδ (info h) h hh rfl⟩

theorem exists_clearing_afterwards_iff [Nonempty R] (duty : R → Set H) (L G : Set H) :
    (∃ δ' : H → R, Clears id duty L G δ') ↔ ∀ h ∈ L ∩ G, ∃ r, h ∈ duty r := by
  rw [exists_clearing_designation_iff]
  constructor
  · intro hex h hh
    obtain ⟨r, hr⟩ := hex h
    exact ⟨r, hr h hh rfl⟩
  · intro hex i
    by_cases hi : i ∈ L ∩ G
    · obtain ⟨r, hr⟩ := hex i hi
      exact ⟨r, fun h _ he => by subst he; exact hr⟩
    · exact ⟨Classical.arbitrary R, fun h hh he => by subst he; exact absurd hh hi⟩

namespace Examples.OrService

/-- The two routes. -/
inductive Route | A | B
  deriving DecidableEq

variable {I : Type*}

/-- Histories: (occasion information, route A delivered, route B delivered). -/
abbrev Hist (I : Type*) := I × Bool × Bool

/-- The duty of a route: it delivers. -/
def duty : Route → Set (Hist I)
  | .A => {h | h.2.1 = true}
  | .B => {h | h.2.2 = true}

/-- The OR-service. -/
def G : Set (Hist I) := {h | h.2.1 = true ∨ h.2.2 = true}

theorem or_afterwards_clears (L : Set (Hist I)) :
    Clears id duty L OrService.G (fun h : Hist I => if h.2.1 = true then Route.A else Route.B) := by
  rintro ⟨i, a, b⟩ ⟨-, hG⟩
  cases a
  · simpa [OrService.G, duty] using hG
  · simp [duty]

end Examples.OrService
end Cascade.DutyAssignment.Designation
namespace Cascade.DutyAssignment.Designation.Examples.AdvanceDesignationWitness
variable {H I R : Type*}
variable {I : Type*}

/-- Two admitted histories with the same (trivial) information: `10` and `01`. -/
def L : Set (OrService.Hist Unit) := {h | (h.2.1 = true ∧ h.2.2 = false) ∨ (h.2.1 = false ∧ h.2.2 = true)}

theorem no_clearing_designation : ¬ ∃ δ : Unit → OrService.Route, Clears Prod.fst OrService.duty L OrService.G δ := by
  rintro ⟨δ, hδ⟩
  have h10 := hδ ((), true, false) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  have h01 := hδ ((), false, true) ⟨Or.inr ⟨rfl, rfl⟩, Or.inr rfl⟩
  cases hr : δ () <;> simp [hr, OrService.duty] at h10 h01

theorem every_success_has_carrier : ∀ h ∈ (OrService.G : Set (OrService.Hist Unit)), ∃ r, h ∈ OrService.duty r := by
  rintro ⟨i, a, b⟩ (h | h)
  · exact ⟨OrService.Route.A, h⟩
  · exact ⟨OrService.Route.B, h⟩

end Cascade.DutyAssignment.Designation.Examples.AdvanceDesignationWitness
