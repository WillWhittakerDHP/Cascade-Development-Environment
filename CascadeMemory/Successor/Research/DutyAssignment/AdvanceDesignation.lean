import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Common

/-!
# Duty assignment VI: designating the carrier in advance, under information (B056, item 6)

General setting.  Histories `H`; `info : H → I` is what is known when the designation is due;
routes `R`, each with a duty `duty r : Set H` ("route `r` delivers").  A designation
`δ : I → R` imposes the duty of the designated route: `h ∈ duty (δ (info h))`.

* `designation_sufficient` : if every route's duty is sufficient for `G` within `L`, so is every
  designation.
* `exists_clearing_designation_iff` : a designation clearing `G` (every success in `L` has its
  designated route's duty met) exists iff in each fibre of `info` some single route's duty contains
  every success of `L` in that fibre.
* `exists_clearing_afterwards_iff` : choosing the carrier afterwards (`δ' : H → R`), a clearing
  choice exists iff every success in `L` has some carrier; this is the previous theorem with
  `info := id`.

Instance (`OrService`): histories `I × Bool × Bool`, routes `A`, `B`, the OR-service.
* `or_designation_sufficient` (6a), `or_clearing_iff` (6b),
* `Witness.no_clearing_designation`, `Witness.every_success_has_carrier` (6c),
* `or_afterwards_clears` (6d).
-/

set_option autoImplicit false

namespace Duty.Designation

variable {H I R : Type*}

/-- The designation `δ` clears `G` within `L`: every success in `L` meets its designated duty. -/
def Clears (info : H → I) (duty : R → Set H) (L G : Set H) (δ : I → R) : Prop :=
  ∀ h ∈ L ∩ G, h ∈ duty (δ (info h))

/-- The designation `δ` is sufficient within `L`: meeting the designated duty guarantees `G`. -/
def Sufficient (info : H → I) (duty : R → Set H) (L G : Set H) (δ : I → R) : Prop :=
  ∀ h ∈ L, h ∈ duty (δ (info h)) → h ∈ G

/-- (6a, general) If each route's duty is sufficient, every designation is. -/
theorem designation_sufficient (info : H → I) (duty : R → Set H) (L G : Set H)
    (hR : ∀ r, ∀ h ∈ L, h ∈ duty r → h ∈ G) (δ : I → R) : Sufficient info duty L G δ :=
  fun h hL hd => hR _ h hL hd

/-- (6b, general) A clearing designation exists iff in each `info`-fibre a single route's duty
holds throughout the successes of `L`. -/
theorem exists_clearing_designation_iff (info : H → I) (duty : R → Set H) (L G : Set H) :
    (∃ δ : I → R, Clears info duty L G δ) ↔
      ∀ i, ∃ r, ∀ h ∈ L ∩ G, info h = i → h ∈ duty r := by
  constructor
  · rintro ⟨δ, hδ⟩ i
    exact ⟨δ i, fun h hh hi => hi ▸ hδ h hh⟩
  · intro hex
    choose δ hδ using hex
    exact ⟨δ, fun h hh => hδ (info h) h hh rfl⟩

/-- (6d, general) Choosing the carrier afterwards: a clearing choice `δ' : H → R` exists iff every
success has some carrier.  Corollary of `exists_clearing_designation_iff` with `info := id`.  Needs a route to exist: with `R` empty and `H` nonempty no `δ'` exists at all. -/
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

/-- Designating in advance is never better than choosing afterwards. -/
theorem clears_afterwards_of_advance (info : H → I) (duty : R → Set H) (L G : Set H)
    (δ : I → R) (hδ : Clears info duty L G δ) : Clears id duty L G (δ ∘ info) := hδ

namespace OrService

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

/-- (6a) Every advance designation is sufficient for the OR-service, for any `L`. -/
theorem or_designation_sufficient (L : Set (Hist I)) (δ : I → Route) :
    Sufficient Prod.fst duty L G δ := by
  refine designation_sufficient _ _ _ _ (fun r h _ hd => ?_) δ
  cases r
  · exact Or.inl hd
  · exact Or.inr hd

/-- (6b) A clearing advance designation exists iff for each occasion `i` one route delivers in
every success of `L` with information `i`. -/
theorem or_clearing_iff (L : Set (Hist I)) :
    (∃ δ : I → Route, Clears Prod.fst duty L G δ) ↔
      ∀ i, ∃ r, ∀ h ∈ L ∩ G, h.1 = i → h ∈ duty r :=
  exists_clearing_designation_iff _ _ _ _

/-- (6d) Choosing the carrier afterwards always clears the OR-service. -/
theorem or_afterwards_clears (L : Set (Hist I)) :
    Clears id duty L G (fun h : Hist I => if h.2.1 = true then Route.A else Route.B) := by
  rintro ⟨i, a, b⟩ ⟨-, hG⟩
  cases a
  · simpa [G, duty] using hG
  · simp [duty]

namespace Witness

/-- Two admitted histories with the same (trivial) information: `10` and `01`. -/
def L : Set (Hist Unit) := {h | (h.2.1 = true ∧ h.2.2 = false) ∨ (h.2.1 = false ∧ h.2.2 = true)}

/-- (6c) No advance designation clears the OR-service. -/
theorem no_clearing_designation : ¬ ∃ δ : Unit → Route, Clears Prod.fst duty L G δ := by
  rintro ⟨δ, hδ⟩
  have h10 := hδ ((), true, false) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  have h01 := hδ ((), false, true) ⟨Or.inr ⟨rfl, rfl⟩, Or.inr rfl⟩
  cases hr : δ () <;> simp [hr, duty] at h10 h01

/-- (6c) Every designation faults some success. -/
theorem every_designation_faults (δ : Unit → Route) :
    ∃ h ∈ L ∩ G, h ∉ duty (δ h.1) := by
  by_contra hc
  exact no_clearing_designation ⟨δ, fun h hh => by by_contra hn; exact hc ⟨h, hh, hn⟩⟩

/-- (6c) Yet every success has some carrier. -/
theorem every_success_has_carrier : ∀ h ∈ (G : Set (Hist Unit)), ∃ r, h ∈ duty r := by
  rintro ⟨i, a, b⟩ (h | h)
  · exact ⟨Route.A, h⟩
  · exact ⟨Route.B, h⟩

end Witness

end OrService

end Duty.Designation
