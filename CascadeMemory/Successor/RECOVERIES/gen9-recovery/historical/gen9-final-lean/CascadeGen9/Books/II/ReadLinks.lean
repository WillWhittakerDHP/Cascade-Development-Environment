import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Organization
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Readings

/-!
# Book II · Links read from records under a shared reading (1March09)

STATUS: 1March09 Steward construction, proposed, **not seated**; repaired after stage-2 review (r1). A new
additive Book II module. No existing declaration is changed.

## Question

Book II takes a record as evidence of an organizational link through a **reading law**
(`Organization.OrgFrame.Warrants F q a b`: every account of the family satisfying the record qualification
`q` has the link from `a` to `b`). A report can name its endpoints only up to a reading (a role label, a
convention about which end is which). When two link records share that reading, does a route verdict
obtained from the links depend on keeping the readings together, or may each record be replaced by its
own qualification (Book I `Readings.marginal`, the existing `Records.readings`)?

## Results

* `WarrantsUnder O F ι e`: under each reading `r`, the record warrants the link `e r` — the existing
  `OrgFrame.Warrants` applied reading by reading. Nothing else is assumed about the reading.
* **Positive (consequential use of Book I `Readings`).** If every **coherent** reading pair of two link
  records yields a route from `a` to `b` through the two read links (read without direction), the route is
  Entailed on the inhabited joint family (`entailed_route_of_read_links`, calling
  `Readings.entailed_route_of_joint_known`, which calls `Reach.route_of_known`).
* **Adverse populated control.** Three bearers `a`, `m`, `b`; two records each report a link with `m`
  whose other end depends on one shared labelling convention. Jointly the route `a ⇝ b` is Entailed;
  with each record replaced by its own qualification the family has MixedAnswers, because an incoherent
  combination (both records naming `a`) leaves `b` cut off (`Examples.joint_entailed_marginal_mixed`).
  The cut is the Book I `Reach.not_route_of_closed`. **What the control does and does not show.** Its
  accounts are the reading coordinates themselves (which end each link has), so each reading's
  qualification is extensionally the link query and the reading law holds by definition — the circular
  form the `Warrants` docstring warns against. The control therefore tests loss of correlation between
  readings, not the warrant for reading a record as a link; the Entailed verdict comes from the coherence
  premise `C := Eq`.
* Commuting the two qualifications does not detect the loss: the marginal qualifications commute
  (`Records.qualify_comm`), as do the extended-account ones (`Readings.ext_order_free`). The defect is
  loss of correlation, not order dependence.

## Placement and limits

The general route rule is Book I-statable and is placed in Book I `Readings`. What remains here is the
Book II reading law (`OrgFrame.Warrants`, applied per reading) and its organizational instance. The
stage-2 reviewer holds that nothing here needs a Book II concept (only `rel` is used; `mem` is trivial);
that objection is recorded, not resolved: the module is kept as the Book II consumer of the Book I rule
because `Warrants` is Book II's existing premise form. No membership premise is used (`mem` is trivial in the
control), no adjacency reading is chosen, and `Routes.AdjacencyCandidate` is not used. The control is an
abstract organization with labels; it is not a case, does not represent a physical report, and gives no
physical passage, connection or continuity. The coherence relation is a premise whose warrant is external.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.ReadLinks

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.Records CascadeGen9.BookI.OneStep
open CascadeGen9.BookI.Readings CascadeGen9.BookII.Organization

universe u v w x

section General

variable {σ : Type u} {B : Type x} {ρ₁ : Type v} {ρ₂ : Type w}

/-- **Reading-indexed reading law:** under each reading `r` the record warrants the link `e r`. -/
def WarrantsUnder {ρ : Type v} (O : OrgFrame σ B) (F : σ → Prop) (ι : Interp σ ρ) (e : ρ → B × B) :
    Prop :=
  ∀ r, O.Warrants F (ι r) (e r).1 (e r).2

/-- The links asserted by two read records. -/
def readPair (p q : B × B) : B → B → Prop := fun x y => (x, y) = p ∨ (x, y) = q

theorem rel_of_readPair {O : OrgFrame σ B} {s : σ} {p q : B × B} (hp : O.rel s p.1 p.2)
    (hq : O.rel s q.1 q.2) {x y : B} (h : readPair p q x y) : O.rel s x y := by
  rcases h with h | h
  · subst h; exact hp
  · subst h; exact hq

/-- **A route from two jointly read link records is Entailed on the inhabited joint family.** -/
theorem entailed_route_of_read_links {O : OrgFrame σ B} {F : σ → Prop} {C : ρ₁ → ρ₂ → Prop}
    {ι₁ : Interp σ ρ₁} {ι₂ : Interp σ ρ₂} {e₁ : ρ₁ → B × B} {e₂ : ρ₂ → B × B} {a b : B}
    (h₁ : WarrantsUnder O F ι₁ e₁) (h₂ : WarrantsUnder O F ι₂ e₂)
    (hroute : ∀ r₁ r₂, C r₁ r₂ → Route (Connected (readPair (e₁ r₁) (e₂ r₂))) a b)
    (hne : ∃ s, qualify F (jointQ C ι₁ ι₂) s) :
    Entailed (qualify F (jointQ C ι₁ ι₂)) (fun s => Route (Connected (O.rel s)) a b) := by
  refine entailed_route_of_joint_known
    (known := fun r₁ r₂ => Connected (readPair (e₁ r₁) (e₂ r₂))) ?_ hroute hne
  intro r₁ r₂ s hF _ k₁ k₂ x y hk
  have hp := h₁ r₁ s hF k₁
  have hq := h₂ r₂ s hF k₂
  rcases hk with hk | hk
  · exact Or.inl (rel_of_readPair hp hq hk)
  · exact Or.inr (rel_of_readPair hp hq hk)

end General

/-! ## Populated organizational control -/

namespace Examples

inductive Node | a | m | b
  deriving DecidableEq

/-- First record: a link at `m`, other end `a` under convention `true`, `b` under `false`. -/
def e₁ : Bool → Node × Node
  | true => (.a, .m)
  | false => (.b, .m)

/-- Second record: a link from `m`, other end `b` under convention `true`, `a` under `false`. -/
def e₂ : Bool → Node × Node
  | true => (.m, .b)
  | false => (.m, .a)

/-- Accounts record which end each link actually has; membership is trivial. -/
def O : OrgFrame (Bool × Bool) Node where
  mem := fun _ _ => True
  rel := fun s x y => (x, y) = e₁ s.1 ∨ (x, y) = e₂ s.2

def all : Bool × Bool → Prop := fun _ => True

theorem warrants₁ : WarrantsUnder O all Readings.Examples.ι₁ e₁ := by
  intro c s _ hs
  have h : s.1 = c := hs
  exact Or.inl (by rw [h])

theorem warrants₂ : WarrantsUnder O all Readings.Examples.ι₂ e₂ := by
  intro c s _ hs
  have h : s.2 = c := hs
  exact Or.inr (by rw [h])

/-- Under each shared convention the two read links join `a` to `b` through `m`. -/
theorem coherent_routes :
    ∀ r₁ r₂ : Bool, r₁ = r₂ → Route (Connected (readPair (e₁ r₁) (e₂ r₂))) Node.a Node.b := by
  rintro r₁ r₂ rfl
  cases r₁
  · exact Relation.TransGen.tail (Relation.TransGen.single (Or.inr (Or.inr rfl)))
      (Or.inr (Or.inl rfl))
  · exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl (Or.inl rfl)))
      (Or.inl (Or.inr rfl))

/-- In the incoherent account `(true, false)` both links end at `a`; `b` is cut off. -/
theorem no_route_incoherent : ¬ Route (Connected (O.rel (true, false))) Node.a Node.b := by
  refine Reach.not_route_of_closed (S := {n | n ≠ Node.b}) ?_ (by decide) (by simp)
  intro x y _ h
  rcases h with (h | h) | (h | h)
  · simp only [e₁, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; decide
  · simp only [e₂, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; decide
  · simp only [e₁, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; decide
  · simp only [e₂, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; decide

/-- **Joint: Entailed. Separate qualifications: MixedAnswers.** The positive half is the general
`entailed_route_of_read_links`. -/
theorem joint_entailed_marginal_mixed :
    Entailed (qualify all (jointQ (· = ·) Readings.Examples.ι₁ Readings.Examples.ι₂))
        (fun s => Route (Connected (O.rel s)) Node.a Node.b) ∧
      MixedAnswers (qualify all (marginalQ Readings.Examples.ι₁ Readings.Examples.ι₂))
        (fun s => Route (Connected (O.rel s)) Node.a Node.b) := by
  refine ⟨entailed_route_of_read_links warrants₁ warrants₂ coherent_routes
    ⟨(true, true), trivial, true, true, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨(true, true), ⟨trivial, ⟨true, rfl⟩, ⟨true, rfl⟩⟩, ?_⟩
    exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl (Or.inl rfl)))
      (Or.inl (Or.inr rfl))
  · exact ⟨(true, false), ⟨trivial, ⟨true, rfl⟩, ⟨false, rfl⟩⟩, no_route_incoherent⟩

end Examples

end CascadeGen9.BookII.ReadLinks
