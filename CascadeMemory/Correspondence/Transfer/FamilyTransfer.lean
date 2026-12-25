import Cascade.Answer.Field
import Cascade.Family
import Cascade.Verdict
import Cascade.Relational
import Mathlib.Tactic.FinCases
import CascadeMemory.Correspondence.Transfer.PresentationTransport
import Organization.Lift
import CascadeMemory.Organization.Lift.RegionEntryExit

/-!
# Fields along a relation of families, and coarse routes lifted from entry to exit

**Families.**  Two families related so that each member of either has a partner in the other, with related members
answering alike, have the same field, for an arbitrary answer type (`field_eq_of_related`), and one answer is
determined for both or for neither (`determined_iff_of_related`); coverage of the first family alone gives inclusion of
the fields (`field_sub_of_covers`).  With the answer type `Cascade.Ans` this covers questions that apply only to some
members (`polar`, `polar_agree`).  A question on one family can be read on the other along the relation if and only if
members sharing a partner answer alike (`readable_iff_cofiber_constant`).

**Routes.**  If in every fibre each point entered from another fibre reaches each point from which a step leaves to
another fibre (`EntryExit`), every coarse route through distinct fibres has a fine route between some members of its
end fibres (`lift_of_entryExit`).  This is `Cascade.Organization.Lift.RegionRoutes.ex_of_entryExit`, where regions may
overlap, for the fibres of a map.  The premise is weaker than `FibreReach`, the hypothesis of
`Cascade.Abstraction.zoom_exact`: it holds for a directed chain in which one point of a fibre does not reach another
(`Chain.entryExit_not_fibreReach`).
-/

namespace Cascade.Correspondence.Transfer.FamilyTransfer
open Cascade.Answer PresentationTransport
open _root_.Organization.Lift (Cov CovR)
open Cascade.Relational.Separations (f)

/-! ## Correspondence between families -/
section Transfer
variable {M N A : Type}

/-- The span of related admissible pairs. -/
def span (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) : Set (M × N) :=
  {p | p.1 ∈ Γ ∧ p.2 ∈ Δ ∧ Rel p.1 p.2}

theorem field_sub_of_covers {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (ha : Respects Rel Γ Δ q q') : Field Γ q ⊆ Field Δ q' := by
  rintro a ⟨m, hm, rfl⟩
  obtain ⟨n, hn, hr⟩ := hc m hm
  exact ⟨n, hn, (ha m hm n hn hr).symm⟩

theorem field_eq_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (hb : CovR Rel Γ Δ) (ha : Respects Rel Γ Δ q q') :
    Field Γ q = Field Δ q' :=
  (field_sub_of_covers hc ha).antisymm
    (field_sub_of_covers (Rel := flip Rel) hb fun n hn m hm r => (ha m hm n hn r).symm)

theorem determined_iff_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (hb : CovR Rel Γ Δ) (ha : Respects Rel Γ Δ q q') (a : A) :
    Field.Determined Γ q a ↔ Field.Determined Δ q' a := by
  rw [Field.determined_iff, Field.determined_iff, field_eq_of_related hc hb ha]

theorem readable_iff_cofiber_constant [Nonempty A] {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {q : M → A} :
    (∃ q' : N → A, Respects Rel Γ Δ q q') ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, ∀ n ∈ Δ, Rel m n → Rel m' n → q m = q m' := by
  classical
  constructor
  · rintro ⟨q', h⟩ m hm m' hm' n hn hr hr'
    exact (h m hm n hn hr).trans (h m' hm' n hn hr').symm
  · intro h
    refine ⟨fun n => if hx : ∃ m, m ∈ Γ ∧ Rel m n then q hx.choose else Classical.arbitrary A, ?_⟩
    intro m hm n hn hr
    have hx : ∃ m, m ∈ Γ ∧ Rel m n := ⟨m, hm, hr⟩
    simp only [dif_pos hx]
    exact h m hm _ hx.choose_spec.1 n hn hr hx.choose_spec.2

/-- A partial question, given by its applicability and its body, read as a three-valued answer. -/
def polar (app body : M → Prop) [DecidablePred app] [DecidablePred body] (m : M) : Cascade.Ans :=
  if app m then (if body m then .yes else .no) else .inapplicable

theorem polar_agree {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {app body : M → Prop} {app' body' : N → Prop}
    [DecidablePred app] [DecidablePred body] [DecidablePred app'] [DecidablePred body']
    (happ : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → (app m ↔ app' n))
    (hbody : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → app m → (body m ↔ body' n)) :
    Respects Rel Γ Δ (polar app body) (polar app' body') := by
  intro m hm n hn hr
  unfold polar
  by_cases h : app m
  · have h' : app' n := (happ m hm n hn hr).1 h
    have hb := hbody m hm n hn hr h
    by_cases hbm : body m
    · simp [h, h', hbm, hb.1 hbm]
    · have : ¬ body' n := fun x => hbm (hb.2 x)
      simp [h, h', hbm, this]
  · have h' : ¬ app' n := fun x => h ((happ m hm n hn hr).2 x)
    simp [h, h']

end Transfer

/-! ## Entry-to-exit lifting -/
section Lift
open Cascade.Relational
variable {α β : Type}

/-- In every fibre, each point entered from another fibre reaches each point from which a step leaves to another. -/
def EntryExit (f : α → β) (R : α → α → Prop) : Prop :=
  ∀ m m', f m = f m' → (∃ a, R a m ∧ f a ≠ f m) → (∃ c, R m' c ∧ f c ≠ f m') →
    Relation.ReflTransGen R m m'

/-- The pushed relation off the diagonal (steps between different fibres). -/
def pushOff (f : α → β) (R : α → α → Prop) (x y : β) : Prop := x ≠ y ∧ push f R x y

theorem lift_of_entryExit {f : α → β} {R : α → α → Prop} (h : EntryExit f R) {x y : β}
    (hxy : Relation.TransGen (pushOff f R) x y) : push f (Relation.TransGen R) x y := by
  have hr : Organization.Lift.RegionRoutes.EntryExit (Set.range fun y => f ⁻¹' {y}) R := by
    rintro _ ⟨_, rfl⟩ m rfl m' hm' ⟨_, ⟨_, rfl⟩, hne, a, rfl, r⟩ ⟨_, ⟨_, rfl⟩, hne', c, rfl, r'⟩
    exact h m m' hm'.symm ⟨a, r, fun e => hne (by rw [e])⟩ ⟨c, r', fun e => hne' (by rw [e, hm'])⟩
  obtain ⟨a, ha, c, hc, r⟩ := Organization.Lift.RegionRoutes.ex_of_entryExit hr (U := f ⁻¹' {x}) (W := f ⁻¹' {y}) <|
    hxy.lift (fun y => f ⁻¹' {y}) fun x y ⟨hne, a, c, ha, hc, r⟩ =>
      ⟨fun e => hne (ha.symm.trans ((Set.ext_iff.1 e a).1 ha)), ⟨x, rfl⟩, ⟨y, rfl⟩, a, ha, c, hc, r⟩
  exact ⟨a, c, ha, hc, r⟩

/-- Within every fibre each point reaches each: the hypothesis of `Cascade.Abstraction.zoom_exact`. -/
def FibreReach (f : α → β) (R : α → α → Prop) : Prop := ∀ u v, f u = f v → Relation.ReflTransGen R u v

theorem entryExit_of_fibreReach {f : α → β} {R : α → α → Prop} (h : FibreReach f R) : EntryExit f R :=
  fun m m' hf _ _ => h m m' hf

namespace Chain
/-- The directed chain `0 → 1 → 2 → 3`. -/
def R : Fin 4 → Fin 4 → Prop := fun a b => a.val + 1 = b.val

theorem reach_mono {a b : Fin 4} (h : Relation.ReflTransGen R a b) : a.val ≤ b.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => have : _ + 1 = _ := hs; omega

theorem entryExit_not_fibreReach : EntryExit f R ∧ ¬ FibreReach f R := by
  constructor
  · intro m m' hf ⟨a, ha, hna⟩ ⟨c, hc, hnc⟩
    have ha' : a.val + 1 = m.val := ha
    have hc' : m'.val + 1 = c.val := hc
    fin_cases m <;> fin_cases m' <;> simp [f] at hf
    · exact .refl
    · exact .refl
    · exact .single (by show (1 : Fin 4).val + 1 = (2 : Fin 4).val; rfl)
    · -- entry `2`, exit `1`: but `2` is entered only from `1`, in the same fibre
      exfalso
      fin_cases a <;> simp [f] at ha' hna
    · exact .refl
    · exact .refl
  · intro h
    have := reach_mono (h 2 1 (by simp [f]))
    exact absurd this (by decide)
end Chain

end Lift
end Cascade.Correspondence.Transfer.FamilyTransfer
