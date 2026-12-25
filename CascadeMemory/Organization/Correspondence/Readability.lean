import Organization.Correspondence
import Cascade.Family
import Cascade.Abstraction

/-!
# Reading a question across a correspondence

Existential transport is `Organization.Grain.coarsen`, universal transport `Organization.Correspondence.allT`, and a
pair of readings that agree along a relation is `Organization.Grain.Homog`.

1. Restricting a family by `q` and then transporting it (`orderA`), or transporting it and then restricting by `q'`
   (`orderB`).  For one family `F` and one target condition `q'`, some source condition makes the two agree iff every
   surviving target has a source in `F` *all* of whose partners satisfy `q'` (`exists_source_reading_iff`), that is, iff
   `orderB` lies in the transport of `F ∩ allT R q'`; then `allT R q'` is such a condition
   (`allT_is_reading_of_exists`).  It is not necessary that `q'` be constant on the partners of every source: sources
   outside `F` do not matter (`uniform_not_necessary`).
2. A source question is readable along a relation iff it has a homogeneous target reading (`readable_iff_homog`).
   Readable along a composite gives readable along the first leg when the second leg covers the image of the first
   (`readable_of_readable_comp`), and not without that (`readable_comp_fails_without_mid_cover`).  Homogeneous readings
   compose (`readable_comp_of_readings`), but readability along the first leg alone does not pass to the composite
   (`readable_first_not_comp`).
3. If every fine account of the family has a related coarse account in the coarse family, and steps are sound along
   every related pair, then the absence of a route in every coarse account excludes one in every fine account
   (`coarse_exclusion_gives_fine_exclusion`).
-/

namespace Cascade.Organization.Correspondence.Readability

open Organization.Grain _root_.Organization.Correspondence

section Orders
variable {A B : Type}

/-- Restrict the source family by `q`, then transport along `R`. -/
def orderA (R : A → B → Prop) (F q : A → Prop) : B → Prop := coarsen R (fun a => F a ∧ q a)

/-- Transport the family along `R`, then restrict by `q'`. -/
def orderB (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) : B → Prop :=
  fun b => coarsen R F b ∧ q' b

theorem orderA_iff (R : A → B → Prop) (F q : A → Prop) (b : B) :
    orderA R F q b ↔ ∃ a, R a b ∧ (F a ∧ q a) := Iff.rfl

theorem orderB_iff (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) (b : B) :
    orderB R F q' b ↔ (∃ a, R a b ∧ F a) ∧ q' b := Iff.rfl

theorem allT_iff (R : A → B → Prop) (Q : B → Prop) (a : A) :
    allT R Q a ↔ ∀ b, R a b → Q b := Iff.rfl

theorem orders_eq_iff (R : A → B → Prop) (F q : A → Prop) (q' : B → Prop) :
    orderA R F q = orderB R F q' ↔
      (∀ a b, F a → R a b → q a → q' b) ∧
      (∀ b, (∃ a, R a b ∧ F a) → q' b → ∃ a, R a b ∧ (F a ∧ q a)) := by
  constructor
  · intro h
    refine ⟨fun a b hF hR hq => ?_, fun b hb hq' => ?_⟩
    · have h1 : orderA R F q b := (orderA_iff R F q b).2 ⟨a, hR, hF, hq⟩
      rw [h] at h1
      exact ((orderB_iff R F q' b).1 h1).2
    · have h1 : orderB R F q' b := (orderB_iff R F q' b).2 ⟨hb, hq'⟩
      rw [← h] at h1
      exact (orderA_iff R F q b).1 h1
  · rintro ⟨h1, h2⟩
    funext b
    apply propext
    rw [orderA_iff, orderB_iff]
    constructor
    · rintro ⟨a, hR, hF, hq⟩
      exact ⟨⟨a, hR, hF⟩, h1 a b hF hR hq⟩
    · rintro ⟨hb, hq'⟩
      exact h2 b hb hq'

theorem exists_source_reading_iff (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) :
    (∃ q, orderA R F q = orderB R F q') ↔
      ∀ b, (∃ a, R a b ∧ F a) → q' b → ∃ a, R a b ∧ (F a ∧ allT R q' a) := by
  constructor
  · rintro ⟨q, h⟩ b hb hq'
    obtain ⟨h1, h2⟩ := (orders_eq_iff R F q q').1 h
    obtain ⟨a, hR, hF, hq⟩ := h2 b hb hq'
    exact ⟨a, hR, hF, (allT_iff R q' a).2 (fun b' hR' => h1 a b' hF hR' hq)⟩
  · intro h
    exact ⟨allT R q', (orders_eq_iff R F (allT R q') q').2
      ⟨fun a b _ hR hq => (allT_iff R q' a).1 hq b hR, h⟩⟩

theorem allT_is_reading_of_exists (R : A → B → Prop) (F : A → Prop) (q' : B → Prop)
    (h : ∃ q, orderA R F q = orderB R F q') : orderA R F (allT R q') = orderB R F q' :=
  (orders_eq_iff R F (allT R q') q').2
    ⟨fun a b _ hR hq => (allT_iff R q' a).1 hq b hR, (exists_source_reading_iff R F q').1 h⟩

/-- Source `false` is related to both targets, source `true` to target `true` only. -/
def Rex : Bool → Bool → Prop := fun s t => s = false ∨ t = true
def Fex : Bool → Prop := fun s => s = true
def qex : Bool → Prop := fun t => t = true

theorem uniform_not_necessary :
    (∃ q, orderA Rex Fex q = orderB Rex Fex qex) ∧
      ¬ (∀ s t t', Rex s t → Rex s t' → (qex t ↔ qex t')) := by
  refine ⟨(exists_source_reading_iff Rex Fex qex).2 ?_, ?_⟩
  · rintro b - hq
    have hq' : b = true := hq
    refine ⟨true, Or.inr hq', rfl, (allT_iff Rex qex true).2 ?_⟩
    intro b' hb'
    have hb'' : true = false ∨ b' = true := hb'
    rcases hb'' with h | h
    · exact absurd h (by decide)
    · exact h
  · intro h
    have h1 : (true = true) ↔ (false = true) := h false true false (Or.inl rfl) (Or.inl rfl)
    exact absurd (h1.1 rfl) (by decide)

end Orders

section Composition
variable {A B D : Type}

/-- A source question is readable along a relation: sources with a common partner have the same answer. -/
def Readable (R : A → B → Prop) (q : A → Prop) : Prop :=
  ∀ a a' b, R a b → R a' b → (q a ↔ q a')

theorem readable_iff_homog (R : A → B → Prop) (q : A → Prop) :
    Readable R q ↔ ∃ q' : B → Prop, Homog R q q' := by
  constructor
  · intro h
    refine ⟨fun b => ∃ a, R a b ∧ q a, fun a b hR => ⟨fun hq => ⟨a, hR, hq⟩, ?_⟩⟩
    rintro ⟨a', hR', hq'⟩
    exact (h a a' b hR hR').2 hq'
  · rintro ⟨q', hq'⟩ a a' b hR hR'
    exact (hq' a b hR).trans (hq' a' b hR').symm

theorem readable_of_readable_comp (R₁ : A → D → Prop) (R₂ : D → B → Prop) (q : A → Prop)
    (hmid : ∀ a d, R₁ a d → ∃ b, R₂ d b)
    (h : Readable (Organization.Grain.comp R₁ R₂) q) : Readable R₁ q := by
  intro a a' d h1 h1'
  obtain ⟨b, h2⟩ := hmid a d h1
  exact h a a' b ⟨d, h1, h2⟩ ⟨d, h1', h2⟩

theorem readable_comp_fails_without_mid_cover :
    ∃ (R₁ : Bool → Unit → Prop) (R₂ : Unit → Unit → Prop) (q : Bool → Prop),
      Readable (Organization.Grain.comp R₁ R₂) q ∧ ¬ Readable R₁ q := by
  refine ⟨fun _ _ => True, fun _ _ => False, fun a => a = true, ?_, ?_⟩
  · rintro a a' b ⟨d, -, h2⟩ -
    exact h2.elim
  · intro h
    have h1 : (true = true) ↔ (false = true) := h true false () trivial trivial
    exact absurd (h1.1 rfl) (by decide)

theorem readable_comp_of_readings {R₁ : A → D → Prop} {R₂ : D → B → Prop} {q : A → Prop}
    {q₁ : D → Prop} {q₂ : B → Prop} (h₁ : Homog R₁ q q₁) (h₂ : Homog R₂ q₁ q₂) :
    Readable (Organization.Grain.comp R₁ R₂) q :=
  (readable_iff_homog _ _).2 ⟨q₂, homog_comp h₁ h₂⟩

theorem readable_first_not_comp :
    ∃ (R₁ : Bool → Bool → Prop) (R₂ : Bool → Unit → Prop) (q : Bool → Prop),
      Readable R₁ q ∧ ¬ Readable (Organization.Grain.comp R₁ R₂) q := by
  refine ⟨fun a d => a = d, fun _ _ => True, fun a => a = true, ?_, ?_⟩
  · intro a a' b h h'
    have e : a = a' := Eq.trans h (Eq.symm h')
    rw [e]
  · intro h
    have h1 : (true = true) ↔ (false = true) :=
      h true false () ⟨true, rfl, trivial⟩ ⟨false, rfl, trivial⟩
    exact absurd (h1.1 rfl) (by decide)

end Composition

section NegativeTransfer

theorem coarse_exclusion_gives_fine_exclusion {W V N M : Type} (f : N → M)
    (F : W → Prop) (G : V → Prop) (Rel : W → V → Prop)
    (s : W → N → N → Prop) (s' : V → M → M → Prop)
    (hcov : ∀ w, F w → ∃ v, G v ∧ Rel w v)
    (hsound : ∀ w v, F w → G v → Rel w v → ∀ x y, s w x y → f x = f y ∨ s' v (f x) (f y))
    (x y : N) (hex : ∀ v, G v → ¬ Relation.ReflTransGen (s' v) (f x) (f y)) :
    ∀ w, F w → ¬ Relation.ReflTransGen (s w) x y := by
  intro w hw hreach
  obtain ⟨v, hv, hr⟩ := hcov w hw
  exact hex v hv (hreach.lift' f fun x y h =>
    (hsound w v hw hv hr x y h).elim (fun e => by rw [Function.onFun, e]) .single)

end NegativeTransfer

end Cascade.Organization.Correspondence.Readability
