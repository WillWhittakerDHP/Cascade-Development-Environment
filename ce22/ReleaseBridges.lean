import Mathlib
import Cascade.Assembly
import Organization.Incidence

/-!
# CE-22 — where the extraction/reconstruction pair already lives in release 1.0.1

Nothing here is adopted.  `E`, `R` are restated verbatim from the experimental
`Research.B026.Recon` (exp:07ea2371…) so that every bridge below is checked against the
release's own declarations only.

1. `gc_from_release`: the card's Galois connection is the release's
   `Organization.Incidence.img_gc` (exImg ⊣ allPre) for the *description incidence*
   `x ↦ (i, r i x)` restricted to the carrier, up to intersecting with the carrier.
   `gc_univ_mathlib`: with carrier `univ` it is the product over `i` of Mathlib's
   `Set.image_subset_iff`.
2. `recovery_iff_irect`: for the two side projections on the interface-matched carrier,
   recovery `R (E Γ) = Γ` is exactly the release's `Cascade.Assembly.IRect` (via `irect_iff`);
   `recovery_univ_iff_rect`: with one-point interface it is `Rect` (via `rect_iff_product`).
3. `amalg_iff_recovery`: the release's `Amalg` is recovery of the realized pairs, proved from
   release declarations only; `fieldEq_all_iff_recovery` chains it with `fieldEq_iff_amalg`.
4. `diag_not_recovered`: the release's `Cascade.Assembly.diag` is the two-bit family whose
   recovery fails.
-/

set_option autoImplicit false

namespace CE22.Bridges

section General
variable {X ι : Type} {L : ι → Type}

/-- Extraction (as in `Research.B026.Recon.E`). -/
def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

/-- Reconstruction (as in `Research.B026.Recon.R`). -/
def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

/-- The description incidence: an admitted case is incident to each of its local readings. -/
def descInc (S : Set X) (r : ∀ i, X → L i) : X → (Σ i, L i) → Prop :=
  fun x p => x ∈ S ∧ r p.1 x = p.2

/-- A family of local sets as one set of tagged readings. -/
def sig (e : ∀ i, Set (L i)) : Set (Σ i, L i) := {p | p.2 ∈ e p.1}

theorem sig_le_iff (e f : ∀ i, Set (L i)) : sig e ⊆ sig f ↔ ∀ i, e i ⊆ f i := by
  constructor
  · intro h i l hl
    exact h (show (⟨i, l⟩ : Σ i, L i) ∈ sig e from hl)
  · rintro h ⟨i, l⟩ hl
    exact h i hl

/-- Extraction is the existential image of the description incidence. -/
theorem exImg_eq (S : Set X) (r : ∀ i, X → L i) {A : Set X} (hA : A ⊆ S) :
    Organization.Incidence.exImg (descInc S r) A = sig (E r A) := by
  ext ⟨i, l⟩
  constructor
  · rintro ⟨x, hx, -, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, hA hx, h⟩

/-- Reconstruction is the carrier cut down by the universal preimage of the description
incidence. -/
theorem R_eq_inter_allPre (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) :
    R S r e = S ∩ Organization.Incidence.allPre (descInc S r) (sig e) := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, l⟩ ⟨-, hl⟩
    have hl' : r i x = l := hl
    subst hl'
    exact h i
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i => h ⟨i, r i x⟩ ⟨hx, rfl⟩⟩

/-- **The card's `gc`, derived from the release's `Organization.Incidence.img_gc`.** -/
theorem gc_from_release (S : Set X) (r : ∀ i, X → L i) {A : Set X} (hA : A ⊆ S)
    (e : ∀ i, Set (L i)) : (∀ i, E r A i ⊆ e i) ↔ A ⊆ R S r e := by
  have key := Organization.Incidence.img_gc (descInc S r) A (sig e)
  rw [← sig_le_iff, ← exImg_eq S r hA, R_eq_inter_allPre]
  constructor
  · intro h
    exact Set.subset_inter hA (key.mp h)
  · intro h
    exact key.mpr (h.trans Set.inter_subset_right)

/-- With carrier `univ`, the connection is the product of Mathlib's image–preimage adjunctions. -/
theorem gc_univ_mathlib (r : ∀ i, X → L i) :
    GaloisConnection (E r) (R (Set.univ : Set X) r) := by
  intro A e
  show (∀ i, r i '' A ⊆ e i) ↔ A ⊆ R Set.univ r e
  simp only [Set.image_subset_iff]
  exact ⟨fun h x hx => ⟨trivial, fun i => h i hx⟩, fun h i x hx => (h hx).2 i⟩

end General

/-! ## Two side projections: the release's rectangularity theorems are recovery -/

section Sides

/-- The two sides of a cut. -/
inductive Side | ins | out

/-- Description types of the two sides. -/
def Lab (X Y : Type) : Side → Type
  | .ins => X
  | .out => Y

/-- The two projections as descriptions. -/
def proj {X Y : Type} : ∀ i, X × Y → Lab X Y i
  | .ins => Prod.fst
  | .out => Prod.snd

/-- Interface-matched pairs. -/
def carrier {X Y I : Type} (ι : X → I) (κ : Y → I) : Set (X × Y) := {p | ι p.1 = κ p.2}

variable {X Y I : Type}

theorem R_E_proj (ι : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    R (carrier ι κ) proj (E proj Γ) =
      Cascade.Assembly.join (Prod.fst '' Γ) (Prod.snd '' Γ) (fun x y => ι x = κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨h .ins, h .out, hc⟩
  · rintro ⟨hx, hy, hc⟩
    refine ⟨hc, ?_⟩
    rintro (_ | _)
    · exact hx
    · exact hy

/-- **Recovery for the two side projections is the release's `IRect`.** -/
theorem recovery_iff_irect (ι : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    R (carrier ι κ) proj (E proj Γ) = Γ ↔ Cascade.Assembly.IRect ι κ Γ := by
  rw [Cascade.Assembly.irect_iff, R_E_proj]
  exact eq_comm

/-- **With carrier all pairs, recovery is the release's `Rect`** (the product theorem). -/
theorem recovery_univ_iff_rect (Γ : Set (X × Y)) :
    R Set.univ proj (E proj Γ) = Γ ↔ Cascade.Assembly.Rect Γ := by
  have h : R Set.univ proj (E proj Γ) = (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h .ins, h .out⟩
    · rintro ⟨hx, hy⟩
      refine ⟨trivial, ?_⟩
      rintro (_ | _)
      · exact hx
      · exact hy
  rw [Cascade.Assembly.rect_iff_product, h]
  exact eq_comm

variable {M : Type}

/-- The realized pairs of a pre-surgery. -/
def img {Γ : Set M} (S : Cascade.Assembly.PreSurgery Γ X Y I) : Set (X × Y) :=
  (fun m => (S.ins m, S.out m)) '' Γ

theorem amalg_iff_irect_img {Γ : Set M} (S : Cascade.Assembly.PreSurgery Γ X Y I) :
    Cascade.Assembly.Amalg S ↔ Cascade.Assembly.IRect S.ι S.κ (img S) := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact S.compat m hm
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp [e1, e2]⟩
  · rintro ⟨-, h⟩ m hm m' hm' he
    obtain ⟨m'', hm'', e⟩ := h _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **The release's `Amalg` is recovery of the realized pairs** (release declarations only). -/
theorem amalg_iff_recovery {Γ : Set M} (S : Cascade.Assembly.PreSurgery Γ X Y I) :
    Cascade.Assembly.Amalg S ↔ R (carrier S.ι S.κ) proj (E proj (img S)) = img S :=
  (amalg_iff_irect_img S).trans (recovery_iff_irect S.ι S.κ (img S)).symm

/-- Field locality through the interface, for every evidence, is recovery of the realized pairs. -/
theorem fieldEq_all_iff_recovery {Γ : Set M} (S : Cascade.Assembly.PreSurgery Γ X Y I) :
    (∀ i o, Cascade.Assembly.FieldEq S i o) ↔
      R (carrier S.ι S.κ) proj (E proj (img S)) = img S :=
  (Cascade.Assembly.fieldEq_iff_amalg S).trans (amalg_iff_recovery S)

end Sides

/-- **The release's `diag` is not recovered** by its two marginals. -/
theorem diag_not_recovered :
    R Set.univ proj (E proj Cascade.Assembly.diag) ≠ Cascade.Assembly.diag := by
  rw [Ne, recovery_univ_iff_rect]
  intro h
  have := h (true, true) rfl (false, false) rfl
  simp [Cascade.Assembly.diag] at this

end CE22.Bridges
