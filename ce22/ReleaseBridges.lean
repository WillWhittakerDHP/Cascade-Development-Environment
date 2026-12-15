import Mathlib
import Organization.Incidence
import Cascade.Assembly
import Cascade.Sufficiency
import Cascade.Agreement
import Cascade.Decomposition

/-!
# CE-22 — where the extraction/reconstruction account (card q5h377qr) meets release 1.0.1

Nothing here is adopted.  `E`, `R` and `LocallySettled` are verbatim copies of
`Research.B026.Recon.E`, `Research.B026.Recon.R` (exp:07ea23718633c94c8ea723d3bc8819842833b9e4) and
`Research.B026.AnswerPreservation.LocallySettled` (exp:88dc060a47c07bea86bf39e3471fbe3f121609bf),
which are not importable here.  Every other name is a release 1.0.1 declaration.

1. The Galois connection `Recon.gc` is `Organization.Incidence.img_gc` for the *graph incidence*
   of the description family (`exImg_graph`, `R_eq_inter_allPre`, `gc_of_img_gc`,
   `galoisConnection_univ'`).
2. Recovery for the two side projections on the interface-matched carrier is the release's
   `Cascade.Assembly.irect_iff` (`recovery_iff_irect`); on the free carrier it is
   `rect_iff_product` (`recovery_univ_iff_rect`).  `Amalg S ↔ IRect (img S)` (`amalg_iff_irect_img`)
   then re-derives `Recon.Assembly.amalg_iff_closed` from the release (`amalg_iff_closed'`).
3. `LocallySettled` with a single description is the release's `Cascade.Sufficiency.Recognizes`
   (`locallySettled_single_iff`).
4. The release's listed `marginalProduct` is `R ∘ E` for the two projections on the free carrier
   (`mem_marginalProduct_iff`).
5. Separation is recovery of every family (`injective_iff_recovers`, the card's "elementary" step,
   proved), and the release's `Agreement.Separating` diagonal/antidiagonal pair is a separation
   failure (`E_coord_diag_anti`).
-/

set_option autoImplicit false

namespace CE22

variable {X ι : Type} {L : ι → Type}

/-- Copy of `Research.B026.Recon.E`. -/
def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

/-- Copy of `Research.B026.Recon.R`. -/
def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

/-- Copy of `Research.B026.AnswerPreservation.LocallySettled`. -/
def LocallySettled {Ω : Type} (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

/-! ## 1. The connection is the release's image adjunction -/

open Organization.Incidence

/-- The graph incidence of a description family: a case is incident to the tagged values it shows. -/
def graphInc (r : ∀ i, X → L i) (x : X) (p : Σ i, L i) : Prop := r p.1 x = p.2

/-- A family of local sets, encoded as one set of tagged values. -/
def enc (e : ∀ i, Set (L i)) : Set (Σ i, L i) := {p | p.2 ∈ e p.1}

theorem enc_subset_iff {e f : ∀ i, Set (L i)} : enc e ⊆ enc f ↔ ∀ i, e i ⊆ f i := by
  constructor
  · intro h i l hl
    exact h (show (⟨i, l⟩ : Σ i, L i) ∈ enc e from hl)
  · rintro h ⟨i, l⟩ hl
    exact h i hl

/-- Extraction is the existential image along the graph incidence. -/
theorem exImg_graph (r : ∀ i, X → L i) (A : Set X) :
    exImg (graphInc r) A = enc (E r A) := by
  ext ⟨i, l⟩
  simp only [exImg, graphInc, enc, E, Set.mem_ofPred_eq, Set.mem_image]

/-- Reconstruction is the carrier cut down by the universal preimage along the graph incidence. -/
theorem R_eq_inter_allPre (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) :
    R S r e = S ∩ allPre (graphInc r) (enc e) := by
  ext x
  simp only [R, allPre, graphInc, enc, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, l⟩ hl
    have hl' : r i x = l := hl
    show l ∈ e i
    rw [← hl']
    exact h i
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i => h ⟨i, r i x⟩ rfl⟩

/-- `Research.B026.Recon.gc`, derived from the release's `Organization.Incidence.img_gc`. -/
theorem gc_of_img_gc (S : Set X) (r : ∀ i, X → L i) {A : Set X} (hA : A ⊆ S)
    (e : ∀ i, Set (L i)) : (∀ i, E r A i ⊆ e i) ↔ A ⊆ R S r e := by
  rw [← enc_subset_iff, ← exImg_graph, R_eq_inter_allPre, Set.subset_inter_iff]
  have key := img_gc (graphInc r) A (enc e)
  constructor
  · intro h
    exact ⟨hA, key.mp h⟩
  · intro h
    exact key.mpr h.2

/-- `Research.B026.Recon.galoisConnection_univ`, from the release. -/
theorem galoisConnection_univ' (r : ∀ i, X → L i) :
    GaloisConnection (E r) (R (Set.univ : Set X) r) := fun A e =>
  gc_of_img_gc Set.univ r (Set.subset_univ A) e

/-- `E ∘ R ∘ E = E` on admitted families (copy of `Recon.E_R_E`, proved directly). -/
theorem E_R_E' {S : Set X} {r : ∀ i, X → L i} {A : Set X} (hA : A ⊆ S) :
    E r (R S r (E r A)) = E r A := by
  funext i
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2 i
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hA hx, fun j => ⟨x, hx, rfl⟩⟩, rfl⟩

/-! ## 5a. Separation is recovery of every family (the card's elementary step) -/

theorem injective_iff_recovers (S : Set X) (r : ∀ i, X → L i) :
    (∀ A ⊆ S, ∀ B ⊆ S, E r A = E r B → A = B) ↔ ∀ A ⊆ S, R S r (E r A) = A := by
  constructor
  · intro h A hA
    exact h (R S r (E r A)) (fun x hx => hx.1) A hA (E_R_E' hA)
  · intro h A hA B hB hE
    rw [← h A hA, ← h B hB, hE]

/-! ## 2. Recovery for two side projections is the release's rectangularity -/

section TwoSides

open Cascade.Assembly

variable {Y I M : Type}

/-- The two sides of a cut (copy of `Recon.Assembly.Side`). -/
inductive Side | ins | out

/-- Description types (copy of `Recon.Assembly.Lab`). -/
def Lab (X Y : Type) : Side → Type
  | .ins => X
  | .out => Y

/-- The two projections (copy of `Recon.Assembly.proj`). -/
def proj : ∀ i, X × Y → Lab X Y i
  | .ins => Prod.fst
  | .out => Prod.snd

/-- Interface-matched pairs (copy of `Recon.Assembly.carrier`). -/
def carrier (ι' : X → I) (κ : Y → I) : Set (X × Y) := {p | ι' p.1 = κ p.2}

theorem R_E_proj (ι' : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    R (carrier ι' κ) proj (E proj Γ) =
      join (Prod.fst '' Γ) (Prod.snd '' Γ) (fun x y => ι' x = κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨h .ins, h .out, hc⟩
  · rintro ⟨hx, hy, hc⟩
    refine ⟨hc, ?_⟩
    rintro (_ | _)
    · exact hx
    · exact hy

/-- **Recovery for the two projections is `Cascade.Assembly.IRect`** (release `irect_iff`). -/
theorem recovery_iff_irect (ι' : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    Γ = R (carrier ι' κ) proj (E proj Γ) ↔ IRect ι' κ Γ := by
  rw [R_E_proj, irect_iff]

theorem R_E_proj_univ (Γ : Set (X × Y)) :
    R Set.univ proj (E proj Γ) = (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨-, h⟩
    exact ⟨h .ins, h .out⟩
  · rintro ⟨hx, hy⟩
    refine ⟨trivial, ?_⟩
    rintro (_ | _)
    · exact hx
    · exact hy

/-- On the free carrier, recovery is the release's product theorem `rect_iff_product`. -/
theorem recovery_univ_iff_rect (Γ : Set (X × Y)) :
    Γ = R Set.univ proj (E proj Γ) ↔ Rect Γ := by
  rw [R_E_proj_univ, rect_iff_product]

/-- The image of a family under a pre-surgery (copy of `Recon.Assembly.img`). -/
def img {Γ : Set M} (S : PreSurgery Γ X Y I) : Set (X × Y) :=
  (fun m => (S.ins m, S.out m)) '' Γ

/-- Amalgamation is interface-indexed rectangularity of the image. -/
theorem amalg_iff_irect_img {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ IRect S.ι S.κ (img S) := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact S.compat m hm
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp only [e1, e2]⟩
  · rintro ⟨-, hr⟩ m hm m' hm' he
    obtain ⟨m'', hm'', e⟩ := hr _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- `Research.B026.Recon.Assembly.amalg_iff_closed`, re-derived from release `irect_iff`. -/
theorem amalg_iff_closed' {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ img S = R (carrier S.ι S.κ) proj (E proj (img S)) := by
  rw [amalg_iff_irect_img, recovery_iff_irect]

/-- The release's listed marginal product is `R ∘ E` on the free carrier. -/
theorem mem_marginalProduct_iff (W : List (X × Y)) (p : X × Y) :
    p ∈ Cascade.Decomposition.marginalProduct W ↔ p ∈ R Set.univ proj (E proj {q | q ∈ W}) := by
  rw [R_E_proj_univ, Cascade.Decomposition.marginalProduct, Cascade.Decomposition.mem_lprod]
  simp [Set.mem_prod, List.mem_map]

end TwoSides

/-! ## 3. One description: `LocallySettled` is the release's `Recognizes` -/

theorem locallySettled_single_iff (S : Set X) {V : Type} (α : X → V) (e : X → Prop) :
    LocallySettled (L := fun _ : Unit => V) S (fun _ => α) e ↔
      Cascade.Sufficiency.Recognizes S α e := by
  constructor
  · rintro h m hm m' hm' hα
    obtain ⟨_, hi⟩ := h m' hm'
    rw [hi m hm hα]
  · rintro h x hx
    exact ⟨(), fun a ha hα => propext (h a ha x hx hα)⟩

/-! ## 5b. The release's diagonal/antidiagonal pair is a separation failure -/

open Cascade.Agreement.Separating in
theorem E_coord_diag_anti :
    E (L := fun _ : Bool => Bool) coord diag = E coord anti ∧ diag ≠ anti := by
  refine ⟨funext fun i => marginals_not_joint.1 i, ?_⟩
  intro h
  have hd : ((false, false) : Bool × Bool) ∈ diag := by
    show (false : Bool) = false
    rfl
  rw [h] at hd
  exact hd rfl

end CE22
