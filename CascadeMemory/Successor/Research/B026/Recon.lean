import Mathlib
import Cascade.Assembly

/-!
# B026 — extraction and reconstruction: an abstract Galois connection

Nothing here is adopted.

Data: a carrier `S : Set X` and descriptions `r i : X → L i` (any index type `ι`).

* extraction `E r A i := r i '' A` (what a family shows under each description);
* reconstruction `R S r e := {x ∈ S | ∀ i, r i x ∈ e i}` (all carrier points every description of
  which is allowed).

`gc`: for `A ⊆ S`, `E A ≤ e ↔ A ⊆ R e`.  Then `E (R e) ≤ e`, `A ⊆ R (E A)` for `A ⊆ S`,
`R (E (R e)) = R e`, `E (R (E A)) = E A`.

`recon_eq_iff`: `A = R e ↔ A = R (E A) ∧ E A = E (R e)` — being a reconstruction factors into
*being closed* (a condition on `A` alone) and *showing the same as the reconstruction* (a condition
comparing extractions).

`realize_iff`: `(∃ A ⊆ S, E A = e) ↔ E (R e) = e` — the reconstruction is the canonical candidate.

`Assembly`: the release's `Cascade.Assembly` fibre-product theorem is the instance with carrier the
interface-matched pairs and the two projections as descriptions: `Amalg ↔ A = R (E A)`
(`amalg_iff_closed`), the two identifications `↔ E A = E (R e)` (`idents_iff_E_eq`), and
B002's `image_eq_join_iff` is re-derived from `recon_eq_iff` (an unnamed second proof; the named
theorem is `Research.B002.image_eq_join_iff`, and this file does not import B002, so the statement
is written out on the release's definitions).
-/

set_option autoImplicit false

namespace Research.B026.Recon

variable {X ι : Type} {L : ι → Type}

/-- Extraction: the image of `A` under each description. -/
def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

/-- Reconstruction: carrier points all of whose descriptions are allowed. -/
def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

variable {S : Set X} {r : ∀ i, X → L i}

lemma R_subset (e : ∀ i, Set (L i)) : R S r e ⊆ S := fun _ hx => hx.1

/-- **The Galois connection** (relative to the carrier). -/
theorem gc {A : Set X} (hA : A ⊆ S) (e : ∀ i, Set (L i)) :
    (∀ i, E r A i ⊆ e i) ↔ A ⊆ R S r e := by
  constructor
  · intro h x hx
    exact ⟨hA hx, fun i => h i ⟨x, hx, rfl⟩⟩
  · rintro h i _ ⟨x, hx, rfl⟩
    exact (h hx).2 i

/-- With the whole type as carrier, `E` and `R` form a Mathlib `GaloisConnection`. -/
theorem galoisConnection_univ :
    GaloisConnection (E r) (R (Set.univ : Set X) r) := fun A e =>
  (gc (S := Set.univ) (Set.subset_univ A) e)

theorem E_R_le (e : ∀ i, Set (L i)) : E r (R S r e) ≤ e :=
  (gc (R_subset e) e).mpr le_rfl

theorem le_R_E {A : Set X} (hA : A ⊆ S) : A ⊆ R S r (E r A) :=
  (gc hA (E r A)).mp fun _ => le_rfl

theorem E_mono {A B : Set X} (h : A ⊆ B) : E r A ≤ E r B :=
  fun i => Set.image_mono h

theorem R_mono {e f : ∀ i, Set (L i)} (h : e ≤ f) : R S r e ⊆ R S r f :=
  fun _ hx => ⟨hx.1, fun i => h i (hx.2 i)⟩

theorem R_E_R (e : ∀ i, Set (L i)) : R S r (E r (R S r e)) = R S r e :=
  Set.Subset.antisymm (R_mono (E_R_le e)) (le_R_E (R_subset e))

theorem E_R_E {A : Set X} (hA : A ⊆ S) : E r (R S r (E r A)) = E r A :=
  le_antisymm (E_R_le _) (E_mono (le_R_E hA))

/-- **Key lemma.** `A` is a reconstruction of `e` iff it is closed (`A = R (E A)`) and shows what
the reconstruction of `e` shows. -/
theorem recon_eq_iff {A : Set X} (e : ∀ i, Set (L i)) :
    A = R S r e ↔ (A = R S r (E r A) ∧ E r A = E r (R S r e)) := by
  constructor
  · rintro rfl
    exact ⟨(R_E_R e).symm, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, R_E_R]

/-- **The reconstruction decides realizability.** -/
theorem realize_iff (e : ∀ i, Set (L i)) :
    (∃ A ⊆ S, E r A = e) ↔ E r (R S r e) = e := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact E_R_E hA
  · intro h
    exact ⟨R S r e, R_subset e, h⟩

/-- Every family realizing `e` lies inside the reconstruction. -/
theorem subset_R_of_E_eq {A : Set X} (hA : A ⊆ S) {e : ∀ i, Set (L i)} (h : E r A = e) :
    A ⊆ R S r e :=
  (gc hA e).mp fun i => (congrFun h i).le

/-! ## Instance: `Cascade.Assembly` fibre products -/

namespace Assembly

open Cascade.Assembly

/-- The two sides of a cut. -/
inductive Side | ins | out
  deriving DecidableEq

variable {M Y I : Type}

/-- Description types: the inside half and the outside half. -/
def Lab (X Y : Type) : Side → Type
  | .ins => X
  | .out => Y

/-- The two projections. -/
def proj : ∀ i, X × Y → Lab X Y i
  | .ins => Prod.fst
  | .out => Prod.snd

/-- Carrier: interface-matched pairs. -/
def carrier (ι : X → I) (κ : Y → I) : Set (X × Y) := {p | ι p.1 = κ p.2}

/-- The pair of side sets as a description family. -/
def sides (Γ₁ : Set X) (Γ₂ : Set Y) : ∀ i, Set (Lab X Y i)
  | .ins => Γ₁
  | .out => Γ₂

/-- The image of a family under a pre-surgery. -/
def img {Γ : Set M} (S : PreSurgery Γ X Y I) : Set (X × Y) := (fun m => (S.ins m, S.out m)) '' Γ

lemma img_subset {Γ : Set M} (S : PreSurgery Γ X Y I) : img S ⊆ carrier S.ι S.κ := by
  rintro _ ⟨m, hm, rfl⟩; exact S.compat m hm

lemma R_sides (ι : X → I) (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    R (carrier ι κ) proj (sides Γ₁ Γ₂) = join Γ₁ Γ₂ (fun x y => ι x = κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨h .ins, h .out, hc⟩
  · rintro ⟨hx, hy, hc⟩
    refine ⟨hc, ?_⟩
    rintro (_ | _)
    · exact hx
    · exact hy

lemma E_eq_sides_iff {A : Set (X × Y)} {Γ₁ : Set X} {Γ₂ : Set Y} :
    E proj A = sides Γ₁ Γ₂ ↔ Prod.fst '' A = Γ₁ ∧ Prod.snd '' A = Γ₂ := by
  constructor
  · intro h
    exact ⟨congrFun h .ins, congrFun h .out⟩
  · rintro ⟨h1, h2⟩
    funext i
    cases i
    · exact h1
    · exact h2

lemma E_img {Γ : Set M} (S : PreSurgery Γ X Y I) :
    E proj (img S) = sides (S.ins '' Γ) (S.out '' Γ) := by
  rw [E_eq_sides_iff]
  refine ⟨?_, ?_⟩ <;> rw [img, Set.image_image]

/-- **Amalgamation is closedness** of the image relative to the interface-matched carrier. -/
theorem amalg_iff_closed {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ img S = R (carrier S.ι S.κ) proj (E proj (img S)) := by
  rw [amalg_iff, E_img, R_sides]
  constructor
  · intro hA
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨x, y⟩ ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp only [e1, e2]⟩
  · intro h m hm m' hm' he
    have : (S.ins m, S.out m') ∈ img S := by
      rw [h]; exact ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    obtain ⟨m'', hm'', e⟩ := this
    exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **The two identifications are equality of extractions** with the reconstruction of the
side sets. -/
theorem idents_iff_E_eq {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
      S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) ↔
    E proj (img S) = E proj (R (carrier S.ι S.κ) proj (sides Γ₁ Γ₂)) := by
  have h1 : Prod.fst '' join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) =
      {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, he⟩, rfl⟩; exact ⟨hx, y, hy, he⟩
    · rintro ⟨hx, y, hy, he⟩; exact ⟨(x, y), ⟨hx, hy, he⟩, rfl⟩
  have h2 : Prod.snd '' join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) =
      {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
    ext y
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, he⟩, rfl⟩; exact ⟨hy, x, hx, he⟩
    · rintro ⟨hy, x, hx, he⟩; exact ⟨(x, y), ⟨hx, hy, he⟩, rfl⟩
  have h := E_eq_sides_iff (A := join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y))
    (Γ₁ := S.ins '' Γ) (Γ₂ := S.out '' Γ)
  rw [h1, h2] at h
  rw [E_img, R_sides]
  constructor
  · rintro ⟨a, b⟩; exact (h.mpr ⟨a.symm, b.symm⟩).symm
  · intro k; obtain ⟨a, b⟩ := h.mp k.symm; exact ⟨a.symm, b.symm⟩

/-- **B002's `image_eq_join_iff`, as an instance of `recon_eq_iff`**: a second proof of the
statement of `Research.B002.image_eq_join_iff` (`Research/B002/CutAbstract.lean`), which is the one
named theorem; this file does not import B002, so the statement is written out. -/
example {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
  have key := recon_eq_iff (S := carrier S.ι S.κ) (r := proj) (A := img S) (sides Γ₁ Γ₂)
  rw [R_sides] at key
  rw [amalg_iff_closed, idents_iff_E_eq, R_sides]
  exact key

end Assembly

end Research.B026.Recon
