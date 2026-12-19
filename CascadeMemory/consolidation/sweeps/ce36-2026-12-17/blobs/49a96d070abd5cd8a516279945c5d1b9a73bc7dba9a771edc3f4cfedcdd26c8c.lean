import Organization.Incidence
import Cascade.Assembly

/-! CE-22 critic-12: independent re-creation of the Lean witnesses claimed in the
ground-truth files T6-a, C1 and C2, on the release definitions. -/

namespace CE22Check

/-! ## T6-a: reconstruction from local descriptions is `img_gc` at the projection incidence -/
namespace Recon
open Organization.Incidence

variable {X ι : Type} {L : ι → Type} (r : ∀ i, X → L i)

/-- Extraction `E(A)ᵢ = rᵢ '' A` (as in q5h377qr §1). -/
def E (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A
/-- Reconstruction with carrier `S = univ`: `R(e) = {x | ∀ i, rᵢ x ∈ eᵢ}`. -/
def R (e : ∀ i, Set (L i)) : Set X := {x | ∀ i, r i x ∈ e i}
/-- The projection incidence `x ~ ⟨i, l⟩ :⟺ rᵢ x = l`. -/
def inc (x : X) (p : Σ i, L i) : Prop := r p.1 x = p.2
/-- Σ-encoding of a local family. -/
def enc (e : ∀ i, Set (L i)) : Set (Σ i, L i) := {p | p.2 ∈ e p.1}

theorem exImg_eq (A : Set X) : exImg (inc r) A = enc (E r A) := by
  ext ⟨i, l⟩
  simp only [exImg, enc, E, inc, Set.mem_ofPred_eq, Set.mem_image]

theorem allPre_eq (e : ∀ i, Set (L i)) : allPre (inc r) (enc e) = R r e := by
  ext x
  simp only [allPre, enc, R, inc, Set.mem_ofPred_eq]
  constructor
  · intro h i; exact h ⟨i, r i x⟩ rfl
  · rintro h ⟨i, l⟩ hl
    change r i x = l at hl
    change l ∈ e i
    rw [← hl]; exact h i

theorem enc_le_iff (e e' : ∀ i, Set (L i)) : enc e ⊆ enc e' ↔ ∀ i, e i ⊆ e' i := by
  constructor
  · intro h i l hl; exact h (show (⟨i, l⟩ : Σ i, L i) ∈ enc e from hl)
  · rintro h ⟨i, l⟩ hl; exact h i hl

/-- q5h377qr §1 `gc` (S = univ), derived from the release's `img_gc`. -/
theorem gc (A : Set X) (e : ∀ i, Set (L i)) : (∀ i, E r A i ⊆ e i) ↔ A ⊆ R r e := by
  rw [← enc_le_iff, ← exImg_eq, ← allPre_eq]
  exact img_gc (inc r) A (enc e)

end Recon

/-! ## C1: the edge compatibility `c p a = !p || a` is not an equality of interface values -/
namespace EdgeCompat
open Cascade.Assembly

/-- child value `a`, parent value `p` (as in `fits_edge_join`, `c y.1 x.1`). -/
def K (a p : Bool) : Prop := (!p || a) = true

theorem K_not_difunctional : ¬ Difunctional K := by
  intro h
  -- K false false, K true false, K true true, but not K false true
  have := h false true false true (by simp [K]) (by simp [K]) (by simp [K])
  simp [K] at this

theorem K_not_eqRep : ¬ EqRep K :=
  fun h => K_not_difunctional ((eqRep_iff_difunctional K).1 h)

end EdgeCompat

/-! ## C2: Amalg with supplied sides does not give the fibre product -/
namespace Supplied
open Cascade.Assembly

/-- One situation; inside half `false : Bool`, outside `()`, one-point interface. -/
def S1 : PreSurgery (Set.univ : Set Unit) Bool Unit Unit :=
  ⟨fun _ => false, fun _ => (), fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem S1_amalg : Amalg S1 := by
  intro m _ m' _ _
  exact ⟨m, trivial, rfl, rfl⟩

def img : Set (Bool × Unit) := (fun m => (S1.ins m, S1.out m)) '' Set.univ

theorem S1_proj_join :
    img = join (S1.ins '' Set.univ) (S1.out '' Set.univ) (fun x y => S1.ι x = S1.κ y) := by
  ext ⟨x, y⟩
  simp [img, join, S1]

theorem S1_not_supplied_join :
    img ≠ join (Set.univ : Set Bool) (Set.univ : Set Unit) (fun x y => S1.ι x = S1.κ y) := by
  intro h
  have : ((true, ()) : Bool × Unit) ∈ img := by
    rw [h]; exact ⟨trivial, trivial, rfl⟩
  simp [img, S1] at this

/-- Positive direction: Amalg plus both identifications gives the fibre product over supplied sides. -/
theorem image_eq_join_of_idents {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)
    (Γ₁ : Set X) (Γ₂ : Set Y) (hA : Amalg S)
    (h₁ : S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y})
    (h₂ : S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, hm, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hx : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
    have hy : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
    rw [h₁] at hx; rw [h₂] at hy
    exact ⟨hx.1, hy.1, S.compat m hm⟩
  · rintro ⟨hx, hy, he⟩
    have hx' : x ∈ S.ins '' Γ := by rw [h₁]; exact ⟨hx, y, hy, he⟩
    have hy' : y ∈ S.out '' Γ := by rw [h₂]; exact ⟨hy, x, hx, he⟩
    obtain ⟨m, hm, rfl⟩ := hx'
    obtain ⟨m', hm', rfl⟩ := hy'
    obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
    exact ⟨m'', hm'', by simp only [e1, e2]⟩

end Supplied
end CE22Check
