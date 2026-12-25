import CascadeMemory.Assembly.Ports.PortSummary
import CascadeMemory.Excursion.Hiding.Passage

/-!
# Walks of an assembly of blocks, with their weights

Blocks may share vertices, and each passage of a block has both ends in it.  A walk of the union is a walk of one block,
or leaves its first block at a shared vertex, crosses from shared vertex to shared vertex by walks each within one
block, and enters its last block at a shared vertex, the weights adding up (`wsteps_iff_through`).  The index and the
blocks may be infinite.

For a family of assemblies on fixed blocks, the image of the family under the crossings and the walks of the blocks that
meet `E` gives the answers to every joint question `Q` about the walks, with their weights, between vertices of `E`
(`image_wsteps`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Excursion Excursion.Hiding.Passage

variable {ι V : Type}

/-- `v` is a shared vertex of block `i`. -/
def SharedIn (B : ι → Set V) (i : ι) (v : V) : Prop := Shared B v ∧ v ∈ B i

/-- A nonempty walk within one block between vertices it shares, with its weight. -/
def crossing (B : ι → Set V) (P : ι → WRel V) : WRel V := fun k x y => ∃ i, Trav (P i) (SharedIn B i) k x y

/-- The walks composed from the walks `W i` of the blocks and the crossings `X`. -/
def through (B : ι → Set V) (X : WRel V) (W : ι → WRel V) : WRel V := fun k a c =>
  a = c ∧ k = 0 ∨ (∃ i, W i k a c) ∨ ∃ i j p q k₁ k₂ k₃, k = k₁ + k₂ + k₃ ∧ SharedIn B i p ∧ SharedIn B j q ∧
    W i k₁ a p ∧ WSteps X k₂ p q ∧ W j k₃ q c

theorem wsteps_iff_through {B : ι → Set V} {P : ι → WRel V} (hB : ∀ i j x y, P i j x y → x ∈ B i ∧ y ∈ B i)
    {k : ℕ} {a c : V} :
    WSteps (fun j x y => ∃ i, P i j x y) k a c ↔ through B (crossing B P) (fun i => WSteps (P i)) k a c := by
  have sub (i : ι) {k a c} (w : WSteps (P i) k a c) : WSteps (fun j x y => ∃ i, P i j x y) k a c :=
    w.mono fun _ _ _ h => ⟨i, h⟩
  constructor
  · intro w
    induction w with
    | nil a => exact .inl ⟨rfl, rfl⟩
    | @cons j k a m c hf _ ih =>
      obtain ⟨i, hf⟩ := hf
      have hm := (hB i j a m hf).2
      -- a walk within block `l` after a first passage in another block starts at a shared vertex, unless it is empty
      have start {l k p} (w : WSteps (P l) k m p) (hl : l ≠ i) :
          m = p ∧ k = 0 ∨ SharedIn B i m ∧ SharedIn B l m ∧ ∃ j n r, k = j + r ∧ P l j m n ∧ WSteps (P l) r n p := by
        cases w with
        | nil => exact .inl ⟨rfl, rfl⟩
        | cons h w =>
          have := (hB l _ _ _ h).1
          have hs : Shared B m := ⟨l, i, hl, this, hm⟩
          exact .inr ⟨⟨hs, hm⟩, ⟨hs, this⟩, _, _, _, rfl, h, w⟩
      rcases ih with ⟨rfl, rfl⟩ | ⟨l, w⟩ | ⟨l, l', p, q, k₁, k₂, k₃, rfl, hp, hq, w₁, w₂, w₃⟩
      · exact .inr (.inl ⟨i, single hf⟩)
      · by_cases hl : l = i
        · exact .inr (.inl ⟨i, .cons hf (hl ▸ w)⟩)
        rcases start w hl with ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
        · exact .inr (.inl ⟨i, single hf⟩)
        · exact .inr (.inr ⟨i, l, m, m, j, 0, k, rfl, h1, h2, single hf, .nil m, w⟩)
      · by_cases hl : l = i
        · subst hl
          exact .inr (.inr ⟨l, l', p, q, j + k₁, k₂, k₃, by omega, hp, hq, .cons hf w₁, w₂, w₃⟩)
        rcases start w₁ hl with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact .inr (.inr ⟨i, l', m, q, j, k₂, k₃, by omega, ⟨⟨l, i, hl, hp.2, hm⟩, hm⟩, hq, single hf, w₂, w₃⟩)
        · exact .inr (.inr ⟨i, l', m, q, j, k₁ + k₂, k₃, by omega, h1, hq, single hf, .cons ⟨l, h2, hp, h3⟩ w₂, w₃⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨i, w⟩ | ⟨i, j, p, q, k₁, k₂, k₃, rfl, -, -, w₁, w₂, w₃⟩)
    · exact .nil a
    · exact sub i w
    · exact ((sub i w₁).append (flatten (fun _ _ _ ⟨l, h⟩ => sub l (trav_walk h)) w₂)).append (sub j w₃)

theorem image_wsteps {A : Type*} {B : ι → Set V} {Γ : Set (ι → WRel V)}
    (hB : ∀ P ∈ Γ, ∀ i j x y, P i j x y → x ∈ B i ∧ y ∈ B i) (E : Set V) (Q : (ℕ → E → E → Prop) → A) :
    (fun P => Q fun k a c => WSteps (fun j (x y : V) => ∃ i, P i j x y) k a c) '' Γ =
      (fun s => Q fun k a c => through B s.1 s.2 k a c) ''
        ((fun P => (crossing B P, fun i k x y => (B i ∩ E).Nonempty ∧ WSteps (P i) k x y)) '' Γ) := by
  rw [Set.image_image]
  refine Set.image_congr fun P hP => congrArg Q ?_
  ext k ⟨a, ha⟩ ⟨c, hc⟩
  have stay {j k q c} (w : WSteps (P j) k q c) (hq : q ∈ B j) : c ∈ B j := by
    induction w with
    | nil => exact hq
    | cons h _ ih => exact ih (hB P hP _ _ _ _ h).2
  refine (wsteps_iff_through (hB P hP)).trans ⟨?_, ?_⟩
  · rintro (h | ⟨i, w⟩ | ⟨i, j, p, q, k₁, k₂, k₃, rfl, hp, hq, w₁, w₂, w₃⟩)
    · exact .inl h
    · cases w with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons h w => exact .inr (.inl ⟨i, ⟨a, (hB P hP i _ _ _ h).1, ha⟩, .cons h w⟩)
    · refine .inr (.inr ⟨i, j, p, q, k₁, k₂, k₃, rfl, hp, hq, ⟨⟨a, ?_, ha⟩, w₁⟩, w₂, ⟨c, stay w₃ hq.2, hc⟩, w₃⟩)
      cases w₁ with
      | nil => exact hp.2
      | cons h _ => exact (hB P hP i _ _ _ h).1
  · rintro (h | ⟨i, -, w⟩ | ⟨i, j, p, q, k₁, k₂, k₃, e, hp, hq, ⟨-, w₁⟩, w₂, -, w₃⟩)
    exacts [.inl h, .inr (.inl ⟨i, w⟩), .inr (.inr ⟨i, j, p, q, k₁, k₂, k₃, e, hp, hq, w₁, w₂, w₃⟩)]

end Cascade.Assembly.Ports
