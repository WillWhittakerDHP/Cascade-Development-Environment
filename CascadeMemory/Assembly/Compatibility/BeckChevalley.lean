import Cascade.Assembly

/-!
# Hiding and reindexing: Beck–Chevalley and amalgamation

Along a map `f`, a set of possibilities can be **reindexed** (preimage `f ⁻¹'`) or **hidden** (image `f ''`).  For a
square

```
        g
   A ───────▶ Y
   │          │
 f │          │ k
   ▼          ▼
   X ───────▶ I
        h
```

the *Beck–Chevalley condition* asks that hiding then reindexing agree with reindexing then hiding:
`f '' (g ⁻¹' O) = h ⁻¹' (k '' O)` for every `O`.  For sets of possibilities it holds iff the square commutes and is a
**weak pullback**: every pair `(x, y)` with `h x = k y` is realised by some `a` (`bc_iff_weakPullback`).

A `Cascade.Assembly.PreSurgery` is such a square restricted to an admitted family `Γ`: inside readout `ins`, outside
readout `out`, interface values `ι, κ`.  The condition relative to `Γ` is **amalgamation** (`bc_iff_amalg`), hence field
locality for every inside and outside evidence (`bc_iff_fieldEq`).  With a one-point interface it is rectangularity
(`bc_point_iff_rect`).

When the condition fails, outside evidence can narrow the inside parts further than the interface does.  In the family
of `Examples.HideFirst` "no smell" leaves only the full seal (`no_smell_full`), while the interface leaves both seal
values (`hide_first_loses`), so the condition fails (`trap_bc_fails`).  A failure may narrow the inside part without
determining it (`narrows_without_determining` in `BaseChange`).  When the outside part determines the inside one, the
condition holds iff the interface value determines it too (`interface_determines_iff` in `BaseChange`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Compatibility.BeckChevalley

open Cascade.Assembly Cascade.Answer Cascade.Family

/-! ## A square of maps -/

section Square
variable {A X Y I : Type} (f : A → X) (g : A → Y) (h : X → I) (k : Y → I)

/-- Hiding along `f` after reindexing along `g` equals reindexing along `h` after hiding along `k`. -/
def BeckChevalley : Prop := ∀ O : Set Y, f '' (g ⁻¹' O) = h ⁻¹' (k '' O)

theorem image_preimage_sub (comm : ∀ a, h (f a) = k (g a)) (O : Set Y) :
    f '' (g ⁻¹' O) ⊆ h ⁻¹' (k '' O) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨g a, ha, (comm a).symm⟩

theorem bc_iff_weakPullback :
    BeckChevalley f g h k ↔
      (∀ a, h (f a) = k (g a)) ∧ ∀ x y, h x = k y → ∃ a, f a = x ∧ g a = y := by
  constructor
  · intro hbc
    refine ⟨fun a => ?_, fun x y hxy => ?_⟩
    · have ha : f a ∈ f '' (g ⁻¹' {g a}) := ⟨a, rfl, rfl⟩
      rw [hbc {g a}] at ha
      obtain ⟨_, rfl, hy⟩ := ha
      exact hy.symm
    · have hx : x ∈ h ⁻¹' (k '' {y}) := ⟨y, rfl, hxy.symm⟩
      rw [← hbc {y}] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, rfl, ha⟩
  · rintro ⟨comm, hwp⟩ O
    apply Set.Subset.antisymm (image_preimage_sub f g h k comm O)
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨a, rfl, rfl⟩ := hwp x y hxy.symm
    exact ⟨a, hy, rfl⟩

end Square

/-! ## Relative to an admitted family -/

section Relative
variable {M X Y I : Type} {Γ : Set M}

theorem bc_iff_amalg (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' (Γ ∩ S.out ⁻¹' O) =
      (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ Amalg S := by
  constructor
  · intro hbc m hm m' hm' he
    have hx : S.ins m ∈ (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ {S.out m'})) :=
      ⟨⟨m, hm, rfl⟩, S.out m', ⟨⟨m', hm', rfl⟩, rfl⟩, he.symm⟩
    rw [← hbc] at hx
    obtain ⟨m'', ⟨hm'', ho⟩, hi⟩ := hx
    exact ⟨m'', hm'', hi, ho⟩
  · intro ham O
    ext x
    constructor
    · rintro ⟨m, ⟨hm, ho⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨⟨m, hm, rfl⟩, ho⟩, (S.compat m hm).symm⟩
    · rintro ⟨⟨m, hm, rfl⟩, _, ⟨⟨m', hm', rfl⟩, ho⟩, he⟩
      obtain ⟨m'', hm'', hi, ho'⟩ := ham m hm m' hm' he.symm
      exact ⟨m'', ⟨hm'', show S.out m'' ∈ O from ho' ▸ ho⟩, hi⟩

theorem bc_iff_fieldEq (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' (Γ ∩ S.out ⁻¹' O) =
      (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ ∀ i o, FieldEq S i o :=
  (bc_iff_amalg S).trans (fieldEq_iff_amalg S).symm

/-- The square of a pair family over a one-point interface. -/
def pointSquare (Γ : Set (X × Y)) : PreSurgery Γ X Y Unit where
  ins := Prod.fst
  out := Prod.snd
  ι := fun _ => ()
  κ := fun _ => ()
  compat := fun _ _ => rfl

theorem bc_point_iff_rect (Γ : Set (X × Y)) : Amalg (pointSquare Γ) ↔ Rect Γ := by
  constructor
  · intro h p hp p' hp'
    obtain ⟨q, hq, h1, h2⟩ := h p hp p' hp' rfl
    have : q = (p.1, p'.2) := Prod.ext h1 h2
    exact this ▸ hq
  · intro h p hp p' hp' _
    exact ⟨(p.1, p'.2), h p hp p' hp', rfl, rfl⟩

end Relative

/-! ## A point square without Beck–Chevalley

The inside part is a seal (`true` = full), the outside part a smell (`true` = smell), and the admitted family is the
graph of the law that there is a smell exactly when the seal is lost. -/

namespace Examples.HideFirst

/-- The admitted (seal, smell) pairs: a smell exactly when the seal is lost. -/
def law : Set (Bool × Bool) := {p | p.2 = !p.1}

theorem trap_bc_fails : ¬ Amalg (pointSquare law) := by
  rw [bc_point_iff_rect]
  intro h
  have := h (true, false) rfl (false, true) rfl
  simp [law] at this

theorem no_smell_full : Prod.fst '' (law ∩ Prod.snd ⁻¹' {false}) = {true} := by
  ext b; cases b <;> simp [law]

theorem hide_first_loses :
    (Prod.fst '' law) ∩ (fun _ => ()) ⁻¹' ((fun _ => ()) '' (Prod.snd '' law ∩ {false})) =
      Set.univ := by
  ext b; cases b <;> simp [law]

end Examples.HideFirst

end Cascade.Assembly.Compatibility.BeckChevalley
