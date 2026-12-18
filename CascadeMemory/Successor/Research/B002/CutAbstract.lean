import Cascade.Assembly

/-!
# B002 — when is the image of a family the fibre product of two side sets? (abstract)

For a `PreSurgery S` on a family `Γ` and arbitrary side sets `Γ₁ ⊆ X`, `Γ₂ ⊆ Y`:

  image(S) = join Γ₁ Γ₂ (ι x = κ y)
    ↔ Amalg S
      ∧ ins '' Γ = {x ∈ Γ₁ | ∃ y ∈ Γ₂, ι x = κ y}     (realized inside halves = feasible ones with a partner)
      ∧ out '' Γ = {y ∈ Γ₂ | ∃ x ∈ Γ₁, ι x = κ y}     (likewise outside)

(`image_eq_join_iff`).  The three conjuncts are independent (`Indep`), the empty family separates
`Amalg` from the fibre product (`Empty`), and the diagonal of `Bool × Bool` separates the two
identifications (and the interface-value form) from `Amalg` (`Diag`).
-/

namespace Research.B002
open Cascade.Assembly

variable {M X Y I : Type}

/-! ## One-directional pieces -/

/-- **Fibre product ⇒ amalgamation.** If the image of the family is the join of any two side sets
over matching interface values, the family amalgamates. -/
theorem amalg_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    Amalg S := by
  rw [amalg_iff]
  intro m hm m' hm' he
  have h1 : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact ⟨m, hm, rfl⟩
  have h2 : (S.ins m', S.out m') ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact ⟨m', hm', rfl⟩
  have h3 : (S.ins m, S.out m') ∈ (fun m => (S.ins m, S.out m)) '' Γ := by
    rw [h]; exact ⟨h1.1, h2.2.1, he⟩
  obtain ⟨m'', hm'', e⟩ := h3
  exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **Fibre product ⇒ inside identification.** -/
theorem ins_image_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    have : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
      rw [← h]; exact ⟨m, hm, rfl⟩
    exact ⟨this.1, S.out m, this.2.1, this.2.2⟩
  · rintro ⟨hx, y, hy, he⟩
    have : (x, y) ∈ (fun m => (S.ins m, S.out m)) '' Γ := by rw [h]; exact ⟨hx, hy, he⟩
    obtain ⟨m, hm, e⟩ := this
    exact ⟨m, hm, congrArg Prod.fst e⟩

/-- **Fibre product ⇒ outside identification.** -/
theorem out_image_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩
    have : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
      rw [← h]; exact ⟨m, hm, rfl⟩
    exact ⟨this.2.1, S.ins m, this.1, this.2.2⟩
  · rintro ⟨hy, x, hx, he⟩
    have : (x, y) ∈ (fun m => (S.ins m, S.out m)) '' Γ := by rw [h]; exact ⟨hx, hy, he⟩
    obtain ⟨m, hm, e⟩ := this
    exact ⟨m, hm, congrArg Prod.snd e⟩

/-- **Amalgamation and the two identifications ⇒ fibre product.**  This is the passage from
"realized halves glue" (Amalg) to "independently feasible halves glue" (the join): the two
identifications say exactly which feasible halves are realized. -/
theorem image_eq_join_of {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (hA : Amalg S) (hi : S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y})
    (ho : S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, hm, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hx : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
    have hy : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
    rw [hi] at hx; rw [ho] at hy
    exact ⟨hx.1, hy.1, S.compat m hm⟩
  · rintro ⟨hx, hy, he⟩
    have hx' : x ∈ S.ins '' Γ := by rw [hi]; exact ⟨hx, y, hy, he⟩
    have hy' : y ∈ S.out '' Γ := by rw [ho]; exact ⟨hy, x, hx, he⟩
    obtain ⟨m, hm, rfl⟩ := hx'
    obtain ⟨m', hm', rfl⟩ := hy'
    obtain ⟨m'', hm'', e1, e2⟩ := (amalg_iff S).1 hA m hm m' hm' he
    exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = _; rw [e1, e2]⟩

/-- **T1. The abstract characterization** (true as proposed). -/
theorem image_eq_join_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} :=
  ⟨fun h => ⟨amalg_of_image_eq_join S Γ₁ Γ₂ h, ins_image_of_image_eq_join S Γ₁ Γ₂ h,
      out_image_of_image_eq_join S Γ₁ Γ₂ h⟩,
    fun ⟨hA, hi, ho⟩ => image_eq_join_of S Γ₁ Γ₂ hA hi ho⟩

/-- Amalgamation is interface-indexed rectangularity of the image (so `T1` with `Γ₁, Γ₂` the
projections of the image is `Cascade.Assembly.irect_iff`). -/
theorem amalg_iff_irect_image {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ IRect S.ι S.κ ((fun m => (S.ins m, S.out m)) '' Γ) := by
  rw [amalg_iff]
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; exact S.compat m hm
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = (S.ins m, S.out m'); rw [e1, e2]⟩
  · rintro ⟨-, hr⟩ m hm m' hm' he
    obtain ⟨m'', hm'', e⟩ := hr _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **The interface-value (separator) form needs only the inside identification**: the interface
values the family realizes are those admitted by both side sets.  No amalgamation is used. -/
theorem iface_of_ins_ident {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (hi : S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y}) :
    S.ι '' (S.ins '' Γ) = {v | (∃ x ∈ Γ₁, S.ι x = v) ∧ ∃ y ∈ Γ₂, S.κ y = v} := by
  rw [hi]
  ext v
  constructor
  · rintro ⟨x, ⟨hx, y, hy, he⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, y, hy, he.symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, he⟩; exact ⟨x, ⟨hx, y, hy, he.symm⟩, rfl⟩

/-! ## The three conjuncts are independent -/

namespace Indep

/-- One member; the inside half is `false`, the outside half is `()`, one-point interface. -/
def insS : PreSurgery (Set.univ : Set Unit) Bool Unit Unit :=
  ⟨fun _ => false, fun _ => (), fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- **Inside identification is independent**: Amalg and the outside identification hold, the inside
identification fails (side sets `univ`, `univ`: the feasible inside half `true` is not realized). -/
theorem ins_independent :
    Amalg insS ∧ ¬ insS.ins '' Set.univ = {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Unit), insS.ι x = insS.κ y} ∧
      insS.out '' Set.univ = {y | y ∈ (Set.univ : Set Unit) ∧ ∃ x ∈ (Set.univ : Set Bool), insS.ι x = insS.κ y} := by
  refine ⟨(amalg_iff _).2 fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩
  · intro h
    have : true ∈ {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Unit), insS.ι x = insS.κ y} :=
      ⟨trivial, (), trivial, rfl⟩
    rw [← h] at this
    obtain ⟨_, _, e⟩ := this
    cases e
  · ext y
    exact ⟨fun _ => ⟨trivial, false, trivial, rfl⟩, fun _ => ⟨(), trivial, rfl⟩⟩

/-- The mirror image. -/
def outS : PreSurgery (Set.univ : Set Unit) Unit Bool Unit :=
  ⟨fun _ => (), fun _ => false, fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- **Outside identification is independent.** -/
theorem out_independent :
    Amalg outS ∧ outS.ins '' Set.univ = {x | x ∈ (Set.univ : Set Unit) ∧ ∃ y ∈ (Set.univ : Set Bool), outS.ι x = outS.κ y} ∧
      ¬ outS.out '' Set.univ = {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Unit), outS.ι x = outS.κ y} := by
  refine ⟨(amalg_iff _).2 fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun _ => ⟨trivial, false, trivial, rfl⟩, fun _ => ⟨(), trivial, rfl⟩⟩
  · intro h
    have : true ∈ {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Unit), outS.ι x = outS.κ y} :=
      ⟨trivial, (), trivial, rfl⟩
    rw [← h] at this
    obtain ⟨_, _, e⟩ := this
    cases e

end Indep

/-! ## T5 (a). The empty family: Amalg without the fibre product -/

namespace Empty

/-- **Every PreSurgery on the empty family amalgamates**, and its image is the join of two side
sets iff no feasible inside half and feasible outside half share an interface value. -/
theorem amalg_and_join_iff (S : PreSurgery (∅ : Set M) X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    Amalg S ∧
      ((fun m => (S.ins m, S.out m)) '' ∅ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
        ¬ ∃ x ∈ Γ₁, ∃ y ∈ Γ₂, S.ι x = S.κ y) := by
  refine ⟨(amalg_iff S).2 fun _ hm => hm.elim, ?_⟩
  rw [Set.image_empty]
  constructor
  · rintro h ⟨x, hx, y, hy, he⟩
    have : (x, y) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := ⟨hx, hy, he⟩
    rw [← h] at this; exact this
  · intro h
    ext ⟨x, y⟩
    exact ⟨fun hp => hp.elim, fun ⟨hx, hy, he⟩ => h ⟨x, hx, y, hy, he⟩⟩

/-- The empty family on `Unit`, identity interface. -/
def S : PreSurgery (∅ : Set Unit) Unit Unit Unit := ⟨id, id, id, id, fun _ h => h.elim⟩

/-- **T5 (a).** Amalg holds; the side sets `univ, univ` share an interface value; the image is not
their join; both identifications fail. -/
theorem separation :
    Amalg S ∧ (∃ x ∈ (Set.univ : Set Unit), ∃ y ∈ (Set.univ : Set Unit), S.ι x = S.κ y) ∧
      (fun m => (S.ins m, S.out m)) '' ∅ ≠ join Set.univ Set.univ (fun x y => S.ι x = S.κ y) ∧
      S.ins '' ∅ ≠ {x | x ∈ (Set.univ : Set Unit) ∧ ∃ y ∈ (Set.univ : Set Unit), S.ι x = S.κ y} ∧
      S.out '' ∅ ≠ {y | y ∈ (Set.univ : Set Unit) ∧ ∃ x ∈ (Set.univ : Set Unit), S.ι x = S.κ y} := by
  have hex : ∃ x ∈ (Set.univ : Set Unit), ∃ y ∈ (Set.univ : Set Unit), S.ι x = S.κ y :=
    ⟨(), trivial, (), trivial, rfl⟩
  obtain ⟨hA, hj⟩ := amalg_and_join_iff S Set.univ Set.univ
  refine ⟨hA, hex, fun h => hj.1 h hex, ?_, ?_⟩
  · intro h
    have : () ∈ {x | x ∈ (Set.univ : Set Unit) ∧ ∃ y ∈ (Set.univ : Set Unit), S.ι x = S.κ y} :=
      ⟨trivial, (), trivial, rfl⟩
    rw [← h, Set.image_empty] at this; exact this
  · intro h
    have : () ∈ {y | y ∈ (Set.univ : Set Unit) ∧ ∃ x ∈ (Set.univ : Set Unit), S.ι x = S.κ y} :=
      ⟨trivial, (), trivial, rfl⟩
    rw [← h, Set.image_empty] at this; exact this

end Empty

/-! ## T5 (b). The Bool × Bool diagonal: identifications and interface values without Amalg -/

namespace Diag

/-- **T5 (b)**, on the release's own `Cascade.Assembly.diagS` (diagonal of `Bool × Bool`, one-point
interface), with side sets `univ, univ`: both identifications hold, hence the interface-value
(separator) form holds, but Amalg fails and the image is not the join.  This also shows that
Amalg is independent of the two identifications. -/
theorem separation :
    ¬ Amalg diagS ∧
      diagS.ins '' Set.diagonal Bool = {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} ∧
      diagS.out '' Set.diagonal Bool = {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} ∧
      diagS.ι '' (diagS.ins '' Set.diagonal Bool) =
        {v | (∃ x ∈ (Set.univ : Set Bool), diagS.ι x = v) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.κ y = v} ∧
      (fun m => (diagS.ins m, diagS.out m)) '' Set.diagonal Bool ≠
        join Set.univ Set.univ (fun x y => diagS.ι x = diagS.κ y) := by
  have hi : diagS.ins '' Set.diagonal Bool =
      {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} := by
    ext x; exact ⟨fun _ => ⟨trivial, x, trivial, rfl⟩, fun _ => ⟨(x, x), rfl, rfl⟩⟩
  have ho : diagS.out '' Set.diagonal Bool =
      {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} := by
    ext y; exact ⟨fun _ => ⟨trivial, y, trivial, rfl⟩, fun _ => ⟨(y, y), rfl, rfl⟩⟩
  have hnA : ¬ Amalg diagS := by
    intro hA
    obtain ⟨⟨a, b⟩, hab, e1, e2⟩ := (amalg_iff _).1 hA (true, true) rfl (false, false) rfl rfl
    have hab' : a = b := hab
    simp only [diagS] at e1 e2
    subst e1; subst e2; exact absurd hab' (by decide)
  refine ⟨hnA, hi, ho, iface_of_ins_ident diagS _ _ hi, fun h => hnA (amalg_of_image_eq_join _ _ _ h)⟩

end Diag

end Research.B002
