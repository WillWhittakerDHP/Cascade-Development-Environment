import Cascade.Assembly

/-!
# When the image of a family is the fibre product of two side sets

For a `PreSurgery S` on a family `Γ` and arbitrary side sets `Γ₁ ⊆ X`, `Γ₂ ⊆ Y`, the image of `S` is
`join Γ₁ Γ₂ (ι x = κ y)` iff three things hold (`image_eq_join_iff`):

* `Amalg S`;
* `ins '' Γ = {x ∈ Γ₁ | ∃ y ∈ Γ₂, ι x = κ y}`: the realized inside halves are the feasible ones with a partner;
* `out '' Γ = {y ∈ Γ₂ | ∃ x ∈ Γ₁, ι x = κ y}`: likewise outside.

The three are independent (`Indep`, `Diag`).  The empty family separates `Amalg` from the fibre product (`Empty`), and
the diagonal of `Bool × Bool` separates the two identifications, and the interface-value form, from `Amalg` (`Diag`).
The inside identification alone gives the realized interface values (`iface_of_ins_ident`).

If the image is the join of the side sets along any compatibility `K`, the realized interface values are those of the
compatible pairs (`iface_of_join_general`); when `K` is equality of interface values, they are the values realized on
both sides (`iface_of_join`).
-/

namespace Cascade.Assembly.CutImage
open Cascade.Assembly

variable {M X Y I : Type}

/-! ## One-directional pieces -/

theorem amalg_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    Amalg S := by
  intro m hm m' hm' he
  have h1 : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact ⟨m, hm, rfl⟩
  have h2 : (S.ins m', S.out m') ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact ⟨m', hm', rfl⟩
  have h3 : (S.ins m, S.out m') ∈ (fun m => (S.ins m, S.out m)) '' Γ := by
    rw [h]; exact ⟨h1.1, h2.2.1, he⟩
  obtain ⟨m'', hm'', e⟩ := h3
  exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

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
    obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
    exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = _; rw [e1, e2]⟩

theorem image_eq_join_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} :=
  ⟨fun h => ⟨amalg_of_image_eq_join S Γ₁ Γ₂ h, ins_image_of_image_eq_join S Γ₁ Γ₂ h,
      out_image_of_image_eq_join S Γ₁ Γ₂ h⟩,
    fun ⟨hA, hi, ho⟩ => image_eq_join_of S Γ₁ Γ₂ hA hi ho⟩

theorem amalg_iff_irect_image {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔ IRect S.ι S.κ ((fun m => (S.ins m, S.out m)) '' Γ) := by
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

theorem iface_of_ins_ident {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (hi : S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y}) :
    S.ι '' (S.ins '' Γ) = {v | (∃ x ∈ Γ₁, S.ι x = v) ∧ ∃ y ∈ Γ₂, S.κ y = v} := by
  rw [hi]
  ext v
  constructor
  · rintro ⟨x, ⟨hx, y, hy, he⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, y, hy, he.symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, he⟩; exact ⟨x, ⟨hx, y, hy, he.symm⟩, rfl⟩

theorem iface_of_join_general {Γ : Set M} (ins : M → X) (out : M → Y)
    (ι : X → I) (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ K) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ ∃ x ∈ Γ₁, ∃ y ∈ Γ₂, K x y ∧ ι x = v := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hj : (ins m, out m) ∈ join Γ₁ Γ₂ K := h ▸ ⟨m, hm, rfl⟩
    exact ⟨ins m, hj.1, out m, hj.2.1, hj.2.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hk, rfl⟩
    have hj : (x, y) ∈ join Γ₁ Γ₂ K := ⟨hx, hy, hk⟩
    rw [← h] at hj
    obtain ⟨m, hm, he⟩ := hj
    exact ⟨m, hm, by simp only [Prod.mk.injEq] at he; simp [he.1]⟩

theorem iface_of_join {Γ : Set M} (ins : M → X) (out : M → Y) (ι : X → I)
    (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ (fun x y => ι x = κ y)) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ v ∈ ι '' Γ₁ ∧ v ∈ κ '' Γ₂ := by
  rw [iface_of_join_general ins out ι Γ₁ Γ₂ _ h v]
  constructor
  · rintro ⟨x, hx, y, hy, e, rfl⟩; exact ⟨⟨x, hx, rfl⟩, y, hy, e.symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩; exact ⟨x, hx, y, hy, e.symm, rfl⟩

/-! ## The three conjuncts are independent -/

namespace Indep

/-- One member; the inside half is `false`, the outside half is `()`, one-point interface. -/
def insS : PreSurgery (Set.univ : Set Unit) Bool Unit Unit :=
  ⟨fun _ => false, fun _ => (), fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem ins_independent :
    Amalg insS ∧
      ¬ insS.ins '' Set.univ =
        {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Unit), insS.ι x = insS.κ y} ∧
      insS.out '' Set.univ =
        {y | y ∈ (Set.univ : Set Unit) ∧ ∃ x ∈ (Set.univ : Set Bool), insS.ι x = insS.κ y} := by
  refine ⟨fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩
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

theorem out_independent :
    Amalg outS ∧
      outS.ins '' Set.univ =
        {x | x ∈ (Set.univ : Set Unit) ∧ ∃ y ∈ (Set.univ : Set Bool), outS.ι x = outS.κ y} ∧
      ¬ outS.out '' Set.univ =
        {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Unit), outS.ι x = outS.κ y} := by
  refine ⟨fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun _ => ⟨trivial, false, trivial, rfl⟩, fun _ => ⟨(), trivial, rfl⟩⟩
  · intro h
    have : true ∈ {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Unit), outS.ι x = outS.κ y} :=
      ⟨trivial, (), trivial, rfl⟩
    rw [← h] at this
    obtain ⟨_, _, e⟩ := this
    cases e

end Indep

/-! ## The empty family: Amalg without the fibre product -/

namespace Empty

theorem amalg_and_join_iff (S : PreSurgery (∅ : Set M) X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    Amalg S ∧
      ((fun m => (S.ins m, S.out m)) '' ∅ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
        ¬ ∃ x ∈ Γ₁, ∃ y ∈ Γ₂, S.ι x = S.κ y) := by
  refine ⟨fun _ hm => hm.elim, ?_⟩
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

/-! ## The diagonal of `Bool × Bool`: identifications and interface values without Amalg -/

namespace Diag

theorem separation :
    ¬ Amalg diagS ∧
      diagS.ins '' diag =
        {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} ∧
      diagS.out '' diag =
        {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} ∧
      diagS.ι '' (diagS.ins '' diag) =
        {v | (∃ x ∈ (Set.univ : Set Bool), diagS.ι x = v) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.κ y = v} ∧
      (fun m => (diagS.ins m, diagS.out m)) '' diag ≠
        join Set.univ Set.univ (fun x y => diagS.ι x = diagS.κ y) := by
  have hi : diagS.ins '' diag =
      {x | x ∈ (Set.univ : Set Bool) ∧ ∃ y ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} := by
    ext x; exact ⟨fun _ => ⟨trivial, x, trivial, rfl⟩, fun _ => ⟨(x, x), rfl, rfl⟩⟩
  have ho : diagS.out '' diag =
      {y | y ∈ (Set.univ : Set Bool) ∧ ∃ x ∈ (Set.univ : Set Bool), diagS.ι x = diagS.κ y} := by
    ext y; exact ⟨fun _ => ⟨trivial, y, trivial, rfl⟩, fun _ => ⟨(y, y), rfl, rfl⟩⟩
  have hnA : ¬ Amalg diagS := by
    intro hA
    obtain ⟨⟨a, b⟩, hab, e1, e2⟩ := hA (true, true) rfl (false, false) rfl rfl
    have hab' : a = b := hab
    simp only [diagS] at e1 e2
    subst e1; subst e2; exact absurd hab' (by decide)
  refine ⟨hnA, hi, ho, iface_of_ins_ident diagS _ _ hi, fun h => hnA (amalg_of_image_eq_join _ _ _ h)⟩

end Diag

end Cascade.Assembly.CutImage
