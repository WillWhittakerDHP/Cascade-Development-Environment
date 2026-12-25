import CascadeMemory.Form.Splits.Closure.Basic
import Mathlib.InformationTheory.Hamming

/-!
# Recodings of a finite product that keep every coordinatewise conjunction

A set that splits along `id` is a product of conditions on the single coordinates (`splits_iff_conj`).  Let there be
finitely many coordinates, each with finitely many and at least two values.  A bijection of the configurations sends
every such set to such a set iff it sends configurations that differ in one coordinate to configurations that differ in
one coordinate, iff it permutes the coordinates and renames the values of each (`preserves_tfae`).
For two values per coordinate the third form is `Hypercube.preserves_iff_signedPerm`.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Recoding.Product

variable {ι : Type} {X : ι → Type} [Fintype ι] [∀ i, DecidableEq (X i)]

theorem hammingDist_add_eq_iff (x y z : ∀ i, X i) :
    hammingDist x z + hammingDist z y = hammingDist x y ↔ ∀ i, z i = x i ∨ z i = y i := by
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le fun i _ => by split_ifs <;> simp_all]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    by_contra! hi
    rw [if_pos hi.1.symm, if_pos hi.2] at this
    split_ifs at this
    omega
  · rcases h i with h | h <;> simp [h]

theorem hammingDist_map_le {f : (∀ i, X i) → ∀ i, X i}
    (hf : ∀ x y, hammingDist x y = 1 → hammingDist (f x) (f y) = 1) (x y : ∀ i, X i) :
    hammingDist (f x) (f y) ≤ hammingDist x y := by
  classical
  induction hn : hammingDist x y generalizing x with
  | zero => simp [hammingDist_eq_zero.1 hn]
  | succ n ih =>
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hammingDist_pos.1 (by omega : 0 < hammingDist x y))
    have h1 : hammingDist x (Function.update x i (y i)) = 1 := by
      rw [hammingDist, Finset.card_eq_one]
      refine ⟨i, Finset.ext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [hj]
    have h2 := (hammingDist_add_eq_iff x y (Function.update x i (y i))).2 fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have := ih (Function.update x i (y i)) (by omega)
    have := hammingDist_triangle (f x) (f (Function.update x i (y i))) (f y)
    have := hf _ _ h1
    omega

omit [∀ i, DecidableEq (X i)] in
theorem splits_id_of_between [Nonempty ι] {C : Set (∀ i, X i)}
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z, (∀ i, z i = x i ∨ z i = y i) → z ∈ C) : Splits (id : ι → ι) C := by
  classical
  intro y hy
  suffices ∀ s : Finset ι, ∃ z ∈ C, ∀ i ∈ s, z i = y i i by
    obtain ⟨z, hz, e⟩ := this Finset.univ
    rwa [show glue id y = z from funext fun i => (e i (Finset.mem_univ i)).symm]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hy (Classical.arbitrary ι), by simp⟩
  | insert i s _ ih =>
    obtain ⟨z, hz, e⟩ := ih
    refine ⟨Function.update z i (y i i), h z hz _ (hy i) _ fun j => ?_, fun j hj => ?_⟩ <;>
      by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
    · subst hji; simp
    · simpa [hji] using e j ((Finset.mem_insert.1 hj).resolve_left hji)

omit [Fintype ι] [∀ i, DecidableEq (X i)] in
theorem eq_of_forall_imp [∀ i, Nontrivial (X i)] {p q : Σ i, X i} (h : ∀ x : ∀ i, X i, x p.1 = p.2 → x q.1 = q.2) :
    p = q := by
  classical
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  let w : ∀ i, X i := fun i => Classical.arbitrary _
  by_cases hij : i = j
  · subst hij
    simpa using h (Function.update w i a) (by simp)
  · obtain ⟨c, hc⟩ := exists_ne b
    exact absurd (by simpa using h (Function.update (Function.update w i a) j c) (by simp [hij])) hc

omit [Fintype ι] [∀ i, DecidableEq (X i)] in
theorem exists_subset_of_splits {C : Set (∀ i, X i)} (hC : Splits (id : ι → ι) C) {x : ∀ i, X i} (hx : x ∉ C) :
    ∃ p : Σ i, X i, C ⊆ {y | y p.1 ≠ p.2} := by
  by_contra! h
  have h' (i) : ∃ y ∈ C, y i = x i := by simpa [Set.not_subset] using h ⟨i, x i⟩
  choose y hy e using h'
  exact hx ((funext e : glue id y = x) ▸ hC y hy)

variable [∀ i, Finite (X i)] [∀ i, Nontrivial (X i)]

theorem preserves_tfae (e : (∀ i, X i) ≃ ∀ i, X i) : List.TFAE [
    ∀ C, Splits (id : ι → ι) C → Splits (id : ι → ι) (e '' C),
    ∀ x y, hammingDist x y = 1 → hammingDist (e x) (e y) = 1,
    ∃ (σ : Equiv.Perm ι) (g : ∀ i, X i ≃ X (σ i)), ∀ x i, e x (σ i) = g i (x i)] := by
  classical
  tfae_have 1 → 3 := fun h => by
    have hs (C) (hC : Splits (id : ι → ι) C) : Splits (id : ι → ι) (e.symm '' C) := by
      obtain ⟨⟨D, hD⟩, hDC⟩ := Finite.surjective_of_injective
        (f := fun C : {C // Splits (id : ι → ι) C} => (⟨e '' C.1, h _ C.2⟩ : {C // Splits (id : ι → ι) C}))
        (fun C D hCD => Subtype.ext (e.injective.image_injective (congrArg Subtype.val hCD))) ⟨C, hC⟩
      obtain rfl : e '' D = C := congrArg Subtype.val hDC
      rwa [Equiv.symm_image_image]
    have hH (p : Σ i, X i) : Splits (id : ι → ι) {y | y p.1 ≠ p.2} := fun y hy => hy p.1
    let w : ∀ i, X i := fun i => Classical.arbitrary _
    have hw (p : Σ i, X i) : Function.update w p.1 p.2 ∉ {y : ∀ i, X i | y p.1 ≠ p.2} := by simp
    have key (p : Σ i, X i) : ∃ q : Σ i, X i, ∀ x, x p.1 = p.2 ↔ e x q.1 = q.2 := by
      obtain ⟨q, hq⟩ := exists_subset_of_splits (h _ (hH p)) (x := e _) (e.injective.mem_set_image.not.2 (hw p))
      obtain ⟨p', hp'⟩ := exists_subset_of_splits (hs _ (hH q)) (x := e.symm _)
        (e.symm.injective.mem_set_image.not.2 (hw q))
      have h1 (x) (hx : e x q.1 = q.2) : x p.1 = p.2 := by_contra fun hn => hq ⟨x, hn, rfl⟩ hx
      have h2 (x : ∀ i, X i) (hx : x p'.1 = p'.2) : e x q.1 = q.2 :=
        by_contra fun hn => hp' ⟨e x, hn, e.symm_apply_apply x⟩ hx
      obtain rfl := eq_of_forall_imp fun x hx => h1 x (h2 x hx)
      exact ⟨q, fun x => ⟨h2 x, h1 x⟩⟩
    choose t ht using key
    have ht' (i) : ∃ j, ∀ a, ∃ c : X j, t ⟨i, a⟩ = ⟨j, c⟩ := by
      refine ⟨(t ⟨i, w i⟩).1, fun a => ?_⟩
      suffices (t ⟨i, a⟩).1 = (t ⟨i, w i⟩).1 from ⟨this ▸ (t ⟨i, a⟩).2, by ext <;> simp [this]⟩
      by_contra hne
      let z := Function.update (Function.update w _ (t ⟨i, a⟩).2) _ (t ⟨i, w i⟩).2
      have h1 := (ht ⟨i, a⟩ (e.symm z)).2 (by simp [z, hne])
      have h2 := (ht ⟨i, w i⟩ (e.symm z)).2 (by simp [z])
      exact hne (by rw [show a = w i from h1.symm.trans h2])
    choose s g hg using ht'
    have hx (i a) (x : ∀ i, X i) : x i = a ↔ e x (s i) = g i a := by
      have := ht ⟨i, a⟩ x
      rwa [hg] at this
    have hgs (i) : Function.Surjective (g i) := fun c =>
      ⟨_, by simpa using ((hx i _ (e.symm (Function.update w (s i) c))).1 rfl).symm⟩
    have hgi (i) : Function.Injective (g i) := fun a b hab => by
      simpa using (hx i b (Function.update w i a)).2 (hab ▸ (hx i a _).1 (by simp))
    have hsi : Function.Injective s := fun i i' hii => by
      have h' (j) (c : X j) (hj : j = s i') : ∃ b, t ⟨i', b⟩ = ⟨j, c⟩ := by
        subst hj; exact (hgs i' c).imp fun b hb => by rw [hg, hb]
      obtain ⟨b, hb⟩ := h' _ (t ⟨i, w i⟩).2 ((congrArg Sigma.fst (hg i _)).trans hii)
      exact congrArg Sigma.fst (eq_of_forall_imp (p := ⟨i, w i⟩) (q := ⟨i', b⟩) fun x h =>
        (ht _ x).2 (hb ▸ (ht _ x).1 h))
    exact ⟨.ofBijective s hsi.bijective_of_finite, fun i => .ofBijective (g i) ⟨hgi i, hgs i⟩,
      fun x i => (hx i _ x).1 rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨σ, g, h⟩ x y hxy
    rw [← hxy]
    exact (Finset.card_equiv σ fun i => by simp [h]).symm
  tfae_have 2 → 1 := fun h C hC => by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact fun y _ => ⟨_, hC isEmptyElim isEmptyElim, Subsingleton.elim _ _⟩
    have h' (x y) (hxy : hammingDist x y = 1) : hammingDist (e.symm x) (e.symm y) = 1 := by
      obtain ⟨⟨⟨a, b⟩, hab⟩, he⟩ := Finite.surjective_of_injective
        (f := fun p : {p : (∀ i, X i) × ∀ i, X i // hammingDist p.1 p.2 = 1} =>
          (⟨(e p.1.1, e p.1.2), h _ _ p.2⟩ : {p : (∀ i, X i) × ∀ i, X i // hammingDist p.1 p.2 = 1}))
        (fun p q hpq => by simpa [Subtype.ext_iff, Prod.ext_iff] using hpq) ⟨(x, y), hxy⟩
      obtain ⟨rfl, rfl⟩ : e a = x ∧ e b = y := by simpa using he
      simpa using hab
    have hd (x y) : hammingDist (e x) (e y) = hammingDist x y :=
      (hammingDist_map_le h x y).antisymm (by simpa using hammingDist_map_le h' (e x) (e y))
    refine splits_id_of_between ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    have := (hammingDist_add_eq_iff x y (e.symm z)).1 (by
      rw [← hd x y, ← hd x, ← hd _ y, e.apply_symm_apply]; exact (hammingDist_add_eq_iff _ _ _).2 hz)
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    convert hC (fun i => if e.symm z i = x i then x else y) fun i => by split_ifs <;> assumption
    funext i
    rcases this i with h | h <;> simp only [glue, id] <;> split_ifs <;> simp_all
  tfae_finish

end Cascade.Form.Splits.Recoding.Product
