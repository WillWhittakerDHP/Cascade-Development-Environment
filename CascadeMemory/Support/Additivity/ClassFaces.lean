import CascadeMemory.Support.Additivity.FaceComparisons

/-!
# What the faces of a warrant fix

* The bounds `edgeOf f` and `prodOf f` are those of the comparison menu of pairs with a complete class: the upward
  closure of its passes, and what lies below none of its failures.  So `sameFaces_iff_between` is the case of
  `Comparisons.fits_iff` for that menu; determination by it is `determinedByFaces_iff_boundary_subset`.
* Two warrants with the same faces, one of them monotone, that differ at a pair where the monotone one holds, differ in
  whether some ground is indispensable (`exists_erase_of_sameFaces`).
* For any nonempty family of classes, a monotone warrant is determined by its faces iff at most one of them can hold
  without its class being complete (`eq_of_faces_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset

section TwoClasses

variable {R P : Type*} [Fintype R] [Fintype P] {f f' : Finset R → Finset P → Prop}

theorem sameFaces_iff_fits {R P : Type} [Fintype R] [Fintype P] {f f' : Finset R → Finset P → Prop} :
    SameFaces f f' ↔ Comparisons.Fits {x : Finset R × Finset P | (x.1 = univ ∨ x.2 = univ) ∧ f x.1 x.2}
      {x | (x.1 = univ ∨ x.2 = univ) ∧ ¬ f x.1 x.2} {x | f' x.1 x.2} := by
  constructor
  · rintro ⟨hr, hp⟩
    refine ⟨?_, ?_⟩ <;> rintro ⟨r, p⟩ ⟨rfl | rfl, h⟩
    exacts [(hp p).2 h, (hr r).2 h, fun h' => h ((hp p).1 h'), fun h' => h ((hr r).1 h')]
  · rintro ⟨h, h'⟩
    exact ⟨fun r => ⟨fun hf => by_contra fun hn => h' (r, univ) ⟨.inr rfl, hn⟩ hf,
        fun hf => @h (r, univ) ⟨.inr rfl, hf⟩⟩,
      fun p => ⟨fun hf => by_contra fun hn => h' (univ, p) ⟨.inl rfl, hn⟩ hf,
        fun hf => @h (univ, p) ⟨.inl rfl, hf⟩⟩⟩

theorem edgeOf_iff_mem_upperClosure (hf : Mono2 f) (r : Finset R) (p : Finset P) :
    edgeOf f r p ↔ (r, p) ∈ upperClosure {x : Finset R × Finset P | (x.1 = univ ∨ x.2 = univ) ∧ f x.1 x.2} := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [⟨(r, univ), ⟨.inr rfl, h⟩, le_rfl⟩, ⟨(univ, p), ⟨.inl rfl, h⟩, le_rfl⟩]
  · rintro ⟨⟨r', p'⟩, ⟨rfl | rfl, h⟩, hr, hp⟩
    exacts [.inr ⟨univ_subset_iff.1 hr, hf subset_rfl hp h⟩, .inl ⟨univ_subset_iff.1 hp, hf hr subset_rfl h⟩]

theorem prodOf_iff_notMem_lowerClosure (hf : Mono2 f) (r : Finset R) (p : Finset P) :
    prodOf f r p ↔ (r, p) ∉ lowerClosure {x : Finset R × Finset P | (x.1 = univ ∨ x.2 = univ) ∧ ¬ f x.1 x.2} := by
  constructor
  · rintro ⟨h, h'⟩ ⟨⟨r', p'⟩, ⟨rfl | rfl, hn⟩, hr, hp⟩
    exacts [hn (hf subset_rfl hp h'), hn (hf hr subset_rfl h)]
  · exact fun h => ⟨by_contra fun hn => h ⟨(r, univ), ⟨.inr rfl, hn⟩, le_rfl, subset_univ _⟩,
      by_contra fun hn => h ⟨(univ, p), ⟨.inl rfl, hn⟩, subset_univ _, le_rfl⟩⟩

theorem exists_erase_of_sameFaces [DecidableEq P] (hf : Mono2 f) (hs : SameFaces f f') {r : Finset R} {p : Finset P}
    (h : f r p) (h' : ¬ f' r p) :
    ∃ s, p ⊆ s ∧ ∃ x ∈ s, (f r s ∧ f r (s.erase x)) ∧ f' r s ∧ ¬ f' r (s.erase x) := by
  obtain ⟨s, -, ⟨hps, hs'⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun s => p ⊆ s ∧ f' r s) univ
    ⟨subset_univ _, (hs.1 r).2 (hf subset_rfl (subset_univ _) h)⟩
  obtain ⟨x, hx, hxp⟩ := exists_of_ssubset (hps.ssubset_of_ne fun e => h' (e ▸ hs'))
  have hpx : p ⊆ s.erase x := subset_erase.2 ⟨hps, hxp⟩
  exact ⟨s, hps, x, hx, ⟨hf subset_rfl hps h, hf subset_rfl hpx h⟩, hs',
    fun hn => notMem_erase x s (hmin ⟨hpx, hn⟩ (erase_subset x s) hx)⟩

end TwoClasses

theorem eq_of_faces_iff {ι : Type*} [DecidableEq ι] [Nonempty ι] {α : ι → Type*} [∀ i, PartialOrder (α i)]
    [∀ i, OrderTop (α i)] {f : (∀ i, α i) → Prop} (hf : Monotone f) :
    (∀ f' : (∀ i, α i) → Prop, Monotone f' →
        (∀ i s, f' (Function.update ⊤ i s) ↔ f (Function.update ⊤ i s)) → f' = f) ↔
      {i | ∃ s ≠ ⊤, f (Function.update ⊤ i s)}.Subsingleton := by
  have le_face (x : ∀ i, α i) (i : ι) : x ≤ Function.update ⊤ i (x i) := le_update_iff.2 ⟨le_rfl, fun _ _ => le_top⟩
  have top_face (i : ι) : Function.update (⊤ : ∀ i, α i) i ⊤ = ⊤ := Function.update_eq_self i ⊤
  constructor
  · rintro h i ⟨s, hs, hi⟩ j ⟨t, ht, hj⟩
    by_contra hij
    -- the greatest and the least monotone warrants with these faces
    have hF := h (fun x => ∀ i, f (Function.update ⊤ i (x i)))
      (fun x y hxy hx i => hf (update_le_update_iff.2 ⟨hxy i, fun _ _ => le_rfl⟩) (hx i))
      fun i s => ⟨fun h => by simpa using h i, fun h k => by
        obtain rfl | hk := eq_or_ne k i
        · simpa using h
        · simpa [hk, top_face] using hf le_top h⟩
    have hL := h (fun x => ∃ i s, f (Function.update ⊤ i s) ∧ Function.update ⊤ i s ≤ x)
      (fun x y hxy ⟨i, s, h, hx⟩ => ⟨i, s, h, hx.trans hxy⟩)
      fun i s => ⟨fun ⟨_, _, h, hx⟩ => hf hx h, fun h => ⟨i, s, h, le_rfl⟩⟩
    obtain ⟨k, u, -, hk⟩ := (congrFun (hL.trans hF.symm) (Function.update (Function.update ⊤ i s) j t)).mpr fun k => by
      obtain rfl | hkj := eq_or_ne k j
      · simpa using hj
      obtain rfl | hki := eq_or_ne k i
      · simpa [hkj] using hi
      · simpa [hkj, hki, top_face] using hf le_top hi
    by_cases hki : k = i
    · have := hk j
      simp [show j ≠ k from fun e => hij (hki.symm.trans e.symm), ht] at this
    · have := hk i
      simp [hij, Ne.symm hki, hs] at this
  · refine fun h f' hf' hs => funext fun x => propext ?_
    -- a point where every face holds has at most one incomplete class, so it lies on a face
    have key (hx : ∀ i, f (Function.update ⊤ i (x i))) : ∃ i, Function.update ⊤ i (x i) = x := by
      by_cases hn : ∃ i, x i ≠ ⊤
      · obtain ⟨i, hi⟩ := hn
        refine ⟨i, Function.update_eq_iff.2 ⟨rfl, fun j hj => ?_⟩⟩
        exact by_contra fun hxj => hj (h ⟨x j, Ne.symm hxj, hx j⟩ ⟨x i, hi, hx i⟩)
      · push Not at hn
        exact ⟨Classical.arbitrary ι, Function.update_eq_iff.2 ⟨rfl, fun j _ => (hn j).symm⟩⟩
    constructor <;> intro hx
    · obtain ⟨i, hi⟩ := key fun i => (hs i _).1 (hf' (le_face x i) hx)
      rw [← hi] at hx ⊢; exact (hs i _).1 hx
    · obtain ⟨i, hi⟩ := key fun i => hf (le_face x i) hx
      rw [← hi] at hx ⊢; exact (hs i _).2 hx

end Cascade.Support.Additivity
