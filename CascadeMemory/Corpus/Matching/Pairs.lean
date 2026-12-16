import CascadeMemory.Corpus.Matching.Selected

/-!
# Matching · what can be said about one pair

A whole matching of `U` onto `V` is an equivalence `U ≃ V`; those inside `R` are `Allowed R U V`.  An
investigation may admit fewer than all of them (a further law on whole matchings): `Γ` is any admitted family.
Relative to `Γ`, a pair `a ↦ b` is **possible** when some admitted matching uses it and **necessary** when
there is an admitted matching and every one uses it.

For the family of all allowed matchings both grades have deletion tests.  Possible: the pair is allowed and
the selections with `a` and `b` removed can still be matched.  Necessary: a matching exists, and none exists
once the one edge `a ↦ b` is no longer allowed.  A further law keeps one direction of the first test and
breaks the other (`remainder_test_fails_under_a_law`).
-/

namespace Corpus.Matching
open Organization.Lift
open Classical

variable {A B : Type} {R : A → B → Prop} {U : Set A} {V : Set B}

variable (R U V) in
/-- The whole matchings of `U` onto `V` that use only allowed pairs. -/
def Allowed : Set (U ≃ V) := {e | ∀ a, R a.1 (e a).1}

/-- **A matching exists exactly when the family of allowed matchings is inhabited.** -/
theorem matching_iff_allowed_nonempty : Matching R U V ↔ (Allowed R U V).Nonempty :=
  ⟨fun ⟨f, hf, hR⟩ => ⟨Equiv.ofBijective f hf, hR⟩, fun ⟨e, he⟩ => ⟨e, e.bijective, he⟩⟩

/-- The pair `a ↦ b` is **possible** in the admitted family: some admitted matching uses it. -/
def Possible (Γ : Set (U ≃ V)) (a : U) (b : V) : Prop := ∃ e ∈ Γ, e a = b

/-- The pair `a ↦ b` is **necessary** in the admitted family: there is an admitted matching, and every
admitted matching uses the pair. -/
def Necessary (Γ : Set (U ≃ V)) (a : U) (b : V) : Prop := Γ.Nonempty ∧ ∀ e ∈ Γ, e a = b

theorem Necessary.possible {Γ : Set (U ≃ V)} {a : U} {b : V} (h : Necessary Γ a b) : Possible Γ a b :=
  let ⟨⟨e, he⟩, hall⟩ := h; ⟨e, he, hall e he⟩

/-- **The empty family.**  Nothing is possible and nothing is necessary; without the existence clause
every pair would count as necessary. -/
theorem empty_family (a : U) (b : V) :
    ¬ Possible (∅ : Set (U ≃ V)) a b ∧ ¬ Necessary (∅ : Set (U ≃ V)) a b ∧
      ∀ e ∈ (∅ : Set (U ≃ V)), e a = b :=
  ⟨fun ⟨_, h, _⟩ => h, fun ⟨⟨_, h⟩, _⟩ => h, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- A possible pair of allowed matchings is an allowed pair. -/
theorem Possible.allowed {Γ : Set (U ≃ V)} (hΓ : Γ ⊆ Allowed R U V) {a : U} {b : V}
    (h : Possible Γ a b) : R a.1 b.1 :=
  let ⟨e, he, hab⟩ := h; hab ▸ hΓ he a

/-- At most one target is necessary for a source. -/
theorem Necessary.unique {Γ : Set (U ≃ V)} {a : U} {b b' : V} (h : Necessary Γ a b)
    (h' : Necessary Γ a b') : b = b' :=
  let ⟨⟨e, he⟩, hall⟩ := h; (hall e he).symm.trans (h'.2 e he)

/-- A larger admitted family keeps every possible pair. -/
theorem Possible.mono {Γ Γ' : Set (U ≃ V)} (h : Γ ⊆ Γ') {a : U} {b : V} (hp : Possible Γ a b) :
    Possible Γ' a b :=
  let ⟨e, he, hab⟩ := hp; ⟨e, h he, hab⟩

/-- A smaller inhabited admitted family keeps every necessary pair. -/
theorem Necessary.anti {Γ Γ' : Set (U ≃ V)} (h : Γ ⊆ Γ') (hne : Γ.Nonempty) {a : U} {b : V}
    (hn : Necessary Γ' a b) : Necessary Γ a b :=
  ⟨hne, fun e he => hn.2 e (h he)⟩

/-! ## The remainder test for a possible pair -/

/-- Removing a used pair from a matching leaves a matching of the remainders. -/
theorem matching_remainder_of_mem {e : U ≃ V} (he : e ∈ Allowed R U V) {a : U} {b : V} (hab : e a = b) :
    Matching R (U \ {a.1}) (V \ {b.1}) := by
  have key : ∀ x : U, x.1 ≠ a.1 → (e x).1 ≠ b.1 := fun x hx h =>
    hx (congrArg Subtype.val (e.injective ((Subtype.ext h).trans hab.symm)))
  refine ⟨fun x => ⟨(e ⟨x.1, x.2.1⟩).1, (e ⟨x.1, x.2.1⟩).2, key ⟨x.1, x.2.1⟩ x.2.2⟩, ⟨?_, ?_⟩,
    fun x => he ⟨x.1, x.2.1⟩⟩
  · intro x y h
    have hv : ((e ⟨x.1, x.2.1⟩ : V) : B) = (e ⟨y.1, y.2.1⟩ : V) := by
      have := Subtype.ext_iff.1 h
      exact this
    have h2 : (⟨x.1, x.2.1⟩ : U) = ⟨y.1, y.2.1⟩ := e.injective (Subtype.ext hv)
    have h3 : x.1 = y.1 := by
      have := Subtype.ext_iff.1 h2
      exact this
    exact Subtype.ext h3
  · rintro ⟨y, hyV, hyb⟩
    have hne : (e.symm ⟨y, hyV⟩).1 ≠ a.1 := by
      intro h
      have h2 : e.symm ⟨y, hyV⟩ = a := Subtype.ext h
      have h3 : (⟨y, hyV⟩ : V) = b := by rw [← hab, ← h2, Equiv.apply_symm_apply]
      exact hyb (congrArg Subtype.val h3)
    refine ⟨⟨(e.symm ⟨y, hyV⟩).1, (e.symm ⟨y, hyV⟩).2, hne⟩, ?_⟩
    apply Subtype.ext
    simp

/-- An allowed pair and a matching of the remainders make a matching that uses the pair. -/
theorem exists_allowed_of_remainder {a : U} {b : V} (hab : R a.1 b.1)
    (h : Matching R (U \ {a.1}) (V \ {b.1})) : ∃ e ∈ Allowed R U V, e a = b := by
  obtain ⟨g, hg, hR⟩ := h
  let f : U → V := fun x =>
    if hx : x.1 = a.1 then b else ⟨(g ⟨x.1, x.2, hx⟩).1, (g ⟨x.1, x.2, hx⟩).2.1⟩
  have fa : f a = b := by simp [f]
  have fne : ∀ x : U, ∀ hx : x.1 ≠ a.1, f x = ⟨(g ⟨x.1, x.2, hx⟩).1, (g ⟨x.1, x.2, hx⟩).2.1⟩ :=
    fun x hx => by simp [f, hx]
  have fval : ∀ x : U, x.1 ≠ a.1 → (f x).1 ≠ b.1 := fun x hx => by
    rw [fne x hx]; exact (g ⟨x.1, x.2, hx⟩).2.2
  have finj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x.1 = a.1
    · by_cases hy : y.1 = a.1
      · exact Subtype.ext (hx.trans hy.symm)
      · have hxa : x = a := Subtype.ext hx
        rw [hxa, fa] at hxy
        exact absurd (congrArg Subtype.val hxy).symm (fval y hy)
    · by_cases hy : y.1 = a.1
      · have hya : y = a := Subtype.ext hy
        rw [hya, fa] at hxy
        exact absurd (congrArg Subtype.val hxy) (fval x hx)
      · rw [fne x hx, fne y hy] at hxy
        have hv : (g ⟨x.1, x.2, hx⟩).1 = (g ⟨y.1, y.2, hy⟩).1 := by
          have := Subtype.ext_iff.1 hxy
          exact this
        have h2 := hg.1 (Subtype.ext hv)
        have h3 : x.1 = y.1 := by
          have := Subtype.ext_iff.1 h2
          exact this
        exact Subtype.ext h3
  have fsurj : Function.Surjective f := by
    intro y
    by_cases hy : y.1 = b.1
    · exact ⟨a, fa.trans (Subtype.ext hy.symm)⟩
    · obtain ⟨x, hx⟩ := hg.2 ⟨y.1, y.2, hy⟩
      refine ⟨⟨x.1, x.2.1⟩, ?_⟩
      rw [fne ⟨x.1, x.2.1⟩ x.2.2]
      have hv : (g x).1 = y.1 := by
        have := Subtype.ext_iff.1 hx
        exact this
      exact Subtype.ext hv
  refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, fun x => ?_, fa⟩
  show R x.1 (f x).1
  by_cases hx : x.1 = a.1
  · have hxa : x = a := Subtype.ext hx
    rw [hxa, fa]; exact hab
  · rw [fne x hx]; exact hR ⟨x.1, x.2, hx⟩

/-- **The remainder test.**  Among all allowed matchings, the pair `a ↦ b` is possible exactly when it is
allowed and the selections with `a` and `b` removed can be matched. -/
theorem possible_iff_remainder (a : U) (b : V) :
    Possible (Allowed R U V) a b ↔ R a.1 b.1 ∧ Matching R (U \ {a.1}) (V \ {b.1}) :=
  ⟨fun ⟨e, he, hab⟩ => ⟨hab ▸ he a, matching_remainder_of_mem he hab⟩,
    fun ⟨hab, h⟩ => exists_allowed_of_remainder hab h⟩

/-- The remainder test on finite selections, in Hall's terms: the pair is allowed, Hall's condition holds
on the remaining sources, and the remainders have equal size. -/
theorem possible_iff_hall_remainder (a : U) (b : V) [Fintype ↥(U \ {a.1})] [Fintype ↥(V \ {b.1})] :
    Possible (Allowed R U V) a b ↔ R a.1 b.1 ∧
      (∀ s : Finset ↥(U \ {a.1}), s.card ≤ (nbhd (restr R (U \ {a.1}) (V \ {b.1})) s).card) ∧
      Fintype.card ↥(U \ {a.1}) = Fintype.card ↥(V \ {b.1}) := by
  rw [possible_iff_remainder, matching_iff_hall_card]

/-- **Under any further law the test still refutes.**  If the admitted matchings are all allowed, a pair
that fails the remainder test is not possible. -/
theorem Possible.remainder {Γ : Set (U ≃ V)} (hΓ : Γ ⊆ Allowed R U V) {a : U} {b : V}
    (h : Possible Γ a b) : R a.1 b.1 ∧ Matching R (U \ {a.1}) (V \ {b.1}) :=
  (possible_iff_remainder a b).1 (h.mono hΓ)

/-! ## The deletion test for a necessary pair -/

/-- The relation with the one pair `a ↦ b` no longer allowed. -/
def without (R : A → B → Prop) (a : A) (b : B) : A → B → Prop := fun x y => R x y ∧ ¬ (x = a ∧ y = b)

/-- The matchings allowed without the pair are the allowed matchings that do not use it. -/
theorem allowed_without (a : U) (b : V) :
    Allowed (without R a.1 b.1) U V = {e | e ∈ Allowed R U V ∧ e a ≠ b} := by
  ext e
  constructor
  · intro h
    exact ⟨fun x => (h x).1, fun hab => (h a).2 ⟨rfl, congrArg Subtype.val hab⟩⟩
  · rintro ⟨h, hne⟩ x
    refine ⟨h x, fun ⟨hx, hy⟩ => hne ?_⟩
    have hxa : x = a := Subtype.ext hx
    exact Subtype.ext (hxa ▸ hy)

/-- **The deletion test.**  Among all allowed matchings, the pair `a ↦ b` is necessary exactly when a
matching exists and none exists once that pair is no longer allowed. -/
theorem necessary_iff_deletion (a : U) (b : V) :
    Necessary (Allowed R U V) a b ↔ Matching R U V ∧ ¬ Matching (without R a.1 b.1) U V := by
  rw [matching_iff_allowed_nonempty, matching_iff_allowed_nonempty, allowed_without]
  constructor
  · rintro ⟨hne, hall⟩
    exact ⟨hne, fun ⟨e, he, hab⟩ => hab (hall e he)⟩
  · rintro ⟨hne, hnone⟩
    exact ⟨hne, fun e he => by_contra fun hab => hnone ⟨e, he, hab⟩⟩

/-! ## A further law on whole matchings -/

/-- **A further law breaks the remainder test.**  Two sources, two targets, every pair allowed, and the
one admitted matching is the identity (read on two points as the even permutations; no statement here
mentions sign).  The pair `true ↦ false`
passes the remainder test and is not possible; the pair `true ↦ true` is necessary under the law and is not
necessary among all allowed matchings. -/
theorem remainder_test_fails_under_a_law :
    let R : Bool → Bool → Prop := fun _ _ => True
    let Γ : Set ((Set.univ : Set Bool) ≃ (Set.univ : Set Bool)) := {Equiv.refl _}
    Γ ⊆ Allowed R Set.univ Set.univ ∧
      (R true false ∧ Matching R (Set.univ \ {true}) (Set.univ \ {false})) ∧
      ¬ Possible Γ ⟨true, trivial⟩ ⟨false, trivial⟩ ∧
      Necessary Γ ⟨true, trivial⟩ ⟨true, trivial⟩ ∧
      ¬ Necessary (Allowed R Set.univ Set.univ) ⟨true, trivial⟩ ⟨true, trivial⟩ := by
  intro R Γ
  have swap : Possible (Allowed R Set.univ Set.univ) ⟨true, trivial⟩ ⟨false, trivial⟩ :=
    ⟨⟨fun x => ⟨!x.1, trivial⟩, fun x => ⟨!x.1, trivial⟩, fun x => by apply Subtype.ext; simp,
        fun x => by apply Subtype.ext; simp⟩, fun _ => trivial, rfl⟩
  refine ⟨fun _ _ _ => trivial, (possible_iff_remainder _ _).1 swap, ?_, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨e, he, hab⟩
    rw [Set.mem_singleton_iff.1 he] at hab
    exact absurd (congrArg Subtype.val hab) (by decide)
  · intro e he
    rw [Set.mem_singleton_iff.1 he]; rfl
  · rintro ⟨-, hall⟩
    obtain ⟨e, he, hab⟩ := swap
    have := (hall e he).symm.trans hab
    exact absurd (congrArg Subtype.val this) (by decide)

/-- **A possible pair need not be necessary.**  Two sources, two targets, every pair allowed: the identity
uses `true ↦ true` and the exchange does not. -/
theorem possible_not_necessary :
    let R : Bool → Bool → Prop := fun _ _ => True
    Possible (Allowed R Set.univ Set.univ) ⟨true, trivial⟩ ⟨true, trivial⟩ ∧
      ¬ Necessary (Allowed R Set.univ Set.univ) ⟨true, trivial⟩ ⟨true, trivial⟩ :=
  ⟨⟨Equiv.refl _, fun _ => trivial, rfl⟩, remainder_test_fails_under_a_law.2.2.2.2⟩

/-- **An allowed pair need not be possible.**  Two sources and
two targets, every pair allowed except `true ↦ true`.  The pair `false ↦ false` is allowed, and a whole
matching that used it would have to send `true` to `true`; so it is not possible, and the pair
`false ↦ true` is necessary. -/
theorem allowed_not_possible :
    let R : Bool → Bool → Prop := fun a b => ¬ (a = true ∧ b = true)
    R false false ∧ ¬ Possible (Allowed R Set.univ Set.univ) ⟨false, trivial⟩ ⟨false, trivial⟩ ∧
      Necessary (Allowed R Set.univ Set.univ) ⟨false, trivial⟩ ⟨true, trivial⟩ := by
  intro R
  have key : ∀ e ∈ Allowed R Set.univ Set.univ, e ⟨false, trivial⟩ = ⟨true, trivial⟩ := by
    intro e he
    by_contra h
    have h0 : (e ⟨false, trivial⟩).1 = false := by
      cases hv : (e ⟨false, trivial⟩).1 with
      | false => rfl
      | true => exact absurd (Subtype.ext hv) h
    have h1 : (e ⟨true, trivial⟩).1 = true := by
      cases hv : (e ⟨true, trivial⟩).1 with
      | true => rfl
      | false =>
        have hh : e ⟨true, trivial⟩ = e ⟨false, trivial⟩ := Subtype.ext (hv.trans h0.symm)
        exact absurd (congrArg Subtype.val (e.injective hh)) (by decide)
    exact he ⟨true, trivial⟩ ⟨rfl, h1⟩
  refine ⟨fun h => absurd h.1 (by decide), ?_, ⟨⟨fun x => ⟨!x.1, trivial⟩, fun x => ⟨!x.1, trivial⟩,
    fun x => by apply Subtype.ext; simp, fun x => by apply Subtype.ext; simp⟩, ?_⟩, key⟩
  · rintro ⟨e, he, hab⟩
    exact absurd (congrArg Subtype.val ((key e he).symm.trans hab)) (by decide)
  · rintro a ⟨h1, h2⟩
    have h2' : (!a.1) = true := h2
    rw [h1] at h2'
    exact absurd h2' (by decide)

end Corpus.Matching
