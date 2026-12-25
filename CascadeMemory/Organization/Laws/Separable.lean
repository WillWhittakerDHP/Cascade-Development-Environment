import Organization.Laws
import Organization.IntegratedLaws

/-!
# Which laws are allowability constraints

`Organization.Laws.Pointwise L` says that `L` is "every bearer's signature lies in one allowed set".  `Separable L` lets
the allowed set depend on the bearer.

* `pointwise_iff_recombination`: a law is pointwise iff it is closed under recombination of realized signatures, where
  any bearer may take any signature that some model realizes at any bearer.
* `pointwise_separable`, `separable_iff_mixing`: a pointwise law is separable, and a law is separable iff it is closed
  under bearerwise mixing, where a bearer may take any signature that some model realizes at that bearer.
* `interiorLaw_separable`, `perspLaw_separable`, `perspLaw_not_pointwise`: the interior law and the law about the one
  portion `0` are separable and neither is pointwise (for the first,
  `Organization.IntegratedLaws.interiorLaw_not_pointwise`).
* `pointwise_of_unique`: with a single bearer every law is pointwise.
* `separable_classLaw_iff`: a law that says only which sets of bearers may be the members of one class is separable iff
  the sets it allows form an interval `Set.Icc F G`.  So with two distinct bearers, neither the law that some bearer is
  in a class nor the law that at most one is, is separable (`exLaw_not_separable_general`,
  `atMostOneLaw_not_separable`).
* `sigC_image_eq_pi_iff`: a law is given by the allowed sets `A b` iff its models, read through the bijection
  `c ↦ (b ↦ sig c b)`, are the product `Set.univ.pi A`.  A list of separable laws with named data is separable, so its
  admissible family is a product over bearers (`adm_separable`, `adm_image_eq_pi`).
-/

namespace Cascade.Organization.SeparableLaws
open Organization.Laws _root_.Organization.Perspectives

variable {β P C : Type}

/-- The signature of bearer `b` under `c` (perspective-independent classes). -/
abbrev sigC (c : Classif β P C) (b : β) : P → Set C := sig (Cl := fun _ => C) c b

/-- A law is **separable** when it says that each bearer's signature lies in that bearer's own
allowed set. -/
def Separable (L : Organization.Laws.Law β P C) : Prop :=
  ∃ A : β → Set (P → Set C), ∀ c, L c ↔ ∀ b, sigC c b ∈ A b

theorem pointwise_iff_recombination (L : Organization.Laws.Law β P C) :
    Pointwise L ↔
      ∀ c, (∀ b, ∃ c' b', L c' ∧ sigC c' b' = sigC c b) → L c := by
  constructor
  · rintro ⟨A, hA⟩ c h
    refine (hA c).2 fun b => ?_
    obtain ⟨c', b', hL, he⟩ := h b
    show sigC c b ∈ A
    rw [← he]; exact (hA c').1 hL b'
  · intro h
    refine ⟨{s | ∃ c' b', L c' ∧ sigC c' b' = s}, fun c => ⟨fun hL b => ⟨c, b, hL, rfl⟩, h c⟩⟩

theorem pointwise_separable {L : Organization.Laws.Law β P C} (h : Pointwise L) : Separable L := by
  obtain ⟨A, hA⟩ := h
  exact ⟨fun _ => A, hA⟩

theorem separable_iff_mixing (L : Organization.Laws.Law β P C) :
    Separable L ↔ ∀ c, (∀ b, ∃ c', L c' ∧ sigC c' b = sigC c b) → L c := by
  constructor
  · rintro ⟨A, hA⟩ c h
    refine (hA c).2 fun b => ?_
    obtain ⟨c', hL, he⟩ := h b
    rw [← he]; exact (hA c').1 hL b
  · intro h
    exact ⟨fun b => {s | ∃ c', L c' ∧ sigC c' b = s},
      fun c => ⟨fun hL b => ⟨c, hL, rfl⟩, h c⟩⟩

/-! ## The laws of `Organization.IntegratedLaws` -/

section IntegratedLaws
open Organization.IntegratedLaws Organization.Integrated

theorem interiorLaw_separable : Separable (β := ℕ) interiorLaw :=
  ⟨fun b => {s | ¬ Named b → Sum.inl AClass.liner ∈ s false}, fun _ => Iff.rfl⟩

theorem perspLaw_separable : Separable (β := ℕ) perspLaw := by
  refine ⟨fun b => {s | b = 0 → Sum.inr () ∉ s true}, fun c => ⟨fun h b hb => ?_, fun h => h 0 rfl⟩⟩
  subst hb; exact h

theorem perspLaw_not_pointwise : ¬ Pointwise (β := ℕ) perspLaw := by
  intro hP
  let c₁ : Classif ℕ Bool ICl := fun p x k => p = true ∧ x = 1 ∧ k = Sum.inr ()
  let c₂ : Classif ℕ Bool ICl := fun p x k => p = true ∧ x = 0 ∧ k = Sum.inr ()
  have h₁ : perspLaw c₁ := by simp [perspLaw, c₁]
  have h₂ : perspLaw c₂ := by
    refine (pointwise_iff_recombination _).1 hP c₂ fun b => ?_
    by_cases hb : b = 0
    · subst hb
      exact ⟨c₁, 1, h₁, by funext p; ext k; simp [sig, c₁, c₂]⟩
    · exact ⟨c₁, 2, h₁, by funext p; ext k; simp [sig, c₁, c₂, hb]⟩
  simp [perspLaw, c₂] at h₂

end IntegratedLaws

/-! ## Laws on which bearers are in one class -/

theorem separable_classLaw_iff (p : P) (x : C) (𝒮 : Set (Set β)) :
    Separable (fun c : Classif β P C => {b | c p b x} ∈ 𝒮) ↔ ∃ F G, 𝒮 = Set.Icc F G := by
  constructor
  · intro h
    refine ⟨⋂₀ 𝒮, ⋃₀ 𝒮, Set.Subset.antisymm (fun S hS => ⟨Set.sInter_subset_of_mem hS, Set.subset_sUnion_of_mem hS⟩)
      fun S hS => ?_⟩
    have := (separable_iff_mixing _).1 h (fun _ b _ => b ∈ S) fun b => ?_
    · exact this
    by_cases hb : b ∈ S
    · obtain ⟨T, hT, hbT⟩ := hS.2 hb
      exact ⟨fun _ b _ => b ∈ T, hT, by funext q; ext y; simp [sig, hb, hbT]⟩
    · obtain ⟨T, hT, hbT⟩ : ∃ T ∈ 𝒮, b ∉ T := by simpa using fun h => hb (hS.1 h)
      exact ⟨fun _ b _ => b ∈ T, hT, by funext q; ext y; simp [sig, hb, hbT]⟩
  · rintro ⟨F, G, rfl⟩
    exact ⟨fun b => {s | (b ∈ F → x ∈ s p) ∧ (x ∈ s p → b ∈ G)}, fun c =>
      ⟨fun h b => ⟨fun hb => h.1 hb, fun hb => h.2 hb⟩, fun h => ⟨fun b => (h b).1, fun b => (h b).2⟩⟩⟩

theorem exLaw_not_separable_general {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    ¬ Separable (ExLaw (β := β) p x) := fun h => by
  obtain ⟨F, G, e⟩ := (separable_classLaw_iff p x {S | S.Nonempty}).1 h
  have h1 := e.subset (Set.singleton_nonempty b₁); have h2 := e.subset (Set.singleton_nonempty b₂)
  exact Set.not_nonempty_empty (e.superset ⟨fun b hb => hne ((h1.1 hb).symm.trans (h2.1 hb)), Set.empty_subset _⟩)

/-- An at-most-one law: at most one bearer is in class `x` of perspective `p`.  It is universal (a
`∀`-statement over bearers). -/
def AtMostOneLaw (p : P) (x : C) : Organization.Laws.Law β P C := fun c => ∀ b b', c p b x → c p b' x → b = b'

theorem atMostOneLaw_not_separable {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    ¬ Separable (AtMostOneLaw (β := β) p x) := fun h => by
  obtain ⟨F, G, e⟩ := (separable_classLaw_iff p x {S | ∀ b b', b ∈ S → b' ∈ S → b = b'}).1 h
  have s (a : β) : {a} ∈ Set.Icc F G := e.subset fun _ _ h h' => h.trans h'.symm
  have : ({b₁, b₂} : Set β) ∈ Set.Icc F G := ⟨(s b₁).1.trans (by simp), Set.union_subset (s b₁).2 (s b₂).2⟩
  exact hne (e.superset this _ _ (.inl rfl) (.inr rfl))

/-! ## Separable laws make the admissible family a product over bearers -/

/-- The inverse of `sigC`, which is a bijection between classifications and families of bearer
signatures. -/
def ofSigs (f : β → P → Set C) : Classif β P C := fun p b x => x ∈ f b p

theorem sigC_ofSigs (f : β → P → Set C) : sigC (ofSigs f) = f := rfl
theorem ofSigs_sigC (c : Classif β P C) : ofSigs (sigC c) = c := rfl

theorem sigC_image_eq_pi_iff {L : Organization.Laws.Law β P C} {A : β → Set (P → Set C)} :
    sigC '' {c | L c} = Set.univ.pi A ↔ ∀ c, L c ↔ ∀ b, sigC c b ∈ A b := by
  have key (f : β → P → Set C) : f ∈ sigC '' {c | L c} ↔ L (ofSigs f) :=
    ⟨by rintro ⟨c, hc, rfl⟩; exact hc, fun h => ⟨_, h, rfl⟩⟩
  simp only [Set.ext_iff, key, Set.mem_univ_pi]
  exact ⟨fun h c => h (sigC c), fun h f => h (ofSigs f)⟩

theorem pointwise_of_unique [Unique β] (L : Organization.Laws.Law β P C) : Pointwise L :=
  (pointwise_iff_recombination L).2 fun c h => by
    obtain ⟨c', b', hc', e⟩ := h default
    have : c' = c := congrArg ofSigs (funext fun b => by
      rw [Unique.eq_default b, ← e, Unique.eq_default b'] : sigC c' = sigC c)
    exact this ▸ hc'

theorem separable_iInter {ι : Type} (L : ι → Organization.Laws.Law β P C) (h : ∀ i, Separable (L i)) :
    Separable (fun c => ∀ i, L i c) := by
  choose A hA using h
  refine ⟨fun b => {s | ∀ i, s ∈ A i b}, fun c => ?_⟩
  simp only [hA, Set.mem_setOf_eq]
  exact forall_comm

theorem agrees_separable (named : Set β) (c₀ : Classif β P C) :
    Separable (Agrees named c₀) := by
  refine ⟨fun b => {s | b ∈ named → s = sigC c₀ b}, fun c => ⟨fun h b hb => ?_, fun h p b hb x => ?_⟩⟩
  · funext p; ext x; exact h p b hb x
  · have := congrFun (h b hb) p
    exact Set.ext_iff.1 this x

theorem adm_separable (named : Set β) (c₀ : Classif β P C) (Ls : List (Organization.Laws.Law β P C))
    (h : ∀ L ∈ Ls, Separable L) : Separable (fun c => c ∈ Adm named c₀ Ls) := by
  obtain ⟨A₀, hA₀⟩ := agrees_separable named c₀
  obtain ⟨A₁, hA₁⟩ := separable_iInter (fun L : {L // L ∈ Ls} => L.1) (fun L => h L.1 L.2)
  refine ⟨fun b => A₀ b ∩ A₁ b, fun c => ?_⟩
  simp only [Adm, Set.mem_setOf_eq, Set.mem_inter_iff, hA₀]
  constructor
  · rintro ⟨ha, hl⟩ b; exact ⟨ha b, (hA₁ c).1 (fun L => hl L.1 L.2) b⟩
  · intro hb
    exact ⟨fun b => (hb b).1, fun L hL => (hA₁ c).2 (fun b => (hb b).2) ⟨L, hL⟩⟩

theorem adm_image_eq_pi (named : Set β) (c₀ : Classif β P C) (Ls : List (Organization.Laws.Law β P C))
    (h : ∀ L ∈ Ls, Separable L) :
    ∃ A : β → Set (P → Set C), sigC '' Adm named c₀ Ls = Set.univ.pi A :=
  (adm_separable named c₀ Ls h).imp fun _ => sigC_image_eq_pi_iff.2

end Cascade.Organization.SeparableLaws
