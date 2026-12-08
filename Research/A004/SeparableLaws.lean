import Organization.Laws
import Organization.IntegratedLaws

/-!
# Which laws are allowability constraints (A004, part B)

In `Organization.Laws` terms.  `Organization.Laws.Pointwise L` says `L` is "every bearer's signature
lies in one allowed set".  `Separable L` lets the allowed set depend on the bearer.

* `pointwise_iff_recombination` (B1): pointwise iff closed under recombination of realized
  signatures (any bearer may take any signature some model of `L` realizes at any bearer).
* `pointwise_separable`, `separable_iff_mixing` (B2): pointwise ⇒ separable; separable iff closed
  under bearerwise mixing (bearer `b` may take any signature some model realizes **at `b`**).
* `interiorLaw_separable`, `perspLaw_separable`, `perspLaw_not_pointwise` (B3).
* `exLaw_not_separable`, `atMostOneLaw_not_separable` (B4).
* `sigMap_image_eq_pi`, `adm_separable`, `adm_image_eq_pi` (B5): a separable law's models are,
  read through the bijection `c ↦ (b ↦ sig c b)`, exactly the product `Set.univ.pi A`; a list of
  separable laws with named data is separable, so its admissible family is a product over bearers.
-/

namespace Organization.SeparableLaws
open Organization.Laws Organization.Perspectives

variable {β P C : Type}

/-- The signature of bearer `b` under `c` (perspective-independent classes). -/
abbrev sigC (c : Classif β P C) (b : β) : P → Set C := sig (Cl := fun _ => C) c b

/-- A law is **separable** when it says that each bearer's signature lies in that bearer's own
allowed set. -/
def Separable (L : Law β P C) : Prop :=
  ∃ A : β → Set (P → Set C), ∀ c, L c ↔ ∀ b, sigC c b ∈ A b

/-- **B1.** Pointwise iff closed under recombination of realized signatures. -/
theorem pointwise_iff_recombination (L : Law β P C) :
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

/-- **B2.** Pointwise laws are separable. -/
theorem pointwise_separable {L : Law β P C} (h : Pointwise L) : Separable L := by
  obtain ⟨A, hA⟩ := h
  exact ⟨fun _ => A, hA⟩

/-- **B2.** Separable iff closed under bearerwise mixing. -/
theorem separable_iff_mixing (L : Law β P C) :
    Separable L ↔ ∀ c, (∀ b, ∃ c', L c' ∧ sigC c' b = sigC c b) → L c := by
  constructor
  · rintro ⟨A, hA⟩ c h
    refine (hA c).2 fun b => ?_
    obtain ⟨c', hL, he⟩ := h b
    rw [← he]; exact (hA c').1 hL b
  · intro h
    exact ⟨fun b => {s | ∃ c', L c' ∧ sigC c' b = s},
      fun c => ⟨fun hL b => ⟨c, hL, rfl⟩, h c⟩⟩

/-! ## B3: the integrated case's laws -/

section B3
open Organization.IntegratedLaws Organization.Integrated

/-- **The interior law is separable**: named portions may have any signature, anonymous ones must
have the liner class. -/
theorem interiorLaw_separable : Separable (β := ℕ) interiorLaw :=
  ⟨fun b => {s | ¬ Named b → Sum.inl AClass.liner ∈ s false}, fun _ => Iff.rfl⟩

/-- **The law about `p₁` is separable**: only bearer `0` is constrained. -/
theorem perspLaw_separable : Separable (β := ℕ) perspLaw := by
  refine ⟨fun b => {s | b = 0 → Sum.inr () ∉ s true}, fun c => ⟨fun h b hb => ?_, fun h => h 0 rfl⟩⟩
  subst hb; exact h

/-- **The law about `p₁` is not pointwise**: the signature it forbids at `p₁` is allowed at `p₂`. -/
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

/-- Interior law: separable but not pointwise (released `interiorLaw_not_pointwise`). -/
theorem interiorLaw_separable_not_pointwise :
    Separable (β := ℕ) interiorLaw ∧ ¬ Pointwise (β := ℕ) interiorLaw :=
  ⟨interiorLaw_separable, interiorLaw_not_pointwise⟩

end B3

/-! ## B4: laws that are not separable -/

/-- **The existential law is not separable** (two bearers, one perspective, one class). -/
theorem exLaw_not_separable : ¬ Separable (ExLaw (β := Bool) (P := Unit) (C := Unit) () ()) := by
  intro hS
  let onlyT : Classif Bool Unit Unit := fun _ b _ => b = true
  let onlyF : Classif Bool Unit Unit := fun _ b _ => b = false
  let none' : Classif Bool Unit Unit := fun _ _ _ => False
  have h := (separable_iff_mixing _).1 hS none' fun b => by
    cases b
    · exact ⟨onlyT, ⟨true, rfl⟩, by funext p; ext x; simp [sig, onlyT, none']⟩
    · exact ⟨onlyF, ⟨false, rfl⟩, by funext p; ext x; simp [sig, onlyF, none']⟩
  obtain ⟨b, hb⟩ := h
  exact hb

/-- **The existential law is not separable on any bearer type with two distinct bearers** (any
`P`, `C`).  Generalization due to critic-1 (`Critic.exLaw_not_separable_general`). -/
theorem exLaw_not_separable_general {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    ¬ Separable (ExLaw (β := β) p x) := by
  classical
  intro hS
  let c₁ : Classif β P C := fun q b y => q = p ∧ b = b₁ ∧ y = x
  let c₂ : Classif β P C := fun q b y => q = p ∧ b = b₂ ∧ y = x
  let none' : Classif β P C := fun _ _ _ => False
  have h := (separable_iff_mixing _).1 hS none' fun b => by
    by_cases hb : b = b₁
    · subst hb
      refine ⟨c₂, ⟨b₂, rfl, rfl, rfl⟩, ?_⟩
      funext q; ext y; simp [sigC, sig, c₂, none', hne]
    · refine ⟨c₁, ⟨b₁, rfl, rfl, rfl⟩, ?_⟩
      funext q; ext y; simp [sigC, sig, c₁, none', hb]
  obtain ⟨b, hb⟩ := h
  exact hb

/-- An at-most-one law: at most one bearer is in class `x` of perspective `p`.  It is universal (a
`∀`-statement over bearers). -/
def AtMostOneLaw (p : P) (x : C) : Law β P C := fun c => ∀ b b', c p b x → c p b' x → b = b'

/-- **The at-most-one law is not separable** on any bearer type with two distinct bearers. -/
theorem atMostOneLaw_not_separable {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    ¬ Separable (AtMostOneLaw (β := β) p x) := by
  classical
  intro hS
  let c₁ : Classif β P C := fun q b y => q = p ∧ b = b₁ ∧ y = x
  let c₂ : Classif β P C := fun q b y => q = p ∧ b = b₂ ∧ y = x
  let c : Classif β P C := fun q b y => q = p ∧ (b = b₁ ∨ b = b₂) ∧ y = x
  have h₁ : AtMostOneLaw p x c₁ := by
    rintro b b' ⟨-, rfl, -⟩ ⟨-, rfl, -⟩; rfl
  have h₂ : AtMostOneLaw p x c₂ := by
    rintro b b' ⟨-, rfl, -⟩ ⟨-, rfl, -⟩; rfl
  have h := (separable_iff_mixing _).1 hS c fun b => by
    by_cases hb : b = b₁
    · subst hb; exact ⟨c₁, h₁, by funext q; ext y; simp [sig, c₁, c]⟩
    · refine ⟨c₂, h₂, ?_⟩
      funext q; ext y; simp [sig, c₂, c, hb]
  exact hne (h b₁ b₂ ⟨rfl, Or.inl rfl, rfl⟩ ⟨rfl, Or.inr rfl, rfl⟩)

/-! ## B5: separable laws make the admissible family a product over bearers -/

/-- The bijection between classifications and families of bearer signatures. -/
def sigMap (c : Classif β P C) : β → P → Set C := fun b => sigC c b

/-- Its inverse. -/
def ofSigs (f : β → P → Set C) : Classif β P C := fun p b x => x ∈ f b p

theorem sigMap_ofSigs (f : β → P → Set C) : sigMap (ofSigs f) = f := rfl
theorem ofSigs_sigMap (c : Classif β P C) : ofSigs (sigMap c) = c := rfl

/-- **B5.** A separable law's models, read as families of bearer signatures, are exactly the
product of the per-bearer allowed sets. -/
theorem sigMap_image_eq_pi {L : Law β P C} {A : β → Set (P → Set C)}
    (hA : ∀ c, L c ↔ ∀ b, sigC c b ∈ A b) :
    sigMap '' {c | L c} = Set.univ.pi A := by
  ext f
  simp only [Set.mem_image, Set.mem_univ_pi]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact (hA c).1 hc
  · intro hf; exact ⟨ofSigs f, (hA _).2 hf, rfl⟩

/-- Separable laws are closed under arbitrary conjunction. -/
theorem separable_iInter {ι : Type} (L : ι → Law β P C) (h : ∀ i, Separable (L i)) :
    Separable (fun c => ∀ i, L i c) := by
  choose A hA using h
  refine ⟨fun b => {s | ∀ i, s ∈ A i b}, fun c => ?_⟩
  simp only [hA, Set.mem_setOf_eq]
  exact forall_comm

/-- Agreement with named data is separable (named bearers have their supplied signature). -/
theorem agrees_separable (named : Set β) (c₀ : Classif β P C) :
    Separable (Agrees named c₀) := by
  refine ⟨fun b => {s | b ∈ named → s = sigC c₀ b}, fun c => ⟨fun h b hb => ?_, fun h p b hb x => ?_⟩⟩
  · funext p; ext x; exact h p b hb x
  · have := congrFun (h b hb) p
    exact Set.ext_iff.1 this x

/-- **B5.** If every supplied law is separable, so is membership in `Adm named c₀ Ls`. -/
theorem adm_separable (named : Set β) (c₀ : Classif β P C) (Ls : List (Law β P C))
    (h : ∀ L ∈ Ls, Separable L) : Separable (fun c => c ∈ Adm named c₀ Ls) := by
  obtain ⟨A₀, hA₀⟩ := agrees_separable named c₀
  obtain ⟨A₁, hA₁⟩ := separable_iInter (fun L : {L // L ∈ Ls} => L.1) (fun L => h L.1 L.2)
  refine ⟨fun b => A₀ b ∩ A₁ b, fun c => ?_⟩
  simp only [Adm, Set.mem_setOf_eq, Set.mem_inter_iff, hA₀]
  constructor
  · rintro ⟨ha, hl⟩ b; exact ⟨ha b, (hA₁ c).1 (fun L => hl L.1 L.2) b⟩
  · intro hb
    exact ⟨fun b => (hb b).1, fun L hL => (hA₁ c).2 (fun b => (hb b).2) ⟨L, hL⟩⟩

/-- **B5, the admissible family as a product**: under separable laws there are per-bearer allowed
sets whose product is the admissible family (read through `sigMap`). -/
theorem adm_image_eq_pi (named : Set β) (c₀ : Classif β P C) (Ls : List (Law β P C))
    (h : ∀ L ∈ Ls, Separable L) :
    ∃ A : β → Set (P → Set C), sigMap '' Adm named c₀ Ls = Set.univ.pi A := by
  obtain ⟨A, hA⟩ := adm_separable named c₀ Ls h
  exact ⟨A, sigMap_image_eq_pi (L := fun c => c ∈ Adm named c₀ Ls) hA⟩

/-- The product form is also sufficient: a law whose models are a product of per-bearer sets is
separable. -/
theorem separable_of_image_eq_pi {L : Law β P C} {A : β → Set (P → Set C)}
    (h : sigMap '' {c | L c} = Set.univ.pi A) : Separable L := by
  refine ⟨A, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have : sigMap c ∈ Set.univ.pi A := h ▸ ⟨c, hc, rfl⟩
    exact fun b => this b (Set.mem_univ b)
  · have : sigMap c ∈ sigMap '' {c | L c} := h ▸ fun b _ => hc b
    obtain ⟨c', hc', he⟩ := this
    rw [← ofSigs_sigMap c, ← he, ofSigs_sigMap]; exact hc'

end Organization.SeparableLaws
