import Mathlib

/-!
# Coherent identification of unnamed constituents across descriptions

Formalization of research card `z8n3g9r2` (commission B021).

* `V` : tokens (constituents across all descriptions).
* `E` : pairs that must receive equal identifiers.
* `D` : pairs that must receive distinct identifiers.

Main results:
* `exists_ident_iff` : identifiers exist iff no `D`-pair lies in one `EqvGen E` class.
* `identEquiv`, `identEquivColoring` : identifier assignments are exactly proper colourings
  of the conflict relation pushed forward to `Quot (EqvGen E)`.
* `Network.exists_ident_iff_holonomy` : for a network of bijective correspondences,
  identifiers exist iff every closed walk has identity holonomy.
* `Choices.determinate_iff` and the triangle examples.
* `Grain.injective_of_isIdent` : many-to-one grain maps admit no identifiers.
-/

universe u v w

namespace CoherentIdentification

open Relation

section General

variable {V : Type u}

/-- `f` is an identifier assignment for equality constraints `E` and distinctness
constraints `D`. -/
def IsIdent {I : Sort v} (E D : V → V → Prop) (f : V → I) : Prop :=
  (∀ a b, E a b → f a = f b) ∧ (∀ a b, D a b → f a ≠ f b)

/-- Respecting `E` propagates along chains: `f` is constant on `EqvGen E`-classes. -/
theorem eq_of_eqvGen {I : Sort v} {E : V → V → Prop} {f : V → I}
    (h : ∀ a b, E a b → f a = f b) {a b : V} (hab : EqvGen E a b) : f a = f b := by
  induction hab with
  | rel x y h' => exact h x y h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem quotMk_eq_iff {E : V → V → Prop} {a b : V} :
    (Quot.mk (EqvGen E) a = Quot.mk (EqvGen E) b) ↔ EqvGen E a b :=
  ⟨fun h => (EqvGen.is_equivalence E).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

/-- Necessity, in any universe of identifiers. -/
theorem not_eqvGen_of_isIdent {I : Sort v} {E D : V → V → Prop} {f : V → I}
    (hf : IsIdent E D f) : ∀ a b, D a b → ¬ EqvGen E a b :=
  fun a b hD hE => hf.2 a b hD (eq_of_eqvGen hf.1 hE)

/-- The quotient map is an identifier assignment exactly when no forbidden pair is
collapsed. -/
theorem isIdent_quotMk_iff (E D : V → V → Prop) :
    IsIdent E D (Quot.mk (EqvGen E)) ↔ ∀ a b, D a b → ¬ EqvGen E a b := by
  refine ⟨not_eqvGen_of_isIdent, fun h => ⟨fun a b hab => Quot.sound (EqvGen.rel a b hab),
    fun a b hab heq => h a b hab (quotMk_eq_iff.mp heq)⟩⟩

/-- **Target 1.** Identifiers exist iff forced equality never collapses a forbidden pair. -/
theorem exists_ident_iff (E D : V → V → Prop) :
    (∃ (I : Type u) (f : V → I), IsIdent E D f) ↔ ∀ a b, D a b → ¬ EqvGen E a b :=
  ⟨fun ⟨_, _, hf⟩ => not_eqvGen_of_isIdent hf,
    fun h => ⟨_, _, (isIdent_quotMk_iff E D).2 h⟩⟩

/-- Under the criterion, two tokens receive equal identifiers under *every* assignment iff
they are `EqvGen E`-related. -/
theorem forall_ident_eq_iff {E D : V → V → Prop} (hc : ∀ a b, D a b → ¬ EqvGen E a b)
    (a b : V) :
    (∀ (I : Type u) (f : V → I), IsIdent E D f → f a = f b) ↔ EqvGen E a b :=
  ⟨fun h => quotMk_eq_iff.mp (h _ _ ((isIdent_quotMk_iff E D).2 hc)),
    fun h _ _ hf => eq_of_eqvGen hf.1 h⟩

/-- **Target 2 (factorization).** A map respects `E` iff it factors through the quotient. -/
theorem respects_iff_factors {I : Sort v} (E : V → V → Prop) (f : V → I) :
    (∀ a b, E a b → f a = f b) ↔ ∃ g : Quot (EqvGen E) → I, f = g ∘ Quot.mk _ := by
  constructor
  · intro h
    exact ⟨Quot.lift f (fun a b hab => eq_of_eqvGen h hab), rfl⟩
  · rintro ⟨g, rfl⟩ a b hab
    exact congrArg g (Quot.sound (EqvGen.rel a b hab))

/-- The conflict relation pushed forward to the quotient by `EqvGen E`. -/
def QConflict (E D : V → V → Prop) (p q : Quot (EqvGen E)) : Prop :=
  ∃ a b, D a b ∧ Quot.mk _ a = p ∧ Quot.mk _ b = q

/-- A map on the quotient is a proper colouring of the pushed-forward conflict relation. -/
def IsProper {E D : V → V → Prop} {I : Sort v} (g : Quot (EqvGen E) → I) : Prop :=
  ∀ p q, QConflict E D p q → g p ≠ g q

/-- **Target 2 (correspondence).** Identifier assignments with values in `I` are exactly
proper colourings of the quotient conflict relation, via `g ↦ g ∘ Quot.mk`. -/
def identEquiv (E D : V → V → Prop) (I : Type v) :
    {f : V → I // IsIdent E D f} ≃ {g : Quot (EqvGen E) → I // IsProper (D := D) g} where
  toFun f := ⟨Quot.lift f.1 (fun _ _ hab => eq_of_eqvGen f.2.1 hab), by
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    exact f.2.2 a b hab⟩
  invFun g := ⟨g.1 ∘ Quot.mk _, fun a b hab => congrArg g.1 (Quot.sound (EqvGen.rel a b hab)),
    fun a b hab => g.2 _ _ ⟨a, b, hab, rfl, rfl⟩⟩
  left_inv f := rfl
  right_inv g := by
    apply Subtype.ext
    funext q
    induction q using Quot.ind
    rfl

@[simp] theorem identEquiv_symm_apply (E D : V → V → Prop) (I : Type v) (g) (a : V) :
    ((identEquiv E D I).symm g).1 a = g.1 (Quot.mk _ a) := rfl

/-- The pushed-forward conflict relation is loop-free iff the existence criterion holds. -/
theorem loopFree_iff (E D : V → V → Prop) :
    (∀ p, ¬ QConflict E D p p) ↔ ∀ a b, D a b → ¬ EqvGen E a b := by
  constructor
  · intro h a b hab hE
    exact h _ ⟨a, b, hab, rfl, (quotMk_eq_iff.mpr hE).symm⟩
  · rintro h _ ⟨a, b, hab, rfl, hb⟩
    exact h a b hab (quotMk_eq_iff.mp hb.symm)

/-- The quotient conflict graph (loops discarded, symmetrized). -/
def conflictGraph (E D : V → V → Prop) : SimpleGraph (Quot (EqvGen E)) :=
  SimpleGraph.fromRel (QConflict E D)

/-- When the criterion holds, identifier assignments in `I` are exactly the `I`-colourings
of the quotient conflict graph. -/
def identEquivColoring {E D : V → V → Prop} (hc : ∀ a b, D a b → ¬ EqvGen E a b)
    (I : Type v) : {f : V → I // IsIdent E D f} ≃ (conflictGraph E D).Coloring I :=
  (identEquiv E D I).trans
    { toFun := fun g => SimpleGraph.Coloring.mk g.1 (by
        rintro p q ⟨-, h | h⟩
        · exact g.2 p q h
        · exact (g.2 q p h).symm)
      invFun := fun C => ⟨C, fun p q hpq => by
        by_cases hpq' : p = q
        · subst hpq'
          exact absurd hpq ((loopFree_iff E D).2 hc p)
        · exact C.valid ⟨hpq', Or.inl hpq⟩⟩
      left_inv := fun g => rfl
      right_inv := fun C => rfl }

/-- Identifiers with `n` values exist iff the quotient conflict graph is `n`-colourable. -/
theorem exists_fin_ident_iff_colorable {E D : V → V → Prop}
    (hc : ∀ a b, D a b → ¬ EqvGen E a b) (n : ℕ) :
    (∃ f : V → Fin n, IsIdent E D f) ↔ (conflictGraph E D).Colorable n :=
  ⟨fun ⟨f, hf⟩ => ⟨identEquivColoring hc (Fin n) ⟨f, hf⟩⟩,
    fun ⟨C⟩ => ⟨_, ((identEquivColoring hc (Fin n)).symm C).2⟩⟩

/-- The minimum number of identifiers is the chromatic number of the quotient conflict
graph. -/
theorem chromaticNumber_eq {E D : V → V → Prop} (hc : ∀ a b, D a b → ¬ EqvGen E a b) :
    (conflictGraph E D).chromaticNumber =
      ⨅ (n : ℕ) (_ : ∃ f : V → Fin n, IsIdent E D f), (n : ℕ∞) := by
  simp only [exists_fin_ident_iff_colorable hc]
  rfl

end General

/-! ## Networks of correspondences -/

namespace Network

variable {ι : Type u} {X : ι → Type u} {Ed : Type w}

/-- Equality constraints from a family of edge maps (bijective or not):
`⟨src e, x⟩ ~ ⟨tgt e, φ e x⟩`. -/
def EdgeE (src tgt : Ed → ι) (φ : ∀ e, X (src e) → X (tgt e)) (a b : Σ i, X i) : Prop :=
  ∃ e x, a = ⟨src e, x⟩ ∧ b = ⟨tgt e, φ e x⟩

/-- Equality constraints from a network of bijections: the special case of `EdgeE`. -/
def NetE (src tgt : Ed → ι) (σ : ∀ e, X (src e) ≃ X (tgt e)) : (Σ i, X i) → (Σ i, X i) → Prop :=
  EdgeE src tgt (fun e => σ e)

/-- Distinctness constraints: distinct constituents of one description. -/
def WithinD (a b : Σ i, X i) : Prop := a.1 = b.1 ∧ a ≠ b

/-- Walks in the correspondence graph, each step traversing an edge forwards or
backwards. -/
inductive Walk (src tgt : Ed → ι) : ι → ι → Type (max u w)
  | nil (i : ι) : Walk src tgt i i
  | fwd (e : Ed) {k : ι} : Walk src tgt (tgt e) k → Walk src tgt (src e) k
  | bwd (e : Ed) {k : ι} : Walk src tgt (src e) k → Walk src tgt (tgt e) k

namespace Walk

variable {src tgt : Ed → ι}

/-- Composite of the correspondences along a walk. For a closed walk this is its
holonomy, a permutation of `X i`. -/
def transport (σ : ∀ e, X (src e) ≃ X (tgt e)) : {i j : ι} → Walk src tgt i j → (X i ≃ X j)
  | _, _, .nil _ => Equiv.refl _
  | _, _, .fwd e w => (σ e).trans (transport σ w)
  | _, _, .bwd e w => (σ e).symm.trans (transport σ w)

def append : {i j k : ι} → Walk src tgt i j → Walk src tgt j k → Walk src tgt i k
  | _, _, _, .nil _, w' => w'
  | _, _, _, .fwd e w, w' => .fwd e (append w w')
  | _, _, _, .bwd e w, w' => .bwd e (append w w')

def reverse : {i j : ι} → Walk src tgt i j → Walk src tgt j i
  | _, _, .nil i => .nil i
  | _, _, .fwd e w => (reverse w).append (.bwd e (.nil _))
  | _, _, .bwd e w => (reverse w).append (.fwd e (.nil _))

variable (σ : ∀ e, X (src e) ≃ X (tgt e))

theorem transport_append {i j k : ι} (w : Walk src tgt i j) (w' : Walk src tgt j k)
    (x : X i) : transport σ (w.append w') x = transport σ w' (transport σ w x) := by
  induction w with
  | nil => rfl
  | fwd e w ih => exact ih w' _
  | bwd e w ih => exact ih w' _

theorem transport_reverse {i j : ι} (w : Walk src tgt i j) (y : X j) :
    transport σ w (transport σ w.reverse y) = y := by
  induction w with
  | nil => rfl
  | fwd e w ih =>
    simpa [reverse, transport_append, transport] using ih y
  | bwd e w ih =>
    simpa [reverse, transport_append, transport] using ih y

theorem transport_reverse' {i j : ι} (w : Walk src tgt i j) (x : X i) :
    transport σ w.reverse (transport σ w x) = x := by
  exact (transport σ w).injective (transport_reverse σ w (transport σ w x))

end Walk

open Walk

variable {src tgt : Ed → ι} (σ : ∀ e, X (src e) ≃ X (tgt e))

/-- Tokens are forced equal iff some walk transports one to the other. -/
theorem eqvGen_iff_exists_walk {i j : ι} (x : X i) (y : X j) :
    EqvGen (NetE src tgt σ) ⟨i, x⟩ ⟨j, y⟩ ↔ ∃ w : Walk src tgt i j, transport σ w x = y := by
  constructor
  · intro h
    suffices H : ∀ a b : Σ i, X i, EqvGen (NetE src tgt σ) a b →
        ∃ w : Walk src tgt a.1 b.1, transport σ w a.2 = b.2 from H _ _ h
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, x, rfl, rfl⟩ := hab
      exact ⟨.fwd e (.nil _), rfl⟩
    | refl a => exact ⟨.nil _, rfl⟩
    | symm a b _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w.reverse, by rw [← hw, transport_reverse']⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨w1, hw1⟩ := ih1
      obtain ⟨w2, hw2⟩ := ih2
      exact ⟨w1.append w2, by rw [transport_append, hw1, hw2]⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact EqvGen.refl _
    | fwd e w ih =>
      exact EqvGen.trans _ _ _ (EqvGen.rel _ _ ⟨e, x, rfl, rfl⟩) (ih (σ e x))
    | bwd e w ih =>
      refine EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨e, (σ e).symm x, rfl, ?_⟩))
        (ih ((σ e).symm x))
      simp

/-- **Target 3.** For a network of bijective correspondences, identifiers exist iff every
closed walk has identity holonomy. -/
theorem exists_ident_iff_holonomy :
    (∃ (I : Type u) (f : (Σ i, X i) → I), IsIdent (NetE src tgt σ) WithinD f) ↔
      ∀ (i : ι) (w : Walk src tgt i i), transport σ w = Equiv.refl (X i) := by
  rw [exists_ident_iff]
  constructor
  · intro h i w
    ext x
    by_contra hne
    refine h ⟨i, x⟩ ⟨i, transport σ w x⟩ ⟨rfl, ?_⟩ ((eqvGen_iff_exists_walk σ _ _).2 ⟨w, rfl⟩)
    intro heq
    exact hne (sigma_mk_injective heq).symm
  · rintro h ⟨i, x⟩ ⟨j, y⟩ ⟨hij, hne⟩ hE
    simp only at hij
    subst hij
    obtain ⟨w, hw⟩ := (eqvGen_iff_exists_walk σ _ _).1 hE
    rw [h, Equiv.refl_apply] at hw
    exact hne (by rw [hw])

/-- Gauge: if each description is labelled bijectively by `Y` compatibly with every edge,
the labels form an identifier assignment. -/
theorem isIdent_of_gauge {Y : Type*} (g : ∀ i, X i ≃ Y)
    (hg : ∀ e x, g (tgt e) (σ e x) = g (src e) x) :
    IsIdent (NetE src tgt σ) WithinD (fun a : Σ i, X i => g a.1 a.2) := by
  refine ⟨?_, ?_⟩
  · rintro a b ⟨e, x, rfl, rfl⟩
    exact (hg e x).symm
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hij, hne⟩ heq
    simp only at hij
    subst hij
    exact hne (congrArg (Sigma.mk i) ((g i).injective heq))

/-! ### Grain maps (target 5) -/

/-- **Target 5.** If an edge carries a many-to-one map, no identifier assignment keeps the
fine parts distinct: every identifier assignment forces each edge map to be injective. -/
theorem injective_of_isIdent (φ : ∀ e, X (src e) → X (tgt e)) {I : Sort v}
    {f : (Σ i, X i) → I} (hf : IsIdent (EdgeE src tgt φ) WithinD f) (e : Ed) :
    Function.Injective (φ e) := by
  intro x y hxy
  by_contra hne
  refine hf.2 ⟨src e, x⟩ ⟨src e, y⟩ ⟨rfl, fun h => hne (sigma_mk_injective h)⟩ ?_
  rw [hf.1 _ _ ⟨e, x, rfl, rfl⟩, hf.1 _ _ ⟨e, y, rfl, rfl⟩, hxy]

/-- With surjective edge maps (every coarse part has a fine part), identifiers exist only
when every edge map is a bijection. -/
theorem bijective_of_isIdent (φ : ∀ e, X (src e) → X (tgt e)) (hs : ∀ e, Function.Surjective (φ e))
    {I : Sort v} {f : (Σ i, X i) → I} (hf : IsIdent (EdgeE src tgt φ) WithinD f) (e : Ed) :
    Function.Bijective (φ e) :=
  ⟨injective_of_isIdent φ hf e, hs e⟩

/-- A bijection that carries one pattern map to another preserves every pattern count. -/
theorem card_filter_eq_of_pattern {α β P : Type*} [Fintype α] [Fintype β] [DecidableEq P]
    (τ : α ≃ β) (pα : α → P) (pβ : β → P) (h : ∀ x, pβ (τ x) = pα x) (v : P) :
    (Finset.univ.filter (fun x => pα x = v)).card =
      (Finset.univ.filter (fun y => pβ y = v)).card :=
  Finset.card_equiv τ (by intro x; simp [h])

/-! ### Correspondence as a family of possibilities (target 4) -/

section Choices

variable (S : ∀ e, Set (X (src e) ≃ X (tgt e)))

/-- A choice of one admissible bijection per edge that admits identifiers. -/
def Consistent (c : ∀ e, X (src e) ≃ X (tgt e)) : Prop :=
  (∀ e, c e ∈ S e) ∧ ∃ (I : Type u) (f : (Σ i, X i) → I), IsIdent (NetE src tgt c) WithinD f

theorem consistent_iff_holonomy (c : ∀ e, X (src e) ≃ X (tgt e)) :
    Consistent S c ↔
      (∀ e, c e ∈ S e) ∧ ∀ (i : ι) (w : Walk src tgt i i), transport c w = Equiv.refl (X i) := by
  rw [Consistent, exists_ident_iff_holonomy]

/-- Under choice `c`, tokens `a` and `b` are identified (forced equal). -/
def Identified (c : ∀ e, X (src e) ≃ X (tgt e)) (a b : Σ i, X i) : Prop :=
  EqvGen (NetE src tgt c) a b

/-- For a consistent choice, "identified" means: equal under every identifier assignment. -/
theorem identified_iff_forall_ident {c : ∀ e, X (src e) ≃ X (tgt e)} (hc : Consistent S c)
    (a b : Σ i, X i) :
    Identified c a b ↔
      ∀ (I : Type u) (f : (Σ i, X i) → I), IsIdent (NetE src tgt c) WithinD f → f a = f b :=
  (forall_ident_eq_iff ((exists_ident_iff _ _).1 hc.2) a b).symm

/-- The identification question for `a, b` has a determinate answer: the same answer under
every consistent choice. -/
def Determinate (a b : Σ i, X i) : Prop :=
  (∀ c, Consistent S c → Identified c a b) ∨ (∀ c, Consistent S c → ¬ Identified c a b)

/-- **Target 4.** Determinate exactly when all consistent choices agree. -/
theorem determinate_iff (a b : Σ i, X i) :
    Determinate S a b ↔
      ∀ c c', Consistent S c → Consistent S c' → (Identified c a b ↔ Identified c' a b) := by
  constructor
  · rintro (h | h) c c' hc hc'
    · exact iff_of_true (h c hc) (h c' hc')
    · exact iff_of_false (h c hc) (h c' hc')
  · intro h
    by_cases h0 : ∃ c, Consistent S c ∧ Identified c a b
    · obtain ⟨c0, hc0, hi⟩ := h0
      exact Or.inl fun c hc => (h c0 c hc0 hc).1 hi
    · simp only [not_exists, not_and] at h0
      exact Or.inr h0

end Choices

end Network

/-! ## The triangle example -/

namespace Triangle

open Network Network.Walk

inductive Desc | A | B | C
  deriving DecidableEq

inductive Link | AB | BC | CA
  deriving DecidableEq

def Link.src : Link → Desc
  | .AB => .A | .BC => .B | .CA => .C

def Link.tgt : Link → Desc
  | .AB => .B | .BC => .C | .CA => .A

/-- Each description has two qualitatively identical parts. -/
abbrev Parts (_ : Desc) : Type := Fin 2

abbrev Choice := ∀ e : Link, Parts e.src ≃ Parts e.tgt

abbrev TE (c : Choice) := NetE (X := Parts) Link.src Link.tgt c

abbrev TD := WithinD (X := Parts)

/-- `σ_AB = σ_BC = id`, `σ_CA = swap`. -/
def twisted : Choice
  | .AB => Equiv.refl _ | .BC => Equiv.refl _ | .CA => Equiv.swap 0 1

def untwisted : Choice := fun _ => Equiv.refl (Fin 2)

/-- `σ_AB = swap`, `σ_BC = id`, `σ_CA = swap`: a second consistent choice. -/
def doubleTwist : Choice
  | .AB => Equiv.swap 0 1 | .BC => Equiv.refl _ | .CA => Equiv.swap 0 1

/-- The cycle `A → B → C → A`. -/
def cycle : Walk Link.src Link.tgt Desc.A Desc.A :=
  .fwd Link.AB (.fwd Link.BC (.fwd Link.CA (.nil Desc.A)))

theorem twisted_holonomy : transport twisted cycle = Equiv.swap 0 1 := by
  ext x
  fin_cases x <;> rfl

/-- Every `σ` preserves every count of a constant (qualitatively uniform) pattern. -/
theorem twisted_preserves_constant_counts {P : Type*} [DecidableEq P] (c v : P) (e : Link) :
    (Finset.univ.filter (fun x : Parts e.src => (fun _ => c) x = v)).card =
      (Finset.univ.filter (fun y : Parts e.tgt => (fun _ => c) y = v)).card :=
  card_filter_eq_of_pattern (twisted e) (fun _ => c) (fun _ => c) (fun _ => rfl) v

/-- A's two parts are forced equal. -/
theorem twisted_forces_A : EqvGen (TE twisted) ⟨Desc.A, 0⟩ ⟨Desc.A, 1⟩ :=
  (eqvGen_iff_exists_walk twisted _ _).2 ⟨cycle, rfl⟩

/-- **Target 3 example.** No identifier assignment exists for the twisted triangle. -/
theorem twisted_no_ident :
    ¬ ∃ (I : Type) (f : (Σ d, Parts d) → I), IsIdent (TE twisted) TD f := by
  rw [exists_ident_iff]
  intro h
  exact h ⟨Desc.A, 0⟩ ⟨Desc.A, 1⟩ ⟨rfl, by decide⟩ twisted_forces_A

theorem untwisted_isIdent :
    IsIdent (TE untwisted) TD (fun a : Σ d, Parts d => (fun _ => Equiv.refl (Fin 2)) a.1 a.2) :=
  isIdent_of_gauge untwisted (fun _ => Equiv.refl (Fin 2)) (fun e _ => by cases e <;> rfl)

/-- The gauge `A ↦ id, B ↦ swap, C ↦ swap`. -/
def dtGauge : ∀ d : Desc, Parts d ≃ Fin 2
  | .A => Equiv.refl _ | .B => Equiv.swap 0 1 | .C => Equiv.swap 0 1

theorem doubleTwist_isIdent :
    IsIdent (TE doubleTwist) TD (fun a : Σ d, Parts d => dtGauge a.1 a.2) :=
  isIdent_of_gauge doubleTwist dtGauge (fun e x => by cases e <;> fin_cases x <;> rfl)

/-- `S_CA = {id, swap}`, other edges `{id}`. -/
def S1 : ∀ e : Link, Set (Parts e.src ≃ Parts e.tgt)
  | .AB => {Equiv.refl _} | .BC => {Equiv.refl _} | .CA => {Equiv.refl _, Equiv.swap 0 1}

/-- All three edges `{id, swap}`. -/
def S2 : ∀ e : Link, Set (Parts e.src ≃ Parts e.tgt) :=
  fun _ => {Equiv.refl _, Equiv.swap 0 1}

theorem untwisted_consistent : Consistent S2 untwisted :=
  ⟨fun e => by cases e <;> simp [S2, untwisted], _, _, untwisted_isIdent⟩

theorem doubleTwist_consistent : Consistent S2 doubleTwist :=
  ⟨fun e => by cases e <;> simp [S2, doubleTwist], _, _, doubleTwist_isIdent⟩

/-- With `S1`, exactly one choice is consistent: the untwisted one. -/
theorem consistent_S1_iff (c : Choice) : Consistent S1 c ↔ c = untwisted := by
  constructor
  · rintro ⟨hmem, hid⟩
    have hAB : c .AB = Equiv.refl _ := by simpa [S1] using hmem .AB
    have hBC : c .BC = Equiv.refl _ := by simpa [S1] using hmem .BC
    have hCA : c .CA = Equiv.refl _ ∨ c .CA = Equiv.swap 0 1 := by simpa [S1] using hmem .CA
    rcases hCA with hCA | hCA
    · funext e
      cases e
      · exact hAB
      · exact hBC
      · exact hCA
    · exfalso
      have : c = twisted := by
        funext e
        cases e
        · exact hAB
        · exact hBC
        · exact hCA
      subst this
      exact twisted_no_ident hid
  · rintro rfl
    exact ⟨fun e => by cases e <;> simp [S1, untwisted], _, _, untwisted_isIdent⟩

theorem untwisted_identifies_A_C : Identified untwisted (⟨Desc.A, 0⟩ : Σ d, Parts d) ⟨Desc.C, 0⟩ :=
  (eqvGen_iff_exists_walk untwisted _ _).2 ⟨.bwd Link.CA (.nil Desc.C), rfl⟩

theorem doubleTwist_separates_A_C :
    ¬ Identified doubleTwist (⟨Desc.A, 0⟩ : Σ d, Parts d) ⟨Desc.C, 0⟩ := by
  intro h
  have := eq_of_eqvGen doubleTwist_isIdent.1 h
  exact absurd this (by decide)

/-- **Target 4 example (forced).** With `S1` the identification of `⟨A,0⟩` with `⟨C,0⟩`
is determinate (and positive). -/
theorem S1_determinate : Determinate S1 (⟨Desc.A, 0⟩ : Σ d, Parts d) ⟨Desc.C, 0⟩ :=
  Or.inl fun c hc => by
    rw [(consistent_S1_iff c).1 hc]
    exact untwisted_identifies_A_C

/-- **Target 4 example (undetermined).** With all three edges `{id, swap}`, whether `⟨A,0⟩`
is identified with its image `⟨C,0⟩` is undetermined. -/
theorem S2_not_determinate : ¬ Determinate S2 (⟨Desc.A, 0⟩ : Σ d, Parts d) ⟨Desc.C, 0⟩ := by
  rintro (h | h)
  · exact doubleTwist_separates_A_C (h _ doubleTwist_consistent)
  · exact h _ untwisted_consistent untwisted_identifies_A_C

end Triangle

/-! ## Coarse-graining example (target 5) -/

namespace Coarsening

open Network

inductive Level | fine | coarse

abbrev Cells : Level → Type
  | .fine => Fin 2
  | .coarse => Fin 1

/-- The single edge collapses both fine cells to the one coarse cell. -/
def coarsen : ∀ _ : Unit, Cells Level.fine → Cells Level.coarse := fun _ _ => (0 : Fin 1)

/-- No identifier assignment (in any universe) keeps the fine cells distinct while
identifying each with its coarse image: persistence across this grain change cannot be
identity of parts. -/
theorem coarsen_no_ident {I : Sort v} (f : (Σ l, Cells l) → I) :
    ¬ IsIdent (EdgeE (X := Cells) (fun _ : Unit => Level.fine) (fun _ => Level.coarse) coarsen)
      WithinD f := by
  intro hf
  have h := injective_of_isIdent (X := Cells) _ hf ()
    (show coarsen () (0 : Fin 2) = coarsen () (1 : Fin 2) from rfl)
  exact absurd h (by decide)

end Coarsening

end CoherentIdentification
