import Mathlib

/-!
# B020: adequate interfaces for constrained families; edits on hitting profiles

Research Lean, commission B020 (formalizer-1). Not part of any release.

The A008 notions (`Hits`, `ProfileEq`, `UnionClosure` and
`profileEq_imp_iff_subset_unionClosure`) are restated here, with the same definitions and proofs
as `Research.A008.Partner` (lab/formal-a008-partner @ 72bbafe0), so that the module is
self-contained (that branch also pulls in `Research.A007.Joint`).

1. Part 1: when one interface value carries a whole constrained question (`Adequate`).
2. Part 2: edits on a hitting profile: acceptance, edit closure, withdrawal, negation, failed
   yes tests.
3. Part 3: an empty partner empties the field.
4. Part 4: reusing a replaced premise with a new partner.
-/

namespace B020

/-! ## 0. Restated A008 notions -/

section A008

variable {U T : Type*}

/-- The fibre `L(u)` meets `S`. -/
def Hits (L : U → T → Prop) (u : U) (S : Set T) : Prop :=
  ∃ t ∈ S, L u t

/-- Equal hitting profiles on a family `𝒮` of test sets. -/
def ProfileEq (𝒮 : Set (Set T)) (L L' : U → T → Prop) : Prop :=
  ∀ u, ∀ S ∈ 𝒮, Hits L u S ↔ Hits L' u S

/-- Closure of a family under arbitrary unions (the empty union included). -/
def UnionClosure (𝒮 : Set (Set T)) : Set (Set T) :=
  {S | ∃ F ⊆ 𝒮, S = ⋃₀ F}

theorem hits_sUnion (L : U → T → Prop) (u : U) (F : Set (Set T)) :
    Hits L u (⋃₀ F) ↔ ∃ S ∈ F, Hits L u S := by
  constructor
  · rintro ⟨t, ⟨S, hS, ht⟩, hL⟩
    exact ⟨S, hS, t, ht, hL⟩
  · rintro ⟨S, hS, t, ht, hL⟩
    exact ⟨t, ⟨S, hS, ht⟩, hL⟩

theorem subset_unionClosure (𝒮 : Set (Set T)) : 𝒮 ⊆ UnionClosure 𝒮 :=
  fun S hS => ⟨{S}, Set.singleton_subset_iff.2 hS, (Set.sUnion_singleton S).symm⟩

theorem profileEq_of_subset_unionClosure {𝒮 𝒮' : Set (Set T)} (h : 𝒮' ⊆ UnionClosure 𝒮)
    {L L' : U → T → Prop} (hp : ProfileEq 𝒮 L L') : ProfileEq 𝒮' L L' := by
  intro u S hS
  obtain ⟨F, hF, rfl⟩ := h hS
  rw [hits_sUnion, hits_sUnion]
  exact ⟨fun ⟨A, hA, hh⟩ => ⟨A, hA, (hp u A (hF hA)).1 hh⟩,
    fun ⟨A, hA, hh⟩ => ⟨A, hA, (hp u A (hF hA)).2 hh⟩⟩

theorem profileEq_unionClosure_iff (𝒮 : Set (Set T)) (L L' : U → T → Prop) :
    ProfileEq (UnionClosure 𝒮) L L' ↔ ProfileEq 𝒮 L L' :=
  ⟨fun h u S hS => h u S (subset_unionClosure 𝒮 hS),
    profileEq_of_subset_unionClosure (fun _ h => h)⟩

theorem mem_unionClosure_of_forall [Nonempty U] {𝒮 : Set (Set T)} {S : Set T}
    (h : ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' → ∀ u, (Hits L u S ↔ Hits L' u S)) :
    S ∈ UnionClosure 𝒮 := by
  refine ⟨{A | A ∈ 𝒮 ∧ A ⊆ S}, fun A hA => hA.1, ?_⟩
  apply Set.Subset.antisymm
  · intro t htS
    by_contra hnot
    obtain ⟨u0⟩ := ‹Nonempty U›
    have key := h (fun _ x => x = t ∨ x ∉ S) (fun _ x => x ∉ S) ?_ u0
    · obtain ⟨x, hxS, hx⟩ := key.1 ⟨t, htS, Or.inl rfl⟩
      exact hx hxS
    · intro u A hA
      constructor
      · rintro ⟨x, hxA, hx | hx⟩
        · have htA : t ∈ A := hx ▸ hxA
          by_contra hno
          apply hnot
          refine ⟨A, ⟨hA, fun y hyA => ?_⟩, htA⟩
          by_contra hyS
          exact hno ⟨y, hyA, hyS⟩
        · exact ⟨x, hxA, hx⟩
      · rintro ⟨x, hxA, hx⟩
        exact ⟨x, hxA, Or.inr hx⟩
  · exact Set.sUnion_subset fun A hA => hA.2

/-- **Profile refinement is union-closure inclusion** (A008, restated). -/
theorem profileEq_imp_iff_subset_unionClosure [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' → ProfileEq 𝒮' L L') ↔ 𝒮' ⊆ UnionClosure 𝒮 :=
  ⟨fun h S hS => mem_unionClosure_of_forall (fun L L' hp u => h L L' hp u S hS),
    fun h _ _ => profileEq_of_subset_unionClosure h⟩

end A008

/-! ## 1. Adequate interfaces for a constrained family -/

section Field

variable {X Y A T : Type*}

/-- The answer field of left evidence `E` against right partner `R`. -/
def field (Γ : X → Y → Prop) (q : X → Y → A) (E : Set X) (R : Set Y) : Set A :=
  {a | ∃ x ∈ E, ∃ y ∈ R, Γ x y ∧ q x y = a}

/-- `τ` is adequate: the constraint and the question (on admissible pairs) factor through `τ`. -/
def Adequate (Γ : X → Y → Prop) (q : X → Y → A) (τ : X → T) : Prop :=
  ∃ C : T → Y → Prop, ∃ g : T → Y → A,
    (∀ x y, Γ x y ↔ C (τ x) y) ∧ (∀ x y, Γ x y → q x y = g (τ x) y)

/-- The kernel relation of the constrained question. -/
def K (Γ : X → Y → Prop) (q : X → Y → A) (x x' : X) : Prop :=
  (∀ y, Γ x y ↔ Γ x' y) ∧ (∀ y, Γ x y → q x y = q x' y)

/-- `τ` identifies only kernel-equivalent left parts. -/
def KerCond (Γ : X → Y → Prop) (q : X → Y → A) (τ : X → T) : Prop :=
  ∀ x x', τ x = τ x' → K Γ q x x'

/-- The test for answer `a` against partner `R`, read through witnesses `C`, `g`. -/
def Test (C : T → Y → Prop) (g : T → Y → A) (R : Set Y) (a : A) : Set T :=
  {t | ∃ y ∈ R, C t y ∧ g t y = a}

/-- A set of interface values meets a test. -/
def Meets (P S : Set T) : Prop := (P ∩ S).Nonempty

variable {Γ : X → Y → Prop} {q : X → Y → A} {τ : X → T}

theorem kerCond_of_adequate (h : Adequate Γ q τ) : KerCond Γ q τ := by
  obtain ⟨C, g, hC, hg⟩ := h
  intro x x' hx
  refine ⟨fun y => by rw [hC, hC, hx], fun y hy => ?_⟩
  have h' : Γ x' y := by
    rw [hC]; rw [← hx]; exact (hC x y).1 hy
  rw [hg x y hy, hg x' y h', hx]

theorem adequate_of_kerCond [Nonempty A] (h : KerCond Γ q τ) : Adequate Γ q τ := by
  classical
  refine ⟨fun t y => ∃ x, τ x = t ∧ Γ x y,
    fun t y => if hh : ∃ x, τ x = t ∧ Γ x y then q hh.choose y else Classical.arbitrary A,
    fun x y => ⟨fun hΓ => ⟨x, rfl, hΓ⟩, fun ⟨x', hx', hΓ'⟩ => ((h x' x hx').1 y).1 hΓ'⟩,
    fun x y hΓ => ?_⟩
  have hex : ∃ x', τ x' = τ x ∧ Γ x' y := ⟨x, rfl, hΓ⟩
  simp only [dif_pos hex]
  exact (h x hex.choose hex.choose_spec.1.symm).2 y hΓ

/-- **(1a)** Adequacy is the kernel condition (`A` nonempty). -/
theorem adequate_iff [Nonempty A] :
    Adequate Γ q τ ↔ ∀ x x', τ x = τ x' →
      (∀ y, Γ x y ↔ Γ x' y) ∧ (∀ y, Γ x y → q x y = q x' y) :=
  ⟨kerCond_of_adequate, adequate_of_kerCond⟩

/-- The `Nonempty A` hypothesis of (1a) cannot be dropped: with no left parts, one interface
value, one right part and no answers, the kernel condition holds vacuously but no
`g : T → Y → A` exists. -/
theorem kerCond_not_adequate_degenerate :
    KerCond (fun (_ : Empty) (_ : Unit) => True) (fun x _ => (x.elim : Empty)) (fun _ => ()) ∧
    ¬ Adequate (fun (_ : Empty) (_ : Unit) => True) (fun x _ => (x.elim : Empty))
      (fun _ => ()) :=
  ⟨fun x => x.elim, fun ⟨_, g, _, _⟩ => (g () ()).elim⟩

theorem field_singleton (x : X) (y : Y) :
    field Γ q {x} {y} = {a | Γ x y ∧ q x y = a} := by
  ext a; simp [field]

theorem kerCond_iff_singleton :
    KerCond Γ q τ ↔ ∀ x x' y, τ x = τ x' → field Γ q {x} {y} = field Γ q {x'} {y} := by
  constructor
  · intro h x x' y hx
    obtain ⟨h1, h2⟩ := h x x' hx
    rw [field_singleton, field_singleton]
    ext a
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hΓ, rfl⟩; exact ⟨(h1 y).1 hΓ, (h2 y hΓ).symm⟩
    · rintro ⟨hΓ, rfl⟩; exact ⟨(h1 y).2 hΓ, h2 y ((h1 y).2 hΓ)⟩
  · intro h x x' hx
    have hm : ∀ y, ∀ a, (Γ x y ∧ q x y = a) ↔ (Γ x' y ∧ q x' y = a) := by
      intro y a
      have := congrArg (a ∈ ·) (h x x' y hx)
      simp only [field_singleton, Set.mem_setOf_eq, eq_iff_iff] at this
      exact this
    refine ⟨fun y => ⟨fun hΓ => ((hm y _).1 ⟨hΓ, rfl⟩).1,
      fun hΓ => ((hm y _).2 ⟨hΓ, rfl⟩).1⟩, fun y hΓ => ((hm y _).1 ⟨hΓ, rfl⟩).2.symm⟩

/-- **(1b)** Singleton evidence against singleton partners already decides adequacy. -/
theorem adequate_iff_singleton [Nonempty A] :
    Adequate Γ q τ ↔ ∀ x x' y, τ x = τ x' → field Γ q {x} {y} = field Γ q {x'} {y} :=
  ⟨fun h => kerCond_iff_singleton.1 (kerCond_of_adequate h),
    fun h => adequate_of_kerCond (kerCond_iff_singleton.2 h)⟩

theorem field_subset_of_image_subset (h : KerCond Γ q τ) {E E' : Set X} (R : Set Y)
    (hs : τ '' E ⊆ τ '' E') : field Γ q E R ⊆ field Γ q E' R := by
  rintro a ⟨x, hx, y, hy, hΓ, rfl⟩
  obtain ⟨x', hx', he⟩ := hs ⟨x, hx, rfl⟩
  have k := h x' x he
  exact ⟨x', hx', y, hy, (k.1 y).2 hΓ, k.2 y ((k.1 y).2 hΓ)⟩

theorem kerCond_iff_image :
    KerCond Γ q τ ↔ ∀ E E' R, τ '' E = τ '' E' → field Γ q E R = field Γ q E' R := by
  constructor
  · intro h E E' R he
    exact Set.Subset.antisymm (field_subset_of_image_subset h R he.le)
      (field_subset_of_image_subset h R he.ge)
  · intro h
    refine kerCond_iff_singleton.2 fun x x' y hx => h {x} {x'} {y} ?_
    rw [Set.image_singleton, Set.image_singleton, hx]

/-- **(1c)** Adequacy iff the field depends on the left evidence only through its image. -/
theorem adequate_iff_image [Nonempty A] :
    Adequate Γ q τ ↔ ∀ E E' R, τ '' E = τ '' E' → field Γ q E R = field Γ q E' R :=
  ⟨fun h => kerCond_iff_image.1 (kerCond_of_adequate h),
    fun h => adequate_of_kerCond (kerCond_iff_image.2 h)⟩

/-- **(1d)** Under adequacy witnesses `C`, `g`: `a` is in the field iff the image of the
evidence meets the test `S(R, a)`. -/
theorem mem_field_iff_meets {C : T → Y → Prop} {g : T → Y → A}
    (hC : ∀ x y, Γ x y ↔ C (τ x) y) (hg : ∀ x y, Γ x y → q x y = g (τ x) y)
    (E : Set X) (R : Set Y) (a : A) :
    a ∈ field Γ q E R ↔ Meets (τ '' E) (Test C g R a) := by
  constructor
  · rintro ⟨x, hx, y, hy, hΓ, rfl⟩
    exact ⟨τ x, ⟨x, hx, rfl⟩, y, hy, (hC x y).1 hΓ, (hg x y hΓ).symm⟩
  · rintro ⟨t, ⟨x, hx, rfl⟩, y, hy, hCt, hga⟩
    exact ⟨x, hx, y, hy, (hC x y).2 hCt, (hg _ _ ((hC x y).2 hCt)).trans hga⟩

variable (Γ q) in
/-- **(1e)** The kernel relation is an equivalence. -/
def KSetoid : Setoid X where
  r := K Γ q
  iseqv :=
    { refl := fun _ => ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
      symm := fun h => ⟨fun y => (h.1 y).symm, fun y hy => (h.2 y ((h.1 y).2 hy)).symm⟩
      trans := fun h1 h2 => ⟨fun y => (h1.1 y).trans (h2.1 y),
        fun y hy => (h1.2 y hy).trans (h2.2 y ((h1.1 y).1 hy))⟩ }

/-- **(1e)** The quotient map is adequate. -/
theorem quotient_adequate [Nonempty A] :
    Adequate Γ q (Quotient.mk (KSetoid Γ q)) :=
  adequate_of_kerCond fun _ _ h => Quotient.exact h

/-- **(1e)** `τ` is adequate iff it identifies only kernel-equivalent parts, i.e. iff the
quotient map is constant on the fibres of `τ`. -/
theorem adequate_iff_quotient [Nonempty A] :
    Adequate Γ q τ ↔ ∀ x x', τ x = τ x' →
      Quotient.mk (KSetoid Γ q) x = Quotient.mk (KSetoid Γ q) x' :=
  ⟨fun h x x' hx => Quotient.sound (kerCond_of_adequate h x x' hx),
    fun h => adequate_of_kerCond fun x x' hx => Quotient.exact (h x x' hx)⟩

/-- **(1e)** Every adequate interface factors the quotient map (`X`, `A` nonempty). -/
theorem adequate_iff_factors [Nonempty A] [Nonempty X] :
    Adequate Γ q τ ↔ ∃ f : T → Quotient (KSetoid Γ q),
      ∀ x, f (τ x) = Quotient.mk (KSetoid Γ q) x := by
  classical
  constructor
  · intro h
    refine ⟨fun t => if hh : ∃ x, τ x = t then Quotient.mk _ hh.choose
      else Quotient.mk _ (Classical.arbitrary X), fun x => ?_⟩
    have hex : ∃ x', τ x' = τ x := ⟨x, rfl⟩
    simp only [dif_pos hex]
    exact Quotient.sound (kerCond_of_adequate h _ _ hex.choose_spec)
  · rintro ⟨f, hf⟩
    exact adequate_iff_quotient.2 fun x x' hx => by rw [← hf, ← hf, hx]

/-! ### Part 3: an empty partner empties the field -/

/-- **(3)** Whatever the left evidence, the empty partner gives the empty field. -/
theorem field_empty_right (E : Set X) : field Γ q E (∅ : Set Y) = ∅ := by
  ext a; simp [field]

/-- **(3)** A verdict stored for unchanged evidence is invalidated by the partner alone. -/
theorem field_ne_of_empty_partner {E : Set X} {R : Set Y} (h : (field Γ q E R).Nonempty) :
    field Γ q E R ≠ field Γ q E ∅ := by
  rw [field_empty_right]; exact h.ne_empty

end Field

/-! ### (1f) The leaking-pipe instance -/

namespace Pipe

/-- References: `A` and `A2` name the same pipe; `B` is the drain. -/
inductive Ref | A | A2 | B
  deriving DecidableEq

instance : Fintype Ref := ⟨{Ref.A, Ref.A2, Ref.B}, by intro x; cases x <;> simp⟩

/-- Structures `(routeA, routeB)`; the drain cannot be routed to the furnace. -/
abbrev pΓ (x : Ref) (p : Bool × Bool) : Prop := ¬(x = Ref.B ∧ p.2 = true)

/-- "Is the referent routed to the furnace?" -/
def pq (x : Ref) (p : Bool × Bool) : Bool := if x = Ref.B then p.2 else p.1

/-- The drain bit. -/
def drain (x : Ref) : Bool := decide (x = Ref.B)

theorem drain_adequate : Adequate pΓ pq drain :=
  ⟨fun t p => ¬(t = true ∧ p.2 = true), fun t p => if t = true then p.2 else p.1,
    by decide, by decide⟩

theorem drain_not_injective : drain Ref.A = drain Ref.A2 ∧ Ref.A ≠ Ref.A2 := by decide

theorem const_not_adequate : ¬ Adequate pΓ pq (fun _ : Ref => ()) := by
  intro h
  have := ((kerCond_of_adequate h Ref.A Ref.B rfl).1 (false, true)).1 (by decide)
  exact this (by decide)

theorem field_univ_univ : field pΓ pq Set.univ Set.univ = {false, true} := by
  ext a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _; cases a <;> simp
  · rintro (rfl | rfl)
    · exact ⟨Ref.A, trivial, (false, false), trivial, by decide, rfl⟩
    · exact ⟨Ref.A, trivial, (true, false), trivial, by decide, rfl⟩

/-- Partner: the structures where `A`'s route is `false`. -/
def RA : Set (Bool × Bool) := {p | p.1 = false}

theorem field_univ_RA : field pΓ pq Set.univ RA = {false} := by
  ext a
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, ⟨ra, rb⟩, hp, hΓ, rfl⟩
    simp only [RA, Set.mem_setOf_eq] at hp
    subst hp
    cases x <;> cases rb <;> simp_all [pq]
  · rintro rfl
    exact ⟨Ref.A, trivial, (false, false), rfl, by decide, rfl⟩

/-- "Yes" is excluded although `B` is a possible referent and `routeB = true` is a possible
structure in the partner. -/
theorem yes_excluded :
    Ref.B ∈ (Set.univ : Set Ref) ∧ (false, true) ∈ RA ∧ true ∉ field pΓ pq Set.univ RA := by
  refine ⟨trivial, rfl, ?_⟩
  rw [field_univ_RA]; simp

end Pipe

/-! ## 2. Edits on a hitting profile -/

section Edits

variable {U T : Type*}

/-- Acceptance of an interface-readable report `A`. Negation: `restrict L Aᶜ`. -/
def restrict (L : U → T → Prop) (A : Set T) : U → T → Prop := fun u t => L u t ∧ t ∈ A

/-- **(2a)** -/
theorem exists_restrict_iff (L : U → T → Prop) (A S : Set T) (u : U) :
    (∃ t ∈ S, restrict L A u t) ↔ (∃ t ∈ S ∩ A, L u t) :=
  ⟨fun ⟨t, hS, hL, hA⟩ => ⟨t, ⟨hS, hA⟩, hL⟩, fun ⟨t, ⟨hS, hA⟩, hL⟩ => ⟨t, hS, hL, hA⟩⟩

theorem hits_restrict (L : U → T → Prop) (A : Set T) (u : U) (S : Set T) :
    Hits (restrict L A) u S ↔ Hits L u (S ∩ A) :=
  exists_restrict_iff L A S u

/-- Negating the claim tests the difference. -/
theorem hits_restrict_compl (L : U → T → Prop) (A : Set T) (u : U) (S : Set T) :
    Hits (restrict L Aᶜ) u S ↔ Hits L u (S \ A) :=
  hits_restrict L Aᶜ u S

theorem profileEq_restrict_iff (𝒯 : Set (Set T)) (A : Set T) (L L' : U → T → Prop) :
    ProfileEq 𝒯 (restrict L A) (restrict L' A) ↔ ProfileEq ((· ∩ A) '' 𝒯) L L' := by
  constructor
  · rintro h u _ ⟨S, hS, rfl⟩
    rw [← hits_restrict, ← hits_restrict]; exact h u S hS
  · intro h u S hS
    rw [hits_restrict, hits_restrict]; exact h u _ ⟨S, hS, rfl⟩

/-- **(2b)** Acceptance can be performed on the saved profile iff each `S ∩ A` is a union of
tests. -/
theorem restrict_performable_iff [Nonempty U] (𝒯 : Set (Set T)) (A : Set T) :
    (∀ L L' : U → T → Prop, ProfileEq 𝒯 L L' → ProfileEq 𝒯 (restrict L A) (restrict L' A)) ↔
      ∀ S ∈ 𝒯, S ∩ A ∈ UnionClosure 𝒯 := by
  simp_rw [profileEq_restrict_iff]
  rw [profileEq_imp_iff_subset_unionClosure]
  exact ⟨fun h S hS => h ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, e⟩ => e ▸ h S hS⟩

/-! ### (2c) Edit closure -/

inductive CloseRel (𝒯 𝒜 : Set (Set T)) : Set T → Prop
  | base {S : Set T} : S ∈ 𝒯 → CloseRel 𝒯 𝒜 S
  | inter {S A : Set T} : CloseRel 𝒯 𝒜 S → A ∈ 𝒜 → CloseRel 𝒯 𝒜 (S ∩ A)

/-- The least family containing `𝒯` and closed under `S ↦ S ∩ A`, `A ∈ 𝒜`. -/
def Close (𝒯 𝒜 : Set (Set T)) : Set (Set T) := {S | CloseRel 𝒯 𝒜 S}

theorem subset_close (𝒯 𝒜 : Set (Set T)) : 𝒯 ⊆ Close 𝒯 𝒜 := fun _ h => CloseRel.base h

theorem close_inter {𝒯 𝒜 : Set (Set T)} {S A : Set T} (hS : S ∈ Close 𝒯 𝒜) (hA : A ∈ 𝒜) :
    S ∩ A ∈ Close 𝒯 𝒜 := CloseRel.inter hS hA

theorem close_least {𝒯 𝒜 𝒮 : Set (Set T)} (h1 : 𝒯 ⊆ 𝒮)
    (h2 : ∀ S ∈ 𝒮, ∀ A ∈ 𝒜, S ∩ A ∈ 𝒮) : Close 𝒯 𝒜 ⊆ 𝒮 := by
  intro S hS
  induction hS with
  | base h => exact h1 h
  | inter _ hA ih => exact h2 _ ih _ hA

/-- Successive acceptance of a list of reports (head first). -/
def restrictList : (U → T → Prop) → List (Set T) → U → T → Prop
  | L, [] => L
  | L, A :: w => restrictList (restrict L A) w

/-- The intersection of a list of reports. -/
def meetAll (w : List (Set T)) : Set T := {t | ∀ A ∈ w, t ∈ A}

theorem inter_meetAll_cons (S A : Set T) (w : List (Set T)) :
    S ∩ meetAll w ∩ A = S ∩ meetAll (A :: w) := by
  ext t; simp only [meetAll, Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_cons]
  constructor
  · rintro ⟨⟨hS, hw⟩, hA⟩; exact ⟨hS, fun B hB => hB.elim (fun e => e ▸ hA) (hw B)⟩
  · rintro ⟨hS, hw⟩; exact ⟨⟨hS, fun B hB => hw B (Or.inr hB)⟩, hw A (Or.inl rfl)⟩

theorem hits_restrictList (L : U → T → Prop) (w : List (Set T)) (u : U) (S : Set T) :
    Hits (restrictList L w) u S ↔ Hits L u (S ∩ meetAll w) := by
  induction w generalizing L with
  | nil =>
    have : S ∩ meetAll ([] : List (Set T)) = S := by ext; simp [meetAll]
    rw [this]; rfl
  | cons A w ih =>
    show Hits (restrictList (restrict L A) w) u S ↔ _
    rw [ih, hits_restrict, inter_meetAll_cons]

theorem mem_close_iff (𝒯 𝒜 : Set (Set T)) (S : Set T) :
    S ∈ Close 𝒯 𝒜 ↔ ∃ S0 ∈ 𝒯, ∃ w : List (Set T), (∀ A ∈ w, A ∈ 𝒜) ∧ S = S0 ∩ meetAll w := by
  constructor
  · intro hS
    induction hS with
    | @base S h => exact ⟨S, h, [], by simp, by ext; simp [meetAll]⟩
    | @inter S A _ hA ih =>
      obtain ⟨S0, h0, w, hw, rfl⟩ := ih
      refine ⟨S0, h0, A :: w, ?_, inter_meetAll_cons S0 A w⟩
      intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact hA
      · exact hw B hB
  · rintro ⟨S0, h0, w, hw, rfl⟩
    induction w with
    | nil =>
      have : S0 ∩ meetAll ([] : List (Set T)) = S0 := by ext; simp [meetAll]
      rw [this]; exact CloseRel.base h0
    | cons A w ih =>
      rw [← inter_meetAll_cons]
      exact CloseRel.inter (ih fun B hB => hw B (List.mem_cons_of_mem A hB))
        (hw A List.mem_cons_self)

/-- **(2c)** Answer preservation after every edit sequence is profile equality on the edit
closure. -/
theorem profileEq_close_iff (𝒯 𝒜 : Set (Set T)) (L L' : U → T → Prop) :
    (∀ w : List (Set T), (∀ A ∈ w, A ∈ 𝒜) →
        ProfileEq 𝒯 (restrictList L w) (restrictList L' w)) ↔
      ProfileEq (Close 𝒯 𝒜) L L' := by
  constructor
  · intro h u S hS
    obtain ⟨S0, h0, w, hw, rfl⟩ := (mem_close_iff 𝒯 𝒜 S).1 hS
    have := h w hw u S0 h0
    rwa [hits_restrictList, hits_restrictList] at this
  · intro h w hw u S hS
    rw [hits_restrictList, hits_restrictList]
    exact h u _ ((mem_close_iff 𝒯 𝒜 _).2 ⟨S, hS, w, hw, rfl⟩)

/-- **(2c)** The profile on the edit closure is self-updating. -/
theorem profileEq_close_restrict {𝒯 𝒜 : Set (Set T)} {L L' : U → T → Prop}
    (h : ProfileEq (Close 𝒯 𝒜) L L') {A : Set T} (hA : A ∈ 𝒜) :
    ProfileEq (Close 𝒯 𝒜) (restrict L A) (restrict L' A) := by
  intro u S hS
  rw [hits_restrict, hits_restrict]
  exact h u _ (close_inter hS hA)

variable (U) in
/-- Promise 1: equal saved profiles on `𝒮` keep the answers on `𝒯` equal after every edit
sequence from `𝒜`. -/
def PreservesAnswers (𝒯 𝒜 𝒮 : Set (Set T)) : Prop :=
  ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' →
    ∀ w : List (Set T), (∀ A ∈ w, A ∈ 𝒜) → ProfileEq 𝒯 (restrictList L w) (restrictList L' w)

variable (U) in
/-- Promise 2: every edit in `𝒜` can be performed on the saved profile on `𝒮`. -/
def PerformsEdits (𝒜 𝒮 : Set (Set T)) : Prop :=
  ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' →
    ∀ A ∈ 𝒜, ProfileEq 𝒮 (restrict L A) (restrict L' A)

/-- **(2c)** Both promises hold for the profile on the edit closure. -/
theorem close_promises (𝒯 𝒜 : Set (Set T)) :
    PreservesAnswers U 𝒯 𝒜 (Close 𝒯 𝒜) ∧ PerformsEdits U 𝒜 (Close 𝒯 𝒜) :=
  ⟨fun L L' h => (profileEq_close_iff 𝒯 𝒜 L L').2 h,
    fun _ _ h _ hA => profileEq_close_restrict h hA⟩

/-- **(2c)** ... and for its union closure. -/
theorem unionClosure_close_promises (𝒯 𝒜 : Set (Set T)) :
    PreservesAnswers U 𝒯 𝒜 (UnionClosure (Close 𝒯 𝒜)) ∧
      PerformsEdits U 𝒜 (UnionClosure (Close 𝒯 𝒜)) := by
  refine ⟨fun L L' h => (close_promises 𝒯 𝒜).1 L L' ((profileEq_unionClosure_iff _ _ _).1 h),
    fun L L' h A hA => ?_⟩
  rw [profileEq_unionClosure_iff] at h ⊢
  exact (close_promises 𝒯 𝒜).2 L L' h A hA

/-- **(2c)** For the profile on `𝒯` itself the two promises coincide. -/
theorem performs_iff_preserves_self (𝒯 𝒜 : Set (Set T)) :
    PerformsEdits U 𝒜 𝒯 ↔ PreservesAnswers U 𝒯 𝒜 𝒯 := by
  constructor
  · intro hP L L' h w hw
    induction w generalizing L L' with
    | nil => exact h
    | cons A w ih =>
      exact ih (restrict L A) (restrict L' A) (hP L L' h A (hw A List.mem_cons_self))
        (fun B hB => hw B (List.mem_cons_of_mem A hB))
  · intro hP L L' h A hA
    exact hP L L' h [A] (by simpa using hA)

/-- **(2c)** ... and (U nonempty) they hold iff `S ∩ A ∈ UnionClosure 𝒯` for all `S ∈ 𝒯`,
`A ∈ 𝒜`. -/
theorem performs_self_iff [Nonempty U] (𝒯 𝒜 : Set (Set T)) :
    PerformsEdits U 𝒜 𝒯 ↔ ∀ A ∈ 𝒜, ∀ S ∈ 𝒯, S ∩ A ∈ UnionClosure 𝒯 := by
  constructor
  · intro h A hA
    exact (restrict_performable_iff 𝒯 A).1 fun L L' hp => h L L' hp A hA
  · intro h L L' hp A hA
    exact (restrict_performable_iff 𝒯 A).2 (h A hA) L L' hp

theorem preserves_self_iff [Nonempty U] (𝒯 𝒜 : Set (Set T)) :
    PreservesAnswers U 𝒯 𝒜 𝒯 ↔ ∀ A ∈ 𝒜, ∀ S ∈ 𝒯, S ∩ A ∈ UnionClosure 𝒯 :=
  (performs_iff_preserves_self 𝒯 𝒜).symm.trans (performs_self_iff 𝒯 𝒜)

/-! ### (2d) Withdrawal of named reports -/

section Named

variable {N : Type*}

/-- The conjunction of the active reports. -/
def active (A : N → Set T) (W : Finset N) : Set T := ⋂ i ∈ W, A i

/-- The current relation: the base restricted by every active report. -/
def current (L0 : U → T → Prop) (A : N → Set T) (W : Finset N) : U → T → Prop :=
  restrict L0 (active A W)

theorem inter_active_mem_close {𝒯 : Set (Set T)} (A : N → Set T) {S : Set T}
    (hS : S ∈ Close 𝒯 (Set.range A)) (W : Finset N) :
    S ∩ active A W ∈ Close 𝒯 (Set.range A) := by
  classical
  induction W using Finset.induction_on with
  | empty => simpa [active] using hS
  | insert j s _ ih =>
    have : S ∩ active A (insert j s) = (S ∩ active A s) ∩ A j := by
      ext t; simp only [active, Finset.set_biInter_insert, Set.mem_inter_iff]; tauto
    rw [this]
    exact close_inter ih ⟨j, rfl⟩

/-- **(2d)** The profile of the base on the edit closure determines the current profile (on the
closure, hence on `𝒯`) for every active set. -/
theorem profileEq_current {𝒯 : Set (Set T)} (A : N → Set T) {L0 L0' : U → T → Prop}
    (h : ProfileEq (Close 𝒯 (Set.range A)) L0 L0') (W : Finset N) :
    ProfileEq (Close 𝒯 (Set.range A)) (current L0 A W) (current L0' A W) := by
  intro u S hS
  rw [current, current, hits_restrict, hits_restrict]
  exact h u _ (inter_active_mem_close A hS W)

/-- Accept or withdraw a named report. -/
inductive Op (N : Type*)
  | accept (i : N)
  | withdraw (i : N)

def Op.apply [DecidableEq N] : Op N → Finset N → Finset N
  | .accept i, W => insert i W
  | .withdraw i, W => W.erase i

def applyOps [DecidableEq N] (ops : List (Op N)) (W : Finset N) : Finset N :=
  ops.foldl (fun W o => o.apply W) W

/-- **(2d) positive form.** The pair (active set, profile of the base on
`Close 𝒯 (range A)`) determines the current profile on `𝒯` after any sequence of
accept/withdraw operations. -/
theorem determined_after_ops [DecidableEq N] {𝒯 : Set (Set T)} (A : N → Set T)
    {L0 L0' : U → T → Prop} (h : ProfileEq (Close 𝒯 (Set.range A)) L0 L0')
    (W : Finset N) (ops : List (Op N)) :
    ProfileEq 𝒯 (current L0 A (applyOps ops W)) (current L0' A (applyOps ops W)) :=
  fun u S hS => profileEq_current A h _ u S (subset_close _ _ hS)

end Named

end Edits

/-- **(2d) counterexample.** One name `()` reporting `{true}`; bases `L0` (everything) and
`L0'` (only `true`). With `()` active the current relations are *equal* (so equal on any
profile), yet after withdrawing `()` the test `{false}` separates them. -/
theorem withdrawal_counterexample :
    let A : Unit → Set Bool := fun _ => {true}
    let L0 : Unit → Bool → Prop := fun _ _ => True
    let L0' : Unit → Bool → Prop := fun _ t => t = true
    let 𝒯 : Set (Set Bool) := {{false}}
    current L0 A {()} = current L0' A {()} ∧
    ProfileEq 𝒯 (current L0 A {()}) (current L0' A {()}) ∧
    ¬ ProfileEq 𝒯 (current L0 A (({()} : Finset Unit).erase ()))
      (current L0' A (({()} : Finset Unit).erase ())) := by
  intro A L0 L0' 𝒯
  have heq : current L0 A {()} = current L0' A {()} := by
    funext u t
    simp [current, restrict, active, A, L0, L0']
  refine ⟨heq, by rw [heq]; exact fun _ _ _ => Iff.rfl, ?_⟩
  intro h
  have := (h () {false} rfl).1 ⟨false, rfl, trivial, by simp [active]⟩
  obtain ⟨t, ht, h1, -⟩ := this
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact absurd h1 (by simp [L0'])

/-! ### (2e) Negating a question -/

inductive Ans | yes | no | inap
  deriving DecidableEq

namespace Ans

def neg : Ans → Ans
  | yes => no
  | no => yes
  | inap => inap

@[simp] theorem neg_neg (a : Ans) : a.neg.neg = a := by cases a <;> rfl

theorem neg_eq_iff (a b : Ans) : a.neg = b ↔ a = b.neg := by
  cases a <;> cases b <;> decide

/-- **(2e)** Membership in a negated field. -/
theorem mem_neg_image (F : Set Ans) (a : Ans) : a ∈ neg '' F ↔ neg a ∈ F := by
  constructor
  · rintro ⟨b, hb, rfl⟩; rwa [neg_neg]
  · intro h; exact ⟨neg a, h, neg_neg a⟩

end Ans

section Negation

variable {X Y T : Type*}

/-- **(2e)** The field of the negated question is the negated field. -/
theorem field_neg (Γ : X → Y → Prop) (q : X → Y → Ans) (E : Set X) (R : Set Y) :
    field Γ (fun x y => (q x y).neg) E R = Ans.neg '' field Γ q E R := by
  ext a
  rw [Ans.mem_neg_image]
  simp only [field, Set.mem_setOf_eq, Ans.neg_eq_iff]

/-- **(2e)** The test for `a` of the negated question is the test for `neg a` of the original. -/
theorem test_neg (C : T → Y → Prop) (g : T → Y → Ans) (R : Set Y) (a : Ans) :
    Test C (fun t y => (g t y).neg) R a = Test C g R a.neg := by
  ext t
  simp only [Test, Set.mem_setOf_eq, Ans.neg_eq_iff]

/-- The negated question is adequate for every interface adequate for the original. -/
theorem adequate_neg {Γ : X → Y → Prop} {q : X → Y → Ans} {τ : X → T}
    (h : Adequate Γ q τ) : Adequate Γ (fun x y => (q x y).neg) τ := by
  obtain ⟨C, g, hC, hg⟩ := h
  exact ⟨C, fun t y => (g t y).neg, hC, fun x y hΓ => congrArg Ans.neg (hg x y hΓ)⟩

end Negation

/-! ### (2f) What a failed yes test can mean -/

section Agree

variable {α : Type*}

/-- Agreement of two fields on an observation family. -/
def AgreeOn (𝒪 : Set (Set α)) (F F' : Set α) : Prop :=
  ∀ O ∈ 𝒪, (F ∩ O).Nonempty ↔ (F' ∩ O).Nonempty

theorem hits_mem_iff (F O : Set α) (u : Unit) :
    Hits (fun (_ : Unit) t => t ∈ F) u O ↔ (F ∩ O).Nonempty :=
  ⟨fun ⟨t, hO, hF⟩ => ⟨t, hF, hO⟩, fun ⟨t, hF, hO⟩ => ⟨t, hO, hF⟩⟩

theorem agreeOn_iff_profileEq (𝒪 : Set (Set α)) (F F' : Set α) :
    AgreeOn 𝒪 F F' ↔ ProfileEq 𝒪 (fun (_ : Unit) t => t ∈ F) (fun _ t => t ∈ F') := by
  simp only [AgreeOn, ProfileEq, hits_mem_iff]
  exact ⟨fun h _ => h, fun h => h ()⟩

/-- **(2f) general.** Agreement on `𝒪` forces agreement on `O'` (for all fields) iff `O'` is a
union of observations. -/
theorem agreeOn_imp_iff (𝒪 : Set (Set α)) (O' : Set α) :
    (∀ F F' : Set α, AgreeOn 𝒪 F F' → ((F ∩ O').Nonempty ↔ (F' ∩ O').Nonempty)) ↔
      O' ∈ UnionClosure 𝒪 := by
  constructor
  · intro h
    apply mem_unionClosure_of_forall (U := Unit)
    intro L L' hp u
    have e : ∀ L : Unit → α → Prop, L = fun _ t => t ∈ {t | L () t} := by
      intro L; funext v t; cases v; rfl
    rw [e L, e L'] at hp ⊢
    rw [hits_mem_iff, hits_mem_iff]
    exact h _ _ ((agreeOn_iff_profileEq _ _ _).2 hp)
  · intro hm F F' hag
    have := profileEq_of_subset_unionClosure (𝒮' := {O'})
      (Set.singleton_subset_iff.2 hm) ((agreeOn_iff_profileEq _ _ _).1 hag) () O' rfl
    rwa [hits_mem_iff, hits_mem_iff] at this

end Agree

namespace Ans

/-- The yes test and the test negation makes available. -/
def 𝒪₁ : Set (Set Ans) := {{yes}, {no}}
/-- ... plus the presupposition test. -/
def 𝒪₂ : Set (Set Ans) := {{yes}, {no}, {inap}}
/-- ... plus the universal (any answer at all) test. -/
def 𝒪₃ : Set (Set Ans) := {{yes}, {no}, Set.univ}

theorem fail_yes :
    ¬ ({no} ∩ {yes} : Set Ans).Nonempty ∧ ¬ ({inap} ∩ {yes} : Set Ans).Nonempty ∧
      ¬ ((∅ : Set Ans) ∩ {yes}).Nonempty := by
  simp

theorem O1_separation :
    ¬ AgreeOn 𝒪₁ {no} {inap} ∧ ¬ AgreeOn 𝒪₁ {no} ∅ ∧ AgreeOn 𝒪₁ {inap} ∅ := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := (h {no} (by simp [𝒪₁])).1 (by simp); simp at this
  · have := (h {no} (by simp [𝒪₁])).1 (by simp); simp at this
  · intro O hO
    simp only [𝒪₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hO
    rcases hO with rfl | rfl <;> simp

theorem O2_separation :
    ¬ AgreeOn 𝒪₂ {no} {inap} ∧ ¬ AgreeOn 𝒪₂ {no} ∅ ∧ ¬ AgreeOn 𝒪₂ {inap} ∅ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h {no} (by simp [𝒪₂])).1 (by simp); simp at this
  · have := (h {no} (by simp [𝒪₂])).1 (by simp); simp at this
  · have := (h {inap} (by simp [𝒪₂])).1 (by simp); simp at this

theorem O3_separation :
    ¬ AgreeOn 𝒪₃ {no} {inap} ∧ ¬ AgreeOn 𝒪₃ {no} ∅ ∧ ¬ AgreeOn 𝒪₃ {inap} ∅ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h {no} (by simp [𝒪₃])).1 (by simp); simp at this
  · have := (h {no} (by simp [𝒪₃])).1 (by simp); simp at this
  · have := (h Set.univ (by simp [𝒪₃])).1 (by simp); simp at this

/-- Via the general theorem: neither the presupposition test nor the universal test is a union of
the yes and no tests. -/
theorem inap_univ_not_mem_unionClosure_O1 :
    ({inap} : Set Ans) ∉ UnionClosure 𝒪₁ ∧ (Set.univ : Set Ans) ∉ UnionClosure 𝒪₁ := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := ((agreeOn_imp_iff 𝒪₁ {inap}).2 hm {inap} ∅ O1_separation.2.2).1 (by simp)
    simp at this
  · have := ((agreeOn_imp_iff 𝒪₁ Set.univ).2 hm {inap} ∅ O1_separation.2.2).1 (by simp)
    simp at this

end Ans

/-! ## 4. Reusing a replaced premise with a new partner -/

section Replace

variable {X Y A T : Type*}

/-- The replacing evidence: what survives deletion and satisfies `φ`. -/
def replEvidence (τ : X → T) (φ : T → Prop) (Rest : Set X) : Set X :=
  {x | x ∈ Rest ∧ φ (τ x)}

theorem mem_replEvidence {τ : X → T} {φ : T → Prop} {Rest : Set X} {x : X} :
    x ∈ replEvidence τ φ Rest ↔ x ∈ Rest ∧ φ (τ x) := Iff.rfl

/-- `φ` replaces `E` for partner `R`. -/
def Replaces (Γ : X → Y → Prop) (q : X → Y → A) (τ : X → T) (φ : T → Prop)
    (E Rest : Set X) (R : Set Y) : Prop :=
  (field Γ q E R).Nonempty ∧ ∃ a, ∀ b ∈ field Γ q (replEvidence τ φ Rest) R, b = a

theorem field_mono_left (Γ : X → Y → Prop) (q : X → Y → A) {E E' : Set X} (h : E ⊆ E')
    (R : Set Y) : field Γ q E R ⊆ field Γ q E' R :=
  fun _ ⟨x, hx, y, hy, hΓ, he⟩ => ⟨x, h hx, y, hy, hΓ, he⟩

/-- **(4)** If `φ` replaces `E` for `R`, both fields are the same singleton: the replacing answer
is `E`'s determined answer. -/
theorem replaces_answer {Γ : X → Y → Prop} {q : X → Y → A} {τ : X → T} {φ : T → Prop}
    {E Rest : Set X} {R : Set Y} (hE : E ⊆ Rest) (hφ : ∀ x ∈ E, φ (τ x))
    (h : Replaces Γ q τ φ E Rest R) :
    ∃ a, field Γ q E R = {a} ∧ field Γ q (replEvidence τ φ Rest) R = {a} := by
  obtain ⟨⟨b, hb⟩, a, ha⟩ := h
  have hsub : field Γ q E R ⊆ field Γ q (replEvidence τ φ Rest) R :=
    field_mono_left Γ q (E' := replEvidence τ φ Rest)
      (fun x hx => mem_replEvidence.2 ⟨hE hx, hφ x hx⟩) R
  have hba : b = a := ha b (hsub hb)
  subst hba
  exact ⟨b, Set.eq_singleton_iff_unique_mem.2 ⟨hb, fun c hc => ha c (hsub hc)⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨hsub hb, ha⟩⟩

theorem image_replEvidence (τ : X → T) (φ : T → Prop) (Rest : Set X) :
    τ '' replEvidence τ φ Rest = τ '' Rest ∩ {t | φ t} := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx, hφ⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hφ⟩
  · rintro ⟨⟨x, hx, rfl⟩, hφ⟩; exact ⟨x, ⟨hx, hφ⟩, rfl⟩

variable {Γ : X → Y → Prop} {q : X → Y → A} {τ : X → T} {C : T → Y → Prop} {g : T → Y → A}

/-- **(4)** Nonemptiness of `E`'s field for a new partner is read off the profile. -/
theorem field_nonempty_iff_meets (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (E : Set X) (R' : Set Y) :
    (field Γ q E R').Nonempty ↔ Meets (τ '' E) (⋃ a, Test C g R' a) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨t, htE, htS⟩ := (mem_field_iff_meets hC hg E R' a).1 ha
    exact ⟨t, htE, Set.mem_iUnion.2 ⟨a, htS⟩⟩
  · rintro ⟨t, htE, htS⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 htS
    exact ⟨a, (mem_field_iff_meets hC hg E R' a).2 ⟨t, htE, ha⟩⟩

/-- **(4)** The replacing field for a new partner is read off the profile. -/
theorem field_replEvidence_eq (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (φ : T → Prop) (Rest : Set X) (R' : Set Y) :
    field Γ q (replEvidence τ φ Rest) R' =
      {a | Meets (τ '' Rest ∩ {t | φ t}) (Test C g R' a)} := by
  ext a
  rw [mem_field_iff_meets hC hg, image_replEvidence]
  rfl

/-- **(4)** Whether `φ` replaces `E` for a partner is decided by the hitting profiles. -/
theorem replaces_iff_meets (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (φ : T → Prop) (E Rest : Set X) (R' : Set Y) :
    Replaces Γ q τ φ E Rest R' ↔
      Meets (τ '' E) (⋃ a, Test C g R' a) ∧
        ∃ a, ∀ b, Meets (τ '' Rest ∩ {t | φ t}) (Test C g R' b) → b = a := by
  rw [Replaces, field_nonempty_iff_meets hC hg, field_replEvidence_eq hC hg]
  rfl

end Replace

namespace ReplaceExample

/-- Every pair admissible; the answer is the partner's bit; interface the identity. -/
def rΓ : Bool → Bool → Prop := fun _ _ => True
def rq : Bool → Bool → Bool := fun _ y => y
def E : Set Bool := {true}
def Rest : Set Bool := Set.univ
def φ : Bool → Prop := fun t => t = true

/-- **(4) counterexample.** `φ` replaces `E` for partner `{true}` but not for the partner
`univ` (two answers), nor for the empty partner (empty field), with `E`, `Rest`, `φ`
unchanged. -/
theorem replaces_not_reusable :
    Replaces rΓ rq id φ E Rest {true} ∧ ¬ Replaces rΓ rq id φ E Rest Set.univ ∧
      ¬ Replaces rΓ rq id φ E Rest ∅ := by
  have hE : true ∈ field rΓ rq E ({true} : Set Bool) :=
    ⟨true, Set.mem_singleton true, true, Set.mem_singleton true, trivial, rfl⟩
  refine ⟨⟨⟨true, hE⟩, true, ?_⟩, ?_, ?_⟩
  · rintro b ⟨x, -, y, hy, -, rfl⟩
    exact hy
  · rintro ⟨-, a, ha⟩
    have hm : true ∈ replEvidence id φ Rest := mem_replEvidence.2 ⟨trivial, rfl⟩
    have h1 := ha true ⟨true, hm, true, trivial, trivial, rfl⟩
    have h2 := ha false ⟨true, hm, false, trivial, trivial, rfl⟩
    rw [← h2] at h1
    exact Bool.noConfusion h1
  · rintro ⟨hne, -⟩
    rw [field_empty_right] at hne
    exact Set.not_nonempty_empty hne

end ReplaceExample

end B020
