import Mathlib
import CascadeMemory.Withdrawal.Partners.Equivalence
import CascadeMemory.Language.GapCodes.PairCode
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import CascadeMemory.Withdrawal.Ledgers.Operations
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Adequate interfaces for constrained families; edits on hitting profiles

1. An interface `τ` is adequate when the constraint, and the question on admissible pairs, factor through it
   (`Adequate`).  For a nonempty answer type this says that `τ` identifies only parts that have the same admissible
   partners and the same answers (`adequate_iff`), and equivalently that the field depends on the left evidence only
   through its image (`adequate_iff_image`).  With an empty answer type the first equivalence can fail
   (`kerCond_not_adequate_degenerate`).  An empty partner empties the field (`field_empty_right`).
2. Edits on a hitting profile.  Equality of the profiles on the tests after every sequence of acceptances is equality of
   the profiles on the closure of the tests under intersection with the accepted sets (`profileEq_close_iff`).  The set
   of active reports and the profile of the base on this closure determine the profile after any acceptances and
   withdrawals of named reports (`determined_after_ops`); the current profile does not (`withdrawal_counterexample`).
   An interface adequate for a question is adequate for its negation (`adequate_neg`).  Agreement on the *yes* and *no*
   tests does not give agreement on *inapplicable* or on the test for any answer (`O1_separation`,
   `inap_univ_not_mem_unionClosure_O1`).
3. Whether evidence satisfying `φ` replaces `E` for a new partner is decided by hitting profiles (`replaces_iff_meets`);
   it can hold for one partner and fail for others (`replaces_not_reusable`).
-/

namespace Cascade.Withdrawal.Partners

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

/-! A set `P` of interface values *meets* a test `S` when `(P ∩ S).Nonempty`
(`Cascade.Contact.Relations.overlap`). -/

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

theorem adequate_iff [Nonempty A] :
    Adequate Γ q τ ↔ ∀ x x', τ x = τ x' →
      (∀ y, Γ x y ↔ Γ x' y) ∧ (∀ y, Γ x y → q x y = q x' y) :=
  ⟨kerCond_of_adequate, adequate_of_kerCond⟩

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

theorem adequate_iff_image [Nonempty A] :
    Adequate Γ q τ ↔ ∀ E E' R, τ '' E = τ '' E' → field Γ q E R = field Γ q E' R :=
  ⟨fun h => kerCond_iff_image.1 (kerCond_of_adequate h),
    fun h => adequate_of_kerCond (kerCond_iff_image.2 h)⟩

theorem mem_field_iff_meets {C : T → Y → Prop} {g : T → Y → A}
    (hC : ∀ x y, Γ x y ↔ C (τ x) y) (hg : ∀ x y, Γ x y → q x y = g (τ x) y)
    (E : Set X) (R : Set Y) (a : A) :
    a ∈ field Γ q E R ↔ (τ '' E ∩ Test C g R a).Nonempty := by
  constructor
  · rintro ⟨x, hx, y, hy, hΓ, rfl⟩
    exact ⟨τ x, ⟨x, hx, rfl⟩, y, hy, (hC x y).1 hΓ, (hg x y hΓ).symm⟩
  · rintro ⟨t, ⟨x, hx, rfl⟩, y, hy, hCt, hga⟩
    exact ⟨x, hx, y, hy, (hC x y).2 hCt, (hg _ _ ((hC x y).2 hCt)).trans hga⟩

variable (Γ q) in
/-- The kernel relation is an equivalence. -/
def KSetoid : Setoid X where
  r := K Γ q
  iseqv :=
    { refl := fun _ => ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
      symm := fun h => ⟨fun y => (h.1 y).symm, fun y hy => (h.2 y ((h.1 y).2 hy)).symm⟩
      trans := fun h1 h2 => ⟨fun y => (h1.1 y).trans (h2.1 y),
        fun y hy => (h1.2 y hy).trans (h2.2 y ((h1.1 y).1 hy))⟩ }

theorem quotient_adequate [Nonempty A] :
    Adequate Γ q (Quotient.mk (KSetoid Γ q)) :=
  adequate_of_kerCond fun _ _ h => Quotient.exact h

theorem adequate_iff_quotient [Nonempty A] :
    Adequate Γ q τ ↔ ∀ x x', τ x = τ x' →
      Quotient.mk (KSetoid Γ q) x = Quotient.mk (KSetoid Γ q) x' :=
  ⟨fun h x x' hx => Quotient.sound (kerCond_of_adequate h x x' hx),
    fun h => adequate_of_kerCond fun x x' hx => Quotient.exact (h x x' hx)⟩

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

/-! ### An empty partner empties the field -/

theorem field_empty_right (E : Set X) : field Γ q E (∅ : Set Y) = ∅ := by
  ext a; simp [field]

end Field

/-! ### Example: an answer that depends on the referent -/

namespace Pipeline

/-- Referents: `A` and `A2` stand for one pipe, `B` for the drain. -/
inductive Ref | A | A2 | B
  deriving DecidableEq

instance : Fintype Ref := ⟨{Ref.A, Ref.A2, Ref.B}, by intro x; cases x <;> simp⟩

/-- A pair `p` is `(routeA, routeB)`.  The only excluded combination is the referent `B` with `routeB = true`. -/
abbrev pΓ (x : Ref) (p : Bool × Bool) : Prop := ¬(x = Ref.B ∧ p.2 = true)

/-- The route of the referent. -/
def pq (x : Ref) (p : Bool × Bool) : Bool := if x = Ref.B then p.2 else p.1

/-- Whether the referent is the drain. -/
def drain (x : Ref) : Bool := decide (x = Ref.B)

theorem drain_adequate : Adequate pΓ pq drain :=
  ⟨fun t p => ¬(t = true ∧ p.2 = true), fun t p => if t = true then p.2 else p.1,
    by decide, by decide⟩

theorem drain_not_injective : drain Ref.A = drain Ref.A2 ∧ Ref.A ≠ Ref.A2 := by decide

theorem const_not_adequate : ¬ Adequate pΓ pq (fun _ : Ref => ()) := by
  intro h
  have := ((kerCond_of_adequate h Ref.A Ref.B rfl).1 (false, true)).1 (by decide)
  exact this (by decide)

end Pipeline

/-! ## 2. Edits on a hitting profile -/

section Edits

open Ledgers.EntryLedger (runOps)

variable {U T : Type*}

/-- Acceptance of the report `A`; acceptance of its negation is `restrict L Aᶜ`. -/
def restrict (L : U → T → Prop) (A : Set T) : U → T → Prop := fun u t => L u t ∧ t ∈ A

theorem hits_restrict (L : U → T → Prop) (A : Set T) (u : U) (S : Set T) :
    Hits (restrict L A) u S ↔ Hits L u (S ∩ A) :=
  ⟨fun ⟨t, ⟨hL, hA⟩, hS⟩ => ⟨t, hL, hS, hA⟩, fun ⟨t, hL, hS, hA⟩ => ⟨t, ⟨hL, hA⟩, hS⟩⟩

theorem profileEq_restrict_iff (𝒯 : Set (Set T)) (A : Set T) (L L' : U → T → Prop) :
    ProfileEq 𝒯 (restrict L A) (restrict L' A) ↔ ProfileEq ((· ∩ A) '' 𝒯) L L' := by
  constructor
  · rintro h u _ ⟨S, hS, rfl⟩
    exact (hits_restrict L A u S).symm.trans ((h u S hS).trans (hits_restrict L' A u S))
  · intro h u S hS
    exact (hits_restrict L A u S).trans ((h u _ ⟨S, hS, rfl⟩).trans (hits_restrict L' A u S).symm)

theorem restrict_performable_iff [Nonempty U] (𝒯 : Set (Set T)) (A : Set T) :
    (∀ L L' : U → T → Prop, ProfileEq 𝒯 L L' → ProfileEq 𝒯 (restrict L A) (restrict L' A)) ↔
      ∀ S ∈ 𝒯, S ∩ A ∈ UnionClosure 𝒯 := by
  simp_rw [profileEq_restrict_iff]
  rw [profileEq_imp_iff_subset_unionClosure]
  exact ⟨fun h S hS => h ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, e⟩ => e ▸ h S hS⟩

/-! ### Edit closure -/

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

/-- The intersection of a list of reports. -/
def meetAll (w : List (Set T)) : Set T := {t | ∀ A ∈ w, t ∈ A}

theorem inter_meetAll_cons (S A : Set T) (w : List (Set T)) :
    S ∩ meetAll w ∩ A = S ∩ meetAll (A :: w) := by
  ext t; simp only [meetAll, Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_cons]
  constructor
  · rintro ⟨⟨hS, hw⟩, hA⟩; exact ⟨hS, fun B hB => hB.elim (fun e => e ▸ hA) (hw B)⟩
  · rintro ⟨hS, hw⟩; exact ⟨⟨hS, fun B hB => hw B (Or.inr hB)⟩, hw A (Or.inl rfl)⟩

theorem hits_restrictList (L : U → T → Prop) (w : List (Set T)) (u : U) (S : Set T) :
    Hits (runOps restrict L w) u S ↔ Hits L u (S ∩ meetAll w) := by
  induction w generalizing L with
  | nil =>
    have : S ∩ meetAll ([] : List (Set T)) = S := by ext; simp [meetAll]
    rw [this]; rfl
  | cons A w ih =>
    show Hits (runOps restrict (restrict L A) w) u S ↔ _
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

theorem profileEq_close_iff (𝒯 𝒜 : Set (Set T)) (L L' : U → T → Prop) :
    (∀ w : List (Set T), (∀ A ∈ w, A ∈ 𝒜) →
        ProfileEq 𝒯 (runOps restrict L w) (runOps restrict L' w)) ↔
      ProfileEq (Close 𝒯 𝒜) L L' := by
  constructor
  · intro h u S hS
    obtain ⟨S0, h0, w, hw, rfl⟩ := (mem_close_iff 𝒯 𝒜 S).1 hS
    exact (hits_restrictList L w u S0).symm.trans ((h w hw u S0 h0).trans (hits_restrictList L' w u S0))
  · intro h w hw u S hS
    exact (hits_restrictList L w u S).trans
      ((h u _ ((mem_close_iff 𝒯 𝒜 _).2 ⟨S, hS, w, hw, rfl⟩)).trans (hits_restrictList L' w u S).symm)

theorem profileEq_close_restrict {𝒯 𝒜 : Set (Set T)} {L L' : U → T → Prop}
    (h : ProfileEq (Close 𝒯 𝒜) L L') {A : Set T} (hA : A ∈ 𝒜) :
    ProfileEq (Close 𝒯 𝒜) (restrict L A) (restrict L' A) := by
  intro u S hS
  exact (hits_restrict L A u S).trans ((h u _ (close_inter hS hA)).trans (hits_restrict L' A u S).symm)

variable (U) in
/-- Equal saved profiles on `𝒮` keep the profiles on `𝒯` equal after every sequence of acceptances from `𝒜`. -/
def PreservesAnswers (𝒯 𝒜 𝒮 : Set (Set T)) : Prop :=
  ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' →
    ∀ w : List (Set T), (∀ A ∈ w, A ∈ 𝒜) → ProfileEq 𝒯 (runOps restrict L w) (runOps restrict L' w)

variable (U) in
/-- Equal saved profiles on `𝒮` stay equal after each acceptance from `𝒜`. -/
def PerformsEdits (𝒜 𝒮 : Set (Set T)) : Prop :=
  ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' →
    ∀ A ∈ 𝒜, ProfileEq 𝒮 (restrict L A) (restrict L' A)

theorem close_promises (𝒯 𝒜 : Set (Set T)) :
    PreservesAnswers U 𝒯 𝒜 (Close 𝒯 𝒜) ∧ PerformsEdits U 𝒜 (Close 𝒯 𝒜) :=
  ⟨fun L L' h => (profileEq_close_iff 𝒯 𝒜 L L').2 h,
    fun _ _ h _ hA => profileEq_close_restrict h hA⟩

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

/-! ### Withdrawal of named reports -/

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

theorem profileEq_current {𝒯 : Set (Set T)} (A : N → Set T) {L0 L0' : U → T → Prop}
    (h : ProfileEq (Close 𝒯 (Set.range A)) L0 L0') (W : Finset N) :
    ProfileEq (Close 𝒯 (Set.range A)) (current L0 A W) (current L0' A W) := by
  intro u S hS
  exact (hits_restrict L0 _ u S).trans
    ((h u _ (inter_active_mem_close A hS W)).trans (hits_restrict L0' _ u S).symm)

theorem determined_after_ops [DecidableEq N] {𝒯 : Set (Set T)} (A : N → Set T)
    {L0 L0' : U → T → Prop} (h : ProfileEq (Close 𝒯 (Set.range A)) L0 L0')
    (W : Finset N) (ops : List (Ledgers.Operations.Op N)) :
    ProfileEq 𝒯 (current L0 A (Ledgers.Operations.run ops W))
      (current L0' A (Ledgers.Operations.run ops W)) :=
  fun u S hS => profileEq_current A h _ u S (subset_close _ _ hS)

end Named

end Edits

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
  have := (h () {false} rfl).1 ⟨false, ⟨trivial, by simp [active]⟩, rfl⟩
  obtain ⟨t, ⟨h1, -⟩, ht⟩ := this
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact absurd h1 (by simp [L0'])

/-! ### Negating a question -/

open Language.GapCodes (neg neg_neg)

namespace Answers

open Cascade.Ans (yes no inapplicable)

theorem neg_eq_iff (a b : Ans) : neg a = b ↔ a = neg b := by
  cases a <;> cases b <;> decide

theorem mem_neg_image (F : Set Ans) (a : Ans) : a ∈ neg '' F ↔ neg a ∈ F := by
  constructor
  · rintro ⟨b, hb, rfl⟩; rwa [neg_neg]
  · intro h; exact ⟨neg a, h, neg_neg a⟩

end Answers

section Negation

variable {X Y T : Type*}

theorem field_neg (Γ : X → Y → Prop) (q : X → Y → Ans) (E : Set X) (R : Set Y) :
    field Γ (fun x y => neg (q x y)) E R = neg '' field Γ q E R := by
  ext a
  rw [Answers.mem_neg_image]
  simp only [field, Set.mem_setOf_eq, Answers.neg_eq_iff]

theorem test_neg (C : T → Y → Prop) (g : T → Y → Ans) (R : Set Y) (a : Ans) :
    Test C (fun t y => neg (g t y)) R a = Test C g R (neg a) := by
  ext t
  simp only [Test, Set.mem_setOf_eq, Answers.neg_eq_iff]

theorem adequate_neg {Γ : X → Y → Prop} {q : X → Y → Ans} {τ : X → T}
    (h : Adequate Γ q τ) : Adequate Γ (fun x y => neg (q x y)) τ := by
  obtain ⟨C, g, hC, hg⟩ := h
  exact ⟨C, fun t y => neg (g t y), hC, fun x y hΓ => congrArg neg (hg x y hΓ)⟩

end Negation

/-! ### What the yes and no tests tell apart -/

open FutureTests.Calculus (Same Hit hit_iff_covered)

section Agree

variable {α : Type*}

/-! Two fields agree on a family `𝒪` of observations when they meet the same members of it:
`Cascade.FutureTests.Calculus.Same`. -/

theorem same_iff_profileEq (𝒪 : Set (Set α)) (F F' : Set α) :
    Same 𝒪 F F' ↔ ProfileEq 𝒪 (fun (_ : Unit) t => t ∈ F) (fun _ t => t ∈ F') :=
  ⟨fun h _ => h, fun h => h ()⟩

end Agree

namespace Answers

open Cascade.Ans (yes no inapplicable)

/-- The *yes* and *no* tests. -/
def 𝒪₁ : Set (Set Ans) := {{yes}, {no}}
theorem O1_separation :
    ¬ Same 𝒪₁ {no} {inapplicable} ∧ ¬ Same 𝒪₁ {no} ∅ ∧ Same 𝒪₁ {inapplicable} ∅ := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := (h {no} (by simp [𝒪₁])).1 (by simp [Hit]); simp [Hit] at this
  · have := (h {no} (by simp [𝒪₁])).1 (by simp [Hit]); simp [Hit] at this
  · intro O hO
    simp only [𝒪₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hO
    rcases hO with rfl | rfl <;> simp [Hit]

theorem inap_univ_not_mem_unionClosure_O1 :
    ({inapplicable} : Set Ans) ∉ UnionClosure 𝒪₁ ∧
      (Set.univ : Set Ans) ∉ UnionClosure 𝒪₁ := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := ((hit_iff_covered 𝒪₁ {inapplicable}).2 ((mem_unionClosure_iff_covered _ _).1 hm) {inapplicable} ∅
      O1_separation.2.2).1 (by simp [Hit])
    simp [Hit] at this
  · have := ((hit_iff_covered 𝒪₁ Set.univ).2 ((mem_unionClosure_iff_covered _ _).1 hm) {inapplicable} ∅
      O1_separation.2.2).1 (by simp [Hit])
    simp [Hit] at this

end Answers

/-! ## 3. Replacing a premise, for a given partner and for a new one -/

section Replace

variable {X Y A T : Type*}

/-- The members of `Rest` whose interface value satisfies `φ`. -/
def replEvidence (τ : X → T) (φ : T → Prop) (Rest : Set X) : Set X :=
  {x | x ∈ Rest ∧ φ (τ x)}

theorem mem_replEvidence {τ : X → T} {φ : T → Prop} {Rest : Set X} {x : X} :
    x ∈ replEvidence τ φ Rest ↔ x ∈ Rest ∧ φ (τ x) := Iff.rfl

/-- `φ` replaces `E` for the partner `R`: `E` has an answer, and the evidence in `Rest` that satisfies `φ` has at most
one.  That `E ⊆ Rest` and that `φ` holds on `E` are not included; with them the answers agree (`replaces_answer`). -/
def Replaces (Γ : X → Y → Prop) (q : X → Y → A) (τ : X → T) (φ : T → Prop)
    (E Rest : Set X) (R : Set Y) : Prop :=
  (field Γ q E R).Nonempty ∧ ∃ a, ∀ b ∈ field Γ q (replEvidence τ φ Rest) R, b = a

theorem field_mono_left (Γ : X → Y → Prop) (q : X → Y → A) {E E' : Set X} (h : E ⊆ E')
    (R : Set Y) : field Γ q E R ⊆ field Γ q E' R :=
  fun _ ⟨x, hx, y, hy, hΓ, he⟩ => ⟨x, h hx, y, hy, hΓ, he⟩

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

theorem field_nonempty_iff_meets (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (E : Set X) (R' : Set Y) :
    (field Γ q E R').Nonempty ↔ (τ '' E ∩ ⋃ a, Test C g R' a).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨t, htE, htS⟩ := (mem_field_iff_meets hC hg E R' a).1 ha
    exact ⟨t, htE, Set.mem_iUnion.2 ⟨a, htS⟩⟩
  · rintro ⟨t, htE, htS⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 htS
    exact ⟨a, (mem_field_iff_meets hC hg E R' a).2 ⟨t, htE, ha⟩⟩

theorem field_replEvidence_eq (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (φ : T → Prop) (Rest : Set X) (R' : Set Y) :
    field Γ q (replEvidence τ φ Rest) R' =
      {a | (τ '' Rest ∩ {t | φ t} ∩ Test C g R' a).Nonempty} := by
  ext a
  rw [mem_field_iff_meets hC hg, image_replEvidence]
  rfl

theorem replaces_iff_meets (hC : ∀ x y, Γ x y ↔ C (τ x) y)
    (hg : ∀ x y, Γ x y → q x y = g (τ x) y) (φ : T → Prop) (E Rest : Set X) (R' : Set Y) :
    Replaces Γ q τ φ E Rest R' ↔
      (τ '' E ∩ ⋃ a, Test C g R' a).Nonempty ∧
        ∃ a, ∀ b, (τ '' Rest ∩ {t | φ t} ∩ Test C g R' b).Nonempty → b = a := by
  rw [Replaces, field_nonempty_iff_meets hC hg, field_replEvidence_eq hC hg]
  rfl

end Replace

namespace Examples.Replacement

def rΓ : Bool → Bool → Prop := fun _ _ => True
def rq : Bool → Bool → Bool := fun _ y => y
def E : Set Bool := {true}
def Rest : Set Bool := Set.univ
def φ : Bool → Prop := fun t => t = true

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

end Examples.Replacement

end Cascade.Withdrawal.Partners
