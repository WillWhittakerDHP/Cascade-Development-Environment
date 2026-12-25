import Cascade.Support
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Withdrawal.Exclusion
import Mathlib.Tactic

/-!
# The coordinates a question depends on, over a family of readings

A background family `D ⊆ ι → β` is any set of readings: a full product, a box, or a correlated family.  A set `J` of
coordinates *determines* a question `f : (ι → β) → γ` on `D` when members of `D` that agree on `J` have the same answer.
The **pair catalogue** of `(D, f)` is a catalogue in the sense of `Cascade.Support`: its situations are the pairs of
members of `D` with different answers (`Cascade.Inquiry.RestrictionFutures.Delta f D`), its premise `i` says that the
pair agrees at `i`, its question is constant and every answer is to be excluded.

A set excludes in it exactly when it determines (`pExcludes_iff`), the supports are the minimal determining sets
(`pSupport_iff`), and a premise is `Cascade.Support.Essential` exactly when a single flip inside `D` changes the answer
(`pEssential_iff_flip`).  `PRelevant` is `Cascade.Support.Relevant` for this catalogue: `PRelevant D f i` exactly when
`i` lies in some minimal determining set (`pRelevant_iff_minDet`).  With finitely many coordinates:

* `Flip D f i` exactly when `i` lies in every minimal determining set (`flip_iff_forall_minDet`);
* `PRelevant D f i` exactly when some `J` without `i` does not determine while `J ∪ {i}` does
  (`pRelevant_iff_setFlip`), and exactly when two members of `D` with different answers exist such that what they share,
  together with `i`, determines (`pRelevant_iff_pairFlip`).

If the flips determine, they are the only minimal determining set (`minDet_iff_eq_flip`).

A coordinate is a flip on `D` exactly when it is a flip, on the full product, of every extension of `f` from `D`
(`flip_iff_forall_extension`).

**Graft-closed families**, closed under copying one coordinate of a member into another, include full products and
boxes.  There a relevant coordinate is a flip and a minimal determining set is the set of flips, with no finiteness
(`flip_of_pRelevant`, `graft_minDet_eq_flip`), and given a finite determining set the flips form the least determining
set and the only support (`graft_least`, `graft_support_unique`).  On a correlated family this can fail: for
the question `x a` on the readings with `x a = x b` there is no flip, and `{a}` and `{b}` are minimal determining sets
(`equal_coordinates`).

**Premises switched on and off** (`flip_cube_iff_relevant`): for a finite catalogue, a premise is a single flip of the
exclusion, as a function of the premises that are present, exactly when it is relevant.  It need not be essential
(`alternatives_flip_not_essential`).
-/

namespace Cascade.Support.Relevance
open Cascade.Support
open Cascade.Inquiry.RestrictionFutures (Delta)

section General
variable {ι β γ : Type} (D : Set (ι → β)) (f : (ι → β) → γ)

/-- Premise `i` of the pair catalogue: the pair agrees at `i`. -/
def pairPrem (i : ι) (xy : (ι → β) × (ι → β)) : Prop := xy.1 i = xy.2 i

/-- `J` determines `f` on `D` (functional dependence `J → f`, dependence atom `=(J, f)`).  The values at a coordinate
may have a type that depends on it. -/
def Determines {β : ι → Type} {γ : Type} (D : Set (∀ i, β i)) (f : (∀ i, β i) → γ) (J : Set ι) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y

/-- A minimal determining set.  With `D` read as a relation instance, the coordinates as its attributes and `f = id`,
these are the candidate keys of that instance. -/
def MinDet (S : Set ι) : Prop := Determines D f S ∧ ∀ T, T ⊂ S → ¬ Determines D f T

/-- **Single-flip sensitivity inside `D`**: two members of `D` that differ at most at `i` have different answers. -/
def Flip (i : ι) : Prop := ∃ x ∈ D, ∃ y ∈ D, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

/-- The coordinates where two readings agree. -/
def Agree (x y : ι → β) : Set ι := {j | x j = y j}

/-- `i` is a relevant premise of the pair catalogue (`Cascade.Support.Relevant`). -/
abbrev PRelevant (i : ι) : Prop :=
  Cascade.Support.Relevant (Delta f D) pairPrem (fun _ => ()) Set.univ Set.univ i

variable {D f}

theorem pExcludes_iff (J : Set ι) :
    Excludes (Delta f D) pairPrem (fun _ => ()) Set.univ J ↔ Determines D f J := by
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    exact h (x, y) ⟨⟨hx, hy, hne⟩, fun i hi => hJ i hi⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hne⟩, hJ⟩ -
    exact hne (h x hx y hy hJ)

theorem Determines.mono {β : ι → Type} {γ : Type} {D : Set (∀ i, β i)} {f : (∀ i, β i) → γ} {J K : Set ι}
    (h : Determines D f J) (hJK : J ⊆ K) : Determines D f K :=
  fun x hx y hy hK => h x hx y hy fun i hi => hK i (hJK hi)

theorem determines_univ : Determines D f Set.univ := by
  intro x _ y _ h
  rw [show x = y from funext fun i => h i trivial]

theorem pSupport_iff (S : Set ι) :
    IsSupport (Delta f D) pairPrem (fun _ => ()) Set.univ Set.univ S ↔ MinDet D f S := by
  unfold IsSupport MinDet
  simp only [pExcludes_iff, Set.subset_univ, true_and]

theorem pEssential_iff_flip (i : ι) :
    Cascade.Support.Essential (Delta f D) pairPrem (fun _ => ()) Set.univ Set.univ i ↔ Flip D f i := by
  unfold Cascade.Support.Essential
  simp only [Set.mem_univ, true_and, pExcludes_iff]
  constructor
  · rintro ⟨-, h⟩
    by_contra hn
    apply h
    intro x hx y hy hJ
    by_contra hne
    exact hn ⟨x, hx, y, hy, fun j hj => hJ j ⟨trivial, hj⟩, hne⟩
  · rintro ⟨x, hx, y, hy, hag, hne⟩
    exact ⟨determines_univ, fun h => hne (h x hx y hy fun j hj => hag j hj.2)⟩

theorem pRelevant_iff_minDet (i : ι) : PRelevant D f i ↔ ∃ S, MinDet D f S ∧ i ∈ S :=
  ⟨fun ⟨S, hS, hi⟩ => ⟨S, (pSupport_iff S).1 hS, hi⟩,
   fun ⟨S, hS, hi⟩ => ⟨S, (pSupport_iff S).2 hS, hi⟩⟩

theorem flip_mem_of_determines {E : Set ι} (h : Determines D f E) {i : ι} (hi : Flip D f i) :
    i ∈ E := by
  by_contra hn
  obtain ⟨x, hx, y, hy, hag, hne⟩ := hi
  exact hne (h x hx y hy fun j hj => hag j fun e => hn (e ▸ hj))

theorem flip_iff_forall_minDet [Fintype ι] [DecidableEq ι] (i : ι) :
    Flip D f i ↔ ∀ S, MinDet D f S → i ∈ S := by
  rw [← pEssential_iff_flip]
  have hx : Excludes (Delta f D) pairPrem (fun _ => ()) Set.univ ↑(Finset.univ : Finset ι) := by
    rw [Finset.coe_univ, pExcludes_iff]; exact determines_univ
  have h := essential_iff_forall_support Finset.univ hx (p := i)
  rw [Finset.coe_univ] at h
  refine h.trans ?_
  simp only [Finset.mem_univ, true_and]
  exact forall_congr' fun S => imp_congr_left (pSupport_iff S)

theorem pRelevant_iff_setFlip [Finite ι] (i : ι) :
    PRelevant D f i ↔
      ∃ J : Set ι, i ∉ J ∧ Determines D f (insert i J) ∧ ¬ Determines D f J := by
  refine (Withdrawal.mem_ground_iff_insert (p := i) Withdrawal.isUpperSet_excluding
    (Withdrawal.minComplete_of_finite _ (Set.toFinite Set.univ))).trans ?_
  simp [Withdrawal.Excluding, pExcludes_iff]

theorem pRelevant_iff_pairFlip [Fintype ι] [DecidableEq ι] (i : ι) :
    PRelevant D f i ↔
      ∃ x ∈ D, ∃ y ∈ D, f x ≠ f y ∧ Determines D f (insert i (Agree x y)) := by
  rw [pRelevant_iff_setFlip]
  constructor
  · rintro ⟨J, -, hdet, hnd⟩
    simp only [Determines, not_forall] at hnd
    obtain ⟨x, hx, y, hy, hag, hne⟩ := hnd
    exact ⟨x, hx, y, hy, hne, hdet.mono (Set.insert_subset_insert fun j hj => hag j hj)⟩
  · rintro ⟨x, hx, y, hy, hne, hdet⟩
    refine ⟨Agree x y \ {i}, fun h => h.2 rfl, ?_, ?_⟩
    · rw [Set.insert_sdiff_singleton]; exact hdet
    · exact fun h => hne (h x hx y hy fun j hj => hj.1)

theorem minDet_iff_eq_flip (h : Determines D f {i | Flip D f i}) (S : Set ι) :
    MinDet D f S ↔ S = {i | Flip D f i} := by
  simpa only [pEssential_iff_flip, pSupport_iff] using
    Withdrawal.isSupport_iff_eq_essential (base := Delta f D) (prem := pairPrem) (q := fun _ => ()) (X := Set.univ)
      (C := Set.univ) (by simpa only [pEssential_iff_flip, pExcludes_iff] using h) S

theorem pRelevant_of_flip [DecidableEq ι] (R : Finset ι) (hR : Determines D f ↑R) {i : ι}
    (h : Flip D f i) : PRelevant D f i := by
  obtain ⟨S, -, hS⟩ := exists_support (C := Set.univ) R (Set.subset_univ _) ((pExcludes_iff _).2 hR)
  exact ⟨↑S, hS, ((pEssential_iff_flip i).2 h).mem_support hS⟩

theorem empty_family_not_relevant (i : ι) : ¬ PRelevant (∅ : Set (ι → β)) f i := by
  intro h
  obtain ⟨S, hS, hi⟩ := (pRelevant_iff_minDet i).1 h
  exact hS.2 ∅ (Set.empty_ssubset.2 ⟨i, hi⟩) (fun x hx => absurd hx (Set.notMem_empty x))

theorem flip_iff_forall_extension (i : ι) :
    Flip D f i ↔ ∀ g : (ι → β) → γ, (∀ x ∈ D, g x = f x) → Flip Set.univ g i := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, hag, hne⟩ g hg
    exact ⟨x, trivial, y, trivial, hag, by rw [hg x hx, hg y hy]; exact hne⟩
  · intro h
    by_contra hn
    have nf : ∀ x ∈ D, ∀ y ∈ D, (∀ j, j ≠ i → x j = y j) → f x = f y := by
      intro x hx y hy hag; by_contra hne; exact hn ⟨x, hx, y, hy, hag, hne⟩
    obtain ⟨z0, -, -⟩ := h f fun _ _ => rfl
    let c : γ := f z0
    let g : (ι → β) → γ := fun z =>
      if hz : ∃ x ∈ D, ∀ j, j ≠ i → x j = z j then f (Classical.choose hz) else c
    have hg : ∀ x ∈ D, g x = f x := by
      intro x hx
      have hz : ∃ x' ∈ D, ∀ j, j ≠ i → x' j = x j := ⟨x, hx, fun _ _ => rfl⟩
      simp only [g, dite_eq_left hz]
      obtain ⟨h1, h2⟩ := Classical.choose_spec hz
      exact nf _ h1 x hx h2
    obtain ⟨z, -, z', -, hag, hne⟩ := h g hg
    apply hne
    have hiff : (∃ x ∈ D, ∀ j, j ≠ i → x j = z j) ↔ (∃ x ∈ D, ∀ j, j ≠ i → x j = z' j) :=
      ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, fun j hj => (e j hj).trans (hag j hj)⟩,
       fun ⟨x, hx, e⟩ => ⟨x, hx, fun j hj => (e j hj).trans (hag j hj).symm⟩⟩
    by_cases hz : ∃ x ∈ D, ∀ j, j ≠ i → x j = z j
    · have hz' := hiff.1 hz
      simp only [g, dite_eq_left hz, dite_eq_left hz']
      obtain ⟨a1, a2⟩ := Classical.choose_spec hz
      obtain ⟨b1, b2⟩ := Classical.choose_spec hz'
      exact nf _ a1 _ b1 fun j hj => (a2 j hj).trans ((hag j hj).trans (b2 j hj).symm)
    · have hz' : ¬ ∃ x ∈ D, ∀ j, j ≠ i → x j = z' j := fun h => hz (hiff.2 h)
      simp only [g, dite_eq_right hz, dite_eq_right hz']

end General

/-! ## Graft-closed families: products and boxes -/

section Graft
variable {ι β γ : Type} [DecidableEq ι] {D : Set (ι → β)} {f : (ι → β) → γ}

/-- `D` is closed under grafting one coordinate of a member into another member. -/
def GraftClosed {ι β : Type*} [DecidableEq ι] (D : Set (ι → β)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i, Function.update x i (y i) ∈ D

theorem graftClosed_univ : GraftClosed (Set.univ : Set (ι → β)) := fun _ _ _ _ _ => trivial

theorem graftClosed_box (K : ι → Set β) : GraftClosed {x : ι → β | ∀ i, x i ∈ K i} := by
  intro x hx y hy i j
  by_cases h : j = i
  · subst h; simpa using hy j
  · simpa [h] using hx j

theorem flip_of_pRelevant (hD : GraftClosed D) {i : ι} (h : PRelevant D f i) :
    Flip D f i := by
  obtain ⟨S, hS, hiS⟩ := h
  have hm := (pSupport_iff S).1 hS
  have hnd := hm.2 _ (Set.sdiff_singleton_ssubset.2 hiS)
  simp only [Determines, not_forall] at hnd
  obtain ⟨x, hx, y, hy, hag, hne⟩ := hnd
  refine ⟨x, hx, Function.update x i (y i), hD x hx y hy i, fun j hj => by simp [hj], ?_⟩
  have e : f (Function.update x i (y i)) = f y := hm.1 _ (hD x hx y hy i) y hy fun j hj => by
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]; exact hag j ⟨hj, hji⟩
  rw [e]; exact hne

theorem graft_minDet_eq_flip (hD : GraftClosed D) {S : Set ι} (hS : MinDet D f S) : S = {i | Flip D f i} :=
  Set.Subset.antisymm (fun _ hi => flip_of_pRelevant hD ((pRelevant_iff_minDet _).2 ⟨S, hS, hi⟩))
    fun _ => flip_mem_of_determines hS.1

theorem graft_relevant_iff_flip (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R)
    (i : ι) : PRelevant D f i ↔ Flip D f i :=
  ⟨flip_of_pRelevant hD, pRelevant_of_flip R hR⟩

theorem graft_least (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R) :
    Determines D f {i | Flip D f i} ∧ ∀ E, Determines D f E → {i | Flip D f i} ⊆ E := by
  refine ⟨?_, fun E hE i hi => flip_mem_of_determines hE hi⟩
  obtain ⟨S, -, hS⟩ := exists_support (C := Set.univ) R (Set.subset_univ _) ((pExcludes_iff _).2 hR)
  refine ((pSupport_iff _).1 hS).1.mono fun i hi => ?_
  exact flip_of_pRelevant hD ⟨_, hS, hi⟩

theorem graft_support_unique (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R)
    (S : Set ι) : MinDet D f S ↔ S = {i | Flip D f i} :=
  minDet_iff_eq_flip (graft_least hD R hR).1 S

/-! ### Full products -/

theorem product [Fintype ι] (i : ι) :
    (PRelevant (Set.univ : Set (ι → β)) f i ↔ Flip Set.univ f i) ∧
    Determines (Set.univ : Set (ι → β)) f {j | Flip Set.univ f j} ∧
    (∀ E, Determines (Set.univ : Set (ι → β)) f E → {j | Flip Set.univ f j} ⊆ E) ∧
    (∀ S, MinDet (Set.univ : Set (ι → β)) f S ↔ S = {j | Flip Set.univ f j}) := by
  have hR : Determines (Set.univ : Set (ι → β)) f ↑(Finset.univ : Finset ι) := by
    rw [Finset.coe_univ]; exact determines_univ
  exact ⟨graft_relevant_iff_flip graftClosed_univ _ hR i,
    (graft_least graftClosed_univ _ hR).1, (graft_least graftClosed_univ _ hR).2,
    graft_support_unique graftClosed_univ _ hR⟩

end Graft

/-! ### Gates on a full product -/

section Product
variable {ι β γ : Type} {f : (ι → β) → γ}

theorem flip_least_of_finite [DecidableEq ι] (R : Finset ι) (hR : Determines Set.univ f ↑R) :
    Determines Set.univ f {i | Flip Set.univ f i} ∧
      ∀ E, Determines Set.univ f E → {i | Flip Set.univ f i} ⊆ E :=
  graft_least graftClosed_univ R hR

/-- A reading lies within a contract box. -/
def Within {ι β : Type*} (K : ι → β → Prop) (σ : ι → β) : Prop := ∀ i, K i (σ i)

/-- The box `K` attains the value that `f` takes at `σ`. -/
def Faithful {ι β γ : Type*} (f : (ι → β) → γ) (K : ι → β → Prop) (σ : ι → β) : Prop := ∃ τ, Within K τ ∧ f τ = f σ

/-- The gate `E` is **sound** for the box `K`: a reading within `K` at every coordinate of `E`
gives a value that some reading within `K` everywhere also gives. -/
def GateSound {ι β γ : Type*} (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) → Faithful f K σ₀

theorem flip_gate_sound [DecidableEq ι] (R : Finset ι) (hR : Determines Set.univ f ↑R)
    (K : ι → β → Prop) (hK : ∀ i, ∃ b, K i b) : GateSound f {i | Flip Set.univ f i} K := by
  classical
  intro σ₀ h0
  let τ : ι → β := fun j => if Flip Set.univ f j then σ₀ j else Classical.choose (hK j)
  refine ⟨τ, fun j => ?_, ?_⟩
  · by_cases hj : Flip Set.univ f j
    · simp only [τ, hj, ↓reduceIte]; exact h0 j hj
    · simp only [τ, hj, ↓reduceIte]; exact Classical.choose_spec (hK j)
  · exact (flip_least_of_finite R hR).1 τ trivial σ₀ trivial
      fun j hj => by simp [τ, show Flip Set.univ f j from hj]

theorem gate_contains_flip {E : Set ι}
    (hs : ∀ K : ι → β → Prop, (∀ i, ∃ b, K i b) → GateSound f E K) {i : ι}
    (hi : Flip Set.univ f i) : i ∈ E := by
  by_contra hn
  obtain ⟨σ, -, σ', -, hag, hne⟩ := hi
  obtain ⟨τ, hτ, he⟩ := hs (fun j b => b = σ' j) (fun j => ⟨σ' j, rfl⟩) σ
    (fun j hj => hag j (fun e => hn (e ▸ hj)))
  have : τ = σ' := funext hτ
  subst this
  exact hne he.symm

end Product

/-! ## On a product: in `σ 0 ∨ σ 1` both coordinates are flips, and relevant -/

namespace Examples.Disjunction

def ff : (Fin 2 → Bool) → Bool := fun σ => σ 0 || σ 1

theorem flip_both (i : Fin 2) : Flip Set.univ ff i := by
  fin_cases i
  · exact ⟨![false, false], trivial, ![true, false], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩
  · exact ⟨![false, false], trivial, ![false, true], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩

end Examples.Disjunction

/-! ## Separation: equal coordinates, and the family `{00, 11}` with the first bit as its question -/

theorem equal_coordinates {ι β : Type} [Nontrivial β] {a b : ι} (hab : a ≠ b) :
    (∀ i, ¬ Flip {x : ι → β | x a = x b} (fun x => x a) i) ∧
      MinDet {x : ι → β | x a = x b} (fun x => x a) {a} ∧ MinDet {x : ι → β | x a = x b} (fun x => x a) {b} ∧
      ¬ Determines {x : ι → β | x a = x b} (fun x => x a) {i | Flip {x : ι → β | x a = x b} (fun x => x a) i} := by
  have h0 : ¬ Determines {x : ι → β | x a = x b} (fun x => x a) ∅ := fun h => by
    obtain ⟨u, v, huv⟩ := exists_pair_ne β
    exact huv (h (fun _ => u) rfl (fun _ => v) rfl (by simp))
  have hn (i : ι) : ¬ Flip {x : ι → β | x a = x b} (fun x => x a) i := by
    rintro ⟨x, hx, y, hy, hag, hne⟩
    by_cases h : a = i
    · exact hne (hx.trans ((hag b (h ▸ hab.symm)).trans hy.symm))
    · exact hne (hag a h)
  have hm {i : ι} (h : Determines {x : ι → β | x a = x b} (fun x => x a) {i}) :
      MinDet {x : ι → β | x a = x b} (fun x => x a) {i} :=
    ⟨h, fun T hT => by rwa [Set.ssubset_singleton_iff.1 hT]⟩
  exact ⟨hn, hm fun x _ y _ h => h a rfl, hm fun x hx y hy h => hx.trans ((h b rfl).trans hy.symm), by simpa [hn]⟩

namespace Examples.CorrelatedFamily

def DD : Set (Fin 2 → Bool) := {x | x 0 = x 1}
def ff : (Fin 2 → Bool) → Bool := fun x => x 0

theorem warrant_single (i : Fin 2) (a : Bool) :
    Answer.Field (Family.restrict DD fun x => x i = a) ff = {a} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx, hi⟩, rfl⟩
    change x 0 = x 1 at hx
    change x 0 = a
    fin_cases i
    · exact hi
    · exact hx.trans hi
  · exact Set.singleton_subset_iff.2 ⟨fun _ => a, ⟨rfl, rfl⟩, rfl⟩

theorem separation :
    (∀ i, ¬ Flip DD ff i) ∧ (∀ i, PRelevant DD ff i) ∧
      MinDet DD ff {0} ∧ MinDet DD ff {1} ∧ ¬ Determines DD ff {i | Flip DD ff i} := by
  obtain ⟨h, h0, h1, h2⟩ := equal_coordinates (β := Bool) (a := (0 : Fin 2)) (b := 1) (by decide)
  exact ⟨h, fun i => (pRelevant_iff_minDet i).2 ⟨{i}, by fin_cases i <;> assumption, rfl⟩, h0, h1, h2⟩

theorem not_graftClosed : ¬ GraftClosed DD := by
  intro h
  have := h (fun _ => true) rfl (fun _ => false) rfl 0
  change Function.update (fun _ : Fin 2 => true) 0 false 0 =
    Function.update (fun _ : Fin 2 => true) 0 false 1 at this
  simp at this

end Examples.CorrelatedFamily

/-! ## The exclusion as a function of the premises that are present -/

section Cube
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

variable (base prem q X) in
/-- The exclusion as a function of which premises of the catalogue `C` are switched on.  Switching a premise off deletes
it; it does not assert its negation. -/
def cubeExcl (C : Finset P) (b : P → Bool) : Prop := Excludes base prem q X {p | p ∈ C ∧ b p = true}

theorem flip_cube_iff_relevant [DecidableEq P] (C : Finset P) (p : P) :
    Flip Set.univ (cubeExcl base prem q X C) p ↔ Relevant base prem q X ↑C p := by
  refine Iff.trans ?_ (Withdrawal.mem_ground_iff_insert Withdrawal.isUpperSet_excluding
    (Withdrawal.minComplete_of_finite _ C.finite_toSet)).symm
  constructor
  · rintro ⟨b, -, b', -, hag, hne⟩
    let S : Set P := {r | r ∈ C ∧ b r = true ∧ r ≠ p}
    have hb : ∀ c : P → Bool, (∀ j, j ≠ p → b j = c j) →
        S ⊆ {r | r ∈ C ∧ c r = true} ∧ {r | r ∈ C ∧ c r = true} ⊆ insert p S := by
      intro c hc
      refine ⟨fun r ⟨h1, h2, h3⟩ => ⟨h1, (hc r h3) ▸ h2⟩, fun r ⟨h1, h2⟩ => ?_⟩
      by_cases hr : r = p
      · exact Or.inl hr
      · exact Or.inr ⟨h1, (hc r hr).symm ▸ h2, hr⟩
    have hb1 := hb b fun _ _ => rfl
    have hb2 := hb b' hag
    have hnS : ¬ Excludes base prem q X S := fun hS =>
      hne (propext ⟨fun _ => hS.mono hb2.1, fun _ => hS.mono hb1.1⟩)
    have hpS : Excludes base prem q X (insert p S) := by
      by_contra hn
      exact hne (propext ⟨fun h => absurd (h.mono hb1.2) hn, fun h => absurd (h.mono hb2.2) hn⟩)
    have hpC : p ∈ C := by
      by_contra hpC
      apply hne
      have e : ∀ c : P → Bool, (∀ j, j ≠ p → b j = c j) →
          ¬ Excludes base prem q X {r | r ∈ C ∧ c r = true} := by
        intro c hc hx
        refine hnS (hx.mono fun r ⟨h1, h2⟩ => ⟨h1, ?_⟩)
        have hr : r ≠ p := fun e => hpC (e ▸ h1)
        exact ⟨(hc r hr).symm ▸ h2, hr⟩
      exact propext ⟨fun h => absurd h (e b fun _ _ => rfl), fun h => absurd h (e b' hag)⟩
    refine ⟨S, ?_, fun h => h.2.2 rfl, hpS, hnS⟩
    rintro r (rfl | ⟨h1, -, -⟩)
    · exact hpC
    · exact h1
  · rintro ⟨S, hSC, hpS, hx, hnx⟩
    classical
    let b : P → Bool := fun r => decide (r ∈ insert p S)
    let b' : P → Bool := fun r => decide (r ∈ S)
    have e1 : {r | r ∈ C ∧ b r = true} = insert p S := by
      ext r; simp only [b, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hSC h, h⟩⟩
    have e2 : {r | r ∈ C ∧ b' r = true} = S := by
      ext r; simp only [b', decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hSC (Or.inr h), h⟩⟩
    refine ⟨b, trivial, b', trivial, fun j hj => ?_, ?_⟩
    · simp only [b, b', Set.mem_insert_iff, hj, false_or]
    · intro h
      apply hnx
      have h' : cubeExcl base prem q X C b' := h ▸ (show cubeExcl base prem q X C b by
        unfold cubeExcl; rw [e1]; exact hx)
      unfold cubeExcl at h'; rw [e2] at h'; exact h'

theorem alternatives_flip_not_essential (i : Fin 2) :
    Flip Set.univ (cubeExcl Set.univ Cascade.Support.Alternatives.prem Cascade.Support.Alternatives.q
        Cascade.Support.Alternatives.X Finset.univ) i ∧
      ¬ Cascade.Support.Essential Set.univ Cascade.Support.Alternatives.prem
        Cascade.Support.Alternatives.q Cascade.Support.Alternatives.X
        Cascade.Support.Alternatives.C i := by
  refine ⟨(flip_cube_iff_relevant _ i).2 ?_, Cascade.Support.Alternatives.not_essential i⟩
  have hC : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = Cascade.Support.Alternatives.C := by
    simp [Cascade.Support.Alternatives.C]
  rw [hC]
  obtain ⟨h0, h1, -⟩ := Cascade.Support.Alternatives.alternatives
  fin_cases i
  · exact ⟨_, h0, rfl⟩
  · exact ⟨_, h1, rfl⟩

theorem cube_two_readings [Fintype P] [DecidableEq P] (C : Finset P) (p : P) :
    PRelevant Set.univ (cubeExcl base prem q X C) p ↔ Relevant base prem q X ↑C p :=
  ((product p).1).trans (flip_cube_iff_relevant C p)

end Cube

end Cascade.Support.Relevance
