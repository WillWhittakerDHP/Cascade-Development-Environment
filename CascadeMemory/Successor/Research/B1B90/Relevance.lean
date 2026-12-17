import Cascade.Support
import Mathlib.Tactic

/-!
# B1-B90 — question relevance is Chapter 9 support theory over a background family

Research Lean (not adopted).  Consolidates the "question relevance" cluster (B1-A05 records).

**Setting.**  A background family `D ⊆ ι → β` (any set: a full product, a box, or correlated) and a
question `f : (ι → β) → γ`.  `J` *determines* `f` on `D` when members of `D` agreeing on `J` agree on
`f`.  The **pair catalogue** of `(D, f)` is the Book I §9.4 premise catalogue whose situations are
the pairs `(x, y) ∈ D²` with `f x ≠ f y`, whose premise `i` says "`x i = y i`", with constant
question and excluded set everything.  (These definitions restate `B1A05.Pair.base`, `B1A05.Pair.prem`,
`B1A05.Pair.Determines` of exp:94e7b866 under new names; nothing here imports or uses them.)

**General theorem** (`general`, finite `ι`, any `D`): with `PEssential`/`PRelevant` the adopted
`Cascade.Support.Essential`/`Cascade.Support.Relevant` of the pair catalogue,

* `PEssential i ↔ Flip D f i` (a single flip *inside `D`* changes the answer)
  `↔ i` lies in every minimal determining set;
* `PRelevant i ↔ i` lies in some minimal determining set
  `↔ ∃ J ∌ i, J ∪ {i}` determines and `J` does not (a set flip)
  `↔ ∃ x y ∈ D, f x ≠ f y` and `Agree x y ∪ {i}` determines (a flip relative to `D`).

`Flip` is the second clause of the last line with `Agree x y ⊇ ι \ {i}`.

**Graft-closed families** (closed under copying one coordinate of a member into another; full
products and boxes `Π K i` are examples): `PRelevant → PEssential` with no finiteness, and with a
finite determining set the flip coordinates are the least determining set and the unique support
(`graft_*`).  On correlated families this fails (`Diag`).

**The cube** (`flip_cube_iff_relevant`): for any finite §9.4 catalogue `C`, single-flip sensitivity of
the exclusion as a function of which premises are included is §9.4 **relevance**, not essentiality.
-/

namespace B1B90.Relevance
open Cascade.Support

section General
variable {ι β γ : Type} (D : Set (ι → β)) (f : (ι → β) → γ)

/-- Situations of the pair catalogue: pairs of members of `D` with different answers.
(Restates `B1A05.Pair.base`.) -/
def pairBase : Set ((ι → β) × (ι → β)) := {xy | xy.1 ∈ D ∧ xy.2 ∈ D ∧ f xy.1 ≠ f xy.2}

/-- Premise `i` of the pair catalogue: the pair agrees at `i`.  (Restates `B1A05.Pair.prem`.) -/
def pairPrem (i : ι) (xy : (ι → β) × (ι → β)) : Prop := xy.1 i = xy.2 i

/-- `J` determines `f` on `D` (functional dependence `J → f`, dependence atom `=(J, f)`). -/
def Determines (J : Set ι) : Prop := ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y

/-- A minimal determining set. -/
def MinDet (S : Set ι) : Prop := Determines D f S ∧ ∀ T, T ⊂ S → ¬ Determines D f T

/-- **Single-flip sensitivity inside `D`** (Book I §14.3's notion, relative to a family): two members
of `D` differing only at `i` give different answers. -/
def Flip (i : ι) : Prop := ∃ x ∈ D, ∃ y ∈ D, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

/-- The coordinates where two readings agree. -/
def Agree (x y : ι → β) : Set ι := {j | x j = y j}

/-- §9.4 exclusion in the pair catalogue. -/
abbrev PExcludes (J : Set ι) : Prop := Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ J
/-- §9.4 support in the pair catalogue (catalogue = all coordinates). -/
abbrev PSupport (S : Set ι) : Prop :=
  IsSupport (pairBase D f) pairPrem (fun _ => ()) Set.univ Set.univ S
/-- §9.4 essential premise of the pair catalogue (adopted `Cascade.Support.Essential`). -/
abbrev PEssential (i : ι) : Prop :=
  Cascade.Support.Essential (pairBase D f) pairPrem (fun _ => ()) Set.univ Set.univ i
/-- §9.4 relevant premise of the pair catalogue (adopted `Cascade.Support.Relevant`). -/
abbrev PRelevant (i : ι) : Prop :=
  Cascade.Support.Relevant (pairBase D f) pairPrem (fun _ => ()) Set.univ Set.univ i

variable {D f}

/-- Exclusion in the pair catalogue is determination. -/
theorem pExcludes_iff (J : Set ι) :
    Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ J ↔ Determines D f J := by
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    exact h (x, y) ⟨⟨hx, hy, hne⟩, fun i hi => hJ i hi⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hne⟩, hJ⟩ -
    exact hne (h x hx y hy hJ)

theorem Determines.mono {J K : Set ι} (h : Determines D f J) (hJK : J ⊆ K) : Determines D f K :=
  fun x hx y hy hK => h x hx y hy fun i hi => hK i (hJK hi)

theorem determines_univ : Determines D f Set.univ := by
  intro x _ y _ h
  rw [show x = y from funext fun i => h i trivial]

/-- **Supports of the pair catalogue are the minimal determining sets.** -/
theorem pSupport_iff (S : Set ι) : PSupport D f S ↔ MinDet D f S := by
  unfold PSupport IsSupport MinDet
  simp only [pExcludes_iff, Set.subset_univ, true_and]

/-- **§9.4 essential = a single flip inside the family** (any `ι`, any `D`). -/
theorem pEssential_iff_flip (i : ι) : PEssential D f i ↔ Flip D f i := by
  unfold PEssential Cascade.Support.Essential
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

/-- **§9.4 relevant = in some minimal determining set** (any `ι`, any `D`). -/
theorem pRelevant_iff_minDet (i : ι) : PRelevant D f i ↔ ∃ S, MinDet D f S ∧ i ∈ S :=
  ⟨fun ⟨S, hS, hi⟩ => ⟨S, (pSupport_iff S).1 hS, hi⟩,
   fun ⟨S, hS, hi⟩ => ⟨S, (pSupport_iff S).2 hS, hi⟩⟩

/-- A determining set contains every flip coordinate (any `D`). -/
theorem flip_mem_of_determines {E : Set ι} (h : Determines D f E) {i : ι} (hi : Flip D f i) :
    i ∈ E := by
  by_contra hn
  obtain ⟨x, hx, y, hy, hag, hne⟩ := hi
  exact hne (h x hx y hy fun j hj => hag j fun e => hn (e ▸ hj))

/-- **§9.4 essential = in every minimal determining set** (finite `ι`). -/
theorem pEssential_iff_forall_minDet [Fintype ι] [DecidableEq ι] (i : ι) :
    PEssential D f i ↔ ∀ S, MinDet D f S → i ∈ S := by
  have hx : Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ ↑(Finset.univ : Finset ι) := by
    rw [Finset.coe_univ, pExcludes_iff]; exact determines_univ
  have h := essential_iff_forall_support Finset.univ hx (p := i)
  rw [Finset.coe_univ] at h
  refine h.trans ?_
  simp only [Finset.mem_univ, true_and]
  exact forall_congr' fun S => imp_congr_left (pSupport_iff S)

/-- **§9.4 relevant = a set flip**: some `J ∌ i` fails to determine while `J ∪ {i}` determines
(finite `ι`). -/
theorem pRelevant_iff_setFlip [Fintype ι] [DecidableEq ι] (i : ι) :
    PRelevant D f i ↔
      ∃ J : Set ι, i ∉ J ∧ Determines D f (insert i J) ∧ ¬ Determines D f J := by
  constructor
  · rintro ⟨S, hS, hiS⟩
    have hm := (pSupport_iff S).1 hS
    refine ⟨S \ {i}, fun h => h.2 rfl, ?_, ?_⟩
    · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hiS]; exact hm.1
    · exact hm.2 _ (Set.sdiff_singleton_ssubset.2 hiS)
  · rintro ⟨J, -, hdet, hnd⟩
    classical
    let T : Finset ι := Finset.univ.filter (· ∈ insert i J)
    have hT : (↑T : Set ι) = insert i J := by ext; simp [T]
    have hx : Excludes (pairBase D f) pairPrem (fun _ => ()) Set.univ ↑T := by
      rw [hT, pExcludes_iff]; exact hdet
    obtain ⟨U, hUT, hU⟩ := exists_support (C := Set.univ) T (Set.subset_univ _) hx
    refine ⟨↑U, hU, ?_⟩
    by_contra hiU
    apply hnd
    rw [← pExcludes_iff]
    refine hU.2.1.mono fun r hr => ?_
    have hr' : r ∈ insert i J := hT ▸ Finset.mem_coe.2 (hUT hr)
    rcases hr' with rfl | h
    · exact absurd hr hiU
    · exact h

/-- **§9.4 relevant = a flip relative to `D`**: two members with different answers such that fixing
what they share, together with `i`, determines the answer (finite `ι`). -/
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

/-- **The general theorem.**  Over any background family `D` (finite coordinates), §9.4 support
theory of the pair catalogue is coordinate relevance: essential = single flip inside `D` = in every
minimal determining set; relevant = in some minimal determining set = a set flip = a flip relative
to `D`. -/
theorem general [Fintype ι] [DecidableEq ι] (i : ι) :
    (PEssential D f i ↔ Flip D f i) ∧
    (PEssential D f i ↔ ∀ S, MinDet D f S → i ∈ S) ∧
    (PRelevant D f i ↔ ∃ S, MinDet D f S ∧ i ∈ S) ∧
    (PRelevant D f i ↔ ∃ J : Set ι, i ∉ J ∧ Determines D f (insert i J) ∧ ¬ Determines D f J) ∧
    (PRelevant D f i ↔ ∃ x ∈ D, ∃ y ∈ D, f x ≠ f y ∧ Determines D f (insert i (Agree x y))) :=
  ⟨pEssential_iff_flip i, pEssential_iff_forall_minDet i, pRelevant_iff_minDet i,
    pRelevant_iff_setFlip i, pRelevant_iff_pairFlip i⟩

/-- Essential implies relevant once some finite set determines (any `ι`). -/
theorem pRelevant_of_pEssential [DecidableEq ι] (R : Finset ι) (hR : Determines D f ↑R) {i : ι}
    (h : PEssential D f i) : PRelevant D f i := by
  obtain ⟨S, -, hS⟩ := exists_support (C := Set.univ) R (Set.subset_univ _) ((pExcludes_iff _).2 hR)
  exact ⟨↑S, hS, h.mem_support hS⟩

/-- Boundary: over the empty family nothing is relevant (the unique support is `∅`). -/
theorem empty_family_not_relevant (i : ι) : ¬ PRelevant (∅ : Set (ι → β)) f i := by
  intro h
  obtain ⟨S, hS, hi⟩ := (pRelevant_iff_minDet i).1 h
  exact hS.2 ∅ (Set.empty_ssubset.2 ⟨i, hi⟩) (fun x hx => absurd hx (Set.notMem_empty x))

/-- **Single flips are an extension property** (librarian-1's clause, no side condition): `i` is a
flip coordinate of `f` on `D` iff every extension of `f|D` to the full product is single-flip
sensitive at `i`. -/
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

variable (D) in
/-- `D` is closed under grafting one coordinate of a member into another member. -/
def GraftClosed : Prop := ∀ x ∈ D, ∀ y ∈ D, ∀ i, Function.update x i (y i) ∈ D

theorem graftClosed_univ : GraftClosed (Set.univ : Set (ι → β)) := fun _ _ _ _ _ => trivial

/-- A box `Π i, K i` (e.g. readings within per-instance contracts) is graft-closed. -/
theorem graftClosed_box (K : ι → Set β) : GraftClosed {x : ι → β | ∀ i, x i ∈ K i} := by
  intro x hx y hy i j
  by_cases h : j = i
  · subst h; simpa using hy j
  · simpa [h] using hx j

/-- **On a graft-closed family, relevant implies essential** (any `ι`, no finiteness). -/
theorem pEssential_of_pRelevant (hD : GraftClosed D) {i : ι} (h : PRelevant D f i) :
    PEssential D f i := by
  obtain ⟨S, hS, hiS⟩ := h
  have hm := (pSupport_iff S).1 hS
  have hnd := hm.2 _ (Set.sdiff_singleton_ssubset.2 hiS)
  rw [pEssential_iff_flip]
  simp only [Determines, not_forall] at hnd
  obtain ⟨x, hx, y, hy, hag, hne⟩ := hnd
  refine ⟨x, hx, Function.update x i (y i), hD x hx y hy i, fun j hj => by simp [hj], ?_⟩
  have e : f (Function.update x i (y i)) = f y := hm.1 _ (hD x hx y hy i) y hy fun j hj => by
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]; exact hag j ⟨hj, hji⟩
  rw [e]; exact hne

/-- **Graft-closed: essential = relevant = single flip**, given a finite determining set. -/
theorem graft_essential_iff_relevant (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R)
    (i : ι) : (PEssential D f i ↔ PRelevant D f i) ∧ (PRelevant D f i ↔ Flip D f i) :=
  ⟨⟨pRelevant_of_pEssential R hR, pEssential_of_pRelevant hD⟩,
   ⟨fun h => (pEssential_iff_flip i).1 (pEssential_of_pRelevant hD h),
    fun h => pRelevant_of_pEssential R hR ((pEssential_iff_flip i).2 h)⟩⟩

/-- **Junta theorem, derived from support theory**: on a graft-closed family with a finite
determining set, the flip coordinates determine `f` and lie in every determining set — the least
determining set. -/
theorem graft_least (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R) :
    Determines D f {i | Flip D f i} ∧ ∀ E, Determines D f E → {i | Flip D f i} ⊆ E := by
  refine ⟨?_, fun E hE i hi => flip_mem_of_determines hE hi⟩
  obtain ⟨S, -, hS⟩ := exists_support (C := Set.univ) R (Set.subset_univ _) ((pExcludes_iff _).2 hR)
  refine ((pSupport_iff _).1 hS).1.mono fun i hi => ?_
  exact (pEssential_iff_flip i).1 (pEssential_of_pRelevant hD ⟨_, hS, hi⟩)

/-- **The unique support**: on a graft-closed family with a finite determining set, the flip
coordinates are the one and only support of the pair catalogue (= minimal determining set). -/
theorem graft_support_unique (hD : GraftClosed D) (R : Finset ι) (hR : Determines D f ↑R)
    (S : Set ι) : PSupport D f S ↔ S = {i | Flip D f i} := by
  have hlt := graft_least hD R hR
  constructor
  · intro hS
    apply Set.Subset.antisymm
    · intro i hi
      exact (pEssential_iff_flip i).1 (pEssential_of_pRelevant hD ⟨S, hS, hi⟩)
    · exact hlt.2 S ((pSupport_iff S).1 hS).1
  · rintro rfl
    refine (pSupport_iff _).2 ⟨hlt.1, fun T hT hdT => ?_⟩
    exact hT.2 (hlt.2 T hdT)

/-! ### (a) The product / junta case -/

/-- **Product case** (finite coordinates): on the full product, essential = relevant = single flip,
and the flip set is the least determining set and the unique support. -/
theorem product [Fintype ι] (i : ι) :
    (PEssential (Set.univ : Set (ι → β)) f i ↔ PRelevant Set.univ f i) ∧
    (PRelevant (Set.univ : Set (ι → β)) f i ↔ Flip Set.univ f i) ∧
    Determines (Set.univ : Set (ι → β)) f {j | Flip Set.univ f j} ∧
    (∀ E, Determines (Set.univ : Set (ι → β)) f E → {j | Flip Set.univ f j} ⊆ E) ∧
    (∀ S, PSupport (Set.univ : Set (ι → β)) f S ↔ S = {j | Flip Set.univ f j}) := by
  have hR : Determines (Set.univ : Set (ι → β)) f ↑(Finset.univ : Finset ι) := by
    rw [Finset.coe_univ]; exact determines_univ
  exact ⟨(graft_essential_iff_relevant graftClosed_univ _ hR i).1,
    (graft_essential_iff_relevant graftClosed_univ _ hR i).2,
    (graft_least graftClosed_univ _ hR).1, (graft_least graftClosed_univ _ hR).2,
    graft_support_unique graftClosed_univ _ hR⟩

/-- **Box case** (contract-restricted readings at a situation): the junta theorem survives on any box
with a finite determining set. -/
theorem box (K : ι → Set β) (R : Finset ι) (hR : Determines {x : ι → β | ∀ i, x i ∈ K i} f ↑R)
    (i : ι) :
    (PEssential {x : ι → β | ∀ i, x i ∈ K i} f i ↔ PRelevant {x : ι → β | ∀ i, x i ∈ K i} f i) ∧
    Determines {x : ι → β | ∀ i, x i ∈ K i} f {j | Flip {x : ι → β | ∀ i, x i ∈ K i} f j} :=
  ⟨(graft_essential_iff_relevant (graftClosed_box K) R hR i).1,
    (graft_least (graftClosed_box K) R hR).1⟩

end Graft

/-! ### (c) Single-flip relevance on a product (record single-flip-relevant-…) -/

section Product
variable {ι β γ : Type} {f : (ι → β) → γ}

/-- Record *single-flip-relevant-coordinates-are-the-least-determining*, abstract part
(`B1A05.relevant_least` restated, derived here from support theory): with a finite determining set,
the single-flip coordinates on the product are the least determining set. -/
theorem flip_least_of_finite [DecidableEq ι] (R : Finset ι) (hR : Determines Set.univ f ↑R) :
    Determines Set.univ f {i | Flip Set.univ f i} ∧
      ∀ E, Determines Set.univ f E → {i | Flip Set.univ f i} ⊆ E :=
  graft_least graftClosed_univ R hR

/-- A reading lies within a contract box. (Restates `B1A05.Within`.) -/
def Within (K : ι → β → Prop) (σ : ι → β) : Prop := ∀ i, K i (σ i)

/-- A per-coordinate gate `E` is sound for the box `K`. (Restates `B1A05.GateSound`.) -/
def GateSound (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) → ∃ τ, Within K τ ∧ f τ = f σ₀

/-- The flip gate is sound for every inhabited box (given a finite determining set). -/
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

/-- A gate sound for every inhabited box contains every flip coordinate. -/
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

/-! ## Small product example: `σ 0 ∨ σ 1` (both coordinates essential = relevant) -/

namespace Or2

def ff : (Fin 2 → Bool) → Bool := fun σ => σ 0 || σ 1

theorem flip_both (i : Fin 2) : Flip Set.univ ff i := by
  fin_cases i
  · exact ⟨![false, false], trivial, ![true, false], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩
  · exact ⟨![false, false], trivial, ![false, true], trivial,
      fun j hj => by fin_cases j <;> simp_all, by decide⟩

theorem essential_and_relevant (i : Fin 2) : PEssential Set.univ ff i ∧ PRelevant Set.univ ff i :=
  ⟨(pEssential_iff_flip i).2 (flip_both i), (product i).2.1.2 (flip_both i)⟩

end Or2

/-! ## Separation: a correlated family (`{00, 11}`, question = first bit) -/

namespace Diag

def DD : Set (Fin 2 → Bool) := {x | x 0 = x 1}
def ff : (Fin 2 → Bool) → Bool := fun x => x 0

theorem det_single (i : Fin 2) : Determines DD ff {i} := by
  intro x hx y hy h
  have hxi := h i rfl
  change x 0 = x 1 at hx
  change y 0 = y 1 at hy
  change x 0 = y 0
  fin_cases i
  · exact hxi
  · rw [hx, hy]; exact hxi

theorem not_det_empty : ¬ Determines DD ff ∅ := by
  intro h
  have := h (fun _ => true) rfl (fun _ => false) rfl (fun _ h => absurd h (Set.notMem_empty _))
  simp [ff] at this

theorem no_flip (i : Fin 2) : ¬ Flip DD ff i := by
  rintro ⟨x, hx, y, hy, hag, hne⟩
  change x 0 = x 1 at hx
  change y 0 = y 1 at hy
  apply hne
  change x 0 = y 0
  fin_cases i
  · rw [hx, hy]; exact hag 1 (by decide)
  · exact hag 0 (by decide)

theorem single_minDet (i : Fin 2) : MinDet DD ff {i} := by
  refine ⟨det_single i, fun T hT => ?_⟩
  have : T = ∅ := by
    rcases Set.subset_singleton_iff_eq.1 hT.1 with h | h
    · exact h
    · exact absurd (h ▸ le_refl _) hT.2
  subst this; exact not_det_empty

/-- **Separation.** On the correlated family `{00, 11}`: no coordinate is §9.4-essential (no flip
inside the family), both are §9.4-relevant, `{0}` and `{1}` are two supports, and the flip set
(empty) does not determine the question — the junta characterization fails. -/
theorem separation :
    (∀ i, ¬ PEssential DD ff i) ∧ (∀ i, PRelevant DD ff i) ∧
      PSupport DD ff {0} ∧ PSupport DD ff {1} ∧ ¬ Determines DD ff {i | Flip DD ff i} := by
  refine ⟨fun i h => no_flip i ((pEssential_iff_flip i).1 h),
    fun i => (pRelevant_iff_minDet i).2 ⟨{i}, single_minDet i, rfl⟩,
    (pSupport_iff _).2 (single_minDet 0), (pSupport_iff _).2 (single_minDet 1), ?_⟩
  have e : {i | Flip DD ff i} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => no_flip i hi
  rw [e]; exact not_det_empty

/-- **The graft hypothesis is what fails**: `{00, 11}` is not graft-closed. -/
theorem not_graftClosed : ¬ GraftClosed DD := by
  intro h
  have := h (fun _ => true) rfl (fun _ => false) rfl 0
  change Function.update (fun _ : Fin 2 => true) 0 false 0 =
    Function.update (fun _ : Fin 2 => true) 0 false 1 at this
  simp at this

end Diag

/-! ## The cube: §14.3-style flips of a §9.4 exclusion are §9.4 relevance (the objection) -/

section Cube
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

variable (base prem q X) in
/-- The exclusion as a function of which premises of the catalogue `C` are switched on. -/
def cubeExcl (C : Finset P) (b : P → Bool) : Prop := Excludes base prem q X {p | p ∈ C ∧ b p = true}

/-- **§9.4 relevance is a set flip in the catalogue** (finite catalogue). (`B1A05.flip_relevant_iff_relevant`
proves a Finset form; this is an independent proof.) -/
theorem relevant_iff_setFlip_cat [DecidableEq P] (C : Finset P) (p : P) :
    Relevant base prem q X ↑C p ↔
      ∃ S : Set P, insert p S ⊆ ↑C ∧ p ∉ S ∧ Excludes base prem q X (insert p S) ∧
        ¬ Excludes base prem q X S := by
  constructor
  · rintro ⟨T, hT, hpT⟩
    refine ⟨T \ {p}, ?_, fun h => h.2 rfl, ?_, hT.remove_member hpT⟩
    · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hpT]; exact hT.1
    · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hpT]; exact hT.2.1
  · rintro ⟨S, hSC, -, hx, hnx⟩
    classical
    let T : Finset P := C.filter (· ∈ insert p S)
    have hT : (↑T : Set P) = insert p S := by
      ext r; simp only [T, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hSC h, h⟩⟩
    obtain ⟨U, hUT, hU⟩ := exists_support (C := ↑C) T (by rw [hT]; exact hSC) (hT ▸ hx)
    refine ⟨↑U, hU, ?_⟩
    by_contra hpU
    apply hnx
    refine hU.2.1.mono fun r hr => ?_
    have hr' : r ∈ insert p S := hT ▸ Finset.mem_coe.2 (hUT hr)
    rcases hr' with rfl | h
    · exact absurd hr hpU
    · exact h

/-- **The objection's fact.**  Book I §14.3's single-flip sensitivity, applied to the exclusion as a
function of which premises are present (the cube `P → Bool`), is exactly §9.4 **relevance**. -/
theorem flip_cube_iff_relevant [DecidableEq P] (C : Finset P) (p : P) :
    Flip Set.univ (cubeExcl base prem q X C) p ↔ Relevant base prem q X ↑C p := by
  rw [relevant_iff_setFlip_cat]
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

/-- **Witness of the objection** (§9.4's alternatives catalogue, adopted
`Cascade.Support.Alternatives`): both premises are flip-sensitive on the cube, neither is §9.4
essential. -/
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

/-- **Where the distinction collapses.**  The cube is a full product, so by `product` the §14.3 flip
notion on it is also §9.4 *essentiality* — but in the *pair catalogue of the cube function*, not in
the original catalogue: `Flip` on the cube = `PEssential` of the cube's pair catalogue =
`Relevant` of the original catalogue. -/
theorem cube_two_readings [Fintype P] [DecidableEq P] (C : Finset P) (p : P) :
    (PEssential Set.univ (cubeExcl base prem q X C) p ↔ Relevant base prem q X ↑C p) ∧
    (PRelevant Set.univ (cubeExcl base prem q X C) p ↔ Relevant base prem q X ↑C p) :=
  ⟨(pEssential_iff_flip p).trans (flip_cube_iff_relevant C p),
   ((product p).2.1).trans (flip_cube_iff_relevant C p)⟩

end Cube

end B1B90.Relevance
