import Cascade.Answer.Field
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Accounts with an unaccounted term

An account lists contributors, has readings for some of them, and says what everything adds up to.  Whatever the listed
contributors leave over is its unaccounted term.  The closed account sets the term to zero.  In a nontrivial group any
value of the term, zero included, is a sum of nonzero unlisted flows, at least one in number (`exists_unlisted`).

With the term free, some flows always fit the record (`exists_mem_fam`); the closed account can have an empty family
(`Examples.closed_empty`).  With the term fixed, a single unread contributor listed once is determined (`flow_eq`).  If
some flows fit, they are the only ones iff at most one index is unread and multiplication by the number of times it is
listed is injective (`fam_subsingleton_iff`).  With the term free, flows and term are determined together iff every
index is read (`open_subsingleton_iff`).  Both hold in every nontrivial commutative group.

A junction is the account of the flows into it, with total zero.  In `Examples.clauses_needed` flows `3` and `-5` into a
junction are read, and the third depends on the unaccounted term and on whether it was recorded into the junction or out
of it; a flow in `ZMod 2` that is listed twice is not determined.
-/

set_option autoImplicit false

namespace Cascade.Balance.RecordedDifferences

/-- `listed` may name a contributor more than once; `reading` counts only on `read`. -/
structure ListedAccount (ι G : Type) where
  listed : Multiset ι
  read : Set ι
  reading : ι → G
  total : G

namespace ListedAccount

variable {ι G : Type} [AddCommGroup G] (A : ListedAccount ι G)

/-- The flows that fit the readings and the total when the unaccounted term is `e`.  The closed account is `A.fam 0`. -/
def fam (e : G) : Set (ι → G) := {x | (∀ i ∈ A.read, x i = A.reading i) ∧ (A.listed.map x).sum + e = A.total}

theorem exists_mem_fam : ∃ e, (A.fam e).Nonempty :=
  ⟨A.total - (A.listed.map A.reading).sum, A.reading, fun _ _ => rfl, add_sub_cancel _ _⟩

theorem exists_unlisted [Nontrivial G] (e : G) : ∃ s : Multiset G, s ≠ 0 ∧ 0 ∉ s ∧ s.sum = e := by
  obtain rfl | he := eq_or_ne e 0
  · obtain ⟨g, hg⟩ := exists_ne (0 : G)
    exact ⟨{g, -g}, by simp, by simp [hg, hg.symm], by simp⟩
  · exact ⟨{e}, by simp, by simp [he.symm], by simp⟩

variable {A} [DecidableEq ι] {e : G}

theorem flow_eq {x : ι → G} (hx : x ∈ A.fam e) {i : ι} (hi : i ∈ A.listed) (h : ∀ j ∈ A.listed.erase i, j ∈ A.read) :
    x i = A.total - e - ((A.listed.erase i).map A.reading).sum := by
  have := hx.2
  rw [← Multiset.cons_erase hi, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_congr rfl fun j hj => hx.1 j (h j hj)] at this
  rw [← this]; abel

private theorem sum_single (s : Multiset ι) (i : ι) (g : G) : (s.map (Pi.single i g)).sum = s.count i • g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_smul, add_comm]
    by_cases h : i = j <;> simp [h, eq_comm]

theorem fam_subsingleton_iff [Nontrivial G] (hne : (A.fam e).Nonempty) :
    (A.fam e).Subsingleton ↔
      A.readᶜ.Subsingleton ∧ ∀ i ∉ A.read, Function.Injective fun g : G => A.listed.count i • g := by
  obtain ⟨x, hx⟩ := hne
  constructor
  · intro h
    have key (d : ι → G) (h0 : ∀ i ∈ A.read, d i = 0) (hs : (A.listed.map d).sum = 0) : d = 0 := by
      refine add_eq_left.1 (h (x := x + d) ⟨fun i hi => ?_, ?_⟩ hx)
      · simp [h0 i hi, hx.1 i hi]
      · simp [Multiset.sum_map_add, hs, hx.2]
    have inj (i : ι) (hi : i ∉ A.read) (g : G) (hg : A.listed.count i • g = 0) : g = 0 := by
      have := key (Pi.single i g) (fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _)
        ((sum_single _ _ _).trans hg)
      simpa using congrFun this i
    refine ⟨fun i hi j hj => by_contra fun hij => ?_, fun i hi =>
      (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := G) (A.listed.count i))).2 (inj i hi)⟩
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    have := key (Pi.single i (A.listed.count j • g) + Pi.single j (-(A.listed.count i • g)))
      (fun k hk => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (by rintro rfl; exact hi hk),
          Pi.single_eq_of_ne (by rintro rfl; exact hj hk), add_zero])
      (by simp only [Pi.add_apply, Multiset.sum_map_add, sum_single, smul_neg]
          rw [smul_comm, add_neg_cancel])
    have := congrFun this i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero, Pi.zero_apply] at this
    exact hg (inj j hj g this)
  · rintro ⟨h1, h2⟩ y hy z hz
    by_contra hyz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hyz
    have hr : i ∉ A.read := fun h => hi ((hy.1 i h).trans (hz.1 i h).symm)
    have e1 : y = z + Pi.single i (y i - z i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have : j ∈ A.read := by_contra fun h => hj (h1 h hr)
        simp [hj, hy.1 j this, hz.1 j this]
    have e2 := hy.2.trans hz.2.symm
    rw [e1] at e2
    simp only [Pi.add_apply, Multiset.sum_map_add, sum_single] at e2
    refine hi (sub_eq_zero.1 (h2 i hr ?_))
    simpa using e2

theorem open_subsingleton_iff [Nontrivial G] :
    {p : (ι → G) × G | p.1 ∈ A.fam p.2}.Subsingleton ↔ ∀ i, i ∈ A.read := by
  constructor
  · intro h i
    by_contra hi
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    have mem (x : ι → G) (hx : ∀ i ∈ A.read, x i = A.reading i) :
        (x, A.total - (A.listed.map x).sum) ∈ {p : (ι → G) × G | p.1 ∈ A.fam p.2} := ⟨hx, add_sub_cancel _ _⟩
    have := congrFun (congrArg Prod.fst (h (mem A.reading fun _ _ => rfl)
      (mem (A.reading + Pi.single i g) fun j hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (by rintro rfl; exact hi hj), add_zero]))) i
    exact hg (by simpa using this)
  · rintro h ⟨x, e⟩ hx ⟨y, e'⟩ hy
    obtain rfl : x = y := funext fun i => (hx.1 i (h i)).trans (hy.1 i (h i)).symm
    exact Prod.ext rfl (add_left_cancel (hx.2.trans hy.2.symm))

namespace Examples

theorem closed_empty : (⟨{()}, Set.univ, fun _ => 1, 0⟩ : ListedAccount Unit ℤ).fam 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun x ⟨h, h'⟩ => by simp [h ()] at h'

theorem clauses_needed :
    let J : ListedAccount (Fin 3) ℤ := ⟨{0, 1, 2}, {0, 1}, ![3, -5, 0], 0⟩
    (J.fam 0 = {![3, -5, 2]} ∧ J.fam (-1) = {![3, -5, 3]}) ∧
      ¬ ((⟨{(), ()}, ∅, 0, 0⟩ : ListedAccount Unit (ZMod 2)).fam 0).Subsingleton ∧
      {x : ℤ | ∃ s ∈ ({1, -1} : Set ℤ), 3 + -5 + s * x = 0} = {2, -2} := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_, ?_⟩
  · ext x; simp [fam, funext_iff, Fin.forall_fin_succ]; omega
  · ext x; simp [fam, funext_iff, Fin.forall_fin_succ]; omega
  · exact absurd (congrFun (h (x := 0) (y := 1) (by simp [fam]) (by simp [fam]; decide)) ()) (by decide)
  · ext x; simp; omega

end Examples

end ListedAccount

end Cascade.Balance.RecordedDifferences
