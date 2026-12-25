import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Where a difference can have spread, for laws with one successor and with several

A state gives every coordinate a value; `D x y` says that the next value at `y` may read the present value at `x`.
Under laws with one successor that read along `D` (`IsLocal`), two courses differ after `n` stages only inside the
spread of their initial difference (`differ_subset_spread`).  `Coherent D R` and `MatchUpTo D R k` are two ways for a
law `R` with several successors to respect `D`: one successor for all unaffected coordinates, or a successor for each
set of at most `k` of them.  Under coherent laws every course has a companion from any other initial state that differs
from it only inside the spread (`coherent_runs`).

`coherent_of_finite`: if there are finitely many values and every state all of whose finite parts are those of
successors is a successor, then `MatchUpTo D R k` for every `k` gives `Coherent D R`.  One `k` is not enough
(`Examples.Parity`), nor is every `k` without the condition on successors (`Examples.SomewhereTrue`) or with
infinitely many values (`Examples.UnboundedValues`).
-/

namespace Cascade.Dynamics.Courses.AffectedRegion

section General
variable {S V : Type*}

/-- The coordinates that read nothing on which the two states differ.  A coordinate that reads nothing is always
unaffected, also where the states themselves differ at it. -/
def Unaffected (D : S → S → Prop) (c c' : S → V) : Set S := {y | ∀ x, D x y → c x = c' x}

/-- The value of `F c` at `y` depends only on what `y` reads. -/
def IsLocal (D : S → S → Prop) (F : (S → V) → S → V) : Prop :=
  ∀ c c', ∀ y ∈ Unaffected D c c', F c y = F c' y

/-- What a set of coordinates can affect after exactly `n` stages, stage `k` reading along `D k`.  The set itself is
not kept. -/
def spread (D : ℕ → S → S → Prop) (A : Set S) : ℕ → Set S
  | 0 => A
  | n + 1 => {y | ∃ x ∈ spread D A n, D n x y}

theorem mem_spread_of_not_unaffected {D : ℕ → S → S → Prop} {A : Set S} {n : ℕ} {c c' : S → V} {y : S}
    (h : {x | c x ≠ c' x} ⊆ spread D A n) (hy : y ∉ Unaffected (D n) c c') : y ∈ spread D A (n + 1) := by
  simp only [Unaffected, Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨x, hx, hne⟩ := hy
  exact ⟨x, h hne, hx⟩

theorem differ_subset_spread (D : ℕ → S → S → Prop) (F : ℕ → (S → V) → S → V)
    (hF : ∀ n, IsLocal (D n) (F n)) (r r' : ℕ → S → V)
    (hr : ∀ n, r (n + 1) = F n (r n)) (hr' : ∀ n, r' (n + 1) = F n (r' n)) (n : ℕ) :
    {y | r n y ≠ r' n y} ⊆ spread D {y | r 0 y ≠ r' 0 y} n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro y hy
    refine mem_spread_of_not_unaffected ih fun h => hy ?_
    rw [hr, hr', hF n _ _ y h]

/-- One successor of `c'` agrees with the given successor of `c` at every unaffected
coordinate. -/
def Coherent (D : S → S → Prop) (R : (S → V) → (S → V) → Prop) : Prop :=
  ∀ c c' d, R c d → ∃ d', R c' d' ∧ ∀ y ∈ Unaffected D c c', d' y = d y

/-- Matching on every set of at most `k` unaffected coordinates.  The successor may change with the set. -/
def MatchUpTo (D : S → S → Prop) (R : (S → V) → (S → V) → Prop) (k : ℕ) : Prop :=
  ∀ c c' d, R c d → ∀ L : Finset S, L.card ≤ k → ↑L ⊆ Unaffected D c c' →
    ∃ d', R c' d' ∧ ∀ y ∈ L, d' y = d y

variable {D : S → S → Prop} {R : (S → V) → (S → V) → Prop}

theorem coherent_iff_bounded :
    Coherent D R ↔ ∀ c c' d, R c d → ∃ d', R c' d' ∧ ∀ y, d y ≠ d' y → ∃ x, c x ≠ c' x ∧ D x y := by
  refine forall₄_congr fun c c' d _ => exists_congr fun d' => and_congr_right fun _ =>
    forall_congr' fun y => ?_
  constructor
  · intro h hne
    by_contra hn
    exact hne (h fun x hx => by_contra fun e => hn ⟨x, e, hx⟩).symm
  · intro h hy
    by_contra hne
    obtain ⟨x, e, hx⟩ := h (Ne.symm hne)
    exact e (hy x hx)

theorem Coherent.matchUpTo (h : Coherent D R) (k : ℕ) : MatchUpTo D R k :=
  fun c c' d hd _ _ hL => let ⟨d', h1, h2⟩ := h c c' d hd; ⟨d', h1, fun y hy => h2 y (hL hy)⟩

theorem coherent_runs (D : ℕ → S → S → Prop) (R : ℕ → (S → V) → (S → V) → Prop)
    (h : ∀ n, Coherent (D n) (R n)) (r : ℕ → S → V) (hr : ∀ n, R n (r n) (r (n + 1))) (c' : S → V) :
    ∃ r' : ℕ → S → V, r' 0 = c' ∧ (∀ n, R n (r' n) (r' (n + 1))) ∧
      ∀ n, {y | r n y ≠ r' n y} ⊆ spread D {y | r 0 y ≠ c' y} n := by
  choose g hg hgy using fun n c => h n (r n) c (r (n + 1)) (hr n)
  let r' : ℕ → S → V := fun n => Nat.rec c' (fun n c => g n c) n
  refine ⟨r', rfl, fun n => hg n (r' n), fun n => ?_⟩
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact fun y hy => mem_spread_of_not_unaffected ih fun hu => hy (hgy n (r' n) y hu).symm

theorem coherent_of_finite [Finite V]
    (hcl : ∀ c e, (∀ L : Finset S, ∃ d, R c d ∧ ∀ y ∈ L, d y = e y) → R c e)
    (h : ∀ k, MatchUpTo D R k) : Coherent D R := by
  classical
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  intro c c' d hd
  have hclosed : IsClosed {e | R c' e} := by
    refine isClosed_of_closure_subset fun e he => hcl c' e fun L => ?_
    have ho : IsOpen ((L : Set S).pi fun y => ({e y} : Set V)) :=
      isOpen_set_pi L.finite_toSet fun _ _ => isOpen_discrete _
    obtain ⟨g, hg, hR⟩ := mem_closure_iff.1 he _ ho fun _ _ => rfl
    exact ⟨g, hR, fun y hy => hg y hy⟩
  let t : {L : Finset S // ↑L ⊆ Unaffected D c c'} → Set (S → V) :=
    fun L => {e | R c' e} ∩ (L.1 : Set S).pi fun y => {d y}
  have hc : ∀ L, IsClosed (t L) := fun L =>
    hclosed.inter (isClosed_set_pi fun _ _ => isClosed_discrete _)
  have hdir : Directed (· ⊇ ·) t := by
    intro L M
    refine ⟨⟨L.1 ∪ M.1, by rw [Finset.coe_union]; exact Set.union_subset L.2 M.2⟩, ?_, ?_⟩
    · exact fun e he => ⟨he.1, fun y hy => he.2 y (Finset.mem_union_left _ hy)⟩
    · exact fun e he => ⟨he.1, fun y hy => he.2 y (Finset.mem_union_right _ hy)⟩
  have _ : Nonempty {L : Finset S // ↑L ⊆ Unaffected D c c'} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir
    (fun L => let ⟨g, h1, h2⟩ := h _ c c' d hd L.1 le_rfl L.2; ⟨g, h1, fun y hy => h2 y hy⟩)
    (fun L => (hc L).isCompact) hc
  rw [Set.mem_iInter] at he
  exact ⟨e, (he ⟨∅, by simp⟩).1, fun y hy =>
    (he ⟨{y}, by simpa using hy⟩).2 y (by simp)⟩

end General

namespace Examples

namespace Parity

/-- No coordinate reads anything.  The successors of a state have the parity of its first value. -/
def R (k : ℕ) (c d : Fin (k + 1) → ZMod 2) : Prop := ∑ i, d i = c 0

theorem matchUpTo (k : ℕ) : MatchUpTo (fun _ _ => False) (R k) k := by
  intro c c' d _ L hL _
  obtain ⟨j, hj⟩ : ∃ j, j ∉ L := by
    by_contra h
    push Not at h
    have : L = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, Fintype.card_fin] at hL
    omega
  refine ⟨Function.update d j (c' 0 - ∑ i ∈ Finset.univ.erase j, d i), ?_, fun y hy => ?_⟩
  · rw [R, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
    ring
  · exact Function.update_of_ne (fun e : y = j => hj (e ▸ hy)) _ _

theorem not_coherent (k : ℕ) : ¬ Coherent (fun _ _ => False) (R k) := by
  intro h
  obtain ⟨d', h1, h2⟩ := h (fun _ => 0) (fun _ => 1) (fun _ => 0) (by simp [R])
  obtain rfl : d' = fun _ => 0 := funext fun y => h2 y fun _ h => h.elim
  simp [R] at h1

end Parity

namespace SomewhereTrue

/-- No coordinate reads anything.  Any state may follow one whose first value is `true`; after one whose
first value is `false`, only states that are `true` somewhere. -/
def R (c d : ℕ → Bool) : Prop := c 0 = false → ∃ n, d n = true

theorem matchUpTo (k : ℕ) : MatchUpTo (fun _ _ => False) R k := by
  classical
  intro c c' d _ L _ _
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset L
  exact ⟨Function.update d n true, fun _ => ⟨n, by simp⟩,
    fun y hy => Function.update_of_ne (fun e : y = n => hn (e ▸ hy)) _ _⟩

theorem not_coherent : ¬ Coherent (fun _ _ => False) R := by
  intro h
  obtain ⟨d', h1, h2⟩ := h (fun _ => true) (fun _ => false) (fun _ => false) (by simp [R])
  obtain ⟨n, hn⟩ := h1 rfl
  exact Bool.noConfusion ((h2 n fun _ h => h.elim).symm.trans hn)

end SomewhereTrue

namespace UnboundedValues

/-- Only the coordinate `none` reads, and it reads itself. -/
def D (x y : Option ℕ) : Prop := x = none ∧ y = none

/-- After a state that is not `0` at `none`, the value at `none` names a coordinate with value `1`. -/
def R (c d : Option ℕ → ℕ) : Prop := c none = 0 ∨ d (some (d none)) = 1

theorem closed (c e : Option ℕ → ℕ) (h : ∀ L : Finset (Option ℕ), ∃ d, R c d ∧ ∀ y ∈ L, d y = e y) :
    R c e := by
  obtain ⟨d, hd, hL⟩ := h {none, some (e none)}
  have a := hL none (by simp)
  have b := hL (some (e none)) (by simp)
  rcases hd with hd | hd
  · exact .inl hd
  · right
    rw [a, b] at hd
    exact hd

theorem matchUpTo (k : ℕ) : MatchUpTo D R k := by
  classical
  intro c c' d hd L _ hL
  by_cases hc : none ∈ L
  · have := hL hc none ⟨rfl, rfl⟩
    exact ⟨d, hd.imp_left fun h => this ▸ h, fun _ _ => rfl⟩
  · obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (L.preimage some (Option.some_injective _).injOn)
    have hn : some n ∉ L := by simpa using hn
    refine ⟨Function.update (Function.update d none n) (some n) 1, .inr ?_, fun y hy => ?_⟩
    · simp [Function.update]
    · rw [Function.update_of_ne (fun e : y = some n => hn (e ▸ hy)),
        Function.update_of_ne (fun e : y = none => hc (e ▸ hy))]

theorem not_coherent : ¬ Coherent D R := by
  intro h
  obtain ⟨d', h1, h2⟩ := h (fun _ => 0) (fun _ => 1) (fun _ => 0) (.inl rfl)
  rcases h1 with h1 | h1
  · simp at h1
  · rw [h2 (some (d' none)) (fun x hx => by simp [D] at hx)] at h1
    simp at h1

end UnboundedValues

end Examples

end Cascade.Dynamics.Courses.AffectedRegion
