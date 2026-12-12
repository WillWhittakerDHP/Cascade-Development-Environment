import Mathlib

/-!
# Menu preservation: finite checks and two counterexamples (B053, critic-1, review of drw24dg2)

* `FaultLog`: the fault log of drw24dg2 §2 (cases `Fin 4`, 0 = no fault, channels 1,2,3).
* `FaultLog2`: the two-channel log, where one armed channel already answers both questions.
* `DirectedUnion`: drw24dg2 §3's "closed under directed unions" does not make finite-menu
  preservation equal to full preservation.
* `InfiniteGrouping`: drw24dg2 §4's coarsest-grouping criterion needs finiteness.
-/

namespace B053.MenuCritic

namespace FaultLog

/-- Record after the first verdict and one detail reading of channel `x`. -/
def rec (x c : Fin 4) : Fin 3 := if c = 0 then 0 else if c = x then 1 else 2

/-- Reading channel `x` settles target `f`. -/
def Settles {Z : Type} (x : Fin 4) (f : Fin 4 → Z) : Prop := ∀ c d, rec x c = rec x d → f c = f d

instance {Z : Type} [DecidableEq Z] (x : Fin 4) (f : Fin 4 → Z) : Decidable (Settles x f) := by
  unfold Settles; infer_instance

def channels : Finset (Fin 4) := {1, 2, 3}

/-- "Was it j?" -/
def wasIt (j : Fin 4) : Fin 4 → Bool := fun c => decide (c = j)

/-- Original reader: settles `f` iff some channel reading settles it. -/
def SOrig {Z : Type} (f : Fin 4 → Z) : Prop := ∃ x ∈ channels, Settles x f

/-- Replacement armed with the pair `P`. -/
def SRepl {Z : Type} (P : Finset (Fin 4)) (f : Fin 4 → Z) : Prop := ∃ x ∈ P, Settles x f

instance {Z : Type} [DecidableEq Z] (f : Fin 4 → Z) : Decidable (SOrig f) := by
  unfold SOrig; infer_instance

instance {Z : Type} [DecidableEq Z] (P : Finset (Fin 4)) (f : Fin 4 → Z) :
    Decidable (SRepl P f) := by
  unfold SRepl; infer_instance

/-- All 16 Boolean targets are settled by the original reader (and so per-question by the
replacement: any one channel can be armed in some pair). -/
theorem all_boolean_settled :
    (Finset.univ.filter (fun f : Fin 4 → Bool => ∃ x ∈ channels, Settles x f)).card = 16 := by
  decide

/-- Restricted-growth encoding of partitions of `Fin 4`. -/
def RG (f : Fin 4 → Fin 4) : Prop :=
  f 0 = 0 ∧ f 1 ≤ 1 ∧ (f 2 : ℕ) ≤ max (f 0) (f 1) + 1 ∧
    (f 3 : ℕ) ≤ max (max (f 0) (f 1)) (f 2) + 1

instance (f : Fin 4 → Fin 4) : Decidable (RG f) := by unfold RG; infer_instance

theorem partitions_card : (Finset.univ.filter RG).card = 15 := by decide

theorem partitions_settled_card :
    (Finset.univ.filter (fun f => RG f ∧ ∃ x ∈ channels, Settles x f)).card = 11 := by decide

/-- Every pair of the three questions is offered by an armed pair. -/
theorem two_menus_offered :
    ∀ i ∈ channels, ∀ j ∈ channels, ∃ P ∈ channels.powerset, P.card ≤ 2 ∧
      SRepl P (wasIt i) ∧ SRepl P (wasIt j) := by
  decide

/-- The three-question menu is offered by no armed pair. -/
theorem three_menu_not_offered :
    ∀ P ∈ channels.powerset, P.card ≤ 2 →
      ¬ (∀ j ∈ channels, SRepl P (wasIt j)) := by
  decide

/-- The original offers it. -/
theorem three_menu_offered_orig : ∀ j ∈ channels, SOrig (wasIt j) := by decide

end FaultLog

namespace FaultLog2

/-- Two channels (1,2), 0 = no fault. -/
def rec (x c : Fin 3) : Fin 3 := if c = 0 then 0 else if c = x then 1 else 2

def Settles (x : Fin 3) (f : Fin 3 → Bool) : Prop := ∀ c d, rec x c = rec x d → f c = f d

instance (x : Fin 3) (f : Fin 3 → Bool) : Decidable (Settles x f) := by
  unfold Settles; infer_instance

/-- With two channels, arming a single channel settles every target at all: the
"n channels, n-1 armable" witness gives no separation at n = 2. -/
theorem one_armed_settles_everything : ∀ f : Fin 3 → Bool, Settles 1 f := by decide

end FaultLog2

namespace DirectedUnion

/-- D's menu family: S(r_n) = ℕ \ {n}. -/
def fam : Set (Set ℕ) := Set.range (fun n : ℕ => ({n}ᶜ : Set ℕ))

lemma compl_singleton_subset {a c : ℕ} (h : ({a}ᶜ : Set ℕ) ⊆ {c}ᶜ) : c = a := by
  by_contra hne
  have : c ∈ ({a}ᶜ : Set ℕ) := by simpa using hne
  exact (h this) rfl

/-- The family is closed under directed unions (its directed subfamilies are singletons). -/
theorem closed_directed (𝒮 : Set (Set ℕ)) (hS : 𝒮 ⊆ fam) (hne : 𝒮.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) 𝒮) : ⋃₀ 𝒮 ∈ fam := by
  obtain ⟨A, hA⟩ := hne
  have key : ⋃₀ 𝒮 = A := by
    apply le_antisymm
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := hx
      obtain ⟨C, hC, hAC, hBC⟩ := hdir A hA B hB
      obtain ⟨a, rfl⟩ := hS hA
      obtain ⟨c, rfl⟩ := hS hC
      have := compl_singleton_subset hAC
      subst this
      exact hBC hxB
    · exact Set.subset_sUnion_of_mem hA
  rw [key]; exact hS hA

/-- Every finite menu of C (whose single S is ℕ) is offered by D. -/
theorem finite_menus_offered (F : Finset ℕ) : ∃ S ∈ fam, (↑F : Set ℕ) ⊆ S := by
  refine ⟨{F.sup id + 1}ᶜ, ⟨_, rfl⟩, ?_⟩
  intro x hx h
  simp only [Set.mem_singleton_iff] at h
  have : x ≤ F.sup id := Finset.le_sup (f := id) hx
  omega

/-- The full menu ℕ is not offered by D. -/
theorem full_menu_not_offered : ¬ ∃ S ∈ fam, (Set.univ : Set ℕ) ⊆ S := by
  rintro ⟨S, ⟨n, rfl⟩, h⟩
  exact (h (Set.mem_univ n)) rfl

end DirectedUnion

namespace InfiniteGrouping

/-- Selector values ℕ; a set of values has a common winning move iff it is finite
(moves: arm a finite set, as in drw24dg2 §3's D). A grouping is a labelling g : ℕ → ℕ;
it is sufficient iff every block is finite. -/
def Sufficient (g : ℕ → ℕ) : Prop := ∀ k, {x | g x = g k}.Finite

/-- g refines h: blocks of g lie inside blocks of h. -/
def Refines (g h : ℕ → ℕ) : Prop := ∀ x y, g x = g y → h x = h y

/-- No maximal sets with a common move exist, so "maximal sets are pairwise disjoint"
holds vacuously. -/
theorem no_maximal (s : Set ℕ) (hs : s.Finite) : ∃ t : Set ℕ, t.Finite ∧ s ⊂ t := by
  obtain ⟨n, hn⟩ := hs.bddAbove
  refine ⟨insert (n + 1) s, hs.insert _, Set.ssubset_insert ?_⟩
  intro h; have := hn h; omega

/-- Merge 0 and n, keep all else separate. -/
def merge (n : ℕ) (x : ℕ) : ℕ := if x = n then 0 else x

lemma merge_sufficient (n : ℕ) : Sufficient (merge n) := by
  intro k
  apply (Set.toFinite ({0, n, merge n k} : Set ℕ)).subset
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold merge at hx ⊢
  by_cases h : x = n
  · exact Or.inr (Or.inl h)
  · rw [if_neg h] at hx
    exact Or.inr (Or.inr hx)

/-- Yet no coarsest sufficient grouping exists. -/
theorem no_coarsest :
    ¬ ∃ g, Sufficient g ∧ ∀ h, Sufficient h → Refines h g := by
  rintro ⟨g, hg, hmax⟩
  have hall : ∀ n, g n = g 0 := by
    intro n
    apply hmax (merge n) (merge_sufficient n) n 0
    simp [merge]
  have : {x | g x = g 0} = Set.univ := by
    ext x; simp [hall x]
  have hfin := hg 0
  rw [this] at hfin
  exact Set.infinite_univ hfin

end InfiniteGrouping

end B053.MenuCritic
