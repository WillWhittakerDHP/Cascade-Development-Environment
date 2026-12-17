import Mathlib
import Research.Organized.ViabilityFiniteSuccessors

/-!
# Answer fields along formation horizons, and completion promises (B040)

`Sys`, `pre`, `formedN`, `ViabDomain`, `Viab`, the lemmas `pre_mono` … `viab_sub_formedN`, `succSet` and
`viab_eq_iInter_of_finiteSucc` are copied verbatim from `RR18.ViabilityFiniteSuccessors`
(Research/Organized/ViabilityFiniteSuccessors.lean at exp:3b4f40628651b0b8d5038f1ba2b40792215af987,
sha256 4b467bf3…), here under the namespace `B040.AnswerHorizons`.

## Part A: answer fields
For `q : S → A` and `L = ⋂ n, formedN T n`:
* `image_viab_sub_image_L`, `image_L_sub_iInter_image`: `q '' Viab ⊆ q '' L ⊆ ⋂ n, q '' formedN n`.
* `mem_image_L_of_finite_fiber`: a finite admitted fiber over `a` lets `a` pass from every horizon to `L`.
* `image_L_eq_iInter_image_of_finite_fibers`: finite fibers everywhere give equality.
* `finite_witness_of_loss`: finite fiber over `a` + `Viab = L` + `a ∉ q '' Viab` gives a finite `N` with
  `a ∉ q '' formedN N`.
* `Fan`: a root fanning out to countdowns plus a holding loop; both inclusions strict.
* `Chains`: a rootless variant (disjoint finite chains, at most one successor per state) where
  `Viab = L` holds but `counting` is lost at no finite horizon.

## Part B: completion promises
`preCtl W`: some input has a response, and every response lies in `W`.  `stage G n`: `W₀ = G`,
`Wₙ₊₁ = G ∪ preCtl Wₙ`.  `mu G`: intersection of the pre-fixed sets of `W ↦ G ∪ preCtl W`.
* `iUnion_stage_sub_mu`: uniform deadline implies guaranteed conclusion.
* `Fan.root_mem_mu`, `Fan.root_not_mem_iUnion_stage`, `Fan.ctr_mem_stage`: environment-chosen countdown.
* `mu_eq_iUnion_stage_of_finite_responses`: finitely many responses per input gives equality.
Note: `preCtl` and `mu` do not consult `adm` (as in the commission's statement).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace B040.AnswerHorizons

variable {S X : Type}

structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

section Copied

variable (T : Sys S X)

def pre (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ K}

def formedN : ℕ → Set S
  | 0 => T.adm
  | n + 1 => pre T (formedN n)

def ViabDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D

def Viab : Set S := ⋃₀ {D | ViabDomain T D}

theorem pre_mono {K K' : Set S} (h : K ⊆ K') : pre T K ⊆ pre T K' :=
  fun _ ⟨hs, x, s', hst, hk⟩ => ⟨hs, x, s', hst, h hk⟩

theorem pre_sub_adm (K : Set S) : pre T K ⊆ T.adm := fun _ h => h.1

theorem formedN_succ_sub : ∀ n, formedN T (n + 1) ⊆ formedN T n
  | 0 => pre_sub_adm T _
  | n + 1 => pre_mono T (formedN_succ_sub n)

theorem formedN_antitone : Antitone (formedN T) :=
  antitone_nat_of_succ_le (formedN_succ_sub T)

theorem viab_domain : ViabDomain T (Viab T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩
    obtain ⟨x, s', h, h'⟩ := hD.2 s hs
    exact ⟨x, s', h, D, hD, h'⟩

theorem viab_largest {D : Set S} (hD : ViabDomain T D) : D ⊆ Viab T :=
  fun _ hs => ⟨D, hD, hs⟩

theorem viab_fixed : pre T (Viab T) = Viab T := by
  apply Set.Subset.antisymm
  · intro s hs
    have hD : ViabDomain T (insert s (Viab T)) := by
      refine ⟨Set.insert_subset hs.1 (viab_domain T).1, ?_⟩
      intro t ht
      rcases ht with rfl | ht
      · obtain ⟨x, s', h, h'⟩ := hs.2
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
      · obtain ⟨x, s', h, h'⟩ := (viab_domain T).2 t ht
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
    exact viab_largest T hD (Set.mem_insert _ _)
  · intro s hs
    exact ⟨(viab_domain T).1 hs, (viab_domain T).2 s hs⟩

theorem viab_greatest_fixed {K : Set S} (hK : K ⊆ pre T K) : K ⊆ Viab T :=
  viab_largest T ⟨fun _ hs => (hK hs).1, fun s hs => (hK hs).2⟩

theorem viab_sub_formedN : ∀ n, Viab T ⊆ formedN T n
  | 0 => (viab_domain T).1
  | n + 1 => by
    rw [← viab_fixed T]
    exact pre_mono T (viab_sub_formedN n)

/-- Admitted successor states of `s`, over all inputs. -/
def succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

/-- **Finitely many admitted successors per admitted state suffice for `Viab = ⋂ formedN`.** -/
theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ T.adm, (succSet T s).Finite) :
    Viab T = ⋂ n, formedN T n := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter (viab_sub_formedN T)
  · apply viab_greatest_fixed
    intro s hs
    have hsn : ∀ n, s ∈ formedN T n := Set.mem_iInter.1 hs
    have hadm : s ∈ T.adm := hsn 0
    haveI : Finite (succSet T s) := (hfin s hadm).to_subtype
    let c : ℕ → Set (succSet T s) := fun n => {t | t.1 ∈ formedN T n}
    have hc : Antitone c := fun m n hmn t ht => formedN_antitone T hmn ht
    have hne : ∀ n, (c n).Nonempty := by
      intro n
      obtain ⟨-, x, t, hst, ht⟩ := hsn (n + 1)
      have htadm : t ∈ T.adm := formedN_antitone T (Nat.zero_le n) ht
      exact ⟨⟨t, htadm, x, hst⟩, ht⟩
    obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
    obtain ⟨t, ht⟩ := hne n₀
    have hall : ∀ m, t.1 ∈ formedN T m := by
      intro m
      rcases le_total m n₀ with h | h
      · exact formedN_antitone T h ht
      · have : c n₀ = c m := hn₀ m h
        have ht' : t ∈ c m := this ▸ ht
        exact ht'
    obtain ⟨x, hx⟩ := t.2.2
    exact ⟨hadm, x, t.1, hx, Set.mem_iInter.2 hall⟩

end Copied

/-! ## Part A: answer fields along horizons -/

section PartA

variable (T : Sys S X) {A : Type}

/-- The conditions that meet every finite horizon. -/
def L : Set S := ⋂ n, formedN T n

theorem viab_sub_L : Viab T ⊆ L T := Set.subset_iInter (viab_sub_formedN T)

/-- A1, first inclusion: an answer carried by a viable condition is carried by one meeting every horizon. -/
theorem image_viab_sub_image_L (q : S → A) : q '' Viab T ⊆ q '' L T :=
  Set.image_mono (viab_sub_L T)

/-- A1, second inclusion: an answer carried at the limit is carried at every horizon. -/
theorem image_L_sub_iInter_image (q : S → A) : q '' L T ⊆ ⋂ n, q '' formedN T n :=
  Set.image_iInter_subset _ _

/-- The admitted fiber of `q` over `a`. -/
def fiber (q : S → A) (a : A) : Set S := {s | s ∈ T.adm ∧ q s = a}

/-- A2: if the admitted fiber over `a` is finite, an answer available at every horizon is available at
the limit `L` (decreasing nonempty finite sets have nonempty intersection). -/
theorem mem_image_L_of_finite_fiber (q : S → A) (a : A) (hfin : (fiber T q a).Finite)
    (ha : a ∈ ⋂ n, q '' formedN T n) : a ∈ q '' L T := by
  have han : ∀ n, a ∈ q '' formedN T n := Set.mem_iInter.1 ha
  have : Finite (fiber T q a) := hfin.to_subtype
  let c : ℕ → Set (fiber T q a) := fun n => {t | t.1 ∈ formedN T n}
  have hc : Antitone c := fun m n hmn t ht => formedN_antitone T hmn ht
  have hne : ∀ n, (c n).Nonempty := by
    intro n
    obtain ⟨s, hs, hqs⟩ := han n
    have hsadm : s ∈ T.adm := formedN_antitone T (Nat.zero_le n) hs
    exact ⟨⟨s, hsadm, hqs⟩, hs⟩
  obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
  obtain ⟨t, ht⟩ := hne n₀
  have hall : ∀ m, t.1 ∈ formedN T m := by
    intro m
    rcases le_total m n₀ with h | h
    · exact formedN_antitone T h ht
    · have : c n₀ = c m := hn₀ m h
      have ht' : t ∈ c m := this ▸ ht
      exact ht'
  exact ⟨t.1, Set.mem_iInter.2 hall, t.2.2⟩

/-- A2 corollary: finite admitted fibers everywhere give `q '' L = ⋂ n, q '' formedN n`. -/
theorem image_L_eq_iInter_image_of_finite_fibers (q : S → A)
    (hfin : ∀ a, (fiber T q a).Finite) : q '' L T = ⋂ n, q '' formedN T n :=
  Set.Subset.antisymm (image_L_sub_iInter_image T q)
    (fun a ha => mem_image_L_of_finite_fiber T q a (hfin a) ha)

/-- A3: with a finite fiber over `a` and `Viab = L` (supplied), an answer that no viable condition
carries is already lost at some finite horizon. -/
theorem finite_witness_of_loss (q : S → A) (a : A) (hfin : (fiber T q a).Finite)
    (hVL : Viab T = L T) (ha : a ∉ q '' Viab T) : ∃ N, a ∉ q '' formedN T N := by
  by_contra h
  push Not at h
  have := mem_image_L_of_finite_fiber T q a hfin (Set.mem_iInter.2 h)
  rw [← hVL] at this
  exact ha this

/-- A3, all answers at once: finite fibers everywhere + `Viab = L` give
`q '' Viab = ⋂ n, q '' formedN n`. -/
theorem image_viab_eq_iInter_image (q : S → A) (hfin : ∀ a, (fiber T q a).Finite)
    (hVL : Viab T = L T) : q '' Viab T = ⋂ n, q '' formedN T n := by
  rw [hVL]; exact image_L_eq_iInter_image_of_finite_fibers T q hfin

end PartA

/-- The answers of the examples. -/
inductive Ans | waiting | counting | holding
  deriving DecidableEq

/-! ### A4: a root fanning out to countdowns, plus a holding loop -/

namespace Fan

inductive St | root | ctr (n : ℕ) | hold

inductive Step : St → Unit → St → Prop
  | fan (n : ℕ) : Step .root () (.ctr n)
  | down (n : ℕ) : Step (.ctr (n + 1)) () (.ctr n)
  | loop : Step .hold () .hold

def sys : Sys St Unit := ⟨Set.univ, Step⟩

def q : St → Ans
  | .root => .waiting
  | .ctr _ => .counting
  | .hold => .holding

theorem ctr_mem_formedN_iff : ∀ k n, St.ctr n ∈ formedN sys k ↔ k ≤ n
  | 0, n => by simp [formedN, sys]
  | k + 1, n => by
    show St.ctr n ∈ pre sys (formedN sys k) ↔ k + 1 ≤ n
    constructor
    · rintro ⟨-, x, s', hst, hs'⟩
      cases hst with
      | down m => exact Nat.succ_le_succ ((ctr_mem_formedN_iff k m).1 hs')
    · intro h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨trivial, (), .ctr m, Step.down m, (ctr_mem_formedN_iff k m).2 (by omega)⟩

theorem root_mem_formedN : ∀ k, St.root ∈ formedN sys k
  | 0 => trivial
  | k + 1 => ⟨trivial, (), .ctr k, Step.fan k, (ctr_mem_formedN_iff k k).2 le_rfl⟩

theorem hold_mem_viab : St.hold ∈ Viab sys :=
  viab_largest sys (D := {St.hold})
    ⟨fun _ _ => trivial, fun s hs => by
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact ⟨(), .hold, Step.loop, rfl⟩⟩ rfl

theorem ctr_not_mem_L (n : ℕ) : St.ctr n ∉ L sys := fun h =>
  absurd ((ctr_mem_formedN_iff (n + 1) n).1 (Set.mem_iInter.1 h (n + 1))) (by omega)

theorem root_mem_L : St.root ∈ L sys := Set.mem_iInter.2 root_mem_formedN

theorem root_not_mem_viab : St.root ∉ Viab sys := by
  intro h
  obtain ⟨x, s', hst, hs'⟩ := (viab_domain sys).2 _ h
  cases hst with
  | fan n => exact ctr_not_mem_L n (viab_sub_L sys hs')

theorem holding_mem : Ans.holding ∈ q '' Viab sys := ⟨_, hold_mem_viab, rfl⟩

theorem waiting_mem_L_not_viab :
    Ans.waiting ∈ q '' L sys ∧ Ans.waiting ∉ q '' Viab sys := by
  refine ⟨⟨_, root_mem_L, rfl⟩, ?_⟩
  rintro ⟨s, hs, hq⟩
  cases s with
  | root => exact root_not_mem_viab hs
  | ctr n => cases hq
  | hold => cases hq

theorem counting_mem_horizons_not_L :
    Ans.counting ∈ (⋂ n, q '' formedN sys n) ∧ Ans.counting ∉ q '' L sys := by
  refine ⟨Set.mem_iInter.2 fun n => ⟨.ctr n, (ctr_mem_formedN_iff n n).2 le_rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs, hq⟩
  cases s with
  | root => cases hq
  | ctr n => exact ctr_not_mem_L n hs
  | hold => cases hq

/-- A4: both inclusions of A1 are strict in `Fan`. -/
theorem both_strict :
    q '' Viab sys ⊂ q '' L sys ∧ q '' L sys ⊂ ⋂ n, q '' formedN sys n :=
  ⟨Set.ssubset_iff_subset_ne.2 ⟨image_viab_sub_image_L sys q, fun h =>
      waiting_mem_L_not_viab.2 (h ▸ waiting_mem_L_not_viab.1)⟩,
   Set.ssubset_iff_subset_ne.2 ⟨image_L_sub_iInter_image sys q, fun h =>
      counting_mem_horizons_not_L.2 (h ▸ counting_mem_horizons_not_L.1)⟩⟩

end Fan

/-! ### A4, rootless variant: disjoint finite chains `(c, k)`, `k ≤ c`, plus a hold loop -/

namespace Chains

inductive St | ctr (c k : ℕ) | hold

inductive Step : St → Unit → St → Prop
  | down (c k : ℕ) : Step (.ctr c (k + 1)) () (.ctr c k)
  | loop : Step .hold () .hold

def ok : St → Prop
  | .ctr c k => k ≤ c
  | .hold => True

def sys : Sys St Unit := ⟨{s | ok s}, Step⟩

def q : St → Ans
  | .ctr _ _ => .counting
  | .hold => .holding

theorem ctr_mem_formedN_iff : ∀ j c k, St.ctr c k ∈ formedN sys j ↔ k ≤ c ∧ j ≤ k
  | 0, c, k => by simp [formedN, sys, ok]
  | j + 1, c, k => by
    show St.ctr c k ∈ pre sys (formedN sys j) ↔ k ≤ c ∧ j + 1 ≤ k
    constructor
    · rintro ⟨hadm, x, s', hst, hs'⟩
      cases hst with
      | down _ m =>
        have := (ctr_mem_formedN_iff j c m).1 hs'
        exact ⟨hadm, by omega⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact ⟨h1, (), .ctr c m, Step.down c m, (ctr_mem_formedN_iff j c m).2 ⟨by omega, by omega⟩⟩

/-- Every state has at most one successor, so admitted successor sets are finite. -/
theorem finiteSucc : ∀ s ∈ sys.adm, (succSet sys s).Finite := by
  intro s _
  cases s with
  | ctr c k =>
    apply (Set.finite_singleton (St.ctr c (k - 1))).subset
    rintro t ⟨-, x, hst⟩
    cases hst with
    | down _ m => simp
  | hold =>
    apply (Set.finite_singleton St.hold).subset
    rintro t ⟨-, x, hst⟩
    cases hst with
    | loop => rfl

theorem viab_eq_L : Viab sys = L sys := viab_eq_iInter_of_finiteSucc sys finiteSucc

theorem ctr_not_mem_L (c k : ℕ) : St.ctr c k ∉ L sys := fun h =>
  absurd ((ctr_mem_formedN_iff (k + 1) c k).1 (Set.mem_iInter.1 h (k + 1))).2 (by omega)

theorem counting_mem_horizons_not_L :
    Ans.counting ∈ (⋂ n, q '' formedN sys n) ∧ Ans.counting ∉ q '' L sys := by
  refine ⟨Set.mem_iInter.2 fun n => ⟨.ctr n n, (ctr_mem_formedN_iff n n n).2 ⟨le_rfl, le_rfl⟩, rfl⟩, ?_⟩
  rintro ⟨s, hs, hq⟩
  cases s with
  | ctr c k => exact ctr_not_mem_L c k hs
  | hold => cases hq

/-- In `Chains`, `Viab = L` holds and `counting` is carried by no viable condition, yet it is lost at
no finite horizon: the finite-fiber hypothesis of `finite_witness_of_loss` cannot be dropped. -/
theorem loss_without_finite_witness :
    Viab sys = L sys ∧ Ans.counting ∉ q '' Viab sys ∧ ∀ N, Ans.counting ∈ q '' formedN sys N := by
  refine ⟨viab_eq_L, ?_, fun N => Set.mem_iInter.1 counting_mem_horizons_not_L.1 N⟩
  rw [viab_eq_L]; exact counting_mem_horizons_not_L.2

/-- The fiber over `counting` is infinite here (as it must be, by `finite_witness_of_loss`). -/
theorem fiber_counting_infinite : ¬ (fiber sys q Ans.counting).Finite := fun hfin => by
  obtain ⟨N, hN⟩ := finite_witness_of_loss sys q _ hfin viab_eq_L loss_without_finite_witness.2.1
  exact hN (loss_without_finite_witness.2.2 N)

end Chains

/-! ## Part B: completion promises (least fixed point) -/

section PartB

variable (T : Sys S X)

/-- Possible predecessor. -/
def preEx (W : Set S) : Set S := {s | ∃ x s', T.step s x s' ∧ s' ∈ W}

/-- Controller-guaranteed predecessor: some input has a response, and every response lies in `W`. -/
def preCtl (W : Set S) : Set S :=
  {s | ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ W}

theorem preCtl_sub_preEx (W : Set S) : preCtl T W ⊆ preEx T W := by
  rintro s ⟨x, ⟨s', hs'⟩, hall⟩
  exact ⟨x, s', hs', hall s' hs'⟩

theorem preCtl_mono {W W' : Set S} (h : W ⊆ W') : preCtl T W ⊆ preCtl T W' :=
  fun _ ⟨x, hx, hall⟩ => ⟨x, hx, fun s' hs' => h (hall s' hs')⟩

/-- Stages: `W₀ = G`, `Wₙ₊₁ = G ∪ preCtl Wₙ`. -/
def stage (G : Set S) : ℕ → Set S
  | 0 => G
  | n + 1 => G ∪ preCtl T (stage G n)

/-- Guaranteed conclusion: the least fixed point of `W ↦ G ∪ preCtl W`, as the intersection of its
pre-fixed sets. -/
def mu (G : Set S) : Set S := ⋂₀ {W | G ∪ preCtl T W ⊆ W}

theorem mu_least (G : Set S) {W : Set S} (hW : G ∪ preCtl T W ⊆ W) : mu T G ⊆ W :=
  Set.sInter_subset_of_mem hW

theorem mu_prefixed (G : Set S) : G ∪ preCtl T (mu T G) ⊆ mu T G := by
  intro s hs
  apply Set.mem_sInter.2
  intro W hW
  apply hW
  rcases hs with hs | hs
  · exact Or.inl hs
  · exact Or.inr (preCtl_mono T (mu_least T G hW) hs)

theorem mu_fixed (G : Set S) : G ∪ preCtl T (mu T G) = mu T G := by
  apply Set.Subset.antisymm (mu_prefixed T G)
  apply mu_least
  apply Set.union_subset_union_right
  exact preCtl_mono T (mu_prefixed T G)

theorem stage_sub_of_prefixed (G : Set S) {W : Set S} (hW : G ∪ preCtl T W ⊆ W) :
    ∀ n, stage T G n ⊆ W
  | 0 => fun _ hs => hW (Or.inl hs)
  | n + 1 => fun _ hs => hW (Set.union_subset_union_right _ (preCtl_mono T (stage_sub_of_prefixed G hW n)) hs)

/-- B1: a uniform deadline implies a guaranteed conclusion. -/
theorem iUnion_stage_sub_mu (G : Set S) : (⋃ n, stage T G n) ⊆ mu T G :=
  Set.iUnion_subset fun n => stage_sub_of_prefixed T G (mu_prefixed T G) n

theorem stage_succ_mono (G : Set S) : ∀ n, stage T G n ⊆ stage T G (n + 1)
  | 0 => Set.subset_union_left
  | n + 1 => Set.union_subset_union_right _ (preCtl_mono T (stage_succ_mono G n))

theorem stage_mono (G : Set S) : Monotone (stage T G) :=
  monotone_nat_of_le_succ (stage_succ_mono T G)

theorem finite_sub_iUnion_of_monotone {W : ℕ → Set S} (hW : Monotone W) {R : Set S}
    (hR : R.Finite) (h : R ⊆ ⋃ n, W n) : ∃ N, R ⊆ W N := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨N, hN⟩ := ih (fun x hx => h (Set.mem_insert_of_mem _ hx))
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (h (Set.mem_insert a s))
    exact ⟨max N m, Set.insert_subset (hW (le_max_right _ _) hm) (hN.trans (hW (le_max_left _ _)))⟩

/-- B3: if each input has finitely many responses, the guaranteed conclusion has a uniform deadline. -/
theorem mu_eq_iUnion_stage_of_finite_responses (G : Set S)
    (hfin : ∀ s x, {s' | T.step s x s'}.Finite) : mu T G = ⋃ n, stage T G n := by
  apply Set.Subset.antisymm _ (iUnion_stage_sub_mu T G)
  apply mu_least
  rintro s (hs | ⟨x, hx, hall⟩)
  · exact Set.mem_iUnion.2 ⟨0, hs⟩
  · obtain ⟨N, hN⟩ := finite_sub_iUnion_of_monotone (stage_mono T G) (hfin s x) (fun s' hs' => hall s' hs')
    exact Set.mem_iUnion.2 ⟨N + 1, Or.inr ⟨x, hx, fun s' hs' => hN hs'⟩⟩

end PartB

/-! ### B2: environment-chosen countdown, on the `Fan` system with `G = {ctr 0}` -/

namespace Fan

def G : Set St := {St.ctr 0}

theorem ctr_mem_stage : ∀ n, St.ctr n ∈ stage sys G n
  | 0 => rfl
  | n + 1 => Or.inr ⟨(), ⟨.ctr n, Step.down n⟩, fun s' hs' => by
      cases hs' with
      | down => exact ctr_mem_stage n⟩

theorem le_of_ctr_mem_stage : ∀ n m, St.ctr m ∈ stage sys G n → m ≤ n
  | 0, m, h => by
    have : St.ctr m = St.ctr 0 := h
    cases this; exact le_rfl
  | n + 1, m, h => by
    rcases h with h | ⟨x, _, hall⟩
    · have : St.ctr m = St.ctr 0 := h
      cases this; omega
    · cases m with
      | zero => omega
      | succ k =>
        have := le_of_ctr_mem_stage n k (hall _ (Step.down k))
        omega

theorem ctr_mem_mu (n : ℕ) : St.ctr n ∈ mu sys G :=
  iUnion_stage_sub_mu sys G (Set.mem_iUnion.2 ⟨n, ctr_mem_stage n⟩)

/-- B2: every course from `root` concludes (guaranteed conclusion). -/
theorem root_mem_mu : St.root ∈ mu sys G :=
  mu_prefixed sys G (Or.inr ⟨(), ⟨.ctr 0, Step.fan 0⟩, fun s' hs' => by
    cases hs' with
    | fan n => exact ctr_mem_mu n⟩)

theorem root_not_mem_stage : ∀ n, St.root ∉ stage sys G n
  | 0, h => by
    have : St.root = St.ctr 0 := h
    cases this
  | n + 1, h => by
    rcases h with h | ⟨x, _, hall⟩
    · have : St.root = St.ctr 0 := h
      cases this
    · have := le_of_ctr_mem_stage n (n + 1) (hall _ (Step.fan (n + 1)))
      omega

/-- B2: no uniform deadline from `root`. -/
theorem root_not_mem_iUnion_stage : St.root ∉ ⋃ n, stage sys G n := by
  rw [Set.mem_iUnion]; rintro ⟨n, hn⟩; exact root_not_mem_stage n hn

/-- B2: the inclusion of B1 is strict in `Fan`. -/
theorem iUnion_stage_ssub_mu : (⋃ n, stage sys G n) ⊂ mu sys G :=
  Set.ssubset_iff_subset_ne.2 ⟨iUnion_stage_sub_mu sys G, fun h =>
    root_not_mem_iUnion_stage (h ▸ root_mem_mu)⟩

end Fan

end B040.AnswerHorizons
