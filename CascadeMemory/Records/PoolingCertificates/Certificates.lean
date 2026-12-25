import CascadeMemory.FutureTests.Calculus.RestrictedClasses
import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Certificates for order-d joint records

A case assigns a value to each bay, `Case I V := I → V`.  A plan is a tree (`BoundedDisturbance.Tree`) that makes
observations of the case, each chosen on the earlier replies, and ends by naming a bay (`run`); it can read the bays
themselves (`bay`) or make other observations of the case.

* `exists_certain_iff`: suppose a record keeps the joint patterns on the sets of bays in `𝒮` (`patterns`).  That some
  action from any stock, fixed before the reading, is acceptable under every reading is preserved among the subfamilies
  of `B` exactly when for every action `a` there is an action `b` whose failures in `B` are each refuted, by a kept
  pattern, against the cases of `B` where `a` is acceptable.  The order-`d` record keeps the patterns on at most `d`
  bays (`same_iff_patterns`).
* `invariant_certain_iff`, the case of one action and the order-`d` record: a claim's certainty is invariant under
  agreement of order-d joint records, among subfamilies of a background `B`, exactly when every background case where
  the claim fails is refuted, against all background cases where it holds, by a pattern on at most `d` bays.
  Certainty then passes from one subfamily to another as soon as the first has every such pattern of the second
  (`certain_of_covers`).
* `invariant_possible_iff`: the dual for possibility.
* `wins_iff_of_le`: winning with a plan that reads at most `k` bays is preserved at order `k + 1` among subfamilies
  of a background; the background of all cases allows any two families.
* `sUnion_pooling_iff`: a predicate of sets that can be read from the union of any nonempty family of nonempty sets,
  as holding of each member, is one that tests the elements one at a time, equivalently inclusion in a fixed set
  (`pointwise_iff_subset`); `sUnion_pooling_exists_iff` is the dual, for holding of some member.
* `menu_wins_iff`: for observations supported on at most `m` bays each, winning with `k` of them is preserved at order
  `k * m + 1`.
* `Mark`: four bays with exactly one survivor.  An adaptive plan of two observations names it (`plan_wins`), and no two
  observations fixed in advance do (`no_fixed_pair`).
-/

namespace Cascade.Records.PoolingCertificates

universe u v w z

section Records

variable {I : Type u} {V : Type v}

abbrev Case (I : Type u) (V : Type v) := I → V
abbrev Family (I : Type u) (V : Type v) := Case I V → Prop

def Covers (d : ℕ) (F G : Family I V) : Prop :=
  ∀ x, F x → ∀ s : Finset I, s.card ≤ d →
    ∃ y, G y ∧ ∀ i ∈ s, x i = y i

/-- `F` and `G` have equal order-`d` records: for each set `s` of at most `d` bays, the patterns on `s` that occur
together in some member.  The set `s = ∅` counts, so at every `d` the record shows whether the family is nonempty. -/
def Same (d : ℕ) (F G : Family I V) : Prop :=
  Covers d F G ∧ Covers d G F

def Certain (F : Family I V) (C : Case I V → Prop) : Prop := ∀ x, F x → C x

def Possible (F : Family I V) (C : Case I V → Prop) : Prop := ∃ x, F x ∧ C x

/-- Every background case where `C` fails is separated from every background case
where `C` holds by its own pattern on at most `d` bays. -/
def LocallyRefutable (d : ℕ) (B : Family I V) (C : Case I V → Prop) : Prop :=
  ∀ x, B x → ¬ C x → ∃ s : Finset I, s.card ≤ d ∧
    ∀ y, B y → C y → ¬ (∀ i ∈ s, x i = y i)

/-- Dual: every background case where `C` holds is separated from every background
case where `C` fails by its own pattern on at most `d` bays. -/
def LocallyConfirmable (d : ℕ) (B : Family I V) (C : Case I V → Prop) : Prop :=
  ∀ x, B x → C x → ∃ s : Finset I, s.card ≤ d ∧
    ∀ y, B y → ¬ C y → ¬ (∀ i ∈ s, x i = y i)

/-- A property of families is invariant under agreement of order-`d` records
among subfamilies of `B` (the empty family included). -/
def Invariant (d : ℕ) (B : Family I V) (Q : Family I V → Prop) : Prop :=
  ∀ F G : Family I V, F ≤ B → G ≤ B → Same d F G → (Q F ↔ Q G)

/-- The tests of a record that keeps, for each set `s` in `𝒮`, the joint patterns occurring on `s`. -/
def patterns (𝒮 : Set (Finset I)) : Set (Set (Case I V)) := {T | ∃ s ∈ 𝒮, ∃ x : Case I V, T = {y | ∀ i ∈ s, x i = y i}}

theorem same_iff_patterns {d : ℕ} {F G : Family I V} :
    Same d F G ↔ FutureTests.Calculus.Same (patterns {s | s.card ≤ d}) {x | F x} {x | G x} := by
  constructor
  · rintro ⟨h, h'⟩ _ ⟨s, hs, x, rfl⟩
    exact ⟨fun ⟨y, hy, e⟩ => let ⟨z, hz, e'⟩ := h y hy s hs; ⟨z, hz, fun i hi => (e i hi).trans (e' i hi)⟩,
      fun ⟨y, hy, e⟩ => let ⟨z, hz, e'⟩ := h' y hy s hs; ⟨z, hz, fun i hi => (e i hi).trans (e' i hi)⟩⟩
  · exact fun h => ⟨fun x hx s hs => (h _ ⟨s, hs, x, rfl⟩).1 ⟨x, hx, fun _ _ => rfl⟩,
      fun x hx s hs => (h _ ⟨s, hs, x, rfl⟩).2 ⟨x, hx, fun _ _ => rfl⟩⟩

theorem exists_certain_iff {A : Sort*} (𝒮 : Set (Finset I)) (B : Family I V) (C : A → Case I V → Prop) :
    (∀ F G : Family I V, F ≤ B → G ≤ B → FutureTests.Calculus.Same (patterns 𝒮) {x | F x} {x | G x} →
      ((∃ a, Certain F (C a)) ↔ ∃ a, Certain G (C a))) ↔
      ∀ a, ∃ b, ∀ x, B x → ¬ C b x → ∃ s ∈ 𝒮, ∀ y, B y → C a y → ¬ ∀ i ∈ s, x i = y i := by
  refine Iff.trans ?_
    ((FutureTests.Calculus.exists_subset_iff (patterns 𝒮) {x | B x} fun a => {x | C a x}).trans ?_)
  · exact ⟨fun h D E hD hE => h (· ∈ D) (· ∈ E) hD hE, fun h F G hF hG => h {x | F x} {x | G x} hF hG⟩
  refine forall_congr' fun a => exists_congr fun b => forall₃_congr fun x _ _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, z, rfl⟩, hx, h⟩
    exact ⟨s, hs, fun y hy hC e => h y hy hC fun i hi => (hx i hi).trans (e i hi)⟩
  · exact fun ⟨s, hs, h⟩ => ⟨_, ⟨s, hs, x, rfl⟩, fun _ _ => rfl, h⟩

theorem invariant_certain_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    Invariant d B (fun F => Certain F C) ↔ LocallyRefutable d B C := by
  have h := exists_certain_iff {s : Finset I | s.card ≤ d} B fun _ : Unit => C
  simp only [← same_iff_patterns, exists_const, forall_const] at h
  exact h

theorem certain_of_covers {d : ℕ} {B F G : Family I V} {C : Case I V → Prop} (h : LocallyRefutable d B C)
    (hF : F ≤ B) (hG : G ≤ B) (hc : Covers d G F) (cert : Certain F C) : Certain G C := fun x hx =>
  by_contra fun hn => let ⟨s, hs, ref⟩ := h x (hG x hx) hn
    let ⟨y, hy, ha⟩ := hc x hx s hs
    ref y (hF y hy) (cert y hy) ha

theorem possible_iff_not_certain (F : Family I V) (C : Case I V → Prop) :
    Possible F C ↔ ¬ Certain F (fun x => ¬ C x) := by
  simp [Possible, Certain]

theorem locallyConfirmable_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    LocallyConfirmable d B C ↔ LocallyRefutable d B (fun x => ¬ C x) := by
  simp only [LocallyConfirmable, LocallyRefutable, not_not]

theorem invariant_possible_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    Invariant d B (fun F => Possible F C) ↔ LocallyConfirmable d B C := by
  rw [locallyConfirmable_iff, ← invariant_certain_iff]
  unfold Invariant
  simp only [possible_iff_not_certain, not_iff_not]

end Records

/-! ## Pooling sets by union -/

section Pooling

variable {α : Type u}

theorem sUnion_pooling_iff (Φ : Set α → Prop) :
    (∀ S : Set (Set α), S.Nonempty → (∀ J ∈ S, J.Nonempty) →
        (Φ (⋃₀ S) ↔ ∀ J ∈ S, Φ J)) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∀ e ∈ J, Φ {e})) := by
  constructor
  · intro h J hJ
    have hS : (Set.range fun e : J => ({(e : α)} : Set α)).Nonempty := by
      obtain ⟨e, he⟩ := hJ
      exact ⟨{e}, ⟨⟨e, he⟩, rfl⟩⟩
    have hu : ⋃₀ (Set.range fun e : J => ({(e : α)} : Set α)) = J := by
      ext a; simp
    have := h _ hS (by rintro _ ⟨e, rfl⟩; exact Set.singleton_nonempty _)
    rw [hu] at this
    rw [this]
    simp
  · intro h S hS hne
    obtain ⟨J0, hJ0⟩ := hS
    obtain ⟨a, ha⟩ := hne J0 hJ0
    rw [h _ ⟨a, Set.mem_sUnion.mpr ⟨J0, hJ0, ha⟩⟩]
    constructor
    · intro hall J hJ
      rw [h J (hne J hJ)]
      exact fun e he => hall e (Set.mem_sUnion.mpr ⟨J, hJ, he⟩)
    · intro hall e he
      obtain ⟨J, hJ, heJ⟩ := Set.mem_sUnion.mp he
      exact (h J (hne J hJ)).mp (hall J hJ) e heJ

theorem pointwise_iff_subset (Φ : Set α → Prop) :
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∀ e ∈ J, Φ {e})) ↔
    (∃ P : Set α, ∀ J : Set α, J.Nonempty → (Φ J ↔ J ⊆ P)) := by
  constructor
  · intro h
    exact ⟨{e | Φ {e}}, fun J hJ => (h J hJ).trans Iff.rfl⟩
  · rintro ⟨P, hP⟩ J hJ
    rw [hP J hJ]
    have hs : ∀ e, Φ {e} ↔ e ∈ P := fun e => by
      rw [hP {e} (Set.singleton_nonempty e)]; simp
    simp only [hs]
    rfl

theorem sUnion_pooling_exists_iff (Φ : Set α → Prop) :
    (∀ S : Set (Set α), S.Nonempty → (∀ J ∈ S, J.Nonempty) →
        (Φ (⋃₀ S) ↔ ∃ J ∈ S, Φ J)) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∃ e ∈ J, Φ {e})) := by
  have key := sUnion_pooling_iff (fun J => ¬ Φ J)
  constructor
  · intro h J hJ
    have := key.mp (fun S hS hne => by
      rw [h S hS hne]; simp) J hJ
    rw [← not_iff_not, this]; simp
  · intro h S hS hne
    have := key.mpr (fun J hJ => by rw [h J hJ]; simp) S hS hne
    rw [← not_iff_not, this]; simp

end Pooling

/-! ## Plans: choose observations one at a time, then name a bay -/

section Menu

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {I : Type u} {V : Type v} {O : Type w} {W : Type z}

/-- The bay a plan names in the case `x`, when observation `o` shows `ev o x`. -/
abbrev run (ev : O → Case I V → W) (p : Tree O W I) (x : Case I V) : I := p.run (fun x o => ev o x) x

/-- The observations are the bays. -/
abbrev bay (i : I) (x : Case I V) : V := x i

/-- `f` depends only on the bays in `s`, among background cases. -/
def Supported {β : Sort*} (B : Family I V) (f : Case I V → β) (s : Finset I) : Prop :=
  ∀ x y, B x → B y → (∀ i ∈ s, x i = y i) → f x = f y

theorem menu_path_certificate {B : Family I V} {ev : O → Case I V → W} {supp : O → Finset I} {m : ℕ}
    (hsupp : ∀ o, Supported B (ev o) (supp o)) (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} {p : Tree O W I}
    (hp : p.Within Set.univ k) (x : Case I V) (hx : B x) :
    ∃ s : Finset I, s.card ≤ k * m + 1 ∧ run ev p x ∈ s ∧
      ∀ y, B y → (∀ i ∈ s, x i = y i) → run ev p y = run ev p x := by
  classical
  refine ⟨insert (run ev p x) ((p.path (fun x o => ev o x) x).toFinset.biUnion supp), ?_, Finset.mem_insert_self _ _,
    fun y hy h => (Tree.run_eq_of_agree _ p fun o ho => (hsupp o x y hx hy fun i hi => h i ?_).symm).1⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_biUnion_le_card_mul _ _ m fun o _ => hcard o).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (Tree.length_path_le hp x)))
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨o, List.mem_toFinset.2 ho, hi⟩)

theorem path_certificate {k : ℕ} {p : Tree I V I} (hp : p.Within Set.univ k) (x : Case I V) :
    ∃ s : Finset I, s.card ≤ k + 1 ∧ run bay p x ∈ s ∧ ∀ y, (∀ i ∈ s, x i = y i) → run bay p y = run bay p x := by
  simpa using menu_path_certificate (B := fun _ => True) (supp := fun i => {i}) (m := 1)
    (fun o x y _ _ h => h o (by simp)) (by simp) hp x trivial

/-- The claim "the plan names a bay whose value is good". -/
def Succeeds (good : V → Prop) (ev : O → Case I V → W) (p : Tree O W I) : Case I V → Prop :=
  fun x => good (x (run ev p x))

theorem menu_locallyRefutable (good : V → Prop) {B : Family I V} {ev : O → Case I V → W}
    {supp : O → Finset I} {m : ℕ} (hsupp : ∀ o, Supported B (ev o) (supp o))
    (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} {p : Tree O W I} (hp : p.Within Set.univ k) :
    LocallyRefutable (k * m + 1) B (Succeeds good ev p) := by
  intro x hx hn
  obtain ⟨s, hs, hmem, cert⟩ := menu_path_certificate hsupp hcard hp x hx
  refine ⟨s, hs, fun y hy hwin ha => hn ?_⟩
  simp only [Succeeds, cert y hy ha, ← ha _ hmem] at hwin ⊢
  exact hwin

theorem succeeds_locallyRefutable (good : V → Prop) {k : ℕ} {p : Tree I V I} (hp : p.Within Set.univ k)
    (B : Family I V) : LocallyRefutable (k + 1) B (Succeeds good bay p) := by
  simpa using menu_locallyRefutable good (B := B) (supp := fun i => {i}) (m := 1)
    (fun o x y _ _ h => h o (by simp)) (by simp) hp

/-- The plan names a bay with value `true` in every case of the family. -/
def Wins (ev : O → Case I Bool → W) (p : Tree O W I) (F : Family I Bool) : Prop :=
  Certain F (Succeeds (· = true) ev p)

theorem menu_wins_iff {B F G : Family I Bool} {ev : O → Case I Bool → W}
    {supp : O → Finset I} {m : ℕ} (hsupp : ∀ o, Supported B (ev o) (supp o))
    (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} (hF : F ≤ B) (hG : G ≤ B)
    (h : Same (k * m + 1) F G) {p : Tree O W I} (hp : p.Within Set.univ k) : Wins ev p F ↔ Wins ev p G :=
  (invariant_certain_iff _ B _).mpr (menu_locallyRefutable _ hsupp hcard hp) F G hF hG h

theorem wins_iff_of_le {k : ℕ} {B F G : Family I Bool} (hF : F ≤ B) (hG : G ≤ B)
    (h : Same (k + 1) F G) {p : Tree I Bool I} (hp : p.Within Set.univ k) : Wins bay p F ↔ Wins bay p G :=
  (invariant_certain_iff (k + 1) B _).mpr (succeeds_locallyRefutable _ hp B) F G hF hG h

end Menu

/-! ## The mark menu: four bays, exactly one survivor -/

namespace Mark

/-- `none` is the mark (survivor among bays 0, 1); `some i` reads bay `i`. -/
abbrev Obs := Option (Fin 4)

def ev : Obs → Case (Fin 4) Bool → Bool
  | none, x => x 0 || x 1
  | some i, x => x i

def ExactlyOne : Family (Fin 4) Bool := fun x => ∃! i, x i = true

/-- The case whose only survivor is `j`. -/
def e (j : Fin 4) : Case (Fin 4) Bool := fun i => decide (i = j)

theorem exactlyOne_eq {x : Case (Fin 4) Bool} (hx : ExactlyOne x) : ∃ j, x = e j := by
  obtain ⟨j, hj, hu⟩ := hx
  refine ⟨j, funext fun i => ?_⟩
  by_cases h : i = j
  · subst h; simp [e, hj]
  · simp only [e, h, decide_false]
    cases hxi : x i
    · rfl
    · exact absurd (hu i hxi) h

theorem exactlyOne_e (j : Fin 4) : ExactlyOne (e j) := ⟨j, by simp [e], fun i h => by simpa [e] using h⟩

/-- Ask the mark; then read bay 0 or bay 2; name accordingly. -/
def plan : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree Obs Bool (Fin 4) :=
  .ask none fun b =>
    if b then .ask (some 0) fun c => if c then .done 0 else .done 1
    else .ask (some 2) fun c => if c then .done 2 else .done 3

theorem plan_within : plan.Within Set.univ 2 :=
  ⟨trivial, by rintro (_ | _) <;> exact ⟨trivial, by rintro (_ | _) <;> trivial⟩⟩

theorem plan_wins : Wins ev plan ExactlyOne := by
  unfold Wins Certain Succeeds
  intro x hx
  obtain ⟨j, rfl⟩ := exactlyOne_eq hx
  fin_cases j <;> decide

theorem pair_confuses : ∀ o₁ o₂ : Obs, ∃ j j' : Fin 4, j ≠ j' ∧
    ev o₁ (e j) = ev o₁ (e j') ∧ ev o₂ (e j) = ev o₂ (e j') := by
  decide

theorem no_fixed_pair :
    ¬ ∃ (o₁ o₂ : Obs) (f : Bool → Bool → Fin 4),
      ∀ x, ExactlyOne x → x (f (ev o₁ x) (ev o₂ x)) = true := by
  rintro ⟨o₁, o₂, f, hf⟩
  obtain ⟨j, j', hne, h1, h2⟩ := pair_confuses o₁ o₂
  have a := hf (e j) (exactlyOne_e j)
  have b := hf (e j') (exactlyOne_e j')
  rw [← h1, ← h2] at b
  simp only [e, decide_eq_true_eq] at a b
  exact hne (a.symm.trans b)

end Mark

end Cascade.Records.PoolingCertificates
