import Mathlib
import CascadeMemory.Histories.Records.Retention
import CascadeMemory.Organization.Occurrence.JointReach

/-!
# The classes of attributions on which the constancy criterion is right for every ground
-/

set_option autoImplicit false

namespace Cascade.Histories.Records.CriterionClasses

open Set

variable {X Z Y : Type*}

/-- What can be derived from `x`: if every past that `H` gives the reading `y` is derived, so is every past that a
member of `𝒞` with the same readings as `H` gives `y`. -/
inductive Reach (v : Z → Y) (𝒞 : Set (Set (X × Z))) (x : X) : X → Prop
  | base : Reach v 𝒞 x x
  | step {H H' : Set (X × Z)} {y : Y} {b : X} (hH : H ∈ 𝒞) (hH' : H' ∈ 𝒞) (hR : R v H = R v H')
      (hall : ∀ a, (a, y) ∈ K v H → Reach v 𝒞 x a) (hb : (b, y) ∈ K v H') : Reach v 𝒞 x b

theorem mem_R_iff_K (v : Z → Y) (H : Set (X × Z)) (y : Y) : y ∈ R v H ↔ ∃ x, (x, y) ∈ K v H := by
  constructor
  · rintro ⟨⟨x, z⟩, h, rfl⟩; exact ⟨x, z, h, rfl⟩
  · rintro ⟨x, z, h, rfl⟩; exact ⟨(x, z), h, rfl⟩

theorem mem_R_adm_iff_K (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) (y : Y) :
    y ∈ R v (adm ψ H) ↔ ∃ x, (x, y) ∈ K v H ∧ x ∈ ψ := by
  constructor
  · rintro ⟨⟨x, z⟩, ⟨h, hx⟩, rfl⟩; exact ⟨x, ⟨z, h, rfl⟩, hx⟩
  · rintro ⟨x, ⟨z, h, rfl⟩, hx⟩; exact ⟨(x, z), ⟨h, hx⟩, rfl⟩

theorem criterion_iff_reach (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H) :
    (∀ ψ : Set X,
      (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
        ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, Reach v 𝒞 x₁ x₂ := by
  constructor
  · intro h y x₁ hx₁ x₂ hx₂
    have key : ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' →
        R v (adm {x | ¬ Reach v 𝒞 x₁ x} H) ⊆ R v (adm {x | ¬ Reach v 𝒞 x₁ x} H') := by
      intro H hH H' hH' hR y hy
      rw [mem_R_adm_iff_K] at hy ⊢
      obtain ⟨b, hb, hnb⟩ := hy
      by_contra hcon
      exact hnb (.step hH' hH hR.symm (fun a ha => by
        by_contra hna
        exact hcon ⟨a, ha, hna⟩) hb)
    have := (h {x | ¬ Reach v 𝒞 x₁ x}).1 (fun H hH H' hH' hR =>
      (key H hH H' hH' hR).antisymm (key H' hH' H hH hR.symm)) y x₁ hx₁ x₂ hx₂
    by_contra hn
    exact this.2 hn .base
  · intro h ψ
    constructor
    · intro hp
      have key : ∀ x b, Reach v 𝒞 x b → x ∉ ψ → b ∉ ψ := by
        intro x b hxb hx
        induction hxb with
        | base => exact hx
        | @step H H' y b hH hH' hR _ hb ih =>
          intro hbψ
          have : y ∈ R v (adm ψ H') := (mem_R_adm_iff_K v ψ H' y).2 ⟨b, hb, hbψ⟩
          rw [← hp H hH H' hH' hR, mem_R_adm_iff_K] at this
          obtain ⟨a, ha, haψ⟩ := this
          exact ih a ha haψ
      intro y x₁ hx₁ x₂ hx₂
      exact not_iff_not.1 ⟨key _ _ (h y x₁ hx₁ x₂ hx₂), key _ _ (h y x₂ hx₂ x₁ hx₁)⟩
    · intro hψ H hH H' hH' hR
      rw [R_adm_eq_inter τ A₀ v ψ hψ H (h𝒞 H hH), R_adm_eq_inter τ A₀ v ψ hψ H' (h𝒞 H' hH'), hR]

/-- The derivation is reach through occurrences: one for each pair of members with the same readings, at each reading,
from the pasts the first gives it to the pasts the second gives it. -/
theorem reach_iff_jointReach {X Z Y : Type} (v : Z → Y) (𝒞 : Set (Set (X × Z))) (x b : X) :
    Reach v 𝒞 x b ↔ Organization.Occurrence.JointReach.Reach
      (O := {o : Set (X × Z) × Set (X × Z) × Y // o.1 ∈ 𝒞 ∧ o.2.1 ∈ 𝒞 ∧ R v o.1 = R v o.2.1})
      (fun o => {a | (a, o.1.2.2) ∈ K v o.1.1}) (fun o => {a | (a, o.1.2.2) ∈ K v o.1.2.1}) {x} b := by
  constructor <;> intro h
  · induction h with
    | base => exact .base rfl
    | @step H H' y b hH hH' hR _ hb ih => exact .step ⟨(H, H', y), hH, hH', hR⟩ ih hb
  · induction h with
    | base h => obtain rfl := h; exact .base
    | step o _ he ih => exact .step o.2.1 o.2.2.1 o.2.2.2 ih he

/-! ### A necessary condition: isolated pasts -/

theorem Reach.exists_isolated {v : Z → Y} {𝒞 : Set (Set (X × Z))} {x b : X} (h : Reach v 𝒞 x b)
    (hb : b ≠ x) : ∃ H ∈ 𝒞, ∃ H' ∈ 𝒞, ∃ y, R v H = R v H' ∧ (∀ a, (a, y) ∈ K v H ↔ a = x) ∧
      ∃ c, c ≠ x ∧ (c, y) ∈ K v H' := by
  induction h with
  | base => exact absurd rfl hb
  | @step H H' y b hH hH' hR _ hbK ih =>
    by_cases hc : ∃ a, (a, y) ∈ K v H ∧ a ≠ x
    · obtain ⟨a, ha, hax⟩ := hc
      exact ih a ha hax
    · push Not at hc
      refine ⟨H, hH, H', hH', y, hR, fun a => ⟨hc a, ?_⟩, b, hb, hbK⟩
      rintro rfl
      obtain ⟨a', ha'⟩ := (mem_R_iff_K v H y).1 (hR ▸ (mem_R_iff_K v H' y).2 ⟨b, hbK⟩)
      exact hc a' ha' ▸ ha'

theorem exists_isolated_of_criterion (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H)
    (h : ∀ ψ : Set X,
      (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
        ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ))
    {y : Y} {x x' : X} (hx : x ∈ P τ A₀ v y) (hx' : x' ∈ P τ A₀ v y) (hne : x' ≠ x) :
    ∃ H ∈ 𝒞, ∃ H' ∈ 𝒞, ∃ y', R v H = R v H' ∧ (∀ a, (a, y') ∈ K v H ↔ a = x) ∧
      ∃ c, c ≠ x ∧ (c, y') ∈ K v H' :=
  ((criterion_iff_reach τ A₀ v h𝒞).1 h y x hx x' hx').exists_isolated hne

/-! ### Sufficient conditions, the singleton theorem among them -/

theorem criterion_of_direct (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H)
    (hd : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, ∃ H ∈ 𝒞, ∃ H' ∈ 𝒞, R v H = R v H' ∧
      (∀ a, (a, y) ∈ K v H → a = x₁) ∧ (x₂, y) ∈ K v H') (ψ : Set X) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  (criterion_iff_reach τ A₀ v h𝒞).2 (fun y x₁ hx₁ x₂ hx₂ => by
    obtain ⟨H, hH, H', hH', hR, h1, h2⟩ := hd y x₁ hx₁ x₂ hx₂
    exact .step hH hH' hR (fun a ha => h1 a ha ▸ .base) h2) ψ

theorem singletons_recovered (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H)
    (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  refine criterion_of_direct τ A₀ v h𝒞 ?_ ψ
  rintro y x₁ ⟨hx₁, z₁, ht₁, rfl⟩ x₂ ⟨hx₂, z₂, ht₂, hz⟩
  refine ⟨_, h₁ x₁ hx₁ z₁ ht₁, _, h₁ x₂ hx₂ z₂ ht₂, by simp [R, hz], ?_, z₂, rfl, hz⟩
  rintro a ⟨z, hz, -⟩
  exact congrArg Prod.fst hz

/-! ### Attributions that reach every attainable reading -/

/-- The admissible attributions that leave no attainable reading out. -/
def Total (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) : Set (Set (X × Z)) :=
  {H | Records.Admissible τ A₀ H ∧ R v H = {y | (P τ A₀ v y).Nonempty}}

theorem criterion_total (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H ∈ Total τ A₀ v, ∀ H' ∈ Total τ A₀ v, R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  refine criterion_of_direct τ A₀ v (𝒞 := Total τ A₀ v) (fun H hH => hH.1) ?_ ψ
  intro y x₁ hx₁ x₂ hx₂
  have key : ∀ x ∈ P τ A₀ v y,
      {p : X × Z | (p.1 ∈ A₀ ∧ τ p.1 p.2) ∧ (v p.2 = y → p.1 = x)} ∈ Total τ A₀ v := by
    rintro x ⟨hx, z, ht, hz⟩
    refine ⟨fun p hp => hp.1, ?_⟩
    ext y'
    constructor
    · rintro ⟨⟨a, c⟩, ⟨⟨ha, hc⟩, -⟩, rfl⟩
      exact ⟨a, ha, c, hc, rfl⟩
    · rintro ⟨a, ha, c, hc, rfl⟩
      by_cases hy : v c = y
      · exact ⟨(x, z), ⟨⟨hx, ht⟩, fun _ => rfl⟩, hz.trans hy.symm⟩
      · exact ⟨(a, c), ⟨⟨ha, hc⟩, fun h => absurd h hy⟩, rfl⟩
  refine ⟨_, key x₁ hx₁, _, key x₂ hx₂, (key x₁ hx₁).2.trans (key x₂ hx₂).2.symm, ?_, ?_⟩
  · rintro a ⟨z, hz, hy⟩
    exact hz.2 hy
  · obtain ⟨hx, z, ht, hz⟩ := hx₂
    exact ⟨z, ⟨⟨hx, ht⟩, fun _ => rfl⟩, hz⟩

theorem singleton_not_mem_total (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {y₁ y₂ : Y}
    (h₁ : (P τ A₀ v y₁).Nonempty) (h₂ : (P τ A₀ v y₂).Nonempty) (hne : y₁ ≠ y₂) (p : X × Z) :
    {p} ∉ Total τ A₀ v := by
  rintro ⟨-, h⟩
  have e₁ : y₁ ∈ R v {p} := h ▸ h₁
  have e₂ : y₂ ∈ R v {p} := h ▸ h₂
  simp only [R, image_singleton, mem_singleton_iff] at e₁ e₂
  exact hne (e₁.trans e₂.symm)

/-! ### Classes closed under passing to a part -/

theorem reach_iff_of_downward (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (hdown : ∀ H ∈ 𝒞, ∀ H' ⊆ H, H' ∈ 𝒞) (x b : X) :
    Reach v 𝒞 x b ↔ Relation.ReflTransGen
      (fun a b => ∃ y, (∃ H ∈ 𝒞, (a, y) ∈ K v H) ∧ ∃ H ∈ 𝒞, (b, y) ∈ K v H) x b := by
  constructor
  · intro h
    induction h with
    | base => exact .refl
    | @step H H' y b hH hH' hR _ hb ih =>
      obtain ⟨a, ha⟩ := (mem_R_iff_K v H y).1 (hR ▸ (mem_R_iff_K v H' y).2 ⟨b, hb⟩)
      exact (ih a ha).tail ⟨y, ⟨H, hH, ha⟩, H', hH', hb⟩
  · intro h
    induction h with
    | refl => exact .base
    | @tail a b _ hab ih =>
      obtain ⟨y, ⟨H, hH, z, hz, hzy⟩, H', hH', z', hz', hzy'⟩ := hab
      refine .step (y := y) (hdown H hH {(a, z)} (singleton_subset_iff.2 hz))
        (hdown H' hH' {(b, z')} (singleton_subset_iff.2 hz')) (by simp [R, hzy, hzy']) ?_
        ⟨z', rfl, hzy'⟩
      rintro c ⟨w, hw, -⟩
      have hc : c = a := congrArg Prod.fst hw
      exact hc ▸ ih

theorem criterion_iff_of_downward (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H)
    (hdown : ∀ H ∈ 𝒞, ∀ H' ⊆ H, H' ∈ 𝒞) :
    (∀ ψ : Set X,
      (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
        ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, Relation.ReflTransGen
        (fun a b => ∃ y, (∃ H ∈ 𝒞, (a, y) ∈ K v H) ∧ ∃ H ∈ 𝒞, (b, y) ∈ K v H) x₁ x₂ := by
  simp only [criterion_iff_reach τ A₀ v h𝒞, reach_iff_of_downward v hdown]

/-! ### Links between single pasts are not enough in general -/

namespace Examples.Joint

def F : Fin 4 → Fin 3 → Bool → Bool
  | 0, a, y => y && a == 0
  | 1, a, y => y && a == 1
  | 2, a, y => !y || a != 2
  | 3, a, y => !y || a == 2

def S (i : Fin 4) : Set (Fin 3 × Bool) := {p | F i p.1 p.2 = true}

def τ : Fin 3 → Bool → Prop := fun _ _ => True

theorem mem_K (i : Fin 4) (a : Fin 3) (y : Bool) : (a, y) ∈ K id (S i) ↔ F i a y = true := by
  simp [K, S]

theorem R_eq_iff (i j : Fin 4) :
    R id (S i) = R id (S j) ↔ ∀ y, (∃ a, F i a y = true) ↔ ∃ a, F j a y = true := by
  simp only [Set.ext_iff, mem_R_iff_K, mem_K]

theorem reach_all (x b : Fin 3) : Reach id (range S) x b := by
  have st : ∀ (x : Fin 3) (i j : Fin 4) (b : Fin 3),
      (∀ y, (∃ a, F i a y = true) ↔ ∃ a, F j a y = true) →
      (∀ a, F i a true = true → Reach id (range S) x a) → F j b true = true →
      Reach id (range S) x b := fun x i j b hR hall hb =>
    .step ⟨i, rfl⟩ ⟨j, rfl⟩ ((R_eq_iff i j).2 hR) (fun a ha => hall a ((mem_K i a true).1 ha))
      ((mem_K j b true).2 hb)
  have f0 : ∀ a, F 0 a true = true → a = 0 := by decide
  have f1 : ∀ a, F 1 a true = true → a = 1 := by decide
  have f2 : ∀ a, F 2 a true = true → a = 0 ∨ a = 1 := by decide
  have f3 : ∀ a, F 3 a true = true → a = 2 := by decide
  have h01 : Reach id (range S) 0 1 :=
    st 0 0 1 1 (by decide) (fun a ha => f0 a ha ▸ .base) (by decide)
  have h10 : Reach id (range S) 1 0 :=
    st 1 1 0 0 (by decide) (fun a ha => f1 a ha ▸ .base) (by decide)
  have to2 : ∀ x, Reach id (range S) x 0 → Reach id (range S) x 1 → Reach id (range S) x 2 :=
    fun x h0 h1 => st x 2 3 2 (by decide)
      (fun a ha => (f2 a ha).elim (fun e => e ▸ h0) (fun e => e ▸ h1)) (by decide)
  have from2 : ∀ b, F 2 b true = true → Reach id (range S) 2 b := fun b hb =>
    st 2 3 2 b (by decide) (fun a ha => f3 a ha ▸ .base) hb
  fin_cases x <;> fin_cases b
  · exact .base
  · exact h01
  · exact to2 0 .base h01
  · exact h10
  · exact .base
  · exact to2 1 h10 .base
  · exact from2 0 (by decide)
  · exact from2 1 (by decide)
  · exact .base

theorem criterion (ψ : Set (Fin 3)) :
    (∀ H ∈ range S, ∀ H' ∈ range S, R id H = R id H' → R id (adm ψ H) = R id (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ univ id y, ∀ x₂ ∈ P τ univ id y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  (criterion_iff_reach τ univ id (fun _ _ _ _ => ⟨trivial, trivial⟩)).2
    (fun _ x₁ _ x₂ _ => reach_all x₁ x₂) ψ

/-- Links whose source stands alone at a reading never lead from `0` to `2`. -/
theorem not_linked : ¬ Relation.ReflTransGen (fun a b : Fin 3 => ∃ H ∈ range S, ∃ H' ∈ range S,
    ∃ y, R id H = R id H' ∧ (∀ c, (c, y) ∈ K id H ↔ c = a) ∧ (b, y) ∈ K id H') 0 2 := by
  have inv : ∀ (i j : Fin 4) (y : Bool) (a b : Fin 3), a ≠ 2 →
      (∀ y, (∃ a, F i a y = true) ↔ ∃ a, F j a y = true) →
      (∀ c, F i c y = true ↔ c = a) → F j b y = true → b ≠ 2 := by decide +kernel
  intro h
  have : ∀ b, Relation.ReflTransGen (fun a b : Fin 3 => ∃ H ∈ range S, ∃ H' ∈ range S,
      ∃ y, R id H = R id H' ∧ (∀ c, (c, y) ∈ K id H ↔ c = a) ∧ (b, y) ∈ K id H') 0 b → b ≠ 2 := by
    intro b hb
    induction hb with
    | refl => decide
    | tail _ hab ih =>
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, y, hR, h1, h2⟩ := hab
      simp only [mem_K] at h1 h2
      exact inv i j y _ _ ih ((R_eq_iff i j).1 hR) h1 h2
  exact this 2 h rfl

end Examples.Joint

end Cascade.Histories.Records.CriterionClasses
