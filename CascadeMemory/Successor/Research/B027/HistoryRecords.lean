import Mathlib

/-!
# B027 · History records (formalizer-1)

Nothing here is adopted.  Plain set theory.

* Setup A (two times with a reading `v`): exactness of the retained reading under admission of a
  past ground (items 1–3), with a textual bridge to `B3A13.Change.present_sufficient_on_grounds_iff`
  (item 2; the B3-A13 definitions `lawful`, `before`, `present`, `pred` are reproduced verbatim in
  `B3A13Copy`, since the experimental module is not importable here).
* Setup B (histories as an abstract type): the joint-satisfiability record `D` (items 4–10).
-/

set_option autoImplicit false

namespace B027.HistoryRecords

open Set

/-! ## A generic factorization lemma -/

/-- A quantity `f` is a function of `g` on `{a | p a}` iff it is constant on the fibres of `g`. -/
theorem exists_factor_iff {α β γ : Type*} [Nonempty γ] (p : α → Prop) (f : α → γ) (g : α → β) :
    (∃ Φ : β → γ, ∀ a, p a → f a = Φ (g a)) ↔
      ∀ a a', p a → p a' → g a = g a' → f a = f a' := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩ a a' ha ha' hg
    rw [hΦ a ha, hΦ a' ha', hg]
  · intro h
    refine ⟨fun b => if hb : ∃ a, p a ∧ g a = b then f hb.choose else Classical.arbitrary γ, ?_⟩
    intro a ha
    have hb : ∃ a', p a' ∧ g a' = g a := ⟨a, ha, rfl⟩
    dsimp only
    rw [dif_pos hb]
    exact h a _ ha hb.choose_spec.1 hb.choose_spec.2.symm

/-! ## Setup A: two times with a reading -/

section SetupA

variable {X Z Y : Type*}

/-- Admissible history attributions: past in the prior `A₀`, lawful under `τ`. -/
def Admissible (τ : X → Z → Prop) (A₀ : Set X) (H : Set (X × Z)) : Prop :=
  H ⊆ {p | p.1 ∈ A₀ ∧ τ p.1 p.2}

/-- Admission of a past ground. -/
def adm (ψ : Set X) (H : Set (X × Z)) : Set (X × Z) := {p ∈ H | p.1 ∈ ψ}

/-- The retained reading. -/
def R (v : Z → Y) (H : Set (X × Z)) : Set Y := (fun p => v p.2) '' H

/-- The admissible predecessors of a reading. -/
def P (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (y : Y) : Set X :=
  {x ∈ A₀ | ∃ z, τ x z ∧ v z = y}

/-- **Intersection form.**  Under predecessor-constancy, admitting `ψ` acts on the reading as
intersection with the fixed set `{y | P y ⊆ ψ}`. -/
theorem R_adm_eq_inter (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    (hψ : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ))
    (H : Set (X × Z)) (hH : Admissible τ A₀ H) :
    R v (adm ψ H) = R v H ∩ {y | P τ A₀ v y ⊆ ψ} := by
  ext y
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hxz, hxψ⟩, rfl⟩
    refine ⟨⟨(x, z), hxz, rfl⟩, ?_⟩
    intro x' hx'
    have hx : x ∈ P τ A₀ v (v z) := ⟨(hH hxz).1, z, (hH hxz).2, rfl⟩
    exact (hψ _ x hx x' hx').mp hxψ
  · rintro ⟨⟨⟨x, z⟩, hxz, rfl⟩, hP⟩
    have hP' : P τ A₀ v (v z) ⊆ ψ := hP
    exact ⟨(x, z), ⟨hxz, hP' ⟨(hH hxz).1, z, (hH hxz).2, rfl⟩⟩, rfl⟩

theorem mem_R_adm_singleton (v : Z → Y) (ψ : Set X) (x : X) (z : Z) :
    v z ∈ R v (adm ψ ({(x, z)} : Set (X × Z))) ↔ x ∈ ψ := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ha
  · intro hx
    exact ⟨(x, z), ⟨rfl, hx⟩, rfl⟩

/-- **Congruence form of item 1**: equal readings give equal readings after admitting `ψ`, over
admissible attributions, iff `ψ` is constant on every admissible predecessor set of a reading. -/
theorem reading_congr_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Admissible τ A₀ H → Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · rintro h y x₁ ⟨hx₁, z₁, ht₁, rfl⟩ x₂ ⟨hx₂, z₂, ht₂, hz⟩
    have a₁ : Admissible τ A₀ ({(x₁, z₁)} : Set (X × Z)) := by
      intro p hp; rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨hx₁, ht₁⟩
    have a₂ : Admissible τ A₀ ({(x₂, z₂)} : Set (X × Z)) := by
      intro p hp; rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨hx₂, ht₂⟩
    have hR : R v ({(x₁, z₁)} : Set (X × Z)) = R v {(x₂, z₂)} := by
      simp only [R, Set.image_singleton, hz]
    have e := h _ _ a₁ a₂ hR
    have m1 := mem_R_adm_singleton v ψ x₁ z₁
    have m2 := mem_R_adm_singleton v ψ x₂ z₂
    rw [hz, ← e] at m2
    exact m1.symm.trans m2
  · intro hψ H H' hH hH' hR
    rw [R_adm_eq_inter τ A₀ v ψ hψ H hH, R_adm_eq_inter τ A₀ v ψ hψ H' hH', hR]

/-- **Item 1 (`reading_exact_iff`).**  The reading after admitting `ψ` is a function of the
reading before, over admissible attributions, iff `ψ` is constant on every `P y`. -/
theorem reading_exact_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∃ f : Set Y → Set Y, ∀ H : Set (X × Z), Admissible τ A₀ H → R v (adm ψ H) = f (R v H)) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← reading_congr_iff]
  exact exists_factor_iff (Admissible τ A₀) (fun H => R v (adm ψ H)) (R v)

/-- Item 1, the explicit factor: `f S = S ∩ {y | P y ⊆ ψ}`. -/
theorem reading_exact_factor (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    (hψ : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)) :
    ∀ H : Set (X × Z), Admissible τ A₀ H →
      R v (adm ψ H) = (fun S => S ∩ {y | P τ A₀ v y ⊆ ψ}) (R v H) :=
  fun H hH => R_adm_eq_inter τ A₀ v ψ hψ H hH

/-! ### Item 3: the past–reading relation -/

/-- The past–reading relation of an attribution. -/
def K (v : Z → Y) (H : Set (X × Z)) : Set (X × Y) := {q | ∃ z, (q.1, z) ∈ H ∧ v z = q.2}

/-- Item 3(a). -/
theorem R_adm_eq_snd_K (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    R v (adm ψ H) = Prod.snd '' (K v H ∩ ψ ×ˢ (univ : Set Y)) := by
  ext y
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hxz, hx⟩, rfl⟩
    exact ⟨(x, v z), ⟨⟨z, hxz, rfl⟩, hx, trivial⟩, rfl⟩
  · rintro ⟨⟨x, y'⟩, ⟨⟨z, hxz, hz⟩, hx, -⟩, rfl⟩
    exact ⟨(x, z), ⟨hxz, hx⟩, hz⟩

/-- Item 3(b): exact self-update of `K`. -/
theorem K_adm (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    K v (adm ψ H) = K v H ∩ ψ ×ˢ (univ : Set Y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, ⟨hxz, hx⟩, hz⟩
    exact ⟨⟨z, hxz, hz⟩, hx, trivial⟩
  · rintro ⟨⟨z, hxz, hz⟩, hx, -⟩
    exact ⟨z, ⟨hxz, hx⟩, hz⟩

theorem mem_R_adm_singleton_iff_K (v : Z → Y) (H : Set (X × Z)) (x : X) (y : Y) :
    y ∈ R v (adm {x} H) ↔ (x, y) ∈ K v H := by
  constructor
  · rintro ⟨⟨x', z⟩, ⟨hxz, hx'⟩, rfl⟩
    have : x' = x := hx'
    subst this
    exact ⟨z, hxz, rfl⟩
  · rintro ⟨z, hxz, rfl⟩
    exact ⟨(x, z), ⟨hxz, rfl⟩, rfl⟩

/-- Item 3(c), singleton grounds suffice. -/
theorem K_eq_of_singletons (v : Z → Y) (H H' : Set (X × Z))
    (h : ∀ x : X, R v (adm {x} H) = R v (adm {x} H')) : K v H = K v H' := by
  ext ⟨x, y⟩
  rw [← mem_R_adm_singleton_iff_K, ← mem_R_adm_singleton_iff_K, h x]

/-- Item 3(c): `K` is exactly what all post-admission readings determine (no admissibility). -/
theorem R_adm_all_iff_K (v : Z → Y) (H H' : Set (X × Z)) :
    (∀ ψ : Set X, R v (adm ψ H) = R v (adm ψ H')) ↔ K v H = K v H' :=
  ⟨fun h => K_eq_of_singletons v H H' fun x => h {x},
   fun h ψ => by rw [R_adm_eq_snd_K, R_adm_eq_snd_K, h]⟩

end SetupA

/-! ### Item 2: the specialization `Y = Z`, `v = id` and B3-A13 -/

/- Verbatim copies of the B3-A13 definitions (`COMMISSIONS/B3-A13/state/Change.lean`,
`Openings.lean` at exp:a4324b86), which are not importable here. -/
namespace B3A13Copy

variable {W : Type}

def lawful (τ : W → W → Prop) : Set (W × W) := {h | τ h.1 h.2}
def before (A : Set W) : Set (W × W) := {h | h.1 ∈ A}
def present (H : Set (W × W)) : Set W := Prod.snd '' H
def pred (τ : W → W → Prop) (w' : W) : Set W := {w | τ w w'}

theorem constant_on_iff (S ψ : Set W) :
    (S ⊆ ψ ∨ S ∩ ψ = ∅) ↔ ∀ w ∈ S, ∀ v ∈ S, (w ∈ ψ ↔ v ∈ ψ) := by
  constructor
  · rintro (h | h) w hw v hv
    · exact ⟨fun _ => h hv, fun _ => h hw⟩
    · have hn := Set.eq_empty_iff_forall_notMem.mp h
      exact ⟨fun hwψ => absurd ⟨hw, hwψ⟩ (hn w), fun hvψ => absurd ⟨hv, hvψ⟩ (hn v)⟩
  · intro h
    by_cases hex : ∃ w ∈ S, w ∈ ψ
    · obtain ⟨w, hw, hwψ⟩ := hex
      exact Or.inl fun v hv => (h w hw v hv).mp hwψ
    · simp only [not_exists, not_and] at hex
      exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun v hv => hex v hv.1 hv.2)

theorem admissible_iff (τ : W → W → Prop) (A₀ : Set W) (H : Set (W × W)) :
    Admissible τ A₀ H ↔ H ⊆ lawful τ ∩ before A₀ := by
  constructor
  · intro h p hp; exact ⟨(h hp).2, (h hp).1⟩
  · intro h p hp; exact ⟨(h hp).2, (h hp).1⟩

theorem adm_eq (ψ : Set W) (H : Set (W × W)) : adm ψ H = H ∩ before ψ := rfl

theorem R_id_eq (H : Set (W × W)) : R (id : W → W) H = present H := rfl

theorem P_id_eq (τ : W → W → Prop) (A₀ : Set W) (y : W) :
    P τ A₀ (id : W → W) y = A₀ ∩ pred τ y := by
  ext x
  simp only [P, pred, id, Set.mem_setOf_eq, Set.mem_inter_iff, exists_eq_right]

/-- **Item 2.**  The statement of `B3A13.Change.present_sufficient_on_grounds_iff`, on verbatim
copies of its definitions, derived from item 1's congruence form at `v = id`. -/
theorem present_sufficient_on_grounds_iff (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) := by
  have key : ∀ ψ : Set W,
      (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' → present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) := by
    intro ψ
    have e := reading_congr_iff τ A₀ (id : W → W) ψ
    simp only [admissible_iff, adm_eq, R_id_eq, P_id_eq] at e
    rw [e]
    exact forall_congr' fun w' => (constant_on_iff _ ψ).symm
  constructor
  · intro h ψ hψ
    exact (key ψ).mp fun H H' a b c => h H H' a b c ψ hψ
  · intro h H H' a b c ψ hψ
    exact (key ψ).mpr (h ψ hψ) H H' a b c

/-- Item 1 at `v = id`, in the function-existence form. -/
theorem present_exact_iff (τ : W → W → Prop) (A₀ : Set W) (ψ : Set W) :
    (∃ f : Set W → Set W, ∀ H : Set (W × W), H ⊆ lawful τ ∩ before A₀ →
        present (H ∩ before ψ) = f (present H)) ↔
      ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅ := by
  have e := reading_exact_iff τ A₀ (id : W → W) ψ
  simp only [admissible_iff, adm_eq, R_id_eq, P_id_eq] at e
  rw [e]
  exact forall_congr' fun w' => (constant_on_iff _ ψ).symm

end B3A13Copy

/-! ## Setup B: histories as an abstract type -/

section SetupB

open scoped Classical

variable {Hist Y : Type*}

/-- Survivors' readings after admitting the finite set `F` of grounds. -/
def surv (v : Hist → Y) (H : Set Hist) (F : Finset (Set Hist)) : Set Y :=
  v '' {h ∈ H | ∀ ψ ∈ F, h ∈ ψ}

/-- The joint-satisfiability record. -/
def D (v : Hist → Y) (Ψ : Set (Set Hist)) (H : Set Hist) (y : Y) : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, v h = y ∧ ∀ ψ ∈ F, h ∈ ψ}

variable (v : Hist → Y) (Ψ : Set (Set Hist))

/-- Item 4(a): downward closed. -/
theorem D_downward (H : Set Hist) (y : Y) {F G : Finset (Set Hist)} (hGF : G ⊆ F)
    (hF : F ∈ D v Ψ H y) : G ∈ D v Ψ H y := by
  obtain ⟨hFΨ, h, hH, hv, hs⟩ := hF
  exact ⟨fun ψ hψ => hFΨ (Finset.mem_coe.mpr (hGF (Finset.mem_coe.mp hψ))), h, hH, hv,
    fun ψ hψ => hs ψ (hGF hψ)⟩

/-- Item 4(b): exact update. -/
theorem D_inter (H : Set Hist) (y : Y) {ψ : Set Hist} (hψ : ψ ∈ Ψ) :
    D v Ψ (H ∩ ψ) y = {F | ↑F ⊆ Ψ ∧ insert ψ F ∈ D v Ψ H y} := by
  ext F
  constructor
  · rintro ⟨hF, h, ⟨hH, hψh⟩, hv, hs⟩
    refine ⟨hF, ?_, h, hH, hv, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset_iff.mpr ⟨hψ, hF⟩
    · intro φ hφ
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact hψh
      · exact hs φ hφ
  · rintro ⟨hF, -, h, hH, hv, hs⟩
    exact ⟨hF, h, ⟨hH, hs ψ (Finset.mem_insert_self ψ F)⟩, hv,
      fun φ hφ => hs φ (Finset.mem_insert_of_mem hφ)⟩

/-- Item 4(c): answers from the record. -/
theorem mem_surv_iff (H : Set Hist) (y : Y) {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ) :
    y ∈ surv v H F ↔ F ∈ D v Ψ H y := by
  constructor
  · rintro ⟨h, ⟨hH, hs⟩, rfl⟩; exact ⟨hF, h, hH, rfl, hs⟩
  · rintro ⟨-, h, hH, rfl, hs⟩; exact ⟨h, ⟨hH, hs⟩, rfl⟩

/-- Item 4(d): `D` is exactly the survivor function on finite subsets of `Ψ`. -/
theorem D_eq_iff_surv (H H' : Set Hist) :
    D v Ψ H = D v Ψ H' ↔ ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → surv v H F = surv v H' F := by
  constructor
  · intro h F hF
    ext y
    rw [mem_surv_iff v Ψ H y hF, mem_surv_iff v Ψ H' y hF, h]
  · intro h
    funext y
    ext F
    constructor
    · intro hFD
      have hF := hFD.1
      rw [← mem_surv_iff v Ψ H y hF, h F hF] at hFD
      exact (mem_surv_iff v Ψ H' y hF).mp hFD
    · intro hFD
      have hF := hFD.1
      rw [← mem_surv_iff v Ψ H' y hF, ← h F hF] at hFD
      exact (mem_surv_iff v Ψ H y hF).mp hFD

/-- Admitting a list of grounds in sequence. -/
def admitList (H : Set Hist) (l : List (Set Hist)) : Set Hist := l.foldl (fun K ψ => K ∩ ψ) H

theorem admitList_eq (H : Set Hist) (l : List (Set Hist)) :
    admitList H l = {h ∈ H | ∀ ψ ∈ l, h ∈ ψ} := by
  induction l generalizing H with
  | nil => ext h; simp [admitList]
  | cons ψ l ih =>
    rw [show admitList H (ψ :: l) = admitList (H ∩ ψ) l from rfl, ih]
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Item 4(d), commutation: the family after a sequence of admissions depends only on the
underlying set of the list. -/
theorem admitList_congr (H : Set Hist) {l l' : List (Set Hist)} (hl : l.toFinset = l'.toFinset) :
    admitList H l = admitList H l' := by
  rw [admitList_eq, admitList_eq]
  ext h
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hH, hs⟩
    refine ⟨hH, fun ψ hψ => hs ψ ?_⟩
    rw [← List.mem_toFinset, hl, List.mem_toFinset]; exact hψ
  · rintro ⟨hH, hs⟩
    refine ⟨hH, fun ψ hψ => hs ψ ?_⟩
    rw [← List.mem_toFinset, ← hl, List.mem_toFinset]; exact hψ

/-- Item 4(d): survivors after a sequence of admissions are `surv` of its underlying set. -/
theorem image_admitList (H : Set Hist) (l : List (Set Hist)) :
    v '' admitList H l = surv v H l.toFinset := by
  rw [admitList_eq]
  unfold surv
  congr 1
  ext h
  simp only [Set.mem_setOf_eq, List.mem_toFinset]

/-- Item 4(e), explicit form: if each survivor set is `g F` of the record `r`, then `D` is read
off `r`. -/
theorem D_eq_of_surv_factor {ρ : Type*} (r : Set Hist → ρ) (g : Finset (Set Hist) → ρ → Set Y)
    (hg : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → ∀ H, surv v H F = g F (r H)) (H : Set Hist) :
    D v Ψ H = fun y => {F | ↑F ⊆ Ψ ∧ y ∈ g F (r H)} := by
  funext y
  ext F
  constructor
  · intro hFD
    refine ⟨hFD.1, ?_⟩
    rw [← hg F hFD.1 H, mem_surv_iff v Ψ H y hFD.1]
    exact hFD
  · rintro ⟨hF, hy⟩
    rw [← hg F hF H, mem_surv_iff v Ψ H y hF] at hy
    exact hy

/-- **Item 4(e).**  Any record from which every survivor set is a function determines `D`. -/
theorem D_factors_through {ρ : Type*} (r : Set Hist → ρ)
    (hr : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → ∃ g : ρ → Set Y, ∀ H, surv v H F = g (r H)) :
    ∃ G : ρ → Y → Set (Finset (Set Hist)), ∀ H, D v Ψ H = G (r H) := by
  let g : Finset (Set Hist) → ρ → Set Y :=
    fun F => if hF : ↑F ⊆ Ψ then (hr F hF).choose else fun _ => ∅
  have hg : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → ∀ H, surv v H F = g F (r H) := by
    intro F hF H
    simp only [g, dif_pos hF]
    exact (hr F hF).choose_spec H
  exact ⟨fun x y => {F | ↑F ⊆ Ψ ∧ y ∈ g F x}, fun H => D_eq_of_surv_factor v Ψ r g hg H⟩

/-! ### Item 6: collapse -/

/-- **Item 6.**  If every ground is constant on the `v`-fibres within `Amb`, then for `H ⊆ Amb` the
record depends on `H` only through `y ∈ v '' H`. -/
theorem D_collapse (Amb : Set Hist)
    (hΨ : ∀ ψ ∈ Ψ, ∀ h ∈ Amb, ∀ h' ∈ Amb, v h = v h' → (h ∈ ψ ↔ h' ∈ ψ))
    (H : Set Hist) (hH : H ⊆ Amb) (y : Y) :
    D v Ψ H y =
      {F : Finset (Set Hist) | ↑F ⊆ Ψ ∧ y ∈ v '' H ∧ ∀ ψ ∈ F, ∀ h ∈ Amb, v h = y → h ∈ ψ} := by
  ext F
  constructor
  · rintro ⟨hF, h, hh, rfl, hs⟩
    exact ⟨hF, ⟨h, hh, rfl⟩, fun ψ hψ h' hh' hv =>
      (hΨ ψ (hF (Finset.mem_coe.mpr hψ)) h (hH hh) h' hh' hv.symm).mp (hs ψ hψ)⟩
  · rintro ⟨hF, ⟨h, hh, rfl⟩, hs⟩
    exact ⟨hF, h, hh, rfl, fun ψ hψ => hs ψ hψ h (hH hh) rfl⟩

theorem D_collapse_congr (Amb : Set Hist)
    (hΨ : ∀ ψ ∈ Ψ, ∀ h ∈ Amb, ∀ h' ∈ Amb, v h = v h' → (h ∈ ψ ↔ h' ∈ ψ))
    (H H' : Set Hist) (hH : H ⊆ Amb) (hH' : H' ⊆ Amb) (he : v '' H = v '' H') :
    D v Ψ H = D v Ψ H' := by
  funext y
  rw [D_collapse v Ψ Amb hΨ H hH, D_collapse v Ψ Amb hΨ H' hH', he]

/-! ### Item 7: the type record -/

/-- The `Ψ`-type of a history. -/
def typeOf (Ψ : Set (Set Hist)) (h : Hist) : Set (Set Hist) := {ψ ∈ Ψ | h ∈ ψ}

/-- The type record. -/
def KT (H : Set Hist) : Set (Set (Set Hist) × Y) := (fun h => (typeOf Ψ h, v h)) '' H

/-- Item 7: `KT` determines `D`. -/
theorem D_eq_of_KT (H : Set Hist) (y : Y) :
    D v Ψ H y = {F : Finset (Set Hist) | ↑F ⊆ Ψ ∧ ∃ T, (T, y) ∈ KT v Ψ H ∧ ↑F ⊆ T} := by
  ext F
  constructor
  · rintro ⟨hF, h, hh, rfl, hs⟩
    exact ⟨hF, typeOf Ψ h, ⟨h, hh, rfl⟩, fun ψ hψ => ⟨hF hψ, hs ψ hψ⟩⟩
  · rintro ⟨hF, T, ⟨h, hh, he⟩, hT⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hF, h, hh, rfl, fun ψ hψ => (hT (Finset.mem_coe.mpr hψ)).2⟩

theorem D_congr_of_KT (H H' : Set Hist) (h : KT v Ψ H = KT v Ψ H') : D v Ψ H = D v Ψ H' := by
  funext y
  rw [D_eq_of_KT, D_eq_of_KT, h]

/-! ### Item 9: a physical step -/

section Step

variable {Z Z' Y' : Type*}

/-- The joint record after one further step. -/
def D' (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (Ψ : Set (Set Hist)) (H : Set Hist)
    (y' : Y') : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, ∃ z', σ (fin h) z' ∧ v' z' = y' ∧ ∀ ψ ∈ F, h ∈ ψ}

/-- **Item 9, forward.**  Relational lumpability gives the new record as a union of old ones. -/
theorem D'_eq_iUnion (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (T : Y → Y' → Prop)
    (hT : ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y') (H : Set Hist) (y' : Y') :
    D' fin σ v' Ψ H y' = ⋃ (y : Y) (_ : T y y'), D (w ∘ fin) Ψ H y := by
  ext F
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hF, h, hh, z', hσ, hv', hs⟩
    exact ⟨w (fin h), (hT (fin h) y').mp ⟨z', hσ, hv'⟩, hF, h, hh, rfl, hs⟩
  · rintro ⟨y, hTy, hF, h, hh, rfl, hs⟩
    obtain ⟨z', hσ, hv'⟩ := (hT (fin h) y').mpr hTy
    exact ⟨hF, h, hh, z', hσ, hv', hs⟩

/-- **Item 9, converse (Nerode form).**  If equal old records give equal new records, and states
of equal reading have preimage histories of equal `Ψ`-type, then a reading-level `T` exists. -/
theorem exists_T_of_D_determines (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y')
    (w : Z → Y) (Ψ : Set (Set Hist))
    (hdet : ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      D' fin σ v' Ψ H = D' fin σ v' Ψ H')
    (hrich : ∀ z₁ z₂, w z₁ = w z₂ →
      ∃ h₁ h₂, fin h₁ = z₁ ∧ fin h₂ = z₂ ∧ ∀ ψ ∈ Ψ, (h₁ ∈ ψ ↔ h₂ ∈ ψ)) :
    ∃ T : Y → Y' → Prop, ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y' := by
  refine ⟨fun y y' => ∃ z, w z = y ∧ ∃ z', σ z z' ∧ v' z' = y',
    fun z y' => ⟨fun hz => ⟨z, rfl, hz⟩, ?_⟩⟩
  rintro ⟨z₂, hz₂, z', hσ, hv'⟩
  obtain ⟨h₁, h₂, rfl, rfl, htype⟩ := hrich z z₂ hz₂.symm
  have hD : D (w ∘ fin) Ψ {h₁} = D (w ∘ fin) Ψ {h₂} := by
    funext y
    ext F
    constructor
    · rintro ⟨hF, h, hh, hv, hs⟩
      rw [Set.mem_singleton_iff] at hh; subst hh
      exact ⟨hF, h₂, Set.mem_singleton h₂, hz₂.trans hv,
        fun ψ hψ => (htype ψ (hF (Finset.mem_coe.mpr hψ))).mp (hs ψ hψ)⟩
    · rintro ⟨hF, h, hh, hv, hs⟩
      rw [Set.mem_singleton_iff] at hh; subst hh
      exact ⟨hF, h₁, Set.mem_singleton h₁, hz₂.symm.trans hv,
        fun ψ hψ => (htype ψ (hF (Finset.mem_coe.mpr hψ))).mpr (hs ψ hψ)⟩
  have hD' := hdet _ _ hD
  have hmem : (∅ : Finset (Set Hist)) ∈ D' fin σ v' Ψ {h₂} y' :=
    ⟨by simp, h₂, Set.mem_singleton h₂, z', hσ, hv', by simp⟩
  rw [← hD'] at hmem
  obtain ⟨-, h, hh, z'', hσ', hv'', -⟩ := hmem
  rw [Set.mem_singleton_iff] at hh; subst hh
  exact ⟨z'', hσ', hv''⟩

/-- Item 9, converse in the function form asked for. -/
theorem exists_T_of_D'_function (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y')
    (w : Z → Y) (Ψ : Set (Set Hist))
    (hΦ : ∃ Φ : (Y → Set (Finset (Set Hist))) → Y' → Set (Finset (Set Hist)),
      ∀ H, D' fin σ v' Ψ H = Φ (D (w ∘ fin) Ψ H))
    (hrich : ∀ z₁ z₂, w z₁ = w z₂ →
      ∃ h₁ h₂, fin h₁ = z₁ ∧ fin h₂ = z₂ ∧ ∀ ψ ∈ Ψ, (h₁ ∈ ψ ↔ h₂ ∈ ψ)) :
    ∃ T : Y → Y' → Prop, ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y' := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  exact exists_T_of_D_determines fin σ v' w Ψ (fun H H' h => by rw [hΦ, hΦ, h]) hrich

end Step

/-! ### Item 10: withdrawal -/

/-- Admit or withdraw a ground. -/
inductive Op (α : Type*)
  | admit (ψ : α)
  | withdraw (ψ : α)

def Op.ground {α : Type*} : Op α → α
  | .admit ψ => ψ
  | .withdraw ψ => ψ

def Op.apply {α : Type*} [DecidableEq α] : Op α → Finset α → Finset α
  | .admit ψ, F => insert ψ F
  | .withdraw ψ, F => F.erase ψ

/-- Run a sequence of admissions and withdrawals on the admitted set. -/
noncomputable def run (ops : List (Op (Set Hist))) (F : Finset (Set Hist)) : Finset (Set Hist) :=
  ops.foldl (fun F o => o.apply F) F

theorem run_subset (ops : List (Op (Set Hist))) (F : Finset (Set Hist)) (hF : ↑F ⊆ Ψ)
    (hops : ∀ o ∈ ops, o.ground ∈ Ψ) : ↑(run ops F) ⊆ Ψ := by
  induction ops generalizing F with
  | nil => exact hF
  | cons o ops ih =>
    show ↑(run ops (o.apply F)) ⊆ Ψ
    apply ih
    · cases o with
      | admit ψ =>
        show ↑(insert ψ F) ⊆ Ψ
        rw [Finset.coe_insert]
        exact Set.insert_subset_iff.mpr ⟨hops (Op.admit ψ) (by simp), hF⟩
      | withdraw ψ =>
        show ↑(F.erase ψ) ⊆ Ψ
        exact (Finset.coe_subset.mpr (Finset.erase_subset ψ F)).trans hF
    · intro o' ho'
      exact hops o' (List.mem_cons_of_mem _ ho')

/-- **Item 10, the state `(D H_base, F)` suffices.**  After any admit/withdraw sequence, the
answer `surv base (run ops F)` is read off `D base` and the current admitted set. -/
theorem surv_run_eq (H : Set Hist) (ops : List (Op (Set Hist))) (F : Finset (Set Hist))
    (hF : ↑F ⊆ Ψ) (hops : ∀ o ∈ ops, o.ground ∈ Ψ) :
    surv v H (run ops F) = {y | run ops F ∈ D v Ψ H y} := by
  ext y
  exact mem_surv_iff v Ψ H y (run_subset Ψ ops F hF hops)

theorem surv_run_determined (H H' : Set Hist) (hD : D v Ψ H = D v Ψ H')
    (ops : List (Op (Set Hist))) (F : Finset (Set Hist))
    (hF : ↑F ⊆ Ψ) (hops : ∀ o ∈ ops, o.ground ∈ Ψ) :
    surv v H (run ops F) = surv v H' (run ops F) := by
  rw [surv_run_eq v Ψ H ops F hF hops, surv_run_eq v Ψ H' ops F hF hops, hD]

end SetupB

/-! ## Examples -/

section Examples

open scoped Classical

/-! ### Item 5: the separating example -/

namespace Ex5

def A : Set (Bool × Bool) := {h | h.1 = true}
def B : Set (Bool × Bool) := {h | h.2 = true}
def Ψ : Set (Set (Bool × Bool)) := {A, B}
def v : Bool × Bool → Unit := fun _ => ()
def Hpar : Set (Bool × Bool) := {(false, false), (true, true)}
def Hcross : Set (Bool × Bool) := {(false, true), (true, false)}

theorem surv_univ_of {H : Set (Bool × Bool)} {F : Finset (Set (Bool × Bool))}
    (h : ∃ x ∈ H, ∀ ψ ∈ F, x ∈ ψ) : surv v H F = univ := by
  obtain ⟨x, hx, hs⟩ := h
  ext ⟨⟩
  exact ⟨fun _ => trivial, fun _ => ⟨x, ⟨hx, hs⟩, rfl⟩⟩

theorem reading_eq : v '' Hpar = v '' Hcross := by
  ext ⟨⟩
  exact ⟨fun _ => ⟨(false, true), by simp [Hcross], rfl⟩,
    fun _ => ⟨(false, false), by simp [Hpar], rfl⟩⟩

theorem surv_empty : surv v Hpar ∅ = surv v Hcross ∅ := by
  rw [surv_univ_of ⟨(false, false), by simp [Hpar], by simp⟩,
    surv_univ_of ⟨(false, true), by simp [Hcross], by simp⟩]

theorem surv_A : surv v Hpar {A} = surv v Hcross {A} := by
  rw [surv_univ_of ⟨(true, true), by simp [Hpar], by simp [A]⟩,
    surv_univ_of ⟨(true, false), by simp [Hcross], by simp [A]⟩]

theorem surv_B : surv v Hpar {B} = surv v Hcross {B} := by
  rw [surv_univ_of ⟨(true, true), by simp [Hpar], by simp [B]⟩,
    surv_univ_of ⟨(false, true), by simp [Hcross], by simp [B]⟩]

theorem surv_AB_par : surv v Hpar {A, B} = univ :=
  surv_univ_of ⟨(true, true), by simp [Hpar], by
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hψ
    · simp [A]
    · rw [Finset.mem_singleton.mp hψ]; simp [B]⟩

theorem surv_AB_cross : surv v Hcross {A, B} = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, ⟨hx, hs⟩, -⟩
  have hA : x ∈ A := hs A (Finset.mem_insert_self A {B})
  have hB : x ∈ B := hs B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  simp only [Hcross, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · simp [A] at hA
  · simp [B] at hB

/-- **Item 5.**  Same reading and same survivors on `∅`, `{A}`, `{B}`, but different joint
records (they differ on `{A, B}`). -/
theorem separating :
    v '' Hpar = v '' Hcross ∧ surv v Hpar ∅ = surv v Hcross ∅ ∧
      surv v Hpar {A} = surv v Hcross {A} ∧ surv v Hpar {B} = surv v Hcross {B} ∧
      surv v Hpar {A, B} ≠ surv v Hcross {A, B} ∧ D v Ψ Hpar ≠ D v Ψ Hcross := by
  have hne : surv v Hpar {A, B} ≠ surv v Hcross {A, B} := by
    rw [surv_AB_par, surv_AB_cross]
    exact Set.univ_nonempty.ne_empty
  refine ⟨reading_eq, surv_empty, surv_A, surv_B, hne, ?_⟩
  intro h
  have hsub : ↑({A, B} : Finset (Set (Bool × Bool))) ⊆ Ψ := by
    intro ψ hψ
    simp only [Finset.coe_insert, Finset.coe_singleton] at hψ
    exact hψ
  exact hne ((D_eq_iff_surv v Ψ Hpar Hcross).mp h _ hsub)

end Ex5

/-! ### Item 7: `KT` is not minimal -/

namespace Ex7

def Ψ : Set (Set Bool) := {{true}}
def v : Bool → Unit := fun _ => ()

theorem sat_true {F : Finset (Set Bool)} (hF : ↑F ⊆ Ψ) : ∀ ψ ∈ F, true ∈ ψ := by
  intro ψ hψ
  have : ψ = {true} := hF (Finset.mem_coe.mpr hψ)
  rw [this]; exact Set.mem_singleton true

/-- **Item 7 example.**  `KT univ ≠ KT {true}` but the joint records agree. -/
theorem KT_not_minimal :
    KT v Ψ (univ : Set Bool) ≠ KT v Ψ {true} ∧ D v Ψ (univ : Set Bool) = D v Ψ {true} := by
  constructor
  · intro h
    have hmem : (typeOf Ψ false, ()) ∈ KT v Ψ (univ : Set Bool) := ⟨false, trivial, rfl⟩
    rw [h] at hmem
    obtain ⟨x, hx, he⟩ := hmem
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp only [Prod.mk.injEq] at he
    have h1 : ({true} : Set Bool) ∈ typeOf Ψ true := ⟨Set.mem_singleton _, Set.mem_singleton _⟩
    rw [he.1] at h1
    exact absurd h1.2 (by simp)
  · funext y
    ext F
    constructor
    · rintro ⟨hF, -⟩; exact ⟨hF, true, Set.mem_singleton true, rfl, sat_true hF⟩
    · rintro ⟨hF, -⟩; exact ⟨hF, true, trivial, rfl, sat_true hF⟩

end Ex7

/-! ### Item 8: composition through an interface -/

section Composition

variable {X₀ X₁ Y : Type*}

/-- Composite family of a two-stage relation. -/
def comp (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) : Set (X₀ × X₁ × Y) :=
  {h | (h.1, h.2.1) ∈ E₁ ∧ (h.2.1, h.2.2) ∈ E₂}

def fin3 : X₀ × X₁ × Y → Y := fun h => h.2.2
def lift₁ (ψ : Set X₀) : Set (X₀ × X₁ × Y) := {h | h.1 ∈ ψ}
def lift₂ (ψ : Set X₁) : Set (X₀ × X₁ × Y) := {h | h.2.1 ∈ ψ}

def liftΨ (Ψ₁ : Set (Set X₀)) (Ψ₂ : Set (Set X₁)) : Set (Set (X₀ × X₁ × Y)) :=
  lift₁ '' Ψ₁ ∪ lift₂ '' Ψ₂

noncomputable def joint (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁)) : Finset (Set (X₀ × X₁ × Y)) :=
  F₁.image lift₁ ∪ F₂.image lift₂

theorem sat_joint (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁)) (h : X₀ × X₁ × Y) :
    (∀ ψ ∈ joint F₁ F₂, h ∈ ψ) ↔ (∀ ψ ∈ F₁, h.1 ∈ ψ) ∧ (∀ ψ ∈ F₂, h.2.1 ∈ ψ) := by
  constructor
  · intro hs
    exact ⟨fun ψ hψ => hs (lift₁ ψ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ)),
      fun ψ hψ => hs (lift₂ ψ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ))⟩
  · rintro ⟨h1, h2⟩ φ hφ
    rcases Finset.mem_union.mp hφ with hφ | hφ
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ; exact h1 ψ hψ
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ; exact h2 ψ hψ

theorem joint_subset {Ψ₁ : Set (Set X₀)} {Ψ₂ : Set (Set X₁)} {F₁ : Finset (Set X₀)}
    {F₂ : Finset (Set X₁)} (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) :
    ((joint F₁ F₂ : Finset (Set (X₀ × X₁ × Y))) : Set (Set (X₀ × X₁ × Y))) ⊆ liftΨ Ψ₁ Ψ₂ := by
  intro φ hφ
  rw [Finset.mem_coe] at hφ
  rcases Finset.mem_union.mp hφ with hφ | hφ
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact Or.inl ⟨ψ, hF₁ (Finset.mem_coe.mpr hψ), rfl⟩
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact Or.inr ⟨ψ, hF₂ (Finset.mem_coe.mpr hψ), rfl⟩

/-- **Item 8.**  The joint record of the composite is computed through the interface. -/
theorem joint_mem_D_iff (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) (Ψ₁ : Set (Set X₀))
    (Ψ₂ : Set (Set X₁)) (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁))
    (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) (c : Y) :
    joint F₁ F₂ ∈ D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁ E₂) c ↔
      ∃ b, (b, c) ∈ E₂ ∧ (∀ ψ ∈ F₂, b ∈ ψ) ∧ ∃ a, (a, b) ∈ E₁ ∧ ∀ ψ ∈ F₁, a ∈ ψ := by
  constructor
  · rintro ⟨-, ⟨a, b, c'⟩, ⟨h1, h2⟩, rfl, hs⟩
    rw [sat_joint] at hs
    exact ⟨b, h2, hs.2, a, h1, hs.1⟩
  · rintro ⟨b, h2, hb, a, h1, ha⟩
    exact ⟨joint_subset hF₁ hF₂, (a, b, c), ⟨h1, h2⟩, rfl, (sat_joint F₁ F₂ _).mpr ⟨ha, hb⟩⟩

/-- The interface-indexed stage-0 record. -/
def stage₁ (E₁ : Set (X₀ × X₁)) (Ψ₁ : Set (Set X₀)) (b : X₁) : Set (Finset (Set X₀)) :=
  {F₁ | ↑F₁ ⊆ Ψ₁ ∧ ∃ a, (a, b) ∈ E₁ ∧ ∀ ψ ∈ F₁, a ∈ ψ}

/-- Item 8, through the interface-indexed stage record. -/
theorem joint_mem_D_iff_stage (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) (Ψ₁ : Set (Set X₀))
    (Ψ₂ : Set (Set X₁)) (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁))
    (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) (c : Y) :
    joint F₁ F₂ ∈ D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁ E₂) c ↔
      ∃ b, (b, c) ∈ E₂ ∧ (∀ ψ ∈ F₂, b ∈ ψ) ∧ F₁ ∈ stage₁ E₁ Ψ₁ b := by
  rw [joint_mem_D_iff E₁ E₂ Ψ₁ Ψ₂ F₁ F₂ hF₁ hF₂ c]
  constructor
  · rintro ⟨b, h2, hb, rest⟩; exact ⟨b, h2, hb, hF₁, rest⟩
  · rintro ⟨b, h2, hb, -, rest⟩; exact ⟨b, h2, hb, rest⟩

end Composition

namespace Ex8

def Ψ₁ : Set (Set Bool) := {{true}}
def Ψ₂ : Set (Set Bool) := {{true}}
def E₁par : Set (Bool × Bool) := {(false, false), (true, true)}
def E₁cross : Set (Bool × Bool) := {(false, true), (true, false)}
def E₂ : Set (Bool × Unit) := univ

abbrev Dpar := D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁par E₂)
abbrev Dcross := D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁cross E₂)

theorem sat_true {F : Finset (Set Bool)} (hF : ↑F ⊆ ({{true}} : Set (Set Bool))) :
    ∀ ψ ∈ F, true ∈ ψ := by
  intro ψ hψ
  have : ψ = {true} := hF (Finset.mem_coe.mpr hψ)
  rw [this]; exact Set.mem_singleton true

theorem empty_sub {α : Type*} (S : Set (Set α)) : ↑(∅ : Finset (Set α)) ⊆ S := by simp

/-- **Item 8, forgetting the interface.**  The per-language records indexed by the final reading
agree for the parallel and crossed composites, but the joint records differ. -/
theorem forget_interface :
    (∀ F₁ : Finset (Set Bool), ↑F₁ ⊆ Ψ₁ → ∀ c,
        (joint F₁ ∅ ∈ Dpar c ↔ joint F₁ ∅ ∈ Dcross c)) ∧
    (∀ F₂ : Finset (Set Bool), ↑F₂ ⊆ Ψ₂ → ∀ c,
        (joint ∅ F₂ ∈ Dpar c ↔ joint ∅ F₂ ∈ Dcross c)) ∧
    joint {{true}} {{true}} ∈ Dpar () ∧ joint {{true}} {{true}} ∉ Dcross () := by
  have h1 : ↑({{true}} : Finset (Set Bool)) ⊆ Ψ₁ := by simp [Ψ₁]
  have h2 : ↑({{true}} : Finset (Set Bool)) ⊆ Ψ₂ := by simp [Ψ₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F₁ hF₁ c
    rw [joint_mem_D_iff _ _ _ _ _ _ hF₁ (empty_sub _) c,
      joint_mem_D_iff _ _ _ _ _ _ hF₁ (empty_sub _) c]
    exact ⟨fun _ => ⟨false, trivial, by simp, true, by simp [E₁cross], sat_true hF₁⟩,
      fun _ => ⟨true, trivial, by simp, true, by simp [E₁par], sat_true hF₁⟩⟩
  · intro F₂ hF₂ c
    rw [joint_mem_D_iff _ _ _ _ _ _ (empty_sub _) hF₂ c,
      joint_mem_D_iff _ _ _ _ _ _ (empty_sub _) hF₂ c]
    exact ⟨fun _ => ⟨true, trivial, sat_true hF₂, false, by simp [E₁cross], by simp⟩,
      fun _ => ⟨true, trivial, sat_true hF₂, true, by simp [E₁par], by simp⟩⟩
  · rw [joint_mem_D_iff _ _ _ _ _ _ h1 h2]
    exact ⟨true, trivial, by simp, true, by simp [E₁par], by simp⟩
  · rw [joint_mem_D_iff _ _ _ _ _ _ h1 h2]
    rintro ⟨b, -, hb, a, hab, ha⟩
    have hb' : b ∈ ({true} : Set Bool) := hb {true} (Finset.mem_singleton_self _)
    have ha' : a ∈ ({true} : Set Bool) := ha {true} (Finset.mem_singleton_self _)
    rw [Set.mem_singleton_iff] at hb' ha'
    subst hb' ha'
    simp [E₁cross] at hab

end Ex8

/-! ### Item 9: the richness hypothesis cannot be dropped -/

namespace Ex9

def Ψ : Set (Set Bool) := {{true}, {false}}
def w : Bool → Unit := fun _ => ()
def σ : Bool → Bool → Prop := fun z z' => z' = z

theorem singleton_sub (b : Bool) : ↑({{b}} : Finset (Set Bool)) ⊆ Ψ := by
  cases b <;> simp [Ψ]

theorem mem_iff_D (H : Set Bool) (b : Bool) :
    ({{b}} : Finset (Set Bool)) ∈ D (w ∘ id) Ψ H () ↔ b ∈ H := by
  constructor
  · rintro ⟨-, h, hh, -, hs⟩
    have : h ∈ ({b} : Set Bool) := hs {b} (Finset.mem_singleton_self _)
    rw [Set.mem_singleton_iff] at this
    rwa [this] at hh
  · intro hb
    refine ⟨singleton_sub b, b, hb, rfl, ?_⟩
    intro ψ hψ
    rw [Finset.mem_singleton.mp hψ]
    exact Set.mem_singleton b

/-- **Item 9 boundary.**  Here `D` determines `D'` (indeed `D` determines `H`), yet no
reading-level `T` exists: the converse needs the richness hypothesis. -/
theorem converse_needs_richness :
    (∀ H H' : Set Bool, D (w ∘ id) Ψ H = D (w ∘ id) Ψ H' →
        D' id σ id Ψ H = D' id σ id Ψ H') ∧
      ¬ ∃ T : Unit → Bool → Prop, ∀ z y', (∃ z', σ z z' ∧ id z' = y') ↔ T (w z) y' := by
  constructor
  · intro H H' h
    have : H = H' := by
      ext b
      rw [← mem_iff_D, ← mem_iff_D, h]
    rw [this]
  · rintro ⟨T, hT⟩
    have ht : T () true := (hT true true).mp ⟨true, rfl, rfl⟩
    obtain ⟨z', hσ, hz'⟩ := (hT false true).mpr ht
    simp only [σ, id] at hσ hz'
    rw [hσ] at hz'
    exact Bool.false_ne_true hz'

end Ex9

/-! ### Item 10: the withdrawal witness -/

namespace Ex10

def Ψ : Set (Set Bool) := {{true}}
def ψ : Set Bool := {true}
def H₁ : Set Bool := {true}
def H₂ : Set Bool := univ

/-- **Item 10 witness.**  `H₁ ⊂ H₂`, equal records after admitting `ψ`, different records before:
no function of the current record recovers the record after withdrawing `ψ`. -/
theorem withdrawal_witness :
    H₁ ⊂ H₂ ∧ ψ ∈ Ψ ∧ D id Ψ (H₁ ∩ ψ) = D id Ψ (H₂ ∩ ψ) ∧ D id Ψ H₁ ≠ D id Ψ H₂ := by
  refine ⟨?_, Set.mem_singleton _, ?_, ?_⟩
  · rw [H₂, Set.ssubset_univ_iff]
    intro h
    have : false ∈ H₁ := h ▸ Set.mem_univ false
    simp [H₁] at this
  · have : H₁ ∩ ψ = H₂ ∩ ψ := by simp [H₁, H₂, ψ]
    rw [this]
  · intro h
    have hm : (∅ : Finset (Set Bool)) ∈ D id Ψ H₂ false := ⟨by simp, false, trivial, rfl, by simp⟩
    rw [← h] at hm
    obtain ⟨-, x, hx, hxv, -⟩ := hm
    rw [H₁, Set.mem_singleton_iff] at hx
    rw [hx] at hxv
    simp at hxv

theorem no_withdrawal_map :
    ¬ ∃ W : (Bool → Set (Finset (Set Bool))) → Bool → Set (Finset (Set Bool)),
      ∀ H : Set Bool, D id Ψ H = W (D id Ψ (H ∩ ψ)) := by
  rintro ⟨W, hW⟩
  obtain ⟨-, -, he, hne⟩ := withdrawal_witness
  exact hne (by rw [hW H₁, hW H₂, he])

end Ex10

end Examples

end B027.HistoryRecords
