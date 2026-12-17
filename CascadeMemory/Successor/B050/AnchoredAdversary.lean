import B050.Certificate

/-!
# Critic (B050, critic-2): anchored adversary systems

* `reports_fail_iff_one_system`: for a menu of reports, one adversary system (the canonical one)
  serves every report; only the fibre depends on the report tried.
* `anchored_adversary`, `not_settleable_of_anchored`: an *anchored* adversary always keeps the
  cell of one fixed case `x` (certificate-complexity form: every agreement cell of `x` on at most
  `n` accessible tests is unwarranted).
* `blockCert_adversary`, `not_settleable_of_blockCert'`: a block-sensitivity certificate is an
  adversary system, and an anchored one (every part contains `x`).
* `Gap.no_anchor_one`: on A009's Gap (Fin 3, identity, tests "is it i?") no case anchors an
  adversary at `n = 1`, though Gap is unsettleable at 1 (`Gap.adversary_one`): its adversary
  keeps the all-"no" record, which no single case realizes.
-/

namespace B050.Remedy

open Classical

variable {X Y ι O : Type}

theorem reports_fail_iff_one_system {J : Type} {β : J → Type} (R : X → Y → Prop)
    (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) (f : (j : J) → X → β j) :
    (∀ j, ¬ ReportSuffices R t A n Γ (f j)) ↔
      ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ ∀ j, ∃ b, fibre (f j) Γ b ∈ F n := by
  constructor
  · intro h
    refine ⟨_, adversary_unsettleable R t A, fun j => ?_⟩
    have := h j
    unfold ReportSuffices at this
    push_neg at this
    exact this
  · rintro ⟨F, hF, hj⟩ j hs
    obtain ⟨b, hb⟩ := hj j
    exact not_settleable_of_adversary hF hb (hs b)

/-- The agreement cell of `x` on the tests `T`. -/
def agree (t : ι → X → O) (Γ : Set X) (x : X) (T : Finset ι) : Set X :=
  {z | z ∈ Γ ∧ ∀ i ∈ T, t i z = t i x}

/-- Anchored adversary: keep the cell of `x`. -/
theorem anchored_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) (x : X)
    (hx : ∀ T : Finset ι, (↑T ⊆ A) → T.card ≤ n → ¬ ∃ y, ∀ z ∈ agree t Γ x T, R z y) :
    Adversary R t A (fun k => {S | ∃ T : Finset ι, ↑T ⊆ A ∧ T.card + k ≤ n ∧ S = agree t Γ x T})
    := by
  refine ⟨fun k S ⟨T, hT, hc, hS⟩ => hS ▸ hx T hT (by omega), ?_⟩
  rintro k S ⟨T, hT, hc, rfl⟩ i hi
  refine ⟨t i x, insert i T, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hT hj
  · have := Finset.card_insert_le i T; omega
  · ext z
    constructor
    · rintro ⟨⟨hz, hzT⟩, hzi⟩
      refine ⟨hz, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hzi
      · exact hzT j hj
    · rintro ⟨hz, hzT⟩
      exact ⟨⟨hz, fun j hj => hzT j (Finset.mem_insert_of_mem hj)⟩,
        hzT i (Finset.mem_insert_self i T)⟩

theorem not_settleable_of_anchored {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} (x : X)
    (hx : ∀ T : Finset ι, (↑T ⊆ A) → T.card ≤ n → ¬ ∃ y, ∀ z ∈ agree t Γ x T, R z y) :
    ¬ Settleable R t A n Γ := by
  refine not_settleable_of_adversary (anchored_adversary R t A n Γ x hx) ⟨∅, by simp, by simp, ?_⟩
  ext z; simp [agree]

/-- A block-sensitivity certificate as an adversary system (every part contains `x`). -/
theorem blockCert_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (x : X) (B : Fin (n + 1) → Set ι) (hB : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (xs : Fin (n + 1) → X) (hag : ∀ j, ∀ i ∈ A, i ∉ B j → t i (xs j) = t i x)
    (hR : ∀ j y, ¬ (R x y ∧ R (xs j) y)) :
    Adversary R t A
      (fun k => {S | x ∈ S ∧ k + 1 ≤ (Finset.univ.filter (fun j => xs j ∈ S)).card}) := by
  refine ⟨fun k S ⟨hxS, hc⟩ ⟨y, hy⟩ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ : (Finset.univ.filter (fun j => xs j ∈ S)).Nonempty :=
      Finset.card_pos.mp (by omega)
    exact hR j y ⟨hy x hxS, hy _ (Finset.mem_filter.mp hj).2⟩
  · rintro k S ⟨hxS, hc⟩ i hi
    refine ⟨t i x, ⟨hxS, rfl⟩, ?_⟩
    have hsub : Finset.univ.filter (fun j => xs j ∈ S) ⊆
        Finset.univ.filter (fun j => xs j ∈ cell t S i (t i x)) ∪
          Finset.univ.filter (fun j => i ∈ B j) := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).2
      by_cases hiB : i ∈ B j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS, hag j i hi hiB⟩)
    have hone : (Finset.univ.filter (fun j => i ∈ B j)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      exact Set.disjoint_left.mp (hB a b hab) (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    show k + 1 ≤ _
    omega

theorem not_settleable_of_blockCert' {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {x : X} (hxΓ : x ∈ Γ) (B : Fin (n + 1) → Set ι)
    (hB : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (xs : Fin (n + 1) → X) (hxs : ∀ j, xs j ∈ Γ) (hag : ∀ j, ∀ i ∈ A, i ∉ B j → t i (xs j) = t i x)
    (hR : ∀ j y, ¬ (R x y ∧ R (xs j) y)) :
    ¬ Settleable R t A n Γ := by
  refine not_settleable_of_adversary (blockCert_adversary R t A n x B hB xs hag hR) ⟨hxΓ, ?_⟩
  have : Finset.univ.filter (fun j => xs j ∈ Γ) = Finset.univ := by
    ext j; simp [hxs j]
  rw [this, Finset.card_univ, Fintype.card_fin]

namespace Gap

def t (i : Fin 3) (x : Fin 3) : Bool := decide (x = i)
def R (x y : Fin 3) : Prop := x = y

/-- No case anchors an adversary at one reading: test `x` isolates `x`. -/
theorem no_anchor_one (x : Fin 3) :
    ¬ ∀ T : Finset (Fin 3), (↑T ⊆ (Set.univ : Set (Fin 3))) → T.card ≤ 1 →
      ¬ ∃ y, ∀ z ∈ agree t Set.univ x T, R z y := by
  intro h
  refine h {x} (by simp) (by simp) ⟨x, fun z hz => ?_⟩
  have := hz.2 x (by simp)
  simpa [t, R] using this

/-- An unanchored adversary: one reading always answers "no"; three level-0 parts. -/
def F : ℕ → Set (Set (Fin 3))
  | 0 => {S | ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S}
  | 1 => {Set.univ}
  | _ + 2 => ∅

theorem adversary_one : Adversary R t Set.univ F := by
  refine ⟨fun k S hS ⟨y, hy⟩ => ?_, fun k S hS i _ => ?_⟩
  · match k, hS with
    | 0, ⟨a, b, hab, ha, hb⟩ => exact hab ((hy a ha).trans (hy b hb).symm)
    | 1, hS =>
        rw [hS] at hy
        have := (hy 0 trivial).trans (hy 1 trivial).symm
        exact absurd this (by decide)
  · match k, hS with
    | 0, hS =>
        rw [hS]
        refine ⟨false, ?_⟩
        show ∃ a b, a ≠ b ∧ _
        fin_cases i
        · exact ⟨1, 2, by decide, ⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
        · exact ⟨0, 2, by decide, ⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
        · exact ⟨0, 1, by decide, ⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩

theorem not_settleable_one : ¬ Settleable R t Set.univ 1 (Set.univ : Set (Fin 3)) :=
  not_settleable_of_adversary adversary_one rfl

end Gap

end B050.Remedy
