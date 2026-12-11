import Mathlib

/-!
# What a warrant says at a fixed negative; granularity of marginal adequacy (B024, critic)

`DetNeg`, `Warrant` are copied verbatim from `PartialClassification.NegativeWarrant`
(exp:33f7d3fe416661e7937db72a0bede754aceab015, Research/B024/NegativeWarrant.lean);
`marg`, `SameMarg`, `MarginalAdequate` verbatim from `PartialClassification.Marginals`
(exp:e88f52cf6918bc15a09cab121793cbf2fc745990, Research/PartialClassification/Marginals.lean).

1. At a fixed family on which `q` has no positive, the warrant is *equivalent* to the exclusion,
   for every correspondence `R` (`warrant_iff_excludes`).  So the warrant has content only as a
   condition established uniformly (before, or independently of, the negative).
2. Likewise the hypothesis of `detNeg_transfer` is, given the old negative, equivalent to the new
   family having no positive (`transfer_hyp_iff`).
3. A warranted *empty* family excludes every target positive (`warrant_empty_iff`); what an empty
   family cannot have is a two-sided warrant over an inhabited target (`two_sided_nonempty`).
4. The soundness condition of `warrant_restrict_sound` is sufficient, not necessary
   (`restrict_keeps_warrant_unsound`).
5. Marginal adequacy depends on the chosen coordinates: "exactly one of two classes" is not
   adequate at entry granularity (`exactlyOne_not_adequate_entry`) and is adequate when the bearer's
   signature is one coordinate (`adequate_of_unique`).
-/

namespace PartialClassification.WarrantCollapse

variable {τ X Y : Type*}

def DetNeg (Γ : Set X) (q : X → Prop) : Prop := Γ.Nonempty ∧ ∀ x ∈ Γ, ¬ q x

def Warrant (T : Set τ) (p : τ → Prop) (R : τ → X → Prop) (Γ : Set X) (q : X → Prop) : Prop :=
  ∀ t ∈ T, p t → ∃ x ∈ Γ, R t x ∧ q x

/-- At a family with no `q`-positive, a warrant (along any `R`) is exactly the exclusion. -/
theorem warrant_iff_excludes {T : Set τ} {p : τ → Prop} (R : τ → X → Prop) {Γ : Set X}
    {q : X → Prop} (hn : ∀ x ∈ Γ, ¬ q x) :
    Warrant T p R Γ q ↔ ∀ t ∈ T, ¬ p t := by
  constructor
  · intro hw t ht hp
    obtain ⟨x, hx, -, hq⟩ := hw t ht hp
    exact hn x hx hq
  · intro h t ht hp
    exact absurd hp (h t ht)

/-- Given the old negative, `detNeg_transfer`'s accounting hypothesis is the new negative. -/
theorem transfer_hyp_iff {Γ : Set X} {q : X → Prop} {Γ' : Set Y} {q' : Y → Prop}
    (S : Y → X → Prop) (h : DetNeg Γ q) :
    Warrant Γ' q' S Γ q ↔ ∀ y ∈ Γ', ¬ q' y :=
  warrant_iff_excludes S h.2

/-- A warranted empty family excludes every target positive. -/
theorem warrant_empty_iff {T : Set τ} {p : τ → Prop} (R : τ → X → Prop) (q : X → Prop) :
    Warrant T p R (∅ : Set X) q ↔ ∀ t ∈ T, ¬ p t :=
  warrant_iff_excludes R (fun _ hx => hx.elim)

/-- A two-sided warrant over an inhabited target forces an inhabited family. -/
theorem two_sided_nonempty {T : Set τ} {p : τ → Prop} {R : τ → X → Prop} {Γ : Set X}
    {q : X → Prop} (hT : T.Nonempty) (h₁ : Warrant T p R Γ q)
    (h₂ : Warrant T (fun t => ¬ p t) R Γ (fun x => ¬ q x)) : Γ.Nonempty := by
  obtain ⟨t, ht⟩ := hT
  by_cases hp : p t
  · obtain ⟨x, hx, -⟩ := h₁ t ht hp; exact ⟨x, hx⟩
  · obtain ⟨x, hx, -⟩ := h₂ t ht hp; exact ⟨x, hx⟩

/-- Soundness for target positives (`warrant_restrict_sound`'s `hA`) is not necessary: restricting
`Fin 3` to `{0,1}` drops the positive correspondent `2` yet keeps the warrant through `1`. -/
theorem restrict_keeps_warrant_unsound :
    let T : Set Unit := Set.univ
    let p : Unit → Prop := fun _ => True
    let R : Unit → Fin 3 → Prop := fun _ _ => True
    let Γ : Set (Fin 3) := Set.univ
    let A : Set (Fin 3) := {0, 1}
    let q : Fin 3 → Prop := fun x => x ≠ 0
    Warrant T p R Γ q ∧
      ¬ (∀ t ∈ T, p t → ∀ x ∈ Γ, R t x → q x → x ∈ A) ∧
      Warrant T p R (Γ ∩ A) q := by
  refine ⟨fun _ _ _ => ⟨1, trivial, trivial, by decide⟩, ?_,
    fun _ _ _ => ⟨1, ⟨trivial, by simp⟩, trivial, by decide⟩⟩
  intro h
  have := h () trivial trivial 2 trivial trivial (by decide)
  simp at this

/-! ### Granularity of marginal adequacy -/

variable {ι α : Type*}

def marg (Γ : Set (ι → α)) (i : ι) : Set α := (fun x => x i) '' Γ
def SameMarg (Γ Γ' : Set (ι → α)) : Prop := ∀ i, marg Γ i = marg Γ' i
def DetNegM (Γ : Set (ι → α)) (q : (ι → α) → Prop) : Prop := Γ.Nonempty ∧ ∀ x ∈ Γ, ¬ q x
def MarginalAdequate (q : (ι → α) → Prop) : Prop :=
  ∀ Γ Γ' : Set (ι → α), SameMarg Γ Γ' → (DetNegM Γ q ↔ DetNegM Γ' q)

/-- With a single coordinate, every question is marginally adequate. -/
theorem adequate_of_unique [Unique ι] (q : (ι → α) → Prop) : MarginalAdequate q := by
  intro Γ Γ' h
  have hΓ : Γ = Γ' := by
    ext x
    have hx := h default
    constructor
    · intro hx'
      have : x default ∈ marg Γ' default := hx ▸ ⟨x, hx', rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      have : y = x := funext fun i => by rw [Subsingleton.elim i default]; exact hyx
      exact this ▸ hy
    · intro hx'
      have : x default ∈ marg Γ default := hx.symm ▸ ⟨x, hx', rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      have : y = x := funext fun i => by rw [Subsingleton.elim i default]; exact hyx
      exact this ▸ hy
  rw [hΓ]

/-- Entry granularity: "the bearer is in exactly one of two classes". -/
def exactlyOne (x : Fin 2 → Bool) : Prop := x 0 ≠ x 1

theorem exactlyOne_not_adequate_entry : ¬ MarginalAdequate exactlyOne := by
  intro h
  let Γ₁ : Set (Fin 2 → Bool) := {![true, false], ![false, true]}
  let Γ₂ : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
  have hs : SameMarg Γ₁ Γ₂ := by
    intro i; ext a
    fin_cases i <;> cases a <;> simp [marg, Γ₁, Γ₂]
  have h2 : DetNegM Γ₂ exactlyOne := by
    refine ⟨⟨![false, false], by simp [Γ₂]⟩, ?_⟩
    intro x hx
    simp only [Γ₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [exactlyOne]
  have h1 := ((h _ _ hs).2 h2).2 ![true, false] (by simp [Γ₁])
  exact h1 (by simp [exactlyOne])

/-- The same question at bearer granularity (one coordinate: the bearer's signature). -/
theorem exactlyOne_adequate_bearer :
    MarginalAdequate (fun y : Unit → (Fin 2 → Bool) => exactlyOne (y ())) :=
  adequate_of_unique _

end PartialClassification.WarrantCollapse
