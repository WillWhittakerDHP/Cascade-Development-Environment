import Mathlib

/-!
# Menu preservation (B053, item 1)

`P`: procedures of component C; `R`: procedures of component D; `Q`: questions.
`SC p` (resp. `SD r`) is the set of questions a continuation can guarantee after
procedure `p` (resp. `r`). A component *offers* a menu `M : Set Q` iff some single
procedure guarantees every question in `M`.
-/

namespace MenuPreservation

variable {P R Q : Type*}

/-- `S` offers the menu `M`: some single procedure guarantees all of `M`. -/
def Offers (S : P → Set Q) (M : Set Q) : Prop := ∃ p, M ⊆ S p

/-- Menu preservation: every menu offered by `SC` is offered by `SD`. -/
def Preserves (SC : P → Set Q) (SD : R → Set Q) : Prop :=
  ∀ M : Set Q, Offers SC M → Offers SD M

/-- Finite-menu preservation: every finite menu offered by `SC` is offered by `SD`. -/
def PreservesFinite (SC : P → Set Q) (SD : R → Set Q) : Prop :=
  ∀ M : Set Q, M.Finite → Offers SC M → Offers SD M

/-- Menu preservation holds iff every procedure of C is dominated by a procedure of D. -/
theorem preserves_iff (SC : P → Set Q) (SD : R → Set Q) :
    Preserves SC SD ↔ ∀ p, ∃ r, SC p ⊆ SD r := by
  constructor
  · intro h p
    exact h (SC p) ⟨p, le_rfl⟩
  · rintro h M ⟨p, hp⟩
    obtain ⟨r, hr⟩ := h p
    exact ⟨r, hp.trans hr⟩

/-- Finite-menu preservation holds iff every finite part of every `SC p` fits in some `SD r`. -/
theorem preservesFinite_iff (SC : P → Set Q) (SD : R → Set Q) :
    PreservesFinite SC SD ↔ ∀ p, ∀ F : Set Q, F.Finite → F ⊆ SC p → ∃ r, F ⊆ SD r := by
  constructor
  · intro h p F hF hFp
    exact h F hF ⟨p, hFp⟩
  · rintro h M hM ⟨p, hp⟩
    exact h p M hM hp

theorem Preserves.preservesFinite {SC : P → Set Q} {SD : R → Set Q}
    (h : Preserves SC SD) : PreservesFinite SC SD :=
  fun M _ hM => h M hM

/-! ## Separating example: finite menus preserved, menus not -/

namespace Example

/-- C: a single procedure guaranteeing every natural-number question. -/
def SC : Unit → Set ℕ := fun _ => Set.univ

/-- D: procedures `r_n` guaranteeing exactly the questions `k ≤ n`. -/
def SD : ℕ → Set ℕ := fun n => Set.Iic n

theorem preservesFinite : PreservesFinite SC SD := by
  rw [preservesFinite_iff]
  intro _ F hF _
  obtain ⟨n, hn⟩ := hF.bddAbove
  exact ⟨n, fun a ha => hn ha⟩

theorem not_preserves : ¬ Preserves SC SD := by
  rw [preserves_iff]
  intro h
  obtain ⟨n, hn⟩ := h ()
  have : n + 1 ∈ SD n := hn (Set.mem_univ _)
  simp [SD] at this

end Example

/-! ## Sufficient conditions under which the two notions agree -/

section Agree

variable (SC : P → Set Q) (SD : R → Set Q)

/-- If D has finitely many procedures, finite-menu preservation implies menu preservation. -/
theorem preserves_iff_preservesFinite_of_finite [Finite R] :
    Preserves SC SD ↔ PreservesFinite SC SD := by
  refine ⟨Preserves.preservesFinite, fun h => ?_⟩
  rw [preserves_iff]
  rw [preservesFinite_iff] at h
  intro p
  by_contra hne
  push Not at hne
  choose q hq1 hq2 using fun r => Set.not_subset.mp (hne r)
  obtain ⟨r, hr⟩ := h p (Set.range q) (Set.finite_range q)
    (by rintro _ ⟨r, rfl⟩; exact hq1 r)
  exact hq2 r (hr ⟨r, rfl⟩)

/-- If every `SC p` is finite, the two notions agree. -/
theorem preserves_iff_preservesFinite_of_finite_SC (hSC : ∀ p, (SC p).Finite) :
    Preserves SC SD ↔ PreservesFinite SC SD := by
  refine ⟨Preserves.preservesFinite, fun h => ?_⟩
  rw [preserves_iff]
  rw [preservesFinite_iff] at h
  intro p
  exact h p (SC p) (hSC p) le_rfl

/-- If the down-closure `{M | ∃ r, M ⊆ SD r}` (the menus D offers) is closed under unions of
nonempty directed families, the two notions agree. -/
theorem preserves_iff_preservesFinite_of_offers_directed_closed
    (hcl : ∀ 𝓕 : Set (Set Q), 𝓕.Nonempty → DirectedOn (· ⊆ ·) 𝓕 →
      (∀ M ∈ 𝓕, Offers SD M) → Offers SD (⋃₀ 𝓕)) :
    Preserves SC SD ↔ PreservesFinite SC SD := by
  refine ⟨Preserves.preservesFinite, fun h => ?_⟩
  rw [preserves_iff]
  intro p
  let 𝓕 : Set (Set Q) := {F | F.Finite ∧ F ⊆ SC p}
  have hne : 𝓕.Nonempty := ⟨∅, Set.finite_empty, Set.empty_subset _⟩
  have hdir : DirectedOn (· ⊆ ·) 𝓕 := by
    rintro F ⟨hF, hFp⟩ G ⟨hG, hGp⟩
    exact ⟨F ∪ G, ⟨hF.union hG, Set.union_subset hFp hGp⟩,
      Set.subset_union_left, Set.subset_union_right⟩
  have hoff : ∀ M ∈ 𝓕, Offers SD M := fun M ⟨hM, hMp⟩ => h M hM ⟨p, hMp⟩
  obtain ⟨r, hr⟩ := hcl 𝓕 hne hdir hoff
  refine ⟨r, fun q hq => hr ?_⟩
  exact ⟨{q}, ⟨Set.finite_singleton q, Set.singleton_subset_iff.mpr hq⟩, rfl⟩

/-- If D has a greatest procedure, the two notions agree. -/
theorem preserves_iff_preservesFinite_of_top (rtop : R) (htop : ∀ r, SD r ⊆ SD rtop) :
    Preserves SC SD ↔ PreservesFinite SC SD := by
  refine ⟨Preserves.preservesFinite, fun h => ?_⟩
  rw [preserves_iff]
  rw [preservesFinite_iff] at h
  intro p
  refine ⟨rtop, fun q hq => ?_⟩
  obtain ⟨r, hr⟩ := h p {q} (Set.finite_singleton q) (Set.singleton_subset_iff.mpr hq)
  exact htop r (hr rfl)

/-- If `{SD r}` is directed and every nonempty directed subfamily has an upper bound in the
family, the two notions agree. (Note: applied to the whole family, these hypotheses force a
greatest procedure, so this reduces to `preserves_iff_preservesFinite_of_top`.) -/
theorem preserves_iff_preservesFinite_of_directed [Nonempty R]
    (hdir : Directed (· ⊆ ·) SD)
    (hsup : ∀ S : Set R, S.Nonempty → DirectedOn (fun r r' => SD r ⊆ SD r') S →
      ∃ r', ∀ r ∈ S, SD r ⊆ SD r') :
    Preserves SC SD ↔ PreservesFinite SC SD := by
  obtain ⟨rtop, htop⟩ := hsup Set.univ Set.univ_nonempty (fun a _ b _ => by
    obtain ⟨c, hc⟩ := hdir a b
    exact ⟨c, trivial, hc⟩)
  exact preserves_iff_preservesFinite_of_top SC SD rtop (fun r => htop r trivial)

end Agree

/-! ## Directedness cannot be dropped: an antichain example

`SD k = ℕ \ {k}`: the family is an antichain (so every directed subfamily is a singleton and
trivially bounded), finite menus are preserved from `Example.SC`, all menus are not. -/

namespace Antichain

def SD : ℕ → Set ℕ := fun k => {k}ᶜ

theorem antichain {k k' : ℕ} (h : SD k ⊆ SD k') : k = k' := by
  by_contra hne
  have : k' ∈ SD k := by simp [SD]; exact fun h' => hne h'.symm
  exact (h this) rfl

theorem preservesFinite : PreservesFinite Example.SC SD := by
  rw [preservesFinite_iff]
  intro _ F hF _
  obtain ⟨n, hn⟩ := hF.bddAbove
  refine ⟨n + 1, fun a ha => ?_⟩
  have := hn ha
  simp [SD]
  omega

theorem not_preserves : ¬ Preserves Example.SC SD := by
  rw [preserves_iff]
  intro h
  obtain ⟨n, hn⟩ := h ()
  have : n ∈ SD n := hn (Set.mem_univ _)
  simp [SD] at this

end Antichain

end MenuPreservation
