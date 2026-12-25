import Mathlib

/-!
# Menu preservation

`P`: procedures of component C; `R`: procedures of component D; `Q`: questions.  A procedure is
everything committed before the client's later choice is known: arming, configuration, the first test.
`SC p` (resp. `SD r`) is the set of questions (functions of the hidden case, with any codomain) that
some continuation after procedure `p` (resp. `r`) answers correctly on every admitted run.
A component *offers* a menu `M : Set Q` iff some single procedure guarantees every question in `M`.

`Preserves 𝓜 SC SD` is preservation of the menus of a class `𝓜`.  All menus are preserved iff every procedure of C is
dominated by one of D (`preserves_univ_iff`), the Hoare (lower) lifting of inclusion; finite menus iff every finite
part of every `SC p` lies in some `SD r` (`preserves_finite_iff`).  The two agree if D has finitely many procedures,
if every `SC p` is finite, or if the menus D offers are closed under unions of nonempty directed families
(`preserves_univ_iff_finite_of_finite`, `preserves_univ_iff_finite_of_finite_SC`,
`preserves_univ_iff_finite_of_offers_directed_closed`).  If the sets `SD r` are directed and each nonempty directed
family of them has an upper bound among them, D has a greatest procedure and the two agree
(`preserves_univ_iff_finite_of_directed`).  In general they differ
(`Examples.OfferedMenus`, and an example whose sets `SD k` form an antichain).
-/

namespace Cascade.Inquiry.Menus.Preservation

variable {P R Q : Type*}

/-- `S` offers the menu `M`: some single procedure guarantees all of `M`.  A menu is a set of
alternatives from which the client will later name one, after the procedure is committed. -/
def Offers (S : P → Set Q) (M : Set Q) : Prop := ∃ p, M ⊆ S p

/-- Menu preservation over a class `𝓜` of menus: every menu of `𝓜` offered by `SC` is offered by `SD`. All menus are
`𝓜 = Set.univ`; finite menus are `𝓜 = {M | M.Finite}`. -/
def Preserves (𝓜 : Set (Set Q)) (SC : P → Set Q) (SD : R → Set Q) : Prop :=
  ∀ M ∈ 𝓜, Offers SC M → Offers SD M

theorem preserves_univ_iff (SC : P → Set Q) (SD : R → Set Q) :
    Preserves Set.univ SC SD ↔ ∀ p, ∃ r, SC p ⊆ SD r := by
  constructor
  · intro h p
    exact h (SC p) trivial ⟨p, le_rfl⟩
  · rintro h M - ⟨p, hp⟩
    obtain ⟨r, hr⟩ := h p
    exact ⟨r, hp.trans hr⟩

theorem preserves_finite_iff (SC : P → Set Q) (SD : R → Set Q) :
    Preserves {M | M.Finite} SC SD ↔ ∀ p, ∀ F : Set Q, F.Finite → F ⊆ SC p → ∃ r, F ⊆ SD r := by
  constructor
  · intro h p F hF hFp
    exact h F hF ⟨p, hFp⟩
  · rintro h M hM ⟨p, hp⟩
    exact h p M hM hp

theorem Preserves.mono {𝓜 𝓝 : Set (Set Q)} {SC : P → Set Q} {SD : R → Set Q}
    (hsub : 𝓜 ⊆ 𝓝) (h : Preserves 𝓝 SC SD) : Preserves 𝓜 SC SD :=
  fun M hM => h M (hsub hM)

/-! ## Separating example: finite menus preserved, menus not -/

namespace Examples.OfferedMenus

/-- C: a single procedure guaranteeing every natural-number question. -/
def SC : Unit → Set ℕ := fun _ => Set.univ

/-- D: procedures `r_n` guaranteeing exactly the questions `k ≤ n`. -/
def SD : ℕ → Set ℕ := fun n => Set.Iic n

theorem preserves_finite : Preserves {M | M.Finite} SC SD := by
  rw [preserves_finite_iff]
  intro _ F hF _
  obtain ⟨n, hn⟩ := hF.bddAbove
  exact ⟨n, fun a ha => hn ha⟩

theorem not_preserves_univ : ¬ Preserves Set.univ SC SD := by
  rw [preserves_univ_iff]
  intro h
  obtain ⟨n, hn⟩ := h ()
  have : n + 1 ∈ SD n := hn (Set.mem_univ _)
  simp [SD] at this

end Examples.OfferedMenus

/-! ## Sufficient conditions under which the two classes of menus agree -/

section Agree

variable (SC : P → Set Q) (SD : R → Set Q)

theorem preserves_univ_iff_finite_of_finite [Finite R] :
    Preserves Set.univ SC SD ↔ Preserves {M | M.Finite} SC SD := by
  refine ⟨Preserves.mono (Set.subset_univ _), fun h => ?_⟩
  rw [preserves_univ_iff]
  rw [preserves_finite_iff] at h
  intro p
  by_contra hne
  push Not at hne
  choose q hq1 hq2 using fun r => Set.not_subset.mp (hne r)
  obtain ⟨r, hr⟩ := h p (Set.range q) (Set.finite_range q)
    (by rintro _ ⟨r, rfl⟩; exact hq1 r)
  exact hq2 r (hr ⟨r, rfl⟩)

theorem preserves_univ_iff_finite_of_finite_SC (hSC : ∀ p, (SC p).Finite) :
    Preserves Set.univ SC SD ↔ Preserves {M | M.Finite} SC SD :=
  ⟨Preserves.mono (Set.subset_univ _), fun h M _ ⟨p, hp⟩ => h M ((hSC p).subset hp) ⟨p, hp⟩⟩

theorem preserves_univ_iff_finite_of_offers_directed_closed
    (hcl : ∀ 𝓕 : Set (Set Q), 𝓕.Nonempty → DirectedOn (· ⊆ ·) 𝓕 →
      (∀ M ∈ 𝓕, Offers SD M) → Offers SD (⋃₀ 𝓕)) :
    Preserves Set.univ SC SD ↔ Preserves {M | M.Finite} SC SD := by
  refine ⟨Preserves.mono (Set.subset_univ _), fun h => ?_⟩
  rw [preserves_univ_iff]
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

theorem preserves_univ_iff_finite_of_directed [Nonempty R]
    (hdir : Directed (· ⊆ ·) SD)
    (hsup : ∀ S : Set R, S.Nonempty → DirectedOn (fun r r' => SD r ⊆ SD r') S →
      ∃ r', ∀ r ∈ S, SD r ⊆ SD r') :
    Preserves Set.univ SC SD ↔ Preserves {M | M.Finite} SC SD := by
  obtain ⟨rtop, htop⟩ := hsup Set.univ Set.univ_nonempty (fun a _ b _ => by
    obtain ⟨c, hc⟩ := hdir a b
    exact ⟨c, trivial, hc⟩)
  exact preserves_univ_iff_finite_of_offers_directed_closed SC SD fun _ _ _ h =>
    ⟨rtop, Set.sUnion_subset fun M hM => (h M hM).elim fun r hr => hr.trans (htop r trivial)⟩

end Agree

/-! ## Directedness cannot be dropped: an antichain example

`SD k = ℕ \ {k}`: the family is an antichain, so every nonempty directed subfamily is a singleton and its union is in
the family (`closed_directed`); finite menus are preserved from `Examples.OfferedMenus.SC`, all menus are not. -/

namespace Antichain

def SD : ℕ → Set ℕ := fun k => {k}ᶜ

theorem antichain {k k' : ℕ} (h : SD k ⊆ SD k') : k = k' := by
  by_contra hne
  have : k' ∈ SD k := by simp [SD]; exact fun h' => hne h'.symm
  exact (h this) rfl

theorem closed_directed {𝒮 : Set (Set ℕ)} (hS : 𝒮 ⊆ Set.range SD) (hne : 𝒮.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) 𝒮) : ⋃₀ 𝒮 ∈ Set.range SD := by
  obtain ⟨A, hA⟩ := hne
  suffices ⋃₀ 𝒮 = A from this ▸ hS hA
  refine (Set.subset_sUnion_of_mem hA).antisymm' (Set.sUnion_subset fun B hB => ?_)
  obtain ⟨C, hC, hAC, hBC⟩ := hdir A hA B hB
  obtain ⟨a, rfl⟩ := hS hA
  obtain ⟨c, rfl⟩ := hS hC
  exact antichain hAC ▸ hBC

theorem preserves_finite : Preserves {M | M.Finite} Examples.OfferedMenus.SC SD := by
  rw [preserves_finite_iff]
  intro _ F hF _
  obtain ⟨n, hn⟩ := hF.bddAbove
  refine ⟨n + 1, fun a ha => ?_⟩
  have := hn ha
  simp [SD]
  omega

theorem not_preserves_univ : ¬ Preserves Set.univ Examples.OfferedMenus.SC SD := by
  rw [preserves_univ_iff]
  intro h
  obtain ⟨n, hn⟩ := h ()
  have : n ∈ SD n := hn (Set.mem_univ _)
  simp [SD] at this

end Antichain

end Cascade.Inquiry.Menus.Preservation
