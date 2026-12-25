import CascadeMemory.Support.Comparisons.Menus
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Comparisons that report more than pass or fail

Let each rival be a monotone map `f` from comparisons to a complete lattice of outcomes, and let the menu `M` report
`f K` for `K ∈ M`.  The rivals with the same reports are the monotone maps between `below M f` and `above M f`
(`eqOn_iff_between`), so an outcome is determined where the two coincide (`value_determined_iff`).  With a finite chain
of at least two outcomes, an outcome is determined above a comparison with the greatest outcome, below one with the
least, and between two comparisons with one outcome (`value_determined_iff_exists`).

When runs can be refused (`some b` is a result, `none` a refused run), the results reported determine at least the
closures of the positive and negative ones (`mem_iff_of_sound`), and more can be determined when it depends on the rival
which runs are refused (`refusal_determines`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

variable {X L : Type*} [Preorder X]

section Lattice

variable [CompleteLattice L] {M : Set X} {f g : X → L} {x : X}

/-- The least outcome at `x` that the reports of `f` on `M` allow. -/
def below (M : Set X) (f : X → L) (x : X) : L := sSup (f '' {K ∈ M | K ≤ x})

/-- The greatest outcome at `x` that the reports of `f` on `M` allow. -/
def above (M : Set X) (f : X → L) (x : X) : L := sInf (f '' {K ∈ M | x ≤ K})

theorem le_below {K : X} (hK : K ∈ M) (h : K ≤ x) : f K ≤ below M f x := le_sSup ⟨K, ⟨hK, h⟩, rfl⟩

theorem above_le {K : X} (hK : K ∈ M) (h : x ≤ K) : above M f x ≤ f K := sInf_le ⟨K, ⟨hK, h⟩, rfl⟩

theorem eqOn_iff_between (hg : Monotone g) : Set.EqOn g f M ↔ ∀ x, below M f x ≤ g x ∧ g x ≤ above M f x := by
  refine ⟨fun h x => ⟨sSup_le ?_, le_sInf ?_⟩, fun h K hK =>
    le_antisymm ((h K).2.trans (above_le hK le_rfl)) ((le_below hK le_rfl).trans (h K).1)⟩ <;>
    rintro _ ⟨K, ⟨hK, hx⟩, rfl⟩ <;> rw [← h hK] <;> exact hg hx

theorem below_monotone : Monotone (below M f) := fun _ _ h =>
  sSup_le_sSup (Set.image_mono fun _ hK => ⟨hK.1, hK.2.trans h⟩)

theorem above_monotone : Monotone (above M f) := fun _ _ h =>
  sInf_le_sInf (Set.image_mono fun _ hK => ⟨hK.1, h.trans hK.2⟩)

theorem below_le_above (hf : Monotone f) (x : X) : below M f x ≤ above M f x :=
  have h := (eqOn_iff_between hf).1 (Set.eqOn_refl f M) x
  h.1.trans h.2

theorem eqOn_below_above (hf : Monotone f) : Set.EqOn (below M f) f M ∧ Set.EqOn (above M f) f M :=
  ⟨(eqOn_iff_between below_monotone).2 fun x => ⟨le_rfl, below_le_above hf x⟩,
    (eqOn_iff_between above_monotone).2 fun x => ⟨below_le_above hf x, le_rfl⟩⟩

theorem value_determined_iff (hf : Monotone f) :
    (∀ g, Monotone g → Set.EqOn g f M → g x = f x) ↔ below M f x = above M f x := by
  refine ⟨fun h => (h _ below_monotone (eqOn_below_above hf).1).trans (h _ above_monotone (eqOn_below_above hf).2).symm,
    fun h g hg e => ?_⟩
  have h1 := (eqOn_iff_between hg).1 e x
  have h2 := (eqOn_iff_between hf).1 (Set.eqOn_refl f M) x
  exact (le_antisymm (h ▸ h1.2) h1.1).trans (le_antisymm (h ▸ h2.2) h2.1).symm

theorem mem_determined_iff (hf : Monotone f) {S : Set L} (hS : IsUpperSet S) :
    (∀ g, Monotone g → Set.EqOn g f M → (g x ∈ S ↔ f x ∈ S)) ↔ below M f x ∈ S ∨ above M f x ∉ S := by
  constructor
  · intro h
    have h1 := h _ below_monotone (eqOn_below_above hf).1
    have h2 := h _ above_monotone (eqOn_below_above hf).2
    tauto
  · intro h g hg e
    have h1 := (eqOn_iff_between hg).1 e x
    have h2 := (eqOn_iff_between hf).1 (Set.eqOn_refl f M) x
    exact h.elim (fun h => iff_of_true (hS h1.1 h) (hS h2.1 h))
      fun h => iff_of_false (fun h' => h (hS h1.2 h')) fun h' => h (hS h2.2 h')

end Lattice

section Chain

variable [CompleteLinearOrder L] [Finite L] {M : Set X} {f : X → L} {x : X}

private theorem below_mem : below M f x = ⊥ ∨ ∃ p ∈ M, p ≤ x ∧ f p = below M f x := by
  rcases (f '' {K ∈ M | K ≤ x}).eq_empty_or_nonempty with h | h
  · exact .inl (by rw [below, h, sSup_empty])
  · obtain ⟨p, hp, e⟩ := h.csSup_mem (Set.toFinite _)
    exact .inr ⟨p, hp.1, hp.2, e⟩

private theorem above_mem : above M f x = ⊤ ∨ ∃ q ∈ M, x ≤ q ∧ f q = above M f x := by
  rcases (f '' {K ∈ M | x ≤ K}).eq_empty_or_nonempty with h | h
  · exact .inl (by rw [above, h, sInf_empty])
  · obtain ⟨p, hp, e⟩ := h.csInf_mem (Set.toFinite _)
    exact .inr ⟨p, hp.1, hp.2, e⟩

theorem value_determined_iff_exists [Nontrivial L] (hf : Monotone f) :
    (∀ g, Monotone g → Set.EqOn g f M → g x = f x) ↔
      (∃ p ∈ M, p ≤ x ∧ f p = ⊤) ∨ (∃ q ∈ M, x ≤ q ∧ f q = ⊥) ∨ ∃ p ∈ M, ∃ q ∈ M, p ≤ x ∧ x ≤ q ∧ f p = f q := by
  constructor
  · intro h
    rw [value_determined_iff hf] at h
    rcases below_mem (M := M) (f := f) (x := x) with h1 | ⟨p, hp, hpx, h1⟩ <;>
      rcases above_mem (M := M) (f := f) (x := x) with h2 | ⟨q, hq, hxq, h2⟩
    · exact absurd (h1.symm.trans (h.trans h2)) bot_ne_top
    · exact .inr (.inl ⟨q, hq, hxq, h2.trans (h.symm.trans h1)⟩)
    · exact .inl ⟨p, hp, hpx, h1.trans (h.trans h2)⟩
    · exact .inr (.inr ⟨p, hp, q, hq, hpx, hxq, h1.trans (h.trans h2.symm)⟩)
  · rintro (⟨p, hp, h, e⟩ | ⟨q, hq, h, e⟩ | ⟨p, hp, q, hq, h, h', e⟩) g hg eg
    · exact (top_le_iff.1 (e ▸ eg hp ▸ hg h)).trans (top_le_iff.1 (e ▸ hf h)).symm
    · exact (le_bot_iff.1 (e ▸ eg hq ▸ hg h)).trans (le_bot_iff.1 (e ▸ hf h)).symm
    · exact (le_antisymm (e ▸ eg hq ▸ hg h') (eg hp ▸ hg h)).trans (le_antisymm (e ▸ hf h') (hf h)).symm

theorem top_determined_iff_exists [Nontrivial L] (hf : Monotone f) :
    (∀ g, Monotone g → Set.EqOn g f M → (g x = ⊤ ↔ f x = ⊤)) ↔
      (∃ p ∈ M, p ≤ x ∧ f p = ⊤) ∨ ∃ q ∈ M, x ≤ q ∧ f q ≠ ⊤ := by
  refine (mem_determined_iff hf (S := {⊤}) fun a b h (ha : a = ⊤) => top_le_iff.1 (ha ▸ h)).trans (or_congr ?_ ?_)
  · refine ⟨fun h => below_mem.elim (fun h' => absurd (h'.symm.trans h) bot_ne_top)
      fun ⟨p, hp, hx, e⟩ => ⟨p, hp, hx, e.trans h⟩, fun ⟨p, hp, hx, e⟩ => top_le_iff.1 (e ▸ le_below hp hx)⟩
  · simp [above, sInf_eq_top, and_assoc]

end Chain

section Refusals

theorem mem_iff_of_sound {r : Set X → X → Option Bool} (hr : ∀ U K b, r U K = some b → (b = true ↔ K ∈ U))
    {M U V : Set X} (hU : IsUpperSet U) (hV : IsUpperSet V) (h : ∀ K ∈ M, r V K = r U K) {K₀ : X}
    (hK : K₀ ∈ (upperClosure {K ∈ M | r U K = some true} : Set X) ∪ lowerClosure {K ∈ M | r U K = some false}) :
    K₀ ∈ V ↔ K₀ ∈ U := by
  rcases hK with ⟨p, ⟨hp, e⟩, hx⟩ | ⟨n, ⟨hn, e⟩, hx⟩
  · exact iff_of_true (hV hx ((hr V p true ((h p hp).trans e)).1 rfl)) (hU hx ((hr U p true e).1 rfl))
  · exact iff_of_false (fun h' => by simpa using (hr V n false ((h n hn).trans e)).2 (hV hx h'))
      fun h' => by simpa using (hr U n false e).2 (hU hx h')

theorem refusal_determines : ∃ r : Set Unit → Unit → Option Bool,
    (∀ U K b, r U K = some b → (b = true ↔ K ∈ U)) ∧ r Set.univ () = none ∧
      ∀ V, r V () = r Set.univ () → V = Set.univ := by
  classical
  refine ⟨fun U K => if K ∈ U then none else some false, fun U K b h => ?_, by simp, fun V h => ?_⟩
  · dsimp only at h
    split_ifs at h with hK
    obtain rfl : false = b := by simpa using h
    simp [hK]
  · exact Set.eq_univ_of_forall fun _ => by by_contra hn; simp [hn] at h

end Refusals

end Cascade.Support.Comparisons
