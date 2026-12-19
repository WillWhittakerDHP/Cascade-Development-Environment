import Research.Organized.SplittingClosure

/-!
# The product hull test for relative splitting

The product hull of a set of configurations along a block map, the least splitting superset
(`hull_min`), and the canonical test `relSplits_iff_hull`: `C` splits along `blk` relative to `Γ` iff the
hull of `C ∩ Γ` adds no admitted configuration outside `C`.  First proved by the critic of B3-A08
(`COMMISSIONS/B3-A08/organized/CriticProbe.lean`), whose probe uses it, as does
`Research/AndOrDecision.lean`; it is stated here, about `RR18.SplittingClosure.RelSplits`, so that neither
imports the other.  Nothing here is adopted.
-/

open RR18.SplittingClosure (Agree Local RelSplits Splits glue)

namespace B3A08.Critic

section Hull
variable {ι : Type} {X : ι → Type} {κ : Type}

/-- The product hull of `D` along `blk`: configurations whose every block agrees with some member. -/
def hull (blk : ι → κ) (D : Set (∀ i, X i)) : Set (∀ i, X i) :=
  {x | ∀ k, ∃ z ∈ D, Agree blk k x z}

theorem sub_hull (blk : ι → κ) (D : Set (∀ i, X i)) : D ⊆ hull blk D :=
  fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

theorem splits_hull (blk : ι → κ) (D : Set (∀ i, X i)) : Splits blk (hull blk D) := by
  intro y hy k
  obtain ⟨z, hz, hyz⟩ := hy k k
  exact ⟨z, hz, fun i hi => by simp only [glue, hi]; exact hyz i hi⟩

/-- **The hull is the least splitting superset.** -/
theorem hull_min (blk : ι → κ) {D E : Set (∀ i, X i)} (hE : Splits blk E) (hDE : D ⊆ E) :
    hull blk D ⊆ E := by
  intro x hx
  choose z hz hxz using hx
  have e : glue blk z = x := funext fun i => ((hxz (blk i)) i rfl).symm
  exact e ▸ hE z fun k => hDE (hz k)

theorem splits_of_local {blk : ι → κ} {P : κ → (∀ i, X i) → Prop} (hl : ∀ k, Local blk k (P k)) :
    Splits blk {x | ∀ k, P k x} := by
  intro y hy k
  exact ((hl k) _ _ (fun i hi => by simp [glue, hi])).2 (hy k k)

/-- **Canonical test.**  Relative splitting holds iff the product hull of `C ∩ Γ` adds no admitted
configuration outside `C`. -/
theorem relSplits_iff_hull (blk : ι → κ) (Γ C : Set (∀ i, X i)) :
    RelSplits blk Γ C ↔ ∀ x ∈ Γ, x ∈ hull blk (C ∩ Γ) → x ∈ C := by
  constructor
  · rintro ⟨P, hl, h⟩ x hx hh
    have hsub : C ∩ Γ ⊆ {x | ∀ k, P k x} := fun z ⟨hzC, hzΓ⟩ => (h z hzΓ).1 hzC
    exact (h x hx).2 (hull_min blk (splits_of_local hl) hsub hh)
  · intro h
    refine ⟨fun k x => ∃ z ∈ C ∩ Γ, Agree blk k x z, ?_, fun x hx => ⟨?_, fun hk => h x hx hk⟩⟩
    · intro k x y hxy
      constructor
      · rintro ⟨z, hz, hxz⟩; exact ⟨z, hz, fun i hi => (hxy i hi).symm.trans (hxz i hi)⟩
      · rintro ⟨z, hz, hyz⟩; exact ⟨z, hz, fun i hi => (hxy i hi).trans (hyz i hi)⟩
    · intro hxC k; exact ⟨x, ⟨hxC, hx⟩, fun _ _ => rfl⟩

/-- **When the admitted family itself splits, relative splitting is splitting of `C ∩ Γ`**: the
statement of `RR18.SplittingClosure.relSplits_iff_of_splits`, proved here through the product hull. -/
example {blk : ι → κ} {Γ C : Set (∀ i, X i)} (hΓ : Splits blk Γ) :
    RelSplits blk Γ C ↔ Splits blk (C ∩ Γ) := by
  rw [relSplits_iff_hull]
  constructor
  · intro h y hy
    have hg : glue blk y ∈ Γ := hΓ y fun k => (hy k).2
    have hh : glue blk y ∈ hull blk (C ∩ Γ) :=
      splits_hull blk _ y fun k => sub_hull blk _ (hy k)
    exact ⟨h _ hg hh, hg⟩
  · intro h x _ hh
    exact (hull_min blk h subset_rfl hh).1

end Hull

end B3A08.Critic
