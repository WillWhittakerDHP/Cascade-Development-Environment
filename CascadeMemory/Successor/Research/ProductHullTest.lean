import Mathlib.Data.Set.Basic

/-!
# The product hull test (verbatim copy of part of `B3A08.Critic`)

The definitions and theorems below are copied verbatim (same names, same bodies, same
namespace) from `COMMISSIONS/B3-A08/organized/CriticProbe.lean` at
exp:65074903006883cc580ad3e9325fe4514288df19 (card am6vc59s, section on disjoint
blocks): `glue`, `Splits`, `Agree`, `Local`, `RelSplits`, `hull`, `sub_hull`,
`splits_hull`, `hull_min`, `splits_of_local`, `relSplits_iff_hull`. Only the import line
differs (the original imports `Cascade.Assembly` and several Mathlib modules; the copied
part needs only `Set`). That file is not a Lake module, so it cannot be imported.
-/

set_option autoImplicit false

namespace B3A08.Critic

section Defs
variable {ι : Type} {X : ι → Type}

def glue {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) : ∀ i, X i := fun i => y (blk i) i

def Splits {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) : Prop :=
  ∀ y : κ → ∀ i, X i, (∀ k, y k ∈ C) → glue blk y ∈ C

def Agree {κ : Type} (blk : ι → κ) (k : κ) (x y : ∀ i, X i) : Prop := ∀ i, blk i = k → x i = y i

def Local {κ : Type} (blk : ι → κ) (k : κ) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x y, Agree blk k x y → (P x ↔ P y)

def RelSplits {κ : Type} (blk : ι → κ) (Γ C : Set (∀ i, X i)) : Prop :=
  ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ k, P k x

end Defs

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

end Hull

end B3A08.Critic
