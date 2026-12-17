import Research.B033.FieldRealization
import Mathlib

namespace B033
open Cascade

variable {A P : Type}

/-- **Converse of `Cascade.Support.field_anti`**, in Cascade's own vocabulary: every antitone
supplier-indexed family of answer sets is the field family of `Support.fam` over some base,
premises and readout. -/
theorem field_anti_converse (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S) :
    ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
      ∀ S, Answer.Field (Support.fam base prem S) q = F S :=
  ⟨A × Set P, carrier F, fun s x => s ∈ x.2, Prod.fst, fun S => realize F hF S⟩

/-- The economical carrier: one witness `(a, T)` per inclusion-maximal `T` allowing `a`. -/
def maxCarrier (F : Set P → Set A) : Set (A × Set P) :=
  {x | Maximal (fun U => x.1 ∈ F U) x.2}

/-- **Upper bound (finite suppliers).** With finitely many suppliers the economical carrier
realizes every antitone `F`; with `maximal_is_witnessed`, the minimum number of witnesses
reading out `a` is the number of inclusion-maximal supplier sets allowing `a`. -/
theorem realize_max [Finite P] (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S)
    (S : Set P) :
    Prod.fst '' {x ∈ maxCarrier F | ∀ s ∈ S, s ∈ x.2} = F S := by
  ext a
  constructor
  · rintro ⟨⟨b, T⟩, ⟨hb, hST⟩, rfl⟩
    have hb' : Maximal (fun U => b ∈ F U) T := hb
    exact hF (fun s hs => hST s hs) hb'.prop
  · intro ha
    have hfin : Set.Finite {U : Set P | a ∈ F U} := Set.toFinite _
    obtain ⟨T, hST, hT⟩ := Set.Finite.exists_le_maximal hfin ha
    exact ⟨⟨a, T⟩, ⟨hT, fun s hs => hST hs⟩, rfl⟩

/-- **The count formula needs finiteness.** With suppliers `ℕ` and `F S = univ` exactly when
`S` is finite, `F` is antitone and realizable (by `field_anti_converse`) but no supplier set
allowing the answer is maximal: the count "number of maximal allowed sets" would be zero. -/
def finField (S : Set ℕ) : Set Unit := {_u | Set.Finite S}

theorem finField_anti : ∀ ⦃S T : Set ℕ⦄, S ⊆ T → finField T ⊆ finField S :=
  fun _ _ h _ hT => Set.Finite.subset hT h

theorem finField_no_maximal (T : Set ℕ) : ¬ Maximal (fun U => () ∈ finField U) T := by
  intro hT
  have hfin : Set.Finite T := hT.prop
  obtain ⟨n, -, hn⟩ := Set.Infinite.nonempty (Set.Infinite.sdiff Set.infinite_univ hfin)
  have hins : () ∈ finField (insert n T) := Set.Finite.insert n hfin
  have hle := hT.2 hins (Set.subset_insert n T)
  exact hn (hle (Set.mem_insert n T))

end B033
