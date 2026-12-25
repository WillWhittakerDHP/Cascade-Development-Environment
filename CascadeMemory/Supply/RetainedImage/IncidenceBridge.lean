import Organization.Incidence

/-!
# Attainable fields as fixed points of an incidence

Each source gives a row with its label and its outcomes (`taggedRow`), and a prescribed image `S` with a prescribed
field `T` is one set of tagged values (`target`).  Some family has image `S` and field `T` iff that set is a fixed
point of the incidence (`attainable_is_incidence_fixed`).  For the subfamilies of `D`, the sources are the subtype of
`D`.
-/

namespace Cascade.Supply.RetainedImage.IncidenceBridge
open _root_.Organization.Incidence

variable {M V A : Type}

/-- The row of the source `m`: its label `v m` and its outcomes `R m`. -/
def taggedRow (v : M → V) (R : M → Set A) (m : M) : V ⊕ A → Prop
  | .inl j => v m = j
  | .inr a => a ∈ R m

/-- The labels in `S` and the outcomes in `T`. -/
def target (S : Set V) (T : Set A) : Set (V ⊕ A) :=
  {x | Sum.elim (fun j => j ∈ S) (fun a => a ∈ T) x}

theorem safe_row_iff (v : M → V) (R : M → Set A) (m : M) (S : Set V) (T : Set A) :
    m ∈ allPre (taggedRow v R) (target S T) ↔ v m ∈ S ∧ R m ⊆ T := by
  constructor
  · intro h
    exact ⟨h (.inl (v m)) rfl, fun a ha => h (.inr a) ha⟩
  · rintro ⟨hS, hT⟩ (j | a) h
    · change v m = j at h
      exact h ▸ hS
    · exact hT h

theorem tagged_image (v : M → V) (R : M → Set A) (G : Set M) :
    exImg (taggedRow v R) G = target (v '' G) {a | ∃ m ∈ G, a ∈ R m} := by
  ext x
  cases x <;> rfl

theorem attainable_is_incidence_fixed (v : M → V) (R : M → Set A) (S : Set V) (T : Set A) :
    (∃ G : Set M, v '' G = S ∧ {a | ∃ m ∈ G, a ∈ R m} = T) ↔
      exImg (taggedRow v R) (allPre (taggedRow v R) (target S T)) = target S T := by
  have ht : ∀ (B C : Set V) (F H : Set A), target B F = target C H ↔ B = C ∧ F = H := by
    intro B C F H
    constructor
    · intro eq
      exact ⟨Set.ext (fun j => Set.ext_iff.mp eq (.inl j)),
        Set.ext (fun a => Set.ext_iff.mp eq (.inr a))⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  constructor
  · rintro ⟨G, pv, pf⟩
    have h : exImg (taggedRow v R) G = target S T := by rw [tagged_image, pv, pf]
    apply Set.Subset.antisymm ((img_gc _ _ _).2 (fun _ z => z))
    rw [← h]
    rintro _ ⟨m, hm, hi⟩
    exact ⟨m, (img_gc _ _ _).1 (fun _ z => z) hm, hi⟩
  · intro h
    rw [tagged_image] at h
    exact ⟨_, (ht _ _ _ _).1 h⟩

end Cascade.Supply.RetainedImage.IncidenceBridge
