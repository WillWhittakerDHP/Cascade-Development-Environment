import Mathlib

/-!
# Union containment over faithful set realizations of a containment preorder

A preorder `G` records exactly the containments of named groups. A *faithful set realization* assigns
each name a fibre `F g : Set U` (any carrier `U`) with `g ≤ h ↔ F g ⊆ F h`. For sets of names `L`, `R`
write `unionF F L = ⋃ g ∈ L, F g`.

* `forced_iff`: `unionF F L ⊆ unionF F R` holds in every faithful realization iff every `g ∈ L`
  lies below some `r ∈ R`; the principal-downset realization `downRep` decides it.
* `possible_iff`: it holds in some faithful realization iff every common upper bound of `R` bounds `L`
  (`upperBounds R ⊆ upperBounds L`); the co-principal realization `coupRep` (`g ↦ {u | ¬ g ≤ u}`)
  decides it, since its union over `L` is the complement of `upperBounds L`.
-/

universe u

namespace WholeContainment

variable {G : Type u} [Preorder G]

/-- A faithful set realization of the preorder: containment of fibres is exactly the order. -/
def Faithful {U : Type u} (F : G → Set U) : Prop := ∀ g h : G, g ≤ h ↔ F g ⊆ F h

/-- The union of the fibres named in `L`. -/
def unionF {U : Type u} (F : G → Set U) (L : Set G) : Set U := ⋃ g ∈ L, F g

theorem mem_unionF {U : Type u} {F : G → Set U} {L : Set G} {x : U} :
    x ∈ unionF F L ↔ ∃ g ∈ L, x ∈ F g := by
  simp [unionF]

/-- Principal downsets. -/
def downRep (g : G) : Set G := Set.Iic g

/-- Co-principal sets: the names not above `g`. -/
def coupRep (g : G) : Set G := {u | ¬ g ≤ u}

theorem downRep_faithful : Faithful (downRep (G := G)) := by
  intro g h
  simp [downRep]

theorem coupRep_faithful : Faithful (coupRep (G := G)) := by
  intro g h
  constructor
  · intro hgh u hu hhu
    exact hu (le_trans hgh hhu)
  · intro hsub
    by_contra hgh
    have : h ∈ coupRep g := hgh
    exact (hsub this) le_rfl

/-- The co-principal union over `L` is the complement of the common upper bounds of `L`. -/
theorem unionF_coupRep (L : Set G) : unionF coupRep L = (upperBounds L)ᶜ := by
  ext x
  simp [unionF, coupRep, upperBounds]

/-- Necessity of a union inclusion, decided by the principal-downset realization. -/
theorem forced_iff (L R : Set G) :
    (∀ (U : Type u) (F : G → Set U), Faithful F → unionF F L ⊆ unionF F R) ↔
      ∀ g ∈ L, ∃ r ∈ R, g ≤ r := by
  constructor
  · intro h g hg
    have hx : g ∈ unionF downRep L := mem_unionF.2 ⟨g, hg, le_rfl⟩
    obtain ⟨r, hr, hgr⟩ := mem_unionF.1 (h G downRep downRep_faithful hx)
    exact ⟨r, hr, hgr⟩
  · intro h U F hF x hx
    obtain ⟨g, hg, hxg⟩ := mem_unionF.1 hx
    obtain ⟨r, hr, hgr⟩ := h g hg
    exact mem_unionF.2 ⟨r, hr, (hF g r).1 hgr hxg⟩

/-- The downset realization satisfies exactly the forced inclusions. -/
theorem downRep_iff (L R : Set G) :
    unionF downRep L ⊆ unionF downRep R ↔ ∀ g ∈ L, ∃ r ∈ R, g ≤ r :=
  ⟨fun h g hg => by
      obtain ⟨r, hr, hgr⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, (le_refl g : g ≤ g)⟩))
      exact ⟨r, hr, hgr⟩,
   fun h => (forced_iff L R).2 h G downRep downRep_faithful⟩

/-- Possibility of a union inclusion. -/
theorem possible_iff (L R : Set G) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ unionF F L ⊆ unionF F R) ↔
      upperBounds R ⊆ upperBounds L := by
  constructor
  · rintro ⟨U, F, hF, hsub⟩ v hv g hg
    -- every fibre in R lies in F v, so F g ⊆ F v
    have : F g ⊆ F v := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_unionF.1 (hsub (mem_unionF.2 ⟨g, hg, hx⟩))
      exact (hF r v).1 (hv hr) hxr
    exact (hF g v).2 this
  · intro h
    refine ⟨G, coupRep, coupRep_faithful, ?_⟩
    rw [unionF_coupRep, unionF_coupRep]
    exact Set.compl_subset_compl.2 h

/-- The co-principal realization satisfies exactly the possible inclusions. -/
theorem coupRep_iff (L R : Set G) :
    unionF coupRep L ⊆ unionF coupRep R ↔ upperBounds R ⊆ upperBounds L := by
  rw [unionF_coupRep, unionF_coupRep, Set.compl_subset_compl]

/-- Every set of individually possible inclusions holds jointly (in `coupRep`), and every set of
individually unforced inclusions fails jointly (in `downRep`). -/
theorem possible_jointly (S : Set (Set G × Set G))
    (hS : ∀ p ∈ S, upperBounds p.2 ⊆ upperBounds p.1) :
    ∀ p ∈ S, unionF coupRep p.1 ⊆ unionF coupRep p.2 :=
  fun p hp => (coupRep_iff p.1 p.2).2 (hS p hp)

theorem unforced_jointly (S : Set (Set G × Set G))
    (hS : ∀ p ∈ S, ¬ ∀ g ∈ p.1, ∃ r ∈ p.2, g ≤ r) :
    ∀ p ∈ S, ¬ unionF downRep p.1 ⊆ unionF downRep p.2 :=
  fun p hp h => hS p hp ((downRep_iff p.1 p.2).1 h)

end WholeContainment
