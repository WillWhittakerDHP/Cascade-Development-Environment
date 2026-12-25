import Cascade.Sufficiency
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# The fields possible at a retained image

The families are the `G ⊆ D` with view image `S`; each source `m` contributes the set of outputs `R m`, so relational
outcomes are included, and the field of `G` is `Sufficiency.PointDetermination.ext R G`.  Which fields are attained
(`attainable_iff`), which answers are in all of them (`forced_iff`) and when there is only one (`fixed_image_exact_iff`)
is read off the fibres of the view.  The intersection of the attained fields need not be attained
(`forced_lower_unattained`).  At every retained image at once, equal images give equal fields iff `R` is constant on the
view fibres in `D` (`Sufficiency.PointDetermination.ext_descent_iff`).  The answers of a question after admission by `e`
are the field of one such `R` (`admitted_output`).
-/
namespace Cascade.Supply.RetainedImage

variable {M V A : Type}

/-- The largest subfamily of `D` over `S` with no outcome outside `T`. -/
def compatible (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (T : Set A) : Set M :=
  {m | m ∈ D ∧ view m ∈ S ∧ R m ⊆ T}

theorem attainable_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (T : Set A) :
    (∃ G ⊆ D, view '' G = S ∧ Sufficiency.PointDetermination.ext R G = T) ↔
      (∀ v ∈ S, ∃ m ∈ compatible D view S R T, view m = v) ∧
      (∀ a ∈ T, ∃ m ∈ compatible D view S R T, a ∈ R m) := by
  constructor
  · rintro ⟨G, sub, proj, field⟩
    have keep : G ⊆ compatible D view S R T := by
      intro m hm
      refine ⟨sub hm, proj ▸ Set.mem_image_of_mem _ hm, ?_⟩
      intro a ha
      exact field ▸ (show a ∈ Sufficiency.PointDetermination.ext R G from ⟨m, hm, ha⟩)
    constructor
    · intro v hv
      obtain ⟨m, hm, h⟩ := proj.symm ▸ hv
      exact ⟨m, keep hm, h⟩
    · intro a ha
      obtain ⟨m, hm, h⟩ := (show a ∈ Sufficiency.PointDetermination.ext R G from field.symm ▸ ha)
      exact ⟨m, keep hm, h⟩
  · rintro ⟨cov, reach⟩
    exact ⟨compatible D view S R T, fun _ h => h.1,
      Set.Subset.antisymm (fun _ ⟨_, h, eq⟩ => eq ▸ h.2.1) cov,
      Set.Subset.antisymm (fun _ ⟨_, h, h'⟩ => h.2.2 h') reach⟩

theorem forced_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (a : A) :
    (∀ G ⊆ D, view '' G = S → a ∈ Sufficiency.PointDetermination.ext R G) ↔
      ∃ v ∈ S, ∀ m ∈ D, view m = v → a ∈ R m := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    let G : Set M := {m | m ∈ D ∧ view m ∈ S ∧ a ∉ R m}
    have p : view '' G = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨m, hm, rfl⟩
        exact hm.2.1
      · intro v hv
        obtain ⟨m, hm, eq, ha⟩ := hn v hv
        exact ⟨m, ⟨hm, eq ▸ hv, ha⟩, eq⟩
    obtain ⟨m, hm, ha⟩ := h G (fun _ hg => hg.1) p
    exact hm.2.2 ha
  · rintro ⟨v, hv, h⟩ G sub proj
    obtain ⟨m, hm, eq⟩ := proj.symm ▸ hv
    exact ⟨m, hm, h m (sub hm) eq⟩

theorem fixed_image_exact_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A)
    (feasible : S ⊆ view '' D) :
    (∀ G ⊆ D, ∀ H ⊆ D, view '' G = S → view '' H = S →
      Sufficiency.PointDetermination.ext R G = Sufficiency.PointDetermination.ext R H) ↔
      ∀ m ∈ D, view m ∈ S → ∀ a ∈ R m, ∃ v ∈ S, ∀ n ∈ D, view n = v → a ∈ R n := by
  constructor
  · intro same m hm hv a ha
    apply (forced_iff D view S R a).1
    intro G hG proj
    let H : Set M := {n | n ∈ D ∧ view n ∈ S}
    have img : view '' H = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, hn, rfl⟩
        exact hn.2
      · intro v mem
        obtain ⟨n, hn, eq⟩ := feasible mem
        exact ⟨n, ⟨hn, eq ▸ mem⟩, eq⟩
    have heq := same H (fun _ h => h.1) G hG img proj
    exact heq ▸ (show a ∈ Sufficiency.PointDetermination.ext R H from ⟨m, ⟨hm, hv⟩, ha⟩)
  · intro forces G hG H hH pG pH
    have incl : ∀ X ⊆ D, ∀ Y ⊆ D, view '' X = S → view '' Y = S →
        Sufficiency.PointDetermination.ext R X ⊆ Sufficiency.PointDetermination.ext R Y := by
      rintro X hX Y hY pX pY a ⟨m, hm, ha⟩
      apply (forced_iff D view S R a).2 _ Y hY pY
      exact forces m (hX hm) (pX ▸ Set.mem_image_of_mem _ hm) a ha
    exact Set.Subset.antisymm (incl G hG H hH pG pH) (incl H hH G hG pH pG)

theorem admitted_output (e : M → Prop) (q : M → A) (G : Set M) :
    Sufficiency.PointDetermination.ext (fun m => {a | e m ∧ q m = a}) G =
      Cascade.Answer.Field (Cascade.Family.restrict G e) q := by
  ext a
  constructor
  · rintro ⟨m, hm, he, eq⟩
    exact ⟨m, ⟨hm, he⟩, eq⟩
  · rintro ⟨m, ⟨hm, he⟩, eq⟩
    exact ⟨m, hm, he, eq⟩

theorem forced_lower_unattained :
    let v : Bool → Unit := fun _ => ()
    let R : Bool → Set Bool := fun b => {b}
    (∀ b, ∃ G : Set Bool, v '' G = Set.univ ∧ b ∉ Sufficiency.PointDetermination.ext R G) ∧
    ¬ ∃ G : Set Bool, v '' G = Set.univ ∧ Sufficiency.PointDetermination.ext R G = ∅ := by
  intro v R
  constructor
  · intro b
    refine ⟨{!b}, ?_, ?_⟩
    · ext u
      cases u
      simp [v]
    · cases b <;> simp [Sufficiency.PointDetermination.ext, R]
  · rintro ⟨G, img, empty⟩
    have hu : () ∈ v '' G := img.symm ▸ Set.mem_univ ()
    obtain ⟨b, hb, _⟩ := hu
    have h : b ∈ Sufficiency.PointDetermination.ext R G := ⟨b, hb, rfl⟩
    exact Set.notMem_empty b (empty ▸ h)

end Cascade.Supply.RetainedImage
