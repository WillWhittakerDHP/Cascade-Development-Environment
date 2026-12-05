import Cascade.Sufficiency

/-! RR-06, retrospective of the November 29 Supply investigation.
A retained image need not determine the original or the admitted question.
Describe all possible resulting fields, including relational future outcomes. -/
namespace SupplyRecovery

variable {M V A : Type}

def outputs (R : M → Set A) (G : Set M) : Set A :=
  {a | ∃ m ∈ G, a ∈ R m}

def compatible (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (T : Set A) : Set M :=
  {m | m ∈ D ∧ view m ∈ S ∧ R m ⊆ T}

/-- The largest source family avoiding all outcomes outside T suffices to test attainability. -/
theorem attainable_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (T : Set A) :
    (∃ G ⊆ D, view '' G = S ∧ outputs R G = T) ↔
      (∀ v ∈ S, ∃ m ∈ compatible D view S R T, view m = v) ∧
      (∀ a ∈ T, ∃ m ∈ compatible D view S R T, a ∈ R m) := by
  constructor
  · rintro ⟨G, sub, proj, field⟩
    have keep : G ⊆ compatible D view S R T := by
      intro m hm
      refine ⟨sub hm, proj ▸ Set.mem_image_of_mem _ hm, ?_⟩
      intro a ha
      exact field ▸ (show a ∈ outputs R G from ⟨m, hm, ha⟩)
    constructor
    · intro v hv
      obtain ⟨m, hm, h⟩ := proj.symm ▸ hv
      exact ⟨m, keep hm, h⟩
    · intro a ha
      obtain ⟨m, hm, h⟩ := (show a ∈ outputs R G from field.symm ▸ ha)
      exact ⟨m, keep hm, h⟩
  · rintro ⟨cov, reach⟩
    exact ⟨compatible D view S R T, fun _ h => h.1,
      Set.Subset.antisymm (fun _ ⟨_, h, eq⟩ => eq ▸ h.2.1) cov,
      Set.Subset.antisymm (fun _ ⟨_, h, h'⟩ => h.2.2 h') reach⟩

/-- A possible answer is forced across every source with a given image exactly when some
visible fibre forces that answer in every source member of the fibre. -/
theorem forced_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (a : A) :
    (∀ G ⊆ D, view '' G = S → a ∈ outputs R G) ↔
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

/-- A fixed retained image determines the entire field exactly when every possible
output is forced on at least one represented fibre. No query factorization is assumed. -/
theorem fixed_image_exact_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A)
    (feasible : S ⊆ view '' D) :
    (∀ G ⊆ D, ∀ H ⊆ D, view '' G = S → view '' H = S → outputs R G = outputs R H) ↔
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
    exact heq ▸ (show a ∈ outputs R H from ⟨m, ⟨hm, hv⟩, ha⟩)
  · intro forces G hG H hH pG pH
    have incl : ∀ X ⊆ D, ∀ Y ⊆ D, view '' X = S → view '' Y = S → outputs R X ⊆ outputs R Y := by
      rintro X hX Y hY pX pY a ⟨m, hm, ha⟩
      apply (forced_iff D view S R a).2 _ Y hY pY
      exact forces m (hX hm) (pX ▸ Set.mem_image_of_mem _ hm) a ha
    exact Set.Subset.antisymm (incl G hG H hH pG pH) (incl H hH G hG pH pG)

/-- Post-admission answer fields are a particular relation, even for a question
that was not previously answerable from the view. -/
theorem admitted_output (e : M → Prop) (q : M → A) (G : Set M) :
    outputs (fun m => {a | e m ∧ q m = a}) G =
      Cascade.Answer.Field (Cascade.Family.restrict G e) q := by
  ext a
  constructor
  · rintro ⟨m, hm, he, eq⟩
    exact ⟨m, ⟨hm, he⟩, eq⟩
  · rintro ⟨m, ⟨hm, he⟩, eq⟩
    exact ⟨m, hm, he, eq⟩

/-- At every retained image, testing singleton source families forces pointwise
equality of all contributed output sets on each view fibre. -/
theorem every_image_iff (D : Set M) (view : M → V) (R : M → Set A) :
    (∀ G ⊆ D, ∀ H ⊆ D, view '' G = view '' H → outputs R G = outputs R H) ↔
      ∀ m ∈ D, ∀ n ∈ D, view m = view n → R m = R n := by
  constructor
  · intro every m hm n hn eq
    have h := every {m} (Set.singleton_subset_iff.2 hm) {n} (Set.singleton_subset_iff.2 hn)
      (by simp [eq])
    simpa [outputs] using h
  · intro uniform G hG H hH eq
    have transport : ∀ (X Y : Set M), X ⊆ D → Y ⊆ D → view '' X = view '' Y →
        outputs R X ⊆ outputs R Y := by
      rintro X Y hX hY images a ⟨m, hm, ha⟩
      obtain ⟨n, hn, hmn⟩ := (show view m ∈ view '' Y from images ▸ Set.mem_image_of_mem _ hm)
      exact ⟨n, hn, (uniform m (hX hm) n (hY hn) hmn.symm) ▸ ha⟩
    exact Set.Subset.antisymm (transport G H hG hH eq) (transport H G hH hG eq.symm)

/-- Even when all represented source sites must contribute an answer, no particular
answer need be forced. The intersection of attainable fields can be unattainable. -/
theorem forced_lower_unattained :
    let v : Bool → Unit := fun _ => ()
    let R : Bool → Set Bool := fun b => {b}
    (∀ b, ∃ G : Set Bool, v '' G = Set.univ ∧ b ∉ outputs R G) ∧
    ¬ ∃ G : Set Bool, v '' G = Set.univ ∧ outputs R G = ∅ := by
  intro v R
  constructor
  · intro b
    refine ⟨{!b}, ?_, ?_⟩
    · ext u
      cases u
      simp [v]
    · cases b <;> simp [outputs, R]
  · rintro ⟨G, img, empty⟩
    have hu : () ∈ v '' G := img.symm ▸ Set.mem_univ ()
    obtain ⟨b, hb, _⟩ := hu
    have h : b ∈ outputs R G := ⟨b, hb, rfl⟩
    exact Set.notMem_empty b (empty ▸ h)

end SupplyRecovery
