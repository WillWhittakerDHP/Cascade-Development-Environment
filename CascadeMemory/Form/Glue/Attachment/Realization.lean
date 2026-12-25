import CascadeMemory.Organization.Views.BooleanReadings

/-!
# Realizations of an organization-level attribution

Among the bearer-level attributions whose local attributions stay inside the supplied ones, the canonical candidate has
the largest local attributions (`attainable_greatest`).  `unique_realization_iff` says when `G` is the only attribution
with its local attributions.  Compatible families on windows listed in a running-intersection order glue when every
value type is inhabited (`running_glue`; Vorob'ev 1962, Beeri–Fagin–Maier–Yannakakis 1983).  With inhabited value types,
organization-level attributions determine all bearer-level ones exactly when some organization of the cover contains
every constituent with two possible values (`separates_iff_effective`).
-/

namespace Cascade.Form.Glue.Attachment

open Attachment
open Windows.JoinDependency (res resSub res_eq_iff)

variable {P : Type} {V : P → Type}
variable (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U))

theorem attainable_greatest :
    (∀ U ∈ C, familyOf (canon C e) U ⊆ e U) ∧
    (∀ (G : Set (∀ p, V p)), (∀ U ∈ C, familyOf G U ⊆ e U) →
      ∀ U ∈ C, familyOf G U ⊆ familyOf (canon C e) U) := by
  constructor
  · intro U hU s hs
    obtain ⟨g, hg, rfl⟩ := hs
    exact mem_canon.1 hg U hU
  · intro G hG U _ s hs
    obtain ⟨g, hg, rfl⟩ := hs
    exact ⟨g, mem_canon.2 fun W hW => hG W hW ⟨g, hg, rfl⟩, rfl⟩

theorem unique_realization_iff (G : Set (∀ p, V p)) :
    (∀ G', Realized C (familyOf G) G' → G' = G) ↔
    (canon C (familyOf G) = G ∧
      ∀ g ∈ G, ∃ U ∈ C, ∀ h ∈ G, res U h = res U g → h = g) := by
  classical
  have hG : Realized C (familyOf G) G := realized_iff.2 fun _ _ => rfl
  constructor
  · intro hu
    refine ⟨hu _ (realizable_iff_canon.1 ⟨G, hG⟩), ?_⟩
    intro g hg
    by_contra hn
    push Not at hn
    have hdel : Realized C (familyOf G) (G \ {g}) := by
      refine realized_iff.2 fun U hU => ?_
      apply Set.Subset.antisymm _ (Set.image_mono Set.sdiff_subset)
      rintro _ ⟨h, hh, rfl⟩
      by_cases he : h = g
      · subst h
        obtain ⟨t, ht, htres, hne⟩ := hn U hU
        exact ⟨t, ⟨ht, hne⟩, htres⟩
      · exact ⟨h, ⟨hh, he⟩, rfl⟩
    have hmem : g ∈ G \ {g} := (hu _ hdel).symm ▸ hg
    exact hmem.2 rfl
  · rintro ⟨hsat, hpriv⟩ G' hr
    have hsub : G' ⊆ G := hsat ▸ realized_sub_canon hr
    apply Set.Subset.antisymm hsub
    intro g hg
    obtain ⟨U, hU, hp⟩ := hpriv g hg
    have hmem : res U g ∈ res U '' G' := realized_iff.1 hr U hU ▸ (show res U g ∈ familyOf G U from ⟨g, hg, rfl⟩)
    obtain ⟨t, ht, he⟩ := hmem
    exact hp t (hsub ht) he ▸ ht

theorem attach_leaf {A X : Set P} (hA : A ∈ C)
    (overlaps : ∀ U ∈ C, U ∩ X ⊆ A)
    (hc : Compatible (insert X C) e)
    {G : Set (∀ p, V p)} (hG : Realized C e G) :
    Realized (insert X C) e (canon (insert X C) e) := by
  classical
  rw [compatible_iff] at hc
  rw [realized_iff] at hG
  have hCX : A ∈ insert X C := Set.mem_insert_of_mem _ hA
  have hXX : X ∈ insert X C := Set.mem_insert _ _
  have hfill (g : ∀ p, V p) (hg : g ∈ G) (s : Local V X) (hs : s ∈ e X)
      (hag : ∀ p, p ∈ A → (hx : p ∈ X) → g p = s ⟨p, hx⟩) :
      ∃ z ∈ canon (insert X C) e, res X z = s ∧ ∀ U ∈ C, res U z = res U g := by
    let z : ∀ p, V p := fun p => if hx : p ∈ X then s ⟨p, hx⟩ else g p
    have hzX : res X z = s := by funext p; simp [res, z, p.2]
    have hzU (U) (hU : U ∈ C) : res U z = res U g := by
      apply res_eq_iff.2
      intro p hp
      by_cases hx : p ∈ X
      · simpa [z, hx] using (hag p (overlaps U hU ⟨hp,hx⟩) hx).symm
      · simp [z, hx]
    refine ⟨z, mem_canon.2 ?_, hzX, hzU⟩
    rintro U (rfl | hU)
    · exact hzX ▸ hs
    · rw [hzU U hU, hG U hU]
      exact ⟨g, hg, rfl⟩
  refine realized_iff.2 fun U hU => ?_
  apply Set.Subset.antisymm _ (by rintro _ ⟨z, hz, rfl⟩; exact mem_canon.1 hz U hU)
  intro t ht
  rcases hU with hEq | hU
  · subst U
    have hover := hc X hXX A hCX
    have hm : resSub (Set.inter_subset_left : X ∩ A ⊆ X) t ∈
        resSub (Set.inter_subset_right : X ∩ A ⊆ A) '' e A := hover ▸ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, he⟩ := hm
    rw [hG A hA] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨z, hz, hzx, _⟩ := hfill g hg t ht
      (fun p hpa hpx => congrFun he ⟨p,hpx,hpa⟩)
    exact ⟨z, hz, hzx⟩
  · rw [hG U hU] at ht
    obtain ⟨g, hg, rfl⟩ := ht
    have hover := hc A hCX X hXX
    have ha : res A g ∈ e A := hG A hA ▸ (show res A g ∈ res A '' G from ⟨g, hg, rfl⟩)
    have hm : resSub (Set.inter_subset_left : A ∩ X ⊆ A) (res A g) ∈
        resSub (Set.inter_subset_right : A ∩ X ⊆ X) '' e X := hover ▸ ⟨_, ha, rfl⟩
    obtain ⟨s, hs, he⟩ := hm
    obtain ⟨z, hz, _, hzU⟩ := hfill g hg s hs
      (fun p hpa hpx => (congrFun he ⟨p,hpa,hpx⟩).symm)
    exact ⟨z, hz, hzU U hU⟩

/-- Nonempty finite families built using a running-intersection ordering. -/
inductive Running {P : Type} : Set (Set P) → Prop where
  | root (U : Set P) : Running {U}
  | attach {C : Set (Set P)} (old : Running C) (X A : Set P) (parent : A ∈ C)
      (overlaps : ∀ U ∈ C, U ∩ X ⊆ A) : Running (insert X C)

theorem running_glue [∀ p, Nonempty (V p)] (tree : Running C) (hc : Compatible C e) :
    Realized C e (canon C e) := by
  induction tree with
  | root U =>
    have hp : Compatible {U, U} e := by simpa using hc
    simpa using glue_two U U e hp
  | attach old X A hA hover ih =>
    exact attach_leaf _ e hA hover hc (ih (compat_mono (Set.subset_insert _ _) hc))

theorem separates_iff_effective [∀ p, Nonempty (V p)] :
    (∀ G G' : Set (∀ p, V p), Realized C (familyOf G) G' → G' = G) ↔
    ∃ U ∈ C, ∀ p, (∃ a b : V p, a ≠ b) → p ∈ U := by
  classical
  constructor
  · intro hall
    let g : ∀ p, V p := fun p => Classical.arbitrary _
    obtain ⟨U, hU, hprivate⟩ :=
      ((unique_realization_iff C (Set.univ : Set (∀ p, V p))).1 (hall _)).2 g trivial
    refine ⟨U, hU, ?_⟩
    rintro p ⟨a,b,hab⟩
    by_contra hp
    have change (v : V p) : v = g p := by
      have hres : res U (Function.update g p v) = res U g := by
        apply res_eq_iff.2
        intro q hq
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        simp [hqp]
      simpa using congrFun (hprivate _ trivial hres) p
    exact hab ((change a).trans (change b).symm)
  · rintro ⟨U, hU, hactive⟩ G G' hr
    have hinj : Function.Injective (@res P V U) := by
      intro g h he
      funext p
      by_contra hne
      exact hne ((res_eq_iff.1 he) p (hactive p ⟨g p,h p,hne⟩))
    have he : res U '' G = res U '' G' := realized_iff.1 hr U hU
    exact (Set.image_injective.mpr hinj he).symm

theorem matched_upper (X : Type) :
    Organization.Views.BooleanReadings.Represents (Mode := X) (V := fun _ : Bool => X)
      (fun m _ v => v = m) (Organization.Views.BooleanReadings.matched X) := by
  intro g
  constructor
  · intro hg
    exact ⟨g false, fun b => by cases b <;> first | rfl | exact hg.symm⟩
  · rintro ⟨m, hm⟩
    exact (hm false).trans (hm true).symm

end Cascade.Form.Glue.Attachment
