import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Cascade.Assembly
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# Conditions of a whole and conditions of its organizations

A bearer has constituents `P`; constituent `p` takes values in `V p`, a type that may vary with `p`.
A *bearer-level attribution* is a set `G` of complete conditions `g : ∀ p, V p`.  An *organization*
is a set `U` of constituents; a *local condition* on `U` is a section `∀ p : U, V p`.  A cover `C`
is a family of organizations, and an *organization-level attribution* gives each `U ∈ C` a set
`e U` of local conditions.  Every bearer-level attribution induces one at the organizations by restriction (`familyOf`).

A cover is the family of windows of `Windows.JoinDependency` indexed by its own members, with every complete
condition admitted: `Realized`, `canon` and `Compatible` are the notions there at these windows.

* There is a canonical greatest bearer-level candidate (`canon`); a family is realised by some
  bearer attribution iff it is realised by the canonical one (`realizable_iff_canon`,
  `realized_sub_canon`).
* Realisable families are compatible: organizations agree on their overlaps (`realized_compat`).
* Two organizations always glue (`glue_two`): when every `V p` is inhabited, compatibility on the overlap
  suffices.
* Three cyclically overlapping organizations need not (`Examples.CyclicTriangle.compatible`,
  `Examples.CyclicTriangle.not_realizable`): each organization says "my two constituents differ",
  every overlap agrees, and no condition of the bearer satisfies all three.  The Boolean core is
  `Cascade.Assembly.CyclicMarginals.cyclic`.  Without any one of the three the other two glue
  (`Examples.CyclicTriangle.withdraw_restores`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Cascade.Form.Glue.Attachment

open Classical

variable {P : Type} {V : P → Type}

/-- A local condition on organization `U`. -/
abbrev Local (V : P → Type) (U : Set P) := ∀ p : U, V p

/-! Restriction of a complete condition to an organization is `Windows.JoinDependency.res`; restriction
between organizations is `Windows.JoinDependency.resSub`. -/

open Windows.JoinDependency (res resSub res_eq_iff)

/-- The organization-level attribution induced by a bearer-level one. -/
def familyOf (G : Set (∀ p, V p)) (U : Set P) : Set (Local V U) := res U '' G

/-- `G` realises `e` on the cover `C`, whose members need not together contain every constituent. -/
def Realized (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) (G : Set (∀ p, V p)) : Prop :=
  Windows.JoinDependency.Realized Set.univ (fun U : C => U.1) (fun U => e U.1) G

/-- The canonical bearer-level candidate: every complete condition whose restrictions are all
attributed. -/
def canon (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) : Set (∀ p, V p) :=
  Windows.JoinDependency.canon Set.univ (fun U : C => U.1) (fun U => e U.1)

theorem realized_iff {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} {G : Set (∀ p, V p)} :
    Realized C e G ↔ ∀ U ∈ C, e U = res U '' G :=
  ⟨fun h U hU => (h.2 ⟨U, hU⟩).symm, fun h => ⟨Set.subset_univ G, fun U => (h U.1 U.2).symm⟩⟩

theorem mem_canon {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} {g : ∀ p, V p} :
    g ∈ canon C e ↔ ∀ U ∈ C, res U g ∈ e U :=
  ⟨fun h U hU => h.2 ⟨U, hU⟩, fun h => ⟨trivial, fun U => h U.1 U.2⟩⟩

theorem realized_sub_canon {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    {G : Set (∀ p, V p)} (h : Realized C e G) : G ⊆ canon C e :=
  Agreement.Rejoining.Reconstruction.Realized.subset_R h

theorem realizable_iff_canon {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} :
    (∃ G, Realized C e G) ↔ Realized C e (canon C e) :=
  Agreement.Rejoining.Reconstruction.realize_iff _

/-- Agreement on overlaps. -/
def Compatible (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) : Prop :=
  Windows.JoinDependency.PairwiseCompatible (fun U : C => U.1) (fun U => e U.1)

theorem compatible_iff {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} :
    Compatible C e ↔ ∀ U ∈ C, ∀ W ∈ C,
      resSub (Set.inter_subset_left : U ∩ W ⊆ U) '' e U =
        resSub (Set.inter_subset_right : U ∩ W ⊆ W) '' e W :=
  ⟨fun h U hU W hW => h ⟨U, hU⟩ ⟨W, hW⟩, fun h U W => h U.1 U.2 W.1 W.2⟩

theorem compat_mono {C C' : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} (h : C' ⊆ C)
    (hc : Compatible C e) : Compatible C' e :=
  fun U W => hc ⟨U.1, h U.2⟩ ⟨W.1, h W.2⟩

theorem realized_compat {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    {G : Set (∀ p, V p)} (h : Realized C e G) : Compatible C e := by
  rw [realized_iff] at h
  refine compatible_iff.2 fun U hU W hW => ?_
  rw [h U hU, h W hW, Set.image_image, Set.image_image]
  rfl

/-! ## Two organizations always glue -/

/-- Glue two local conditions that agree on the overlap. -/
noncomputable def glue [∀ p, Nonempty (V p)] (U W : Set P) (s : Local V U) (t : Local V W) :
    ∀ p, V p := fun p =>
  if hU : p ∈ U then s ⟨p, hU⟩ else if hW : p ∈ W then t ⟨p, hW⟩ else Classical.arbitrary _

theorem glue_left [∀ p, Nonempty (V p)] (U W : Set P) (s : Local V U) (t : Local V W) :
    res U (glue U W s t) = s := by
  funext p; simp [res, glue, p.2]

theorem glue_right [∀ p, Nonempty (V p)] (U W : Set P) (s : Local V U) (t : Local V W)
    (agree : resSub (Set.inter_subset_left : U ∩ W ⊆ U) s =
      resSub (Set.inter_subset_right : U ∩ W ⊆ W) t) :
    res W (glue U W s t) = t := by
  funext p
  by_cases hU : (p : P) ∈ U
  · have := congrFun agree ⟨p, hU, p.2⟩
    simp only [resSub] at this
    simp [res, glue, hU, this]
  · simp [res, glue, hU, p.2]

theorem extend_side [∀ p, Nonempty (V p)] (X Y : Set P) (e : ∀ U : Set P, Set (Local V U))
    (hc : resSub (Set.inter_subset_left : X ∩ Y ⊆ X) '' e X =
      resSub (Set.inter_subset_right : X ∩ Y ⊆ Y) '' e Y) :
    e X ⊆ res X '' {g | res X g ∈ e X ∧ res Y g ∈ e Y} := by
  intro s hs
  have hmem : resSub (Set.inter_subset_left : X ∩ Y ⊆ X) s ∈
      resSub (Set.inter_subset_right : X ∩ Y ⊆ Y) '' e Y := by
    rw [← hc]; exact ⟨s, hs, rfl⟩
  obtain ⟨t, ht, hst⟩ := hmem
  refine ⟨glue X Y s t, ⟨?_, ?_⟩, glue_left X Y s t⟩
  · rw [glue_left]; exact hs
  · rw [glue_right X Y s t hst.symm]; exact ht

theorem canon_pair (U W : Set P) (e : ∀ U : Set P, Set (Local V U)) :
    canon {U, W} e = {g | res U g ∈ e U ∧ res W g ∈ e W} := by
  ext g; simp [mem_canon]

theorem glue_two [∀ p, Nonempty (V p)] (U W : Set P) (e : ∀ U : Set P, Set (Local V U))
    (hc : Compatible {U, W} e) : Realized {U, W} e (canon {U, W} e) := by
  rw [compatible_iff] at hc
  refine realized_iff.2 fun X hX => ?_
  apply Set.Subset.antisymm _ (by rintro _ ⟨g, hg, rfl⟩; exact mem_canon.1 hg X hX)
  rw [canon_pair]
  rcases hX with rfl | hX
  · exact extend_side X W e (hc X (by simp) W (by simp))
  · rw [Set.mem_singleton_iff] at hX; subst hX
    have h := extend_side X U e (hc X (by simp) U (by simp))
    intro s hs
    obtain ⟨g, ⟨h1, h2⟩, rfl⟩ := h hs
    exact ⟨g, ⟨h2, h1⟩, rfl⟩

/-! ## Three organizations in a cycle need not -/

namespace Examples.CyclicTriangle

/-- Three constituents. -/
abbrev Q := Fin 3

def U01 : Set Q := {0, 1}
def U12 : Set Q := {1, 2}
def U20 : Set Q := {2, 0}

/-- Each organization of a pair of constituents. -/
def cover : Set (Set Q) := {U01, U12, U20}

/-- Complete conditions in which the two members of `U` differ, for `U = {a, b}`. -/
def differ (a b : Q) : Set (Q → Bool) := {g | g a ≠ g b}

/-- Each organization attributes "my two constituents differ". -/
noncomputable def e (U : Set Q) : Set (Local (fun _ : Q => Bool) U) :=
  if U = U01 then res U '' differ 0 1 else if U = U12 then res U '' differ 1 2
  else if U = U20 then res U '' differ 2 0 else ∅

theorem U01_ne_U12 : U01 ≠ U12 := by
  intro h; have : (0 : Q) ∈ U12 := h ▸ Or.inl rfl
  exact absurd this (by unfold U12; rintro (h | h) <;> exact absurd h (by decide))
theorem U01_ne_U20 : U01 ≠ U20 := by
  intro h; have : (1 : Q) ∈ U20 := h ▸ Or.inr rfl
  exact absurd this (by unfold U20; rintro (h | h) <;> exact absurd h (by decide))
theorem U12_ne_U20 : U12 ≠ U20 := by
  intro h; have : (1 : Q) ∈ U20 := h ▸ Or.inl rfl
  exact absurd this (by unfold U20; rintro (h | h) <;> exact absurd h (by decide))

theorem e01 : e U01 = res U01 '' differ 0 1 := by simp [e]
theorem e12 : e U12 = res U12 '' differ 1 2 := by simp [e, U01_ne_U12.symm]
theorem e20 : e U20 = res U20 '' differ 2 0 := by
  simp [e, U01_ne_U20.symm, U12_ne_U20.symm]

theorem e_eq : ∀ U ∈ cover, ∃ a b, a ≠ b ∧ e U = res U '' differ a b := by
  intro U hU
  rcases hU with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, e01⟩
  · exact ⟨1, 2, by decide, e12⟩
  · exact ⟨2, 0, by decide, e20⟩

theorem differ_hits (a b : Q) (hab : a ≠ b) (g : Q → Bool) (c : Q) :
    ∃ g' ∈ differ a b, g' c = g c := by
  by_cases hc : c = a
  · subst hc
    refine ⟨fun p => if p = c then g c else !g c, ?_, by simp⟩
    simp [differ, hab.symm]
  · refine ⟨fun p => if p = a then !g c else g c, ?_, by simp [hc]⟩
    simp [differ, hab.symm]

theorem inter_single : ∀ U ∈ cover, ∀ W ∈ cover, U ≠ W → ∃ c : Q, U ∩ W ⊆ {c} := by
  intro U hU W hW hUW
  simp only [cover, Set.mem_insert_iff, Set.mem_singleton_iff] at hU hW
  rcases hU with rfl | rfl | rfl <;> rcases hW with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hUW
    | (refine ⟨1, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)
    | (refine ⟨0, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)
    | (refine ⟨2, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)

theorem overlap_full (D U : Set Q) (hD : D ⊆ U) (a b : Q) (hab : a ≠ b)
    (hUe : e U = res U '' differ a b) (c : Q) (hc : D ⊆ {c}) :
    resSub (V := fun _ : Q => Bool) hD '' e U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  let v : Bool := if h : c ∈ D then r ⟨c, h⟩ else false
  obtain ⟨g', hg', hv⟩ := differ_hits a b hab (fun _ => v) c
  refine ⟨res U g', hUe ▸ ⟨g', hg', rfl⟩, ?_⟩
  funext p
  have hp : (p : Q) = c := hc p.2
  have hcm : c ∈ D := hp ▸ p.2
  have hpe : p = ⟨c, hcm⟩ := Subtype.ext hp
  simp only [resSub, res]
  rw [hp, hv, hpe]
  simp [v, hcm]

theorem compatible : Compatible cover e := by
  refine compatible_iff.2 fun U hU W hW => ?_
  by_cases hUW : U = W
  · subst hUW; rfl
  obtain ⟨c, hc⟩ := inter_single U hU W hW hUW
  obtain ⟨a, b, hab, hUe⟩ := e_eq U hU
  obtain ⟨a', b', hab', hWe⟩ := e_eq W hW
  rw [overlap_full (U ∩ W) U _ a b hab hUe c hc, overlap_full (U ∩ W) W _ a' b' hab' hWe c hc]

theorem canon_empty : canon cover e = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  rw [mem_canon] at hg
  have h01 := hg U01 (by simp [cover])
  have h12 := hg U12 (by simp [cover])
  have h20 := hg U20 (by simp [cover])
  rw [e01] at h01; rw [e12] at h12; rw [e20] at h20
  obtain ⟨g1, hg1, he1⟩ := h01
  obtain ⟨g2, hg2, he2⟩ := h12
  obtain ⟨g3, hg3, he3⟩ := h20
  rw [res_eq_iff] at he1 he2 he3
  have x1 : g 0 ≠ g 1 := by
    rw [← he1 0 (by simp [U01]), ← he1 1 (by simp [U01])]; exact hg1
  have x2 : g 1 ≠ g 2 := by
    rw [← he2 1 (by simp [U12]), ← he2 2 (by simp [U12])]; exact hg2
  have x3 : g 2 ≠ g 0 := by
    rw [← he3 2 (by simp [U20]), ← he3 0 (by simp [U20])]; exact hg3
  exact Cascade.Assembly.CyclicMarginals.cyclic.2.2.2 ⟨g 0, g 1, g 2, x1, x2, x3⟩

theorem not_realizable : ¬ ∃ G, Realized cover e G := by
  rw [realizable_iff_canon, canon_empty]
  intro h
  have := realized_iff.1 h U01 (by simp [cover])
  rw [Set.image_empty, e01] at this
  have hm : res U01 (fun p : Q => decide (p = 0)) ∈ res U01 '' differ 0 1 :=
    ⟨_, by simp [differ], rfl⟩
  rw [this] at hm; exact hm

theorem withdraw_restores : ∀ U ∈ cover, ∃ G, Realized (cover \ {U}) e G := by
  have two : ∀ A B : Set Q, A ∈ cover → B ∈ cover → ∃ G, Realized {A, B} e G :=
    fun A B hA hB => ⟨_, glue_two A B e (compat_mono (by
      intro X hX; rcases hX with rfl | hX
      · exact hA
      · rw [Set.mem_singleton_iff] at hX; exact hX ▸ hB) compatible)⟩
  have h01 : U01 ∈ cover := by simp [cover]
  have h12 : U12 ∈ cover := by simp [cover]
  have h20 : U20 ∈ cover := by simp [cover]
  intro U hU
  simp only [cover, Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl
  · have : cover \ {U01} = {U12, U20} := by
      ext X; simp only [cover, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h | h, hn⟩
        · exact absurd h hn
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), U01_ne_U12.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), U01_ne_U20.symm⟩
    rw [this]; exact two _ _ h12 h20
  · have : cover \ {U12} = {U01, U20} := by
      ext X; simp only [cover, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h | h, hn⟩
        · exact Or.inl h
        · exact absurd h hn
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, U01_ne_U12⟩
        · exact ⟨Or.inr (Or.inr rfl), U12_ne_U20.symm⟩
    rw [this]; exact two _ _ h01 h20
  · have : cover \ {U20} = {U01, U12} := by
      ext X; simp only [cover, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h | h, hn⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hn
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, U01_ne_U20⟩
        · exact ⟨Or.inr (Or.inl rfl), U12_ne_U20⟩
    rw [this]; exact two _ _ h01 h12

end Examples.CyclicTriangle

end Cascade.Form.Glue.Attachment
