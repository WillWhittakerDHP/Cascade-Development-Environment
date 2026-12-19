import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Cascade.Assembly

/-!
# B3-A12 · Attachment — state of a bearer versus state of its organizations

Nothing here is adopted.  Imports Mathlib and locked N-r2 (`Cascade.Assembly`, for its cyclic
marginals example).

Will's question keeps three attachments live: state attributed **directly to the bearer**, state
attributed **to an organization** (blob, grouping) of the bearer, and state attached to a
**relationship carrying both**.  This module makes the first two precise and measures the gap; the
third is what the gap forces.

## The setting

A bearer has constituents `P`; constituent `p` takes values in `V p` (heterogeneous, as Will asked).
A *bearer-level attribution* is a set `G` of complete conditions `g : ∀ p, V p`.  An *organization*
is a set `U` of constituents; a *local condition* on `U` is a section `∀ p : U, V p`.  A cover `C`
is a family of organizations, and an *organization-level attribution* gives each `U ∈ C` a set
`e U` of local conditions.

Every bearer-level attribution induces one at the organizations by restriction (`familyOf`).  The
questions are the two halves of a sheaf condition:

* **Gluing** — is a given organization-level attribution induced by *some* bearer-level one?
* **Separation** — does the organization-level attribution determine the bearer-level one?

## What is proved

* There is a **canonical greatest** bearer-level candidate (`canon`); a family is realised by some
  bearer attribution iff it is realised by the canonical one (`realizable_iff_canon`,
  `realized_sub_canon`).
* Realisable families are **compatible** — organizations agree on their overlaps (`realized_compat`).
* **Two organizations always glue** (`glue_two`): compatibility on the overlap suffices.  This is
  Book II's assembly along an interface in sheaf form.
* **Three cyclically overlapping organizations need not** (`Triangle.compatible`,
  `Triangle.not_realizable`): each organization says "my two constituents differ", every overlap
  agrees, and no condition of the bearer satisfies all three.  The Boolean core is N-r2's
  `CyclicMarginals.cyclic`, reused here.  This is the possibilistic form of Abramsky–Brandenburger
  contextuality, and the acyclic/cyclic boundary is the one studied by Vorob'ev (1962) and by
  Beeri–Fagin–Maier–Yannakakis (1983) for database schemes.
* **Separation for every attribution needs an organization that takes in the whole bearer**
  (`separates_all_iff`): if every constituent can vary, then organization-level attributions
  determine all bearer-level ones exactly when some organization in the cover is the whole.

## What it means

Attaching state to organizations and attaching it to the bearer agree only under conditions on the
*shape* of the organizations: a whole-level organization for separation, acyclic overlap for gluing.
Where gluing fails, the reading of the organizations matters: if they are simultaneous descriptions
of one bearer at one time (intended and observed, say), an unrealisable compatible family is an
**inconsistency to be located**; if they are different occasions or measurement contexts, it may be
a coherent attribution with **no bearer-level state** at all.  The mathematics does not choose; the
supplied interpretation must.  That choice is what a relationship-carrying attachment would record.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace B3A12.Attachment

open Classical

variable {P : Type} {V : P → Type}

/-- A local condition on organization `U`. -/
abbrev Local (V : P → Type) (U : Set P) := ∀ p : U, V p

/-- Restriction of a complete condition to an organization. -/
def res (U : Set P) (g : ∀ p, V p) : Local V U := fun p => g p

/-- Restriction between organizations. -/
def resTo {U W : Set P} (h : U ⊆ W) (s : Local V W) : Local V U := fun p => s ⟨p, h p.2⟩

theorem res_eq_iff {U : Set P} {g g' : ∀ p, V p} : res U g = res U g' ↔ ∀ p ∈ U, g p = g' p := by
  constructor
  · intro h p hp; exact congrFun h ⟨p, hp⟩
  · intro h; funext p; exact h p p.2

theorem resTo_res {U W : Set P} (h : U ⊆ W) (g : ∀ p, V p) : resTo h (res W g) = res U g := rfl

/-- The organization-level attribution induced by a bearer-level one. -/
def familyOf (G : Set (∀ p, V p)) (U : Set P) : Set (Local V U) := res U '' G

/-- `G` realises `e` on the cover `C`. -/
def Realized (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) (G : Set (∀ p, V p)) : Prop :=
  ∀ U ∈ C, e U = res U '' G

/-- The canonical bearer-level candidate: every complete condition whose restrictions are all
attributed. -/
def canon (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) : Set (∀ p, V p) :=
  {g | ∀ U ∈ C, res U g ∈ e U}

/-- Any realising attribution lies inside the canonical one. -/
theorem realized_sub_canon {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    {G : Set (∀ p, V p)} (h : Realized C e G) : G ⊆ canon C e :=
  fun g hg U hU => (h U hU).symm ▸ ⟨g, hg, rfl⟩

/-- **A family has a bearer-level realisation iff the canonical candidate realises it.** -/
theorem realizable_iff_canon {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} :
    (∃ G, Realized C e G) ↔ Realized C e (canon C e) := by
  refine ⟨fun ⟨G, hG⟩ U hU => ?_, fun h => ⟨_, h⟩⟩
  apply Set.Subset.antisymm
  · rw [hG U hU]; exact Set.image_mono (realized_sub_canon hG)
  · rintro _ ⟨g, hg, rfl⟩; exact hg U hU

/-- Agreement on overlaps. -/
def Compatible (C : Set (Set P)) (e : ∀ U : Set P, Set (Local V U)) : Prop :=
  ∀ U ∈ C, ∀ W ∈ C,
    resTo (Set.inter_subset_left : U ∩ W ⊆ U) '' e U =
      resTo (Set.inter_subset_right : U ∩ W ⊆ W) '' e W

/-- **Realisable families are compatible.** -/
theorem compat_mono {C C' : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)} (h : C' ⊆ C)
    (hc : Compatible C e) : Compatible C' e :=
  fun U hU W hW => hc U (h hU) W (h hW)

theorem realized_compat {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    {G : Set (∀ p, V p)} (h : Realized C e G) : Compatible C e := by
  intro U hU W hW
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
    (agree : resTo (Set.inter_subset_left : U ∩ W ⊆ U) s =
      resTo (Set.inter_subset_right : U ∩ W ⊆ W) t) :
    res W (glue U W s t) = t := by
  funext p
  by_cases hU : (p : P) ∈ U
  · have := congrFun agree ⟨p, hU, p.2⟩
    simp only [resTo] at this
    simp [res, glue, hU, this]
  · simp [res, glue, hU, p.2]

/-- A local condition on `X` that the overlap admits extends to a complete condition attributed
on both organizations. -/
theorem extend_side [∀ p, Nonempty (V p)] (X Y : Set P) (e : ∀ U : Set P, Set (Local V U))
    (hc : resTo (Set.inter_subset_left : X ∩ Y ⊆ X) '' e X =
      resTo (Set.inter_subset_right : X ∩ Y ⊆ Y) '' e Y) :
    e X ⊆ res X '' {g | res X g ∈ e X ∧ res Y g ∈ e Y} := by
  intro s hs
  have hmem : resTo (Set.inter_subset_left : X ∩ Y ⊆ X) s ∈
      resTo (Set.inter_subset_right : X ∩ Y ⊆ Y) '' e Y := by
    rw [← hc]; exact ⟨s, hs, rfl⟩
  obtain ⟨t, ht, hst⟩ := hmem
  refine ⟨glue X Y s t, ⟨?_, ?_⟩, glue_left X Y s t⟩
  · rw [glue_left]; exact hs
  · rw [glue_right X Y s t hst.symm]; exact ht

theorem canon_pair (U W : Set P) (e : ∀ U : Set P, Set (Local V U)) :
    canon {U, W} e = {g | res U g ∈ e U ∧ res W g ∈ e W} := by
  ext g; simp [canon]

/-- **Two organizations always glue**: on a two-organization cover, compatibility suffices for a
bearer-level realisation.  (Book II's interface assembly, in sheaf form.) -/
theorem glue_two [∀ p, Nonempty (V p)] (U W : Set P) (e : ∀ U : Set P, Set (Local V U))
    (hc : Compatible {U, W} e) : Realized {U, W} e (canon {U, W} e) := by
  intro X hX
  apply Set.Subset.antisymm _ (by rintro _ ⟨g, hg, rfl⟩; exact hg X hX)
  rw [canon_pair]
  rcases hX with rfl | hX
  · exact extend_side X W e (hc X (by simp) W (by simp))
  · rw [Set.mem_singleton_iff] at hX; subst hX
    have h := extend_side X U e (hc X (by simp) U (by simp))
    intro s hs
    obtain ⟨g, ⟨h1, h2⟩, rfl⟩ := h hs
    exact ⟨g, ⟨h2, h1⟩, rfl⟩

/-! ## Three organizations in a cycle need not -/

namespace Triangle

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
  intro h; have : (0 : Q) ∈ U12 := h ▸ (by simp [U01]); simp [U12] at this
theorem U01_ne_U20 : U01 ≠ U20 := by
  intro h; have : (1 : Q) ∈ U20 := h ▸ (by simp [U01]); simp [U20] at this
theorem U12_ne_U20 : U12 ≠ U20 := by
  intro h; have : (1 : Q) ∈ U20 := h ▸ (by simp [U12]); simp [U20] at this

theorem e01 : e U01 = res U01 '' differ 0 1 := by simp [e]
theorem e12 : e U12 = res U12 '' differ 1 2 := by simp [e, U01_ne_U12.symm]
theorem e20 : e U20 = res U20 '' differ 2 0 := by
  simp [e, U01_ne_U20.symm, U12_ne_U20.symm]

/-- The induced family of `differ a b` on `U`. -/
theorem e_eq : ∀ U ∈ cover, ∃ a b, a ≠ b ∧ e U = res U '' differ a b := by
  intro U hU
  rcases hU with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, e01⟩
  · exact ⟨1, 2, by decide, e12⟩
  · exact ⟨2, 0, by decide, e20⟩

/-- Restricting `differ a b` to any proper overlap that meets the pair in at most one point gives
every local condition there; we use it in the form: for any `g` and any point `c`, some member of
`differ a b` (with `a ≠ b`) agrees with `g` at `c`. -/
theorem differ_hits (a b : Q) (hab : a ≠ b) (g : Q → Bool) (c : Q) :
    ∃ g' ∈ differ a b, g' c = g c := by
  by_cases hc : c = a
  · subst hc
    refine ⟨fun p => if p = c then g c else !g c, ?_, by simp⟩
    simp [differ, hab.symm]
  · refine ⟨fun p => if p = a then !g c else g c, ?_, by simp [hc]⟩
    simp [differ, hab.symm]

/-- Distinct organizations of the cover overlap in at most one constituent. -/
theorem inter_single : ∀ U ∈ cover, ∀ W ∈ cover, U ≠ W → ∃ c : Q, U ∩ W ⊆ {c} := by
  intro U hU W hW hUW
  simp only [cover, Set.mem_insert_iff, Set.mem_singleton_iff] at hU hW
  rcases hU with rfl | rfl | rfl <;> rcases hW with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hUW
    | (refine ⟨1, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)
    | (refine ⟨0, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)
    | (refine ⟨2, fun p hp => ?_⟩; (fin_cases p <;> simp_all [U01, U12, U20]); done)

/-- On an overlap of at most one constituent, a "differ" attribution restricts to every local
condition. -/
theorem overlap_full (D U : Set Q) (hD : D ⊆ U) (a b : Q) (hab : a ≠ b)
    (hUe : e U = res U '' differ a b) (c : Q) (hc : D ⊆ {c}) :
    resTo hD '' e U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  let v : Bool := if h : c ∈ D then r ⟨c, h⟩ else false
  obtain ⟨g', hg', hv⟩ := differ_hits a b hab (fun _ => v) c
  refine ⟨res U g', hUe ▸ ⟨g', hg', rfl⟩, ?_⟩
  funext p
  have hp : (p : Q) = c := hc p.2
  have hcm : c ∈ D := hp ▸ p.2
  have hpe : p = ⟨c, hcm⟩ := Subtype.ext hp
  simp only [resTo, res]
  rw [hp, hv, hpe]
  simp [v, hcm]

/-- **Every overlap agrees**: the family is compatible. -/
theorem compatible : Compatible cover e := by
  intro U hU W hW
  by_cases hUW : U = W
  · subst hUW; rfl
  obtain ⟨c, hc⟩ := inter_single U hU W hW hUW
  obtain ⟨a, b, hab, hUe⟩ := e_eq U hU
  obtain ⟨a', b', hab', hWe⟩ := e_eq W hW
  rw [overlap_full (U ∩ W) U _ a b hab hUe c hc, overlap_full (U ∩ W) W _ a' b' hab' hWe c hc]

/-- **No condition of the bearer realises it**: the canonical candidate is empty, while each
organization attributes something.  The Boolean core is N-r2's `CyclicMarginals.cyclic`. -/
theorem canon_empty : canon cover e = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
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

/-- **The compatible family has no bearer-level realisation.** -/
theorem not_realizable : ¬ ∃ G, Realized cover e G := by
  rw [realizable_iff_canon, canon_empty]
  intro h
  have := h U01 (by simp [cover])
  rw [Set.image_empty, e01] at this
  have hm : res U01 (fun p : Q => decide (p = 0)) ∈ res U01 '' differ 0 1 :=
    ⟨_, by simp [differ], rfl⟩
  rw [this] at hm; exact hm

/-- **Withdrawing any one organization's attribution restores a bearer-level realisation**: the
remaining two organizations glue.  The minimal withdrawals are exactly the single organizations —
the diagnoses of the conflict, in the sense of consistency-based diagnosis (Reiter 1987). -/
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

end Triangle

/-! ## Separation needs a whole-level organization -/

/-- **If every constituent can vary, organization-level attributions determine every bearer-level
attribution exactly when some organization of the cover is the whole bearer.** -/
theorem separates_all_iff [∀ p, Nonempty (V p)] [∀ p, Nontrivial (V p)] (C : Set (Set P)) :
    (∀ G G' : Set (∀ p, V p), (∀ U ∈ C, res U '' G = res U '' G') → G = G') ↔
      Set.univ ∈ C := by
  constructor
  · intro hsep
    by_contra hno
    let g0 : ∀ p, V p := fun _ => Classical.arbitrary _
    have key : ∀ U ∈ C, res U '' Set.univ = res U '' (Set.univ \ {g0}) := by
      intro U hU
      apply Set.Subset.antisymm _ (Set.image_mono Set.sdiff_subset)
      rintro _ ⟨g, -, rfl⟩
      by_cases hg : g = g0
      · subst hg
        have hU' : U ≠ Set.univ := fun h => hno (h ▸ hU)
        obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
          by_contra h
          exact hU' (Set.eq_univ_of_forall fun p => by by_contra hp; exact h ⟨p, hp⟩)
        obtain ⟨v, hv⟩ := exists_ne (g0 p)
        refine ⟨Function.update g0 p v, ⟨trivial, ?_⟩, ?_⟩
        · intro h
          have := congrFun h p
          simp at this; exact hv this
        · rw [res_eq_iff]; intro q hq
          have : q ≠ p := fun h => hp (h ▸ hq)
          simp [this]
      · exact ⟨g, ⟨trivial, hg⟩, rfl⟩
    have := hsep _ _ key
    have hm : g0 ∈ (Set.univ \ {g0} : Set (∀ p, V p)) := this ▸ trivial
    exact hm.2 rfl
  · intro hC G G' h
    have := h _ hC
    ext g
    constructor
    · intro hg
      obtain ⟨g', hg', he⟩ : res Set.univ g ∈ res Set.univ '' G' := this ▸ ⟨g, hg, rfl⟩
      have : g' = g := funext fun p => (res_eq_iff.1 he) p trivial
      exact this ▸ hg'
    · intro hg
      obtain ⟨g', hg', he⟩ : res Set.univ g ∈ res Set.univ '' G := this.symm ▸ ⟨g, hg, rfl⟩
      have : g' = g := funext fun p => (res_eq_iff.1 he) p trivial
      exact this ▸ hg'

end B3A12.Attachment
