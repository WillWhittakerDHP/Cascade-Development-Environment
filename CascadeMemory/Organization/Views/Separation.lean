import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic
import Cascade.Answer.Field
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Agreement.Rejoining.Reconstruction

open Cascade.Form.Glue.Windows.JoinDependency (res)

/-!
# When views of a subject determine every attribution

A **view** is a map `v i : W → L i` from the conditions of a subject to a local vocabulary.  An attribution is a set
`G` of conditions, and the views turn it into the family `E v G` of its images, the answer fields `Field G (v i)`.
Restriction to a subset of constituents is a view (`Form.Glue.Attachment`); a Boolean question about the whole
condition is one that need not be a restriction.

* `separates_iff_isolating`: within an admissible class `S`, the views determine every attribution `G ⊆ S` iff each
  condition in `S` is isolated by some view, that is, shares its value with no other condition in `S`.
* `Examples.Flat.isolates_iff_whole`: when every constituent can vary, restrictions determine every attribution iff one
  of them is to all constituents; `Examples.Flat.factors_not_isolating`: a view that factors through a restriction
  omitting a constituent isolates no condition.
* `intended_separate`: the questions "is the subject in condition `k`?", one for each `k`, determine every attribution.
  With three conditions or more none of them is injective (`intended_not_injective`).
* `separates_of_factor`: if views that separate within `S'` factor on `S ⊆ S'` through views `w`, then `w` separate
  within `S`.
* `Examples.Coupled.separates`: under a law that makes two constituents agree, the restriction to one of them
  determines every admitted attribution.
* `separates_card`: finitely many views that separate within a finite `S` have at least `|S|` local values in all.
  Boolean views are at least `|S|` in number once `S` has three elements (`bool_separates_card`), while one is enough
  for two (`bool_two_points_one_view`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Cascade.Answer
open Agreement.Rejoining.Reconstruction (E)

variable {W ι : Type} {L : ι → Type}

/-- The views determine every admissible attribution. An attribution is a set of possible conditions. -/
def Separates (S : Set W) (v : ∀ i, W → L i) : Prop :=
  ∀ G G' : Set W, G ⊆ S → G' ⊆ S → E v G = E v G' → G = G'

/-- Some view singles out `w` among the admissible conditions. -/
def Isolates (S : Set W) (v : ∀ i, W → L i) (w : W) : Prop :=
  ∃ i, ∀ w' ∈ S, v i w' = v i w → w' = w

theorem separates_iff_isolating (S : Set W) (v : ∀ i, W → L i) :
    Separates S v ↔ ∀ w ∈ S, Isolates S v w := by
  constructor
  · intro hs w hw
    by_contra hni
    simp only [Isolates, not_exists, not_forall] at hni
    have hp : E v S = E v (S \ {w}) := by
      funext i
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxw : x = w
        · subst hxw
          obtain ⟨w', hw', he, hne⟩ := hni i
          exact ⟨w', ⟨hw', hne⟩, he⟩
        · exact ⟨x, ⟨hx, hxw⟩, rfl⟩
      · exact Set.image_mono Set.sdiff_subset
    have := hs S (S \ {w}) le_rfl Set.sdiff_subset hp
    have hmem : w ∈ S \ {w} := this ▸ hw
    exact hmem.2 rfl
  · intro hi G G' hG hG' hp
    have key : ∀ G G' : Set W, G ⊆ S → G' ⊆ S → E v G = E v G' → G ⊆ G' := by
      intro G G' hG hG' hp x hx
      obtain ⟨i, hiso⟩ := hi x (hG hx)
      have : v i x ∈ Field G' (v i) := by
        have e : Field G (v i) = Field G' (v i) := congrFun hp i
        rw [← e]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      rwa [hiso y (hG' hy) hyx] at hy
    exact Set.Subset.antisymm (key G G' hG hG' hp) (key G' G hG' hG hp.symm)

theorem separates_of_factor {κ : Type} {M : κ → Type} {S S' : Set W} (hS : S ⊆ S') {v : ∀ i, W → L i}
    {w : ∀ k, W → M k} (σ : ι → κ) (f : ∀ i, M (σ i) → L i) (hf : ∀ i, ∀ x ∈ S, v i x = f i (w (σ i) x))
    (h : Separates S' v) : Separates S w := by
  rw [separates_iff_isolating] at h ⊢
  intro x hx
  obtain ⟨i, hi⟩ := h x (hS hx)
  exact ⟨σ i, fun y hy e => hi y (hS hy) (by rw [hf i y hy, hf i x hx, e])⟩

theorem intended_separate [DecidableEq W] (S : Set W) :
    Separates S (fun (k : W) (w : W) => decide (w = k)) := by
  rw [separates_iff_isolating]
  intro w _
  exact ⟨w, fun w' _ h => by simpa using h⟩

/-! ## Flat organizations: separation needs the whole bearer -/

namespace Examples.Flat

variable {P : Type} {V : P → Type}

theorem res_isolates_iff [∀ p, Nontrivial (V p)] (U : Set P) (g : ∀ p, V p) :
    (∀ g' : ∀ p, V p, res U g' = res U g → g' = g) ↔ ∀ p, p ∈ U := by
  classical
  constructor
  · intro h p
    by_contra hp
    obtain ⟨x, hx⟩ := exists_ne (g p)
    have := h (Function.update g p x) (by
      funext q; simp only [res]; rw [Function.update_of_ne]; rintro rfl; exact hp q.2)
    have := congrFun this p
    simp at this
    exact hx this
  · intro hU g' he
    funext p
    exact congrFun he ⟨p, hU p⟩

theorem isolates_iff_whole [∀ p, Nontrivial (V p)] [Nonempty (∀ p, V p)] (C : Set (Set P)) :
    Separates Set.univ (fun (U : C) (g : ∀ p, V p) => res (V := V) U.1 g) ↔ ∃ U ∈ C, ∀ p, p ∈ U := by
  rw [separates_iff_isolating]
  constructor
  · intro h
    obtain ⟨g⟩ := ‹Nonempty (∀ p, V p)›
    obtain ⟨U, hU⟩ := h g trivial
    exact ⟨U.1, U.2, (res_isolates_iff U.1 g).mp fun g' he => hU g' trivial he⟩
  · rintro ⟨U, hUC, hU⟩ g _
    exact ⟨⟨U, hUC⟩, fun g' _ he => (res_isolates_iff U g).mpr hU g' he⟩

theorem factors_not_isolating [∀ p, Nontrivial (V p)] {Lv : Type} (U : Set P) (p : P) (hp : p ∉ U)
    (f : (∀ q : U, V q) → Lv) (g : ∀ q, V q) :
    ¬ ∀ g' : ∀ q, V q, f (res U g') = f (res U g) → g' = g := by
  intro h
  have := (res_isolates_iff U g).mp (fun g' he => h g' (by rw [he])) p
  exact hp this

end Examples.Flat

/-! ## A law that makes a proper part sufficient -/

namespace Examples.Coupled

/-- Two Boolean constituents coupled by a law: they always agree. -/
def S : Set (Fin 2 → Bool) := {g | g 0 = g 1}

/-- The single organization `{0}`. -/
def v (_ : Unit) (g : Fin 2 → Bool) : Bool := g 0

theorem separates : Separates S v := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨(), fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · exact he
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 1 = g 1
    rw [← hg, ← hg']; exact he

end Examples.Coupled

/-! ## How many views it takes -/

section Card

theorem isolating_injects (S : Set W) (v : ∀ i, W → L i) (h : ∀ w ∈ S, Isolates S v w) :
    ∃ f : S → Σ i, L i, Function.Injective f := by
  choose c hc using h
  refine ⟨fun w => ⟨c w.1 w.2, v (c w.1 w.2) w.1⟩, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  obtain ⟨hi, hv⟩ := Sigma.mk.inj_iff.mp hxy
  simp only at hi hv
  have e : v (c y hy) x = v (c y hy) y := by
    have := hv; revert this; rw [hi]; intro e; exact eq_of_heq e
  exact Subtype.ext (hc y hy x hx e)

theorem separates_card [Finite ι] [∀ i, Finite (L i)] (S : Set W)
    (v : ∀ i, W → L i) (h : Separates S v) : S.ncard ≤ Nat.card (Σ i, L i) := by
  obtain ⟨f, hf⟩ := isolating_injects S v ((separates_iff_isolating S v).mp h)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

theorem intended_not_injective {W : Type} [DecidableEq W] (a b c : W) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : W) : ¬ Function.Injective (fun w : W => decide (w = k)) := by
  intro hk
  by_cases ha : a = k
  · subst ha
    exact hbc (hk (by simp [Ne.symm hab, Ne.symm hac]))
  · by_cases hb : b = k
    · subst hb
      exact hac (hk (by simp [hab, Ne.symm hbc]))
    · exact hab (hk (by simp [ha, hb]))

theorem bool_isolates_unique {W ι : Type} (S : Set W) (v : ι → W → Bool) (h3 : 2 < S.ncard)
    (i : ι) (x y : W) (hx : x ∈ S) (hy : y ∈ S)
    (hix : ∀ w' ∈ S, v i w' = v i x → w' = x) (hiy : ∀ w' ∈ S, v i w' = v i y → w' = y) :
    x = y := by
  by_contra hxy
  have hvxy : v i x ≠ v i y := fun e => hxy (hiy x hx e)
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {x, y} := fun z hz => by
      by_cases e : z = x
      · exact Or.inl e
      · exact Or.inr (hno z hz e)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({x, y} : Set W).ncard ≤ 2 := by
      have := Set.ncard_insert_le x ({y} : Set W)
      rw [Set.ncard_singleton] at this
      exact this
    omega
  rcases Bool.eq_false_or_eq_true (v i z) with hz1 | hz1 <;>
  rcases Bool.eq_false_or_eq_true (v i x) with hx1 | hx1 <;>
  rcases Bool.eq_false_or_eq_true (v i y) with hy1 | hy1 <;>
  first
  | exact hvxy (hx1.trans hy1.symm)
  | exact hzx (hix z hz (hz1.trans hx1.symm))
  | exact hzy (hiy z hz (hz1.trans hy1.symm))

theorem bool_separates_card {W ι : Type} [Finite ι] (S : Set W) (v : ι → W → Bool)
    (h3 : 2 < S.ncard) (h : Separates S (L := fun _ => Bool) v) : S.ncard ≤ Nat.card ι := by
  have hiso := (separates_iff_isolating (L := fun _ => Bool) S v).mp h
  choose c hc using hiso
  have hinj : Function.Injective (fun w : S => c w.1 w.2) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    simp only at e
    have hy' := hc y hy
    rw [← e] at hy'
    exact Subtype.ext (bool_isolates_unique S v h3 (c x hx) x y hx hy (hc x hx) hy')
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

theorem bool_two_points_one_view :
    Separates (Set.univ : Set Bool) (L := fun _ => Bool) (fun (_ : Unit) (b : Bool) => b) ∧
      (Set.univ : Set Bool).ncard = 2 ∧ Nat.card Unit = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [separates_iff_isolating]
  intro w _
  exact ⟨(), fun w' _ h => h⟩

end Card

end Cascade.Organization.Views
