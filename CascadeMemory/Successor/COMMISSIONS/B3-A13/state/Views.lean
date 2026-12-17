import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic
import Cascade.Answer.Field

/-!
# B3-A13 · Organizations as questions: what separation actually needs

Nothing here is adopted.  Provisional Phase A research; imports Mathlib and locked N-r2
(`Cascade.Answer.Field`, Book I's answer field `Field Γ q = q '' Γ`).

A12 treated an organization of a bearer as a *flat subset* `U` of fixed constituents and an
attribution to it as the restriction of complete conditions to `U`.  Its `separates_all_iff` says
that, when every constituent can vary, the organization-level attributions determine every
bearer-level attribution exactly when some organization is the whole bearer.

Here an organization is generalised to a **view**: any map `v i : W → L i` from conditions of the
subject to a local vocabulary.  The organization-level attribution induced by a bearer-level
attribution `G` is then exactly a family of Book I answer fields, `Field G (v i)`.  Flat subsets are
the special case `v U = restriction to U`; whole-relative Boolean readings ("is the subject in the
condition intended for it?") are views that are not restrictions.

## What is proved

* **Separation is isolation** (`separates_iff_isolating`).  Within an admissible class `S`, the
  fields of a family of views determine every attribution `G ⊆ S` exactly when each admissible
  condition is *isolated* by some view: some view's fibre through it contains no other admissible
  condition.  No single view needs to be injective — but on a free product every isolating view
  must read every constituent (`Flat.factors_not_isolating`), and separation needs at least `|S|`
  local values in total (critique `isolating_card`).
* **A12's whole-organization theorem is the coordinate special case**
  (`Flat.isolates_iff_whole`): a restriction to a proper subset never isolates a condition when the
  omitted constituents can vary, and the whole restriction always does.
* **Views factoring through a proper part never isolate** (`Flat.factors_not_isolating`): this is
  the precise content of "local vocabulary cannot see whole-level facts".
* **Intended-condition readings separate everything** (`intended_separate`): the binary questions
  "is the subject in condition `k`?", one per `k`, separate all attributions, although each is
  Boolean and none is injective when there are three or more conditions (`Three.no_view_injective`).
  A whole-relative Boolean reading is whole-level information in non-coordinate form.
* **Laws can make proper parts sufficient** (`Coupled.separates`): when an admitted law couples two
  constituents, the single-constituent organization separates every admitted attribution.
* **Gluing generalises unchanged** (`realizable_iff_canon`): a family of local attributions is the
  family of fields of some admitted attribution iff the greatest admitted candidate realises it.

## What it means

Separation here is a property of *possibility sets*: what proper views miss is a correlation among
the possibilities an attribution holds open, not a fact about a known complete condition.  The
relevant distinction is not "part versus whole" but **which conditions some question can single
out**.  A whole-level organization is one way to single out every condition; a supplied law, or a
reading that refers to an intended condition of the whole, are others.  Each relocates whole-level
content: into a coordinate, into the admissible class, or into the meaning of the reading.

Generalising to bare views loses overlaps, so A12's two-organization gluing fails: two views glue
every compatible pair exactly when their square is a weak pullback (critique `glue_two_iff`), and the
`Coupled` law that makes `{0}` separating destroys gluing for the two singleton organizations
(`coupled_no_glue`).

Scope.  Possibility sets; fixed conditions `W`; no time.  Views are arbitrary functions — their
meaning (what makes a map an *organization* of the bearer rather than any question about it) is
supplied, not derived.
-/

set_option autoImplicit false

namespace B3A13.Views

open Cascade.Answer

variable {W ι : Type} {L : ι → Type}

/-- The organization-level attribution induced by `G`: Book I answer fields of each view. -/
def profile (v : ∀ i, W → L i) (G : Set W) : ∀ i, Set (L i) := fun i => Field G (v i)

/-- The views determine every admissible attribution. -/
def Separates (S : Set W) (v : ∀ i, W → L i) : Prop :=
  ∀ G G' : Set W, G ⊆ S → G' ⊆ S → profile v G = profile v G' → G = G'

/-- Some view singles out `w` among the admissible conditions. -/
def Isolates (S : Set W) (v : ∀ i, W → L i) (w : W) : Prop :=
  ∃ i, ∀ w' ∈ S, v i w' = v i w → w' = w

/-- **Separation is isolation.** -/
theorem separates_iff_isolating (S : Set W) (v : ∀ i, W → L i) :
    Separates S v ↔ ∀ w ∈ S, Isolates S v w := by
  constructor
  · intro hs w hw
    by_contra hni
    simp only [Isolates, not_exists, not_forall] at hni
    have hp : profile v S = profile v (S \ {w}) := by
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
    have key : ∀ G G' : Set W, G ⊆ S → G' ⊆ S → profile v G = profile v G' → G ⊆ G' := by
      intro G G' hG hG' hp x hx
      obtain ⟨i, hiso⟩ := hi x (hG hx)
      have : v i x ∈ Field G' (v i) := by
        have e : Field G (v i) = Field G' (v i) := congrFun hp i
        rw [← e]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      rwa [hiso y (hG' hy) hyx] at hy
    exact Set.Subset.antisymm (key G G' hG hG' hp) (key G' G hG' hG hp.symm)

/-- **Intended-condition readings separate every attribution.** -/
theorem intended_separate [DecidableEq W] (S : Set W) :
    Separates S (fun (k : W) (w : W) => decide (w = k)) := by
  rw [separates_iff_isolating]
  intro w _
  exact ⟨w, fun w' _ h => by simpa using h⟩

/-! ## Gluing for views -/

/-- Admissible attributions realising a family of local attributions. -/
def Realized (S : Set W) (v : ∀ i, W → L i) (e : ∀ i, Set (L i)) (G : Set W) : Prop :=
  G ⊆ S ∧ profile v G = e

/-- The greatest admissible candidate. -/
def canon (S : Set W) (v : ∀ i, W → L i) (e : ∀ i, Set (L i)) : Set W :=
  {w | w ∈ S ∧ ∀ i, v i w ∈ e i}

theorem realized_sub_canon {S : Set W} {v : ∀ i, W → L i} {e : ∀ i, Set (L i)} {G : Set W}
    (h : Realized S v e G) : G ⊆ canon S v e := by
  intro w hw
  refine ⟨h.1 hw, fun i => ?_⟩
  rw [← h.2]; exact ⟨w, hw, rfl⟩

/-- **A family is realisable iff the canonical candidate realises it.** -/
theorem realizable_iff_canon {S : Set W} {v : ∀ i, W → L i} {e : ∀ i, Set (L i)} :
    (∃ G, Realized S v e G) ↔ Realized S v e (canon S v e) := by
  refine ⟨fun ⟨G, hG⟩ => ⟨fun w hw => hw.1, ?_⟩, fun h => ⟨_, h⟩⟩
  funext i
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩; exact hw.2 i
  · have e : Field G (v i) = e i := congrFun hG.2 i
    rw [← e]; exact Set.image_mono (realized_sub_canon hG)

/-! ## Flat organizations: A12's theorem as a special case -/

namespace Flat

variable {P : Type} {V : P → Type}

/-- Restriction to a subset of constituents. -/
def res (U : Set P) (g : ∀ p, V p) : ∀ p : U, V p := fun p => g p

/-- **A restriction isolates a condition (among all conditions) iff it sees every constituent**,
when every constituent can vary. -/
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

/-- **A12's separation theorem, recovered**: flat organizations separate every attribution iff one
of them is the whole bearer. -/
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

/-- **A view that factors through a proper part never isolates**, when the omitted constituents can
vary. -/
theorem factors_not_isolating [∀ p, Nontrivial (V p)] {Lv : Type} (U : Set P) (p : P) (hp : p ∉ U)
    (f : (∀ q : U, V q) → Lv) (g : ∀ q, V q) :
    ¬ ∀ g' : ∀ q, V q, f (res U g') = f (res U g) → g' = g := by
  intro h
  have := (res_isolates_iff U g).mp (fun g' he => h g' (by rw [he])) p
  exact hp this

end Flat

/-! ## Three conditions, three Boolean readings, no injective view -/

namespace Three

/-- "Is the subject in condition `k`?" -/
def intended (k w : Fin 3) : Bool := decide (w = k)

theorem no_view_injective : ∀ k, ¬ Function.Injective (intended k) := by
  intro k hk
  fin_cases k <;> [exact absurd (hk (a₁ := 1) (a₂ := 2) (by decide)) (by decide);
    exact absurd (hk (a₁ := 0) (a₂ := 2) (by decide)) (by decide);
    exact absurd (hk (a₁ := 0) (a₂ := 1) (by decide)) (by decide)]

theorem separates : Separates Set.univ intended := intended_separate Set.univ

end Three

/-! ## A law that makes a proper part sufficient -/

namespace Coupled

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

end Coupled

end B3A13.Views
