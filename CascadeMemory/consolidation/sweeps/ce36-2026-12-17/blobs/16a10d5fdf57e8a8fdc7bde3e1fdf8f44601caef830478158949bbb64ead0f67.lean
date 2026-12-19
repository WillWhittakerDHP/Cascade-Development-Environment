import Organization.Incidence
import Cascade.PriorArt.Harel
import Mathlib.Combinatorics.Hall.Finite

/-!
# Organization.Lift — lifting a typed relation to sets: quantifier lifts and their calculus

A typed relation `R : A → B → Prop` is lifted to independently specified selections `U ⊆ A`,
`V ⊆ B` by four quantifier patterns:

| lift | definition | reading (formal only) |
|---|---|---|
| `Ex R U V`  | `∃ a ∈ U, ∃ b ∈ V, R a b` | some pair related |
| `All R U V` | `∀ a ∈ U, ∀ b ∈ V, R a b` | every pair related |
| `Cov R U V` | `∀ a ∈ U, ∃ b ∈ V, R a b` | every element of `U` reaches `V` |
| `CovR R U V`| `∀ b ∈ V, ∃ a ∈ U, R a b` | every element of `V` is reached from `U` |

## The calculus (all proved)
* **Variance** (`ex_mono`, `all_anti`, `cov_mono`) and **duality**: converse swaps the arguments
  (`ex_conv`, `all_conv`, `covR_iff_cov_conv`); negation exchanges `Ex` and `All` of the
  complement relation (`not_ex_iff`, `not_all_iff`).
* **Distribution.**  `Ex` distributes over unions in each argument (`ex_union_left`,
  `ex_union_right`) and only sub-distributes over intersections (`ex_inter_left`, refuted
  converse `ex_inter_not`).  `All` turns unions into conjunctions (`all_union_left`).  `Cov`
  turns unions on the left into conjunctions (`cov_union_left`) but only sub-distributes over unions
  on the right (`cov_union_right`, refuted converse `cov_union_not`).
* **Images.**  `Ex` is nonempty meeting of an image with the target (`ex_iff_exImg`); `Cov` is
  inclusion in an existential preimage (`cov_iff_subset`).  These are the
  `Incidence.img_gc` adjunction applied to `R`.
* **Vacuity.**  `All` and `Cov` hold on an empty left argument and `Ex` fails there
  (`all_empty_left`, `cov_empty_left`, `not_ex_empty_left`); `All ⇒ Cov ⇒ Ex` only under
  non-emptiness of the appropriate side (`cov_of_all`, `ex_of_cov`), and each premise is needed
  (`Bicover.all_not_cov_empty`).
* **Composition through a declared middle region** (`compVia R S V`).  `Ex` of the composite is
  the *meeting* of the two middle witness sets: `Ex (compVia R S V) U W ↔ (R[U] ∩ V ∩ S⁻¹[W])`
  nonempty (`ex_compVia_iff`).  Two separately true existential lifts through the same region need
  not meet (`UnmetWitnesses.witnesses_do_not_meet`); they do when the region is a single element
  (`ex_compVia_singleton`), or when one side covers the region (`ex_compVia_of_cov`,
  `ex_compVia_of_covR`).  Coverage composes through **the same** region (`cov_compVia`) and not
  through different ones (`UnmetWitnesses.cov_different_regions`); `All` composes only through a nonempty
  region (`all_compVia`, `UnmetWitnesses.all_comp_vacuous`).
* **Region families and closure.**  For a family `𝒱` of regions on one carrier, the whole-level
  relation `onRegions 𝒱 R` (an `Ex` lift between members of `𝒱`) over-approximates: a route between
  points of two regions is a route of regions whenever `𝒱` covers the carrier
  (`tc_lift_of_tc`), and the middle-cover premise is needed (`UnmetWitnesses.lift_needs_middle_cover`).  The
  converse fails (`UnmetWitnesses.region_route_fabricated`: composing whole-level lifts uses incompatible
  witnesses in the intermediate region) and holds when every region is internally connected
  (`tc_of_tc_lift`).  This is *analogous* to `Cascade.Abstraction.zoom_exact` (fibres of a map are
  the partition case; regions here may overlap), but no theorem here specializes one to the other,
  and the quantifier shapes differ: `tc_of_tc_lift` yields a route between *some* members of the
  end regions.
* **A whole-level edge says nothing about member pairs.**  In one well-formed higraph with one
  model and one edge, three member relations give `Ex ∧ ¬ All`, `All` and `¬ Ex` between the
  constituents of its ends (`HarelEdge.edge_says_nothing`): which lift an edge means is a supplied
  reading, not part of Harel's data.
* **Uniqueness and matching.**  Exactly one target (`Func`) is stronger than coverage
  (`func_cov`, `Bicover.cov_not_func`).  The restricted relation being a bijection (`RelBij`) is
  stronger than containing a bijective matching (`relBij_matching`, `Bicover.matching_not_relBij`);
  two-sided coverage does not give a matching (`Bicover.bicover_no_matching`).

## Matchings and coverage through a middle region
* **Matchings compose through the middle region** (`matching_compVia`): a matching of `U` onto `V`
  followed by a matching of `V` onto `W` is a matching of `U` onto `W` through `V`.  A matching
  followed by a coverage covers (`cov_compVia_of_matching`).
* **Neither converse holds.**  A composite can match although no factor does, because the middle
  region is larger (`MatchingComposition.composite_matching_no_factor`); a matching followed by a coverage need not
  be a matching, because two middle witnesses can share a target (`MatchingComposition.matching_cov_not_matching`).
  So whole-level matching is not a compositional invariant of regions unless the middle factors
  are themselves matchings; for the composite itself, `matching_iff_hall` applies to
  `compVia R S V` like any relation.
-/

namespace Organization.Lift
open Organization.Incidence


section General

variable {A : Type} {B : Type} {C : Type}

section Defs
variable (R : A → B → Prop)

def Ex (U : Set A) (V : Set B) : Prop := ∃ a ∈ U, ∃ b ∈ V, R a b
def All (U : Set A) (V : Set B) : Prop := ∀ a ∈ U, ∀ b ∈ V, R a b
def Cov (U : Set A) (V : Set B) : Prop := ∀ a ∈ U, ∃ b ∈ V, R a b
def CovR (U : Set A) (V : Set B) : Prop := ∀ b ∈ V, ∃ a ∈ U, R a b
/-- Exactly one target in `V` for every element of `U`. -/
def Func (U : Set A) (V : Set B) : Prop := ∀ a ∈ U, ∃ b ∈ V, R a b ∧ ∀ b' ∈ V, R a b' → b' = b
/-- The converse relation. -/
def conv : B → A → Prop := fun b a => R a b
/-- The restriction of `R` to `U × V` is the graph of a bijection. -/
def RelBij (U : Set A) (V : Set B) : Prop := Func R U V ∧ Func (conv R) V U
/-- `R` contains a bijective matching of `U` onto `V`. -/
def Matching (U : Set A) (V : Set B) : Prop :=
  ∃ f : U → V, Function.Bijective f ∧ ∀ a, R a.1 (f a).1
end Defs

variable {R : A → B → Prop} {U U' : Set A} {V V' : Set B}

/-! ## Variance and duality -/

theorem ex_mono (hU : U ⊆ U') (hV : V ⊆ V') : Ex R U V → Ex R U' V' :=
  fun ⟨a, ha, b, hb, h⟩ => ⟨a, hU ha, b, hV hb, h⟩

theorem all_anti (hU : U' ⊆ U) (hV : V' ⊆ V) : All R U V → All R U' V' :=
  fun h a ha b hb => h a (hU ha) b (hV hb)

theorem cov_mono (hU : U' ⊆ U) (hV : V ⊆ V') : Cov R U V → Cov R U' V' :=
  fun h a ha => let ⟨b, hb, h⟩ := h a (hU ha); ⟨b, hV hb, h⟩

theorem ex_conv : Ex (conv R) V U ↔ Ex R U V :=
  ⟨fun ⟨b, hb, a, ha, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, h⟩⟩

theorem all_conv : All (conv R) V U ↔ All R U V :=
  ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem covR_iff_cov_conv : CovR R U V ↔ Cov (conv R) V U := Iff.rfl

theorem not_ex_iff : ¬ Ex R U V ↔ All (fun a b => ¬ R a b) U V :=
  ⟨fun h a ha b hb hr => h ⟨a, ha, b, hb, hr⟩, fun h ⟨a, ha, b, hb, hr⟩ => h a ha b hb hr⟩

theorem not_all_iff : ¬ All R U V ↔ Ex (fun a b => ¬ R a b) U V := by
  simp only [All, Ex, not_forall, exists_prop]

/-! ## Distribution -/

theorem ex_union_left : Ex R (U ∪ U') V ↔ Ex R U V ∨ Ex R U' V := by
  constructor
  · rintro ⟨a, ha | ha, b, hb, h⟩
    · exact Or.inl ⟨a, ha, b, hb, h⟩
    · exact Or.inr ⟨a, ha, b, hb, h⟩
  · rintro (h | h)
    · exact ex_mono Set.subset_union_left le_rfl h
    · exact ex_mono Set.subset_union_right le_rfl h

theorem ex_union_right : Ex R U (V ∪ V') ↔ Ex R U V ∨ Ex R U V' := by
  rw [← ex_conv, ex_union_left, ex_conv, ex_conv]

theorem ex_inter_left : Ex R (U ∩ U') V → Ex R U V ∧ Ex R U' V := fun h =>
  ⟨ex_mono Set.inter_subset_left le_rfl h, ex_mono Set.inter_subset_right le_rfl h⟩

theorem all_union_left : All R (U ∪ U') V ↔ All R U V ∧ All R U' V :=
  ⟨fun h => ⟨all_anti Set.subset_union_left le_rfl h, all_anti Set.subset_union_right le_rfl h⟩,
    fun ⟨h, h'⟩ a ha => ha.elim (h a) (h' a)⟩

theorem cov_union_left : Cov R (U ∪ U') V ↔ Cov R U V ∧ Cov R U' V :=
  ⟨fun h => ⟨cov_mono Set.subset_union_left le_rfl h, cov_mono Set.subset_union_right le_rfl h⟩,
    fun ⟨h, h'⟩ a ha => ha.elim (h a) (h' a)⟩

theorem cov_union_right : Cov R U V ∨ Cov R U V' → Cov R U (V ∪ V') := by
  rintro (h | h)
  · exact cov_mono le_rfl Set.subset_union_left h
  · exact cov_mono le_rfl Set.subset_union_right h

/-- `Ex` does not distribute over intersection. -/
theorem ex_inter_not :
    let R : Bool → Unit → Prop := fun _ _ => True
    Ex R {true} {()} ∧ Ex R {false} {()} ∧ ¬ Ex R ({true} ∩ {false}) {()} := by
  refine ⟨⟨true, rfl, (), rfl, trivial⟩, ⟨false, rfl, (), rfl, trivial⟩, ?_⟩
  rintro ⟨a, ⟨h1, h2⟩, -⟩
  have : (true : Bool) = false := (h1 : a = true).symm.trans h2
  exact absurd this (by decide)

/-- Coverage of a union of targets does not split. -/
theorem cov_union_not :
    let R : Bool → Bool → Prop := fun a b => a = b
    Cov R Set.univ ({true} ∪ {false}) ∧ ¬ Cov R Set.univ {true} ∧ ¬ Cov R Set.univ {false} := by
  refine ⟨fun a _ => ⟨a, by cases a <;> simp, rfl⟩, ?_, ?_⟩
  · intro h; obtain ⟨b, hb, h⟩ := h false trivial
    have hb' : b = true := hb
    rw [hb'] at h; exact absurd h (by decide)
  · intro h; obtain ⟨b, hb, h⟩ := h true trivial
    have hb' : b = false := hb
    rw [hb'] at h; exact absurd h (by decide)

/-! ## Images -/

theorem ex_iff_exImg : Ex R U V ↔ (exImg R U ∩ V).Nonempty :=
  ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨b, ⟨a, ha, h⟩, hb⟩, fun ⟨b, ⟨a, ha, h⟩, hb⟩ => ⟨a, ha, b, hb, h⟩⟩

theorem cov_iff_subset : Cov R U V ↔ U ⊆ exImg (conv R) V :=
  ⟨fun h a ha => let ⟨b, hb, h⟩ := h a ha; ⟨b, hb, h⟩, fun h a ha => let ⟨b, hb, h⟩ := h ha; ⟨b, hb, h⟩⟩

/-! ## Vacuity -/

theorem all_empty_left (V : Set B) : All R ∅ V := fun _ h => h.elim
theorem cov_empty_left (V : Set B) : Cov R ∅ V := fun _ h => h.elim
theorem not_ex_empty_left (V : Set B) : ¬ Ex R ∅ V := fun ⟨_, h, _⟩ => h

theorem cov_of_all (hV : V.Nonempty) (h : All R U V) : Cov R U V :=
  fun a ha => let ⟨b, hb⟩ := hV; ⟨b, hb, h a ha b hb⟩

theorem ex_of_cov (hU : U.Nonempty) (h : Cov R U V) : Ex R U V :=
  let ⟨a, ha⟩ := hU; let ⟨b, hb, h⟩ := h a ha; ⟨a, ha, b, hb, h⟩

/-! ## Uniqueness and matching -/

theorem func_cov (h : Func R U V) : Cov R U V := fun a ha => let ⟨b, hb, h, _⟩ := h a ha; ⟨b, hb, h⟩

/-- A relation whose restriction is a bijection contains a bijective matching. -/
theorem relBij_matching (h : RelBij R U V) : Matching R U V := by
  classical
  obtain ⟨hf, hg⟩ := h
  choose f hfV hfR hfu using hf
  choose g hgU hgR hgu using hg
  refine ⟨fun a => ⟨f a.1 a.2, hfV _ _⟩, ⟨?_, ?_⟩, fun a => hfR _ _⟩
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ e
    simp only [Subtype.mk.injEq] at e
    have h1 : a = g (f a ha) (hfV a ha) := hgu _ (hfV a ha) a ha (hfR a ha)
    have h2 : a' = g (f a' ha') (hfV a' ha') := hgu _ (hfV a' ha') a' ha' (hfR a' ha')
    apply Subtype.ext; simp only
    rw [h1, h2]; congr 1
  · rintro ⟨b, hb⟩
    refine ⟨⟨g b hb, hgU b hb⟩, ?_⟩
    apply Subtype.ext; simp only
    exact (hfu _ _ b hb (hgR b hb)).symm

/-! ## Matching: Hall's theorem (prior art, Mathlib's proof)

P. Hall, *On representatives of subsets*, J. London Math. Soc. 10 (1935).  The exact criterion
for an injective matching of a finite carrier is Hall's condition; it is imported from Mathlib
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`), not reproved.  Two-sided coverage is
strictly weaker (`Bicover.bicover_no_matching`, `Bicover.hall_fails`). -/

section Hall
variable [Fintype A] [DecidableEq B] [Fintype B] (R) [∀ a b, Decidable (R a b)]

/-- The neighbourhood of a finite set of sources. -/
def nbhd (s : Finset A) : Finset B := s.biUnion (fun a => Finset.univ.filter (R a))

/-- **Hall's theorem for a relation**: an injective matching of all of `A` inside `R` exists iff
every finite set of sources has at least as many neighbours. -/
theorem matching_iff_hall :
    (∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a)) ↔ ∀ s : Finset A, s.card ≤ (nbhd R s).card := by
  have h := Finset.all_card_le_biUnion_card_iff_existsInjective' (fun a => Finset.univ.filter (R a))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.symm

end Hall

/-! ## Composition through a declared middle region -/

section Comp
variable (R) (S : B → C → Prop)

/-- Relational composition. -/
def comp (a : A) (c : C) : Prop := ∃ b, R a b ∧ S b c

/-- Composition through the middle region `V`. -/
def compVia (V : Set B) (a : A) (c : C) : Prop := ∃ b ∈ V, R a b ∧ S b c

variable {R S}

/-- **The meeting theorem**: an existential lift of a composite through `V` is the nonempty
intersection of the forward witnesses of `U`, the region, and the backward witnesses of `W`. -/
theorem ex_compVia_iff {W : Set C} :
    Ex (compVia R S V) U W ↔ (exImg R U ∩ V ∩ exImg (conv S) W).Nonempty := by
  constructor
  · rintro ⟨a, ha, c, hc, b, hb, hr, hs⟩; exact ⟨b, ⟨⟨a, ha, hr⟩, hb⟩, c, hc, hs⟩
  · rintro ⟨b, ⟨⟨a, ha, hr⟩, hb⟩, c, hc, hs⟩; exact ⟨a, ha, c, hc, b, hb, hr, hs⟩

theorem ex_compVia_of_cov {W : Set C} (h₁ : Ex R U V) (h₂ : Cov S V W) :
    Ex (compVia R S V) U W := by
  obtain ⟨a, ha, b, hb, hr⟩ := h₁; obtain ⟨c, hc, hs⟩ := h₂ b hb
  exact ⟨a, ha, c, hc, b, hb, hr, hs⟩

theorem ex_compVia_of_covR {W : Set C} (h₁ : CovR R U V) (h₂ : Ex S V W) :
    Ex (compVia R S V) U W := by
  obtain ⟨b, hb, c, hc, hs⟩ := h₂; obtain ⟨a, ha, hr⟩ := h₁ b hb
  exact ⟨a, ha, c, hc, b, hb, hr, hs⟩

/-- Through a one-element region the two lifts always meet. -/
theorem ex_compVia_singleton {W : Set C} {b : B} :
    Ex (compVia R S {b}) U W ↔ Ex R U {b} ∧ Ex S {b} W := by
  constructor
  · rintro ⟨a, ha, c, hc, b', hb', hr, hs⟩
    rw [Set.mem_singleton_iff] at hb'; subst hb'
    exact ⟨⟨a, ha, _, rfl, hr⟩, ⟨_, rfl, c, hc, hs⟩⟩
  · rintro ⟨⟨a, ha, b₁, hb₁, hr⟩, ⟨b₂, hb₂, c, hc, hs⟩⟩
    rw [Set.mem_singleton_iff] at hb₁ hb₂; subst hb₁; subst hb₂
    exact ⟨a, ha, c, hc, _, rfl, hr, hs⟩

theorem cov_compVia {W : Set C} (h₁ : Cov R U V) (h₂ : Cov S V W) : Cov (compVia R S V) U W := by
  intro a ha; obtain ⟨b, hb, hr⟩ := h₁ a ha; obtain ⟨c, hc, hs⟩ := h₂ b hb
  exact ⟨c, hc, b, hb, hr, hs⟩

theorem all_compVia {W : Set C} (h₁ : All R U V) (h₂ : All S V W) (hV : V.Nonempty) :
    All (compVia R S V) U W := by
  intro a ha c hc; obtain ⟨b, hb⟩ := hV; exact ⟨b, hb, h₁ a ha b hb, h₂ b hb c hc⟩

theorem compVia_le_comp {V : Set B} {a : A} {c : C} : compVia R S V a c → comp R S a c :=
  fun ⟨b, _, hr, hs⟩ => ⟨b, hr, hs⟩

end Comp

/-! ## Region families on one carrier, and closure -/

section Regions
variable {X : Type} (𝒱 : Set (Set X)) (R : X → X → Prop)

/-- The whole-level relation between regions of `𝒱`: an existential lift. -/
def onRegions (U V : Set X) : Prop := U ∈ 𝒱 ∧ V ∈ 𝒱 ∧ Ex R U V

/-- `𝒱` covers the carrier. -/
def CoversX : Prop := ∀ x, ∃ V ∈ 𝒱, x ∈ V

/-- Every region is internally connected by `R`-routes (in both directions). -/
def Connected : Prop := ∀ V ∈ 𝒱, ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen R x y

variable {𝒱 R}

/-- **Over-approximation**: if the regions cover the carrier, every point route between two
regions is a route of regions. -/
theorem tc_lift_of_tc (hcov : CoversX 𝒱) {U W : Set X} (hU : U ∈ 𝒱) (hW : W ∈ 𝒱)
    (h : Ex (fun a c => Relation.TransGen R a c) U W) :
    Relation.TransGen (onRegions 𝒱 R) U W := by
  obtain ⟨a, ha, c, hc, hac⟩ := h
  suffices key : ∀ c, Relation.TransGen R a c → ∀ W, W ∈ 𝒱 → c ∈ W →
      Relation.TransGen (onRegions 𝒱 R) U W from key c hac W hW hc
  intro c hac
  induction hac with
  | single hr => intro W hW hc; exact .single ⟨hU, hW, a, ha, _, hc, hr⟩
  | @tail b c' _ hr ih =>
    intro W hW hc
    obtain ⟨V, hV, hbV⟩ := hcov b
    exact .tail (ih V hV hbV) ⟨hV, hW, b, hbV, c', hc, hr⟩

/-- **Exactness under internal connectivity**: a route of regions lifts to a point route when every
region is internally connected. -/
theorem tc_of_tc_lift (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    ∃ a ∈ U, ∃ c ∈ W, Relation.TransGen R a c := by
  induction h with
  | single h => obtain ⟨-, -, a, ha, c, hc, hr⟩ := h; exact ⟨a, ha, c, hc, .single hr⟩
  | @tail V W' hUV hVW ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := ih
    obtain ⟨hV, -, b', hb', c, hc, hr⟩ := hVW
    exact ⟨a, ha, c, hc, Relation.TransGen.trans_left hab
      ((hconn V hV b hb b' hb').tail hr)⟩

end Regions

end General

/-! ## Matchings through a middle region -/

section MatchComp
variable {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

/-- **Matchings compose through the middle region.** -/
theorem matching_compVia (h₁ : Matching R U V) (h₂ : Matching S V W) :
    Matching (compVia R S V) U W := by
  obtain ⟨f, hf, hR⟩ := h₁
  obtain ⟨g, hg, hS⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun a => ⟨(f a).1, (f a).2, hR a, hS (f a)⟩⟩

/-- A matching followed by a coverage covers. -/
theorem cov_compVia_of_matching (h₁ : Matching R U V) (h₂ : Cov S V W) :
    Cov (compVia R S V) U W := by
  obtain ⟨f, -, hR⟩ := h₁
  intro a ha
  obtain ⟨c, hc, hs⟩ := h₂ _ (f ⟨a, ha⟩).2
  exact ⟨c, hc, _, (f ⟨a, ha⟩).2, hR ⟨a, ha⟩, hs⟩

end MatchComp

/-! ## Separating examples -/

/-! **Witnesses that do not meet** in the intermediate whole. -/
namespace UnmetWitnesses
/-- Points: `0 = a`, `1 = b₁`, `2 = b₂`, `3 = c`.  `R`: `a → b₁`; `S`: `b₂ → c`. -/
def R : Fin 4 → Fin 4 → Prop := fun x y => x = 0 ∧ y = 1
def S : Fin 4 → Fin 4 → Prop := fun x y => x = 2 ∧ y = 3
def U : Set (Fin 4) := {0}
def V : Set (Fin 4) := {1, 2}
def W : Set (Fin 4) := {3}

theorem witnesses_do_not_meet : Ex R U V ∧ Ex S V W ∧ ¬ Ex (comp R S) U W := by
  refine ⟨⟨0, rfl, 1, by simp [V], rfl, rfl⟩, ⟨2, by simp [V], 3, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨a, ha, c, hc, b, ⟨-, rfl⟩, ⟨h, -⟩⟩; exact absurd h (by decide)

-- REUSE whole-goal probe: Organization.Lift.UnmetWitnesses.same_witness_control
set_option maxHeartbeats 80000 in
#time example :
    let S' : Fin 4 → Fin 4 → Prop := fun x y => x = 1 ∧ y = 3
    Ex R U V ∧ Ex S' V W ∧ Ex (compVia R S' V) U W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Lift.UnmetWitnesses.same_witness_control
/-- The same-witness control: when the two lifts pass through one element, they compose. -/
theorem same_witness_control :
    let S' : Fin 4 → Fin 4 → Prop := fun x y => x = 1 ∧ y = 3
    Ex R U V ∧ Ex S' V W ∧ Ex (compVia R S' V) U W :=
  ⟨⟨0, rfl, 1, by simp [V], rfl, rfl⟩, ⟨1, by simp [V], 3, rfl, rfl, rfl⟩,
    ⟨0, rfl, 3, rfl, 1, by simp [V], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- Coverage through **different** regions does not compose. -/
theorem cov_different_regions : Cov R U {1} ∧ Cov S {2} W ∧ ¬ Cov (comp R S) U W := by
  refine ⟨fun a ha => ⟨1, rfl, by rw [ha]; exact ⟨rfl, rfl⟩⟩, fun b hb => ⟨3, rfl, by
    rw [hb]; exact ⟨rfl, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨c, -, b, ⟨-, rfl⟩, ⟨h, -⟩⟩ := h 0 rfl; exact absurd h (by decide)

/-- `All` through an empty region is vacuous on both sides but not composed. -/
theorem all_comp_vacuous :
    All R U ∅ ∧ All S ∅ W ∧ ¬ All (comp R S) U W :=
  ⟨all_anti le_rfl le_rfl (fun _ _ _ h => h.elim), all_empty_left W, fun h => by
    obtain ⟨b, ⟨-, rfl⟩, ⟨h, -⟩⟩ := h 0 rfl 3 rfl; exact absurd h (by decide)⟩

/-- The regions `U`, `V`, `W` as a family; `R ∪ S` as the point relation. -/
def RS : Fin 4 → Fin 4 → Prop := fun x y => R x y ∨ S x y
def fam : Set (Set (Fin 4)) := {U, V, W}

/-- **Composing whole-level lifts fabricates a route**: `U → V → W` at region level, while no
point of `U` reaches a point of `W`. -/
theorem region_route_fabricated :
    Relation.TransGen (onRegions fam RS) U W ∧
      ¬ Ex (fun a c => Relation.TransGen RS a c) U W := by
  have hU : U ∈ fam := Set.mem_insert U _
  have hV : V ∈ fam := Set.mem_insert_of_mem _ (Set.mem_insert V _)
  have hW : W ∈ fam := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  refine ⟨Relation.TransGen.tail (b := V)
    (.single ⟨hU, hV, 0, rfl, 1, by simp [V], Or.inl ⟨rfl, rfl⟩⟩)
    ⟨hV, hW, 2, by simp [V], 3, rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨a, ha, c, hc, h⟩
  have ha' : a = 0 := ha
  have hc' : c = 3 := hc
  subst ha'; subst hc'
  -- every `RS`-route from `0` ends at `1`
  have key : ∀ y, Relation.TransGen RS 0 y → y = 1 := by
    intro y hy
    induction hy with
    | single h => rcases h with ⟨-, h⟩ | ⟨h, -⟩
                  · exact h
                  · exact absurd h (by decide)
    | tail _ h ih =>
      subst ih
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  exact absurd (key 3 h) (by decide)

/-- The region `V` is not internally connected, which is what `tc_of_tc_lift` needs. -/
theorem V_not_connected : ¬ Connected fam RS := by
  intro h
  have := h V (by simp [fam]) 2 (by simp [V]) 1 (by simp [V])
  -- every `RS`-route from `2` ends at `3`
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 this with h | h
  · exact absurd h (by decide)
  · have key : ∀ y, Relation.TransGen RS 2 y → y = 3 := by
      intro y hy
      induction hy with
      | single h => rcases h with ⟨h, -⟩ | ⟨-, h⟩
                    · exact absurd h (by decide)
                    · exact h
      | tail _ h ih =>
        subst ih
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
    exact absurd (key 1 h) (by decide)

/-- A route through the point `1`, which lies in no region of `{U, W}`. -/
def Rm : Fin 4 → Fin 4 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 3)

-- REUSE whole-goal probe: Organization.Lift.UnmetWitnesses.lift_needs_middle_cover
set_option maxHeartbeats 80000 in
#time example :
    Ex (fun a c => Relation.TransGen Rm a c) U W ∧
      ¬ Relation.TransGen (onRegions {U, W} Rm) U W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Lift.UnmetWitnesses.lift_needs_middle_cover
/-- **The middle-cover premise of `tc_lift_of_tc` is needed**: the point route `0 → 1 → 3` passes
through `1`, which lies in no region of `{U, W}`. -/
theorem lift_needs_middle_cover :
    Ex (fun a c => Relation.TransGen Rm a c) U W ∧
      ¬ Relation.TransGen (onRegions {U, W} Rm) U W := by
  refine ⟨⟨0, rfl, 3, rfl, .tail (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
  have key : ∀ X Y, onRegions {U, W} Rm X Y → False := by
    rintro X Y ⟨hX, hY, a, ha, c, hc, hr⟩
    have hX' : X = U ∨ X = W := hX
    have hY' : Y = U ∨ Y = W := hY
    rcases hX' with rfl | rfl <;> rcases hY' with rfl | rfl <;>
    · simp only [U, W, Set.mem_singleton_iff] at ha hc
      subst ha; subst hc
      simp [Rm] at hr
  intro h
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
  exact key _ _ hc

end UnmetWitnesses

/-! **Two-sided coverage without a matching**; uniqueness, bijection and matching. -/
namespace Bicover
/-- `a₀, a₁ → b₀` only; `a₂ → b₁, b₂`. -/
def R : Fin 3 → Fin 3 → Prop := fun a b => (a ≠ 2 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 0)

theorem bicover_no_matching :
    Cov R Set.univ Set.univ ∧ CovR R Set.univ Set.univ ∧ ¬ Matching R Set.univ Set.univ ∧
      ¬ All R Set.univ Set.univ := by
  refine ⟨fun a _ => ?_, fun b _ => ?_, ?_, fun h => ?_⟩
  · by_cases h : a = 2
    · exact ⟨1, trivial, Or.inr ⟨h, by decide⟩⟩
    · exact ⟨0, trivial, Or.inl ⟨h, rfl⟩⟩
  · by_cases h : b = 0
    · exact ⟨0, trivial, Or.inl ⟨by decide, h⟩⟩
    · exact ⟨2, trivial, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨f, hf, hR⟩
    have h0 : (f ⟨0, trivial⟩).1 = 0 := by
      rcases hR ⟨0, trivial⟩ with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    have h1 : (f ⟨1, trivial⟩).1 = 0 := by
      rcases hR ⟨1, trivial⟩ with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    have := hf.1 (Subtype.ext (h0.trans h1.symm))
    exact absurd (congrArg Subtype.val this) (by decide)
  · rcases h 0 trivial 1 trivial with ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- Coverage is not uniqueness. -/
theorem cov_not_func : Cov R Set.univ Set.univ ∧ ¬ Func R Set.univ Set.univ := by
  refine ⟨bicover_no_matching.1, fun h => ?_⟩
  obtain ⟨b, -, -, hu⟩ := h 2 trivial
  have e1 := hu 1 trivial (Or.inr ⟨rfl, by decide⟩)
  have e2 := hu 2 trivial (Or.inr ⟨rfl, by decide⟩)
  exact absurd (e1.trans e2.symm) (by decide)

-- REUSE whole-goal probe: Organization.Lift.Bicover.matching_not_relBij
set_option maxHeartbeats 80000 in
#time example :
    Matching (fun _ _ : Bool => True) Set.univ Set.univ ∧
      ¬ RelBij (fun _ _ : Bool => True) Set.univ Set.univ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Lift.Bicover.matching_not_relBij
/-- Containing a matching is not being a bijection: the complete relation on `Bool`. -/
theorem matching_not_relBij :
    Matching (fun _ _ : Bool => True) Set.univ Set.univ ∧
      ¬ RelBij (fun _ _ : Bool => True) Set.univ Set.univ := by
  refine ⟨⟨fun a => ⟨a.1, trivial⟩, ⟨fun a a' e => Subtype.ext (congrArg Subtype.val e),
    fun b => ⟨⟨b.1, trivial⟩, rfl⟩⟩, fun _ => trivial⟩, fun ⟨h, _⟩ => ?_⟩
  obtain ⟨b, -, -, hu⟩ := h true trivial
  have e1 := hu true trivial trivial
  have e2 := hu false trivial trivial
  exact absurd (e1.trans e2.symm) (by decide)

instance : DecidableRel R := fun a b => by unfold R; infer_instance

/-- **Hall's condition fails** at `{a₀, a₁}`, whose only neighbour is `b₀`. -/
theorem hall_fails : ¬ ∀ s : Finset (Fin 3), s.card ≤ (nbhd R s).card := fun h =>
  absurd (h {0, 1}) (by decide)

/-- The same conclusion as `bicover_no_matching`, now for injective maps, through Hall. -/
theorem no_injective_matching : ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ a, R a (f a) :=
  fun h => hall_fails ((matching_iff_hall R).1 h)

/-- Each non-emptiness premise in `All ⇒ Cov ⇒ Ex` is needed. -/
theorem all_not_cov_empty :
    All R Set.univ ∅ ∧ ¬ Cov R Set.univ ∅ ∧ Cov R ∅ Set.univ ∧ ¬ Ex R ∅ Set.univ :=
  ⟨fun _ _ _ h => h.elim, fun h => let ⟨_, h, _⟩ := h 0 trivial; h, cov_empty_left _,
    not_ex_empty_left _⟩

end Bicover

/-! **Converse is not symmetry**; a direct step can coexist with a longer route. -/
namespace ConverseRoute
def R : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

theorem converse_not_symmetric : conv R 1 0 ∧ ¬ R 1 0 := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

/-- `0 → 1` directly and through `2`: "one step" is a property of the step relation, not of the
pair, and becomes "mediated" as soon as the register contains `2`. -/
theorem direct_and_mediated :
    R 0 1 ∧ (∃ m, R 0 m ∧ R m 1) ∧ ¬ R 1 0 ∧ ¬ Relation.TransGen R 1 0 := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
    converse_not_symmetric.2, fun h => ?_⟩
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
  rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
end ConverseRoute

/-! **The converses of matching composition fail.** -/
namespace MatchingComposition

/-- **A composite matching without a factor matching**: one point matched to one point through a
two-point middle region; no matching of one point onto two exists. -/
theorem composite_matching_no_factor :
    Matching (compVia (fun (_ : Unit) (_ : Bool) => True) (fun (_ : Bool) (_ : Unit) => True)
        Set.univ) (Set.univ : Set Unit) (Set.univ : Set Unit) ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) (Set.univ : Set Unit) (Set.univ : Set Bool) := by
  refine ⟨⟨id, Function.bijective_id, fun _ => ⟨true, trivial, trivial, trivial⟩⟩, ?_⟩
  rintro ⟨f, hf, -⟩
  obtain ⟨x, hx⟩ := hf.2 ⟨true, trivial⟩
  obtain ⟨y, hy⟩ := hf.2 ⟨false, trivial⟩
  have hxy : x = y := Subtype.ext (Subsingleton.elim _ _)
  rw [hxy, hy] at hx
  exact absurd (congrArg Subtype.val hx) (by decide)

/-- **A matching followed by a coverage need not be a matching**: both middle witnesses go to the
same target. -/
theorem matching_cov_not_matching :
    Matching (fun (a b : Bool) => a = b) Set.univ Set.univ ∧
      Cov (fun (_ c : Bool) => c = false) Set.univ Set.univ ∧
      ¬ Matching (compVia (fun (a b : Bool) => a = b) (fun (_ c : Bool) => c = false) Set.univ)
        Set.univ Set.univ := by
  refine ⟨⟨fun a => ⟨a.1, trivial⟩, ⟨fun x y h => Subtype.ext (congrArg Subtype.val h),
      fun b => ⟨⟨b.1, trivial⟩, rfl⟩⟩, fun _ => rfl⟩, fun _ _ => ⟨false, trivial, rfl⟩, ?_⟩
  rintro ⟨f, hf, hc⟩
  obtain ⟨x, hx⟩ := hf.2 ⟨true, trivial⟩
  obtain ⟨_, _, _, hs⟩ := hc x
  rw [hx] at hs
  exact absurd hs (by decide)

end MatchingComposition

/-! **A whole-level edge says nothing about member pairs** (Harel's higraphs). -/
namespace HarelEdge
open Cascade.PriorArt.Harel
/-- Two atomic blobs and one edge `false → true`. -/
def G : Higraph Bool where
  σ _ := ∅
  π _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  E := {(false, true)}

theorem isAtom (b : Bool) : b ∈ atoms G := rfl

theorem rtg_self {x y : Bool} (h : Relation.ReflTransGen (child G) x y) : y = x := by
  induction h with
  | refl => rfl
  | tail _ h _ => exact False.elim h

theorem no_tc {x y : Bool} (h : Relation.TransGen (child G) x y) : False := by
  induction h with
  | single h => exact False.elim h
  | tail _ h _ => exact False.elim h

theorem cycleFree : CycleFree G := by
  intro x hx
  rw [mem_sigmaPlus_iff] at hx
  exact no_tc hx

theorem reflexiveOD : ReflexiveOrthogonalDisjoint G := fun _ _ _ hy => False.elim hy

/-- A genuine Harel model: blob `false` means `{0, 1}`, blob `true` means `{2, 3}`. -/
def M : Model G (Fin 4) where
  μ a := if a.1 then {2, 3} else {0, 1}
  disjoint a b hab := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [Bool.false_eq_true, if_false, if_true]
      rw [Set.disjoint_left]; intro d h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
    · simp only [Bool.false_eq_true, if_false, if_true]
      rw [Set.disjoint_left]; intro d h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
    · exact absurd rfl hab

/-- Constituents of a blob, through Harel's own meaning (`SetMeans`). -/
def Cst (b : Bool) : Set (Fin 4) := {d | SetMeans G M b (.atom d)}

theorem mem_cst (b : Bool) (d : Fin 4) : d ∈ Cst b ↔ d ∈ M.μ ⟨b, isAtom b⟩ := by
  show SetMeans G M b (.atom d) ↔ _
  rw [setMeans_atom_iff_of_unpartitioned G M (fun y _ ⟨_, _, h⟩ => h trivial)]
  constructor
  · rintro ⟨⟨a, ha⟩, hr, hd⟩
    have := rtg_self hr; subst this; exact hd
  · intro hd; exact ⟨⟨b, isAtom b⟩, Relation.ReflTransGen.refl, hd⟩

theorem cst_false : Cst false = {0, 1} := by
  ext d; rw [mem_cst]; simp [M]
theorem cst_true : Cst true = {2, 3} := by
  ext d; rw [mem_cst]; simp [M]

/-- Three member relations. -/
def R₁ : Fin 4 → Fin 4 → Prop := fun x y => x = 0 ∧ y = 2
def R₂ : Fin 4 → Fin 4 → Prop := fun _ _ => True
def R₃ : Fin 4 → Fin 4 → Prop := fun _ _ => False

/-- **The edge says nothing about member pairs.**  One well-formed higraph (cycle-free, reflexive
orthogonal disjointness), one model, the edge `false → true` present, constituents of two elements
each read through `SetMeans` — and the three member relations give `Ex ∧ ¬ All`, `All`, and
`¬ Ex`.  The member relation is not part of the Harel data; nothing in `G` or `M` selects a lift. -/
theorem edge_says_nothing :
    CycleFree G ∧ ReflexiveOrthogonalDisjoint G ∧ (false, true) ∈ G.E ∧
      Disjoint (Cst false) (Cst true) ∧
      (Ex R₁ (Cst false) (Cst true) ∧ ¬ All R₁ (Cst false) (Cst true)) ∧
      All R₂ (Cst false) (Cst true) ∧ ¬ Ex R₃ (Cst false) (Cst true) := by
  rw [cst_false, cst_true]
  refine ⟨cycleFree, reflexiveOD, Set.mem_singleton _, ?_, ⟨⟨0, by simp, 2, by simp, rfl, rfl⟩, ?_⟩,
    fun _ _ _ _ => trivial, fun ⟨_, _, _, _, h⟩ => h⟩
  · rw [Set.disjoint_left]; intro d h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
  · intro h
    have := h 1 (by simp) 2 (by simp)
    exact absurd this.1 (by decide)
end HarelEdge

end Organization.Lift
