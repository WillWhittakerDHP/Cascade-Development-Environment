import BookIII.Procedures.Evaluator
import Cascade.Agreement

/-!
# Cascade.Port.G20 — value, origin with value, separate marginals, the same witness

Native Book III draft for parent row D22 (first draft §22 "Projections, marginals, the same witness") and for
unit G20 of row A-Gen.  No `sorry`, no new axiom.

Source: `history/asi/returns/Generalization/20/candidate/ASI_Generalization20.lean` (v3), namespace
`ASI.Generalization20`, §2 "A correlated prefix observation: joint provenance".  The source imports the
Generalization09/15/18 chain over the pre-assembly monolith.  Only five definitions are needed for the
provenance results and they are restated here, at `Type` (the source is universe polymorphic):

* `avail R w x` (G09 L395) — the readings `w` of the continuations of `x`.  Here it is stated as Book I's
  answer field of `w` over the family of continuations of `x`; it unfolds to the source's `w '' {u | R x u}`.
* `Cont R x` (G15 L58), `MergeExact k A R w` (G18 L266), `provR o R`, `provRead w` (G20 L315, L318).

## Contents

1. **G20 natively.**  `avail_provR`, `mergeExact_prov_iff` (the source statement, word for word),
   `rep_support`, `rep_joint`, `rep_joint_loses`, restated on the five definitions.
2. **The family of whole cases.**  `Whole A R` is the set of pairs (reached member, one of its continuations).
   On it the value is `valueQ w`, the origin is `originQ o`, origin with value is `jointQ o w`.
   `joint_field_eq_prov` identifies Book I's field of `jointQ` with the source's joint support.
3. **Projection (the bridge that exists).**  For any family: the value field and the origin field are the two
   projections of the joint field (`value_field_of_joint`, `origin_field_of_joint`, both by
   `Cascade.Family.field_view`); so equal joint fields give equal marginals (`marginals_of_joint`), and every
   question of the pair is answered on the joint field (`field_of_joint`).
4. **The bridge back, and exactly when.**  `joint_eq_prod_iff`: the joint field is the product of the
   marginals iff the family is rectangular for the two questions (any value occurring with any origin).
   `joint_of_marginals_of_rect`: two rectangular families with equal marginals have equal joint fields.
   `rect_of_value_determined`: a family with one value is rectangular.
   `joint_sub_pooled`, `pooled_eq_joint_of_rect`, `rect_of_pooled_id`, `joint_determined_of_pooled`: the field
   form of G21 `JointImage` (pooled against joint verdicts); `pooled_invents_answer` is its finite adverse case.
5. **The witness lost** (finite examples).
   * `same_marginals_different_joint`: two families with the same value field and the same origin field, with
     different joint fields and opposite determined answers to "does the value equal the origin?".
   * `rep_loses_origin`: G20's adverse boundary in two junctions and one outcome — a representative keeps the
     value field, loses a (origin, value) pair, and turns a mixed origin question into a determined one.  In
     this example the ORIGIN MARGINAL already differs; it is a loss of the origin, not of the correlation.
   * `prov_exact_not_whole`, `whole_exact_not_prov`: as conditions on a key, exactness for origin with value
     and exactness for the continuation witness (`MergeExact … id`) are INCOMPARABLE.  The first draft's
     "in order of strength" holds for fields of the whole-case family (item 3), not for these two criteria.
   * `same_joint_different_cases`: equal joint fields, different families of whole cases.
6. **Link to `Cascade.Procedure.marginals_lose_joint`** (`durations_not_suff`): on the two logs of that
   theorem the pair of per-channel durations is one value and the joint duration is underdetermined; so the
   joint duration is not a function of the pair of marginals there.
-/

set_option autoImplicit false

namespace Cascade.Port.G20

open Cascade.Answer Cascade.Family

/-! ## 1. The source definitions and `mergeExact_prov_iff` -/

section Source

variable {X Y K W P : Type}

/-- The readings available from `x`: Book I's answer field of the reading `w` over the continuations of
`x`.  (G09 `avail`: `w '' {u | R x u}`; the two agree by unfolding.) -/
def avail (R : X → Y → Prop) (w : Y → W) (x : X) : Set W := Field {u | R x u} w

theorem avail_eq_image (R : X → Y → Prop) (w : Y → W) (x : X) : avail R w x = w '' {u | R x u} := rfl

/-- `x` has a continuation (G15 `Cont`). -/
def Cont (R : X → Y → Prop) (x : X) : Prop := ∃ u, R x u

/-- **Merge exactness at a reached set** (G18 `MergeExact`): members of `A` with one key have the same
available readings. -/
def MergeExact (k : X → K) (A : Set X) (R : X → Y → Prop) (w : Y → W) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, k a = k b → avail R w a = avail R w b

/-- The continuation read jointly with an observation `o` of the member it came through (G20 `provR`). -/
def provR (o : X → P) (R : X → Y → Prop) : X → P × Y → Prop := fun x q => q.1 = o x ∧ R x q.2

/-- The joint reading: the observation with the value (G20 `provRead`). -/
def provRead (w : Y → W) : P × Y → P × W := fun q => (q.1, w q.2)

theorem avail_nonempty_iff (R : X → Y → Prop) (w : Y → W) (x : X) : (avail R w x).Nonempty ↔ Cont R x :=
  ⟨fun ⟨_, u, hu, _⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨w u, u, hu, rfl⟩⟩

/-- G20 `avail_provR`. -/
theorem avail_provR (o : X → P) (R : X → Y → Prop) (w : Y → W) (x : X) :
    avail (provR o R) (provRead w) x = {q | q.1 = o x ∧ q.2 ∈ avail R w x} := by
  ext ⟨p, v⟩
  constructor
  · rintro ⟨⟨p', u⟩, ⟨hp, hu⟩, e⟩
    simp only [provRead, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hp, u, hu, rfl⟩
  · rintro ⟨hp, u, hu, rfl⟩
    exact ⟨(p, u), ⟨hp, hu⟩, rfl⟩

/-- **G20 `mergeExact_prov_iff`, natively.**  A key is exact for the consumer that reads the value together
with the observation `o` of its origin iff it is exact for the value alone AND refines `o` on continuing
members. -/
theorem mergeExact_prov_iff (k : X → K) (A : Set X) (o : X → P) (R : X → Y → Prop) (w : Y → W) :
    MergeExact k A (provR o R) (provRead w) ↔
      MergeExact k A R w ∧ ∀ a ∈ A, ∀ b ∈ A, k a = k b → Cont R a → o a = o b := by
  have hm : MergeExact k A (provR o R) (provRead w) → ∀ a ∈ A, ∀ b ∈ A, k a = k b → ∀ q : P × W,
      (q.1 = o a ∧ q.2 ∈ avail R w a) → (q.1 = o b ∧ q.2 ∈ avail R w b) := by
    intro h a ha b hb e q hq
    have hab := h a ha b hb e
    rw [avail_provR, avail_provR] at hab
    have hq' : q ∈ {q : P × W | q.1 = o a ∧ q.2 ∈ avail R w a} := hq
    rw [hab] at hq'
    exact hq'
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha b hb e
      ext v
      exact ⟨fun hv => (hm h a ha b hb e (o a, v) ⟨rfl, hv⟩).2,
        fun hv => (hm h b hb a ha e.symm (o b, v) ⟨rfl, hv⟩).2⟩
    · intro a ha b hb e ca
      obtain ⟨v, hv⟩ := (avail_nonempty_iff R w a).2 ca
      exact (hm h a ha b hb e (o a, v) ⟨rfl, hv⟩).1
  · rintro ⟨h, ho⟩ a ha b hb e
    rw [avail_provR, avail_provR, h a ha b hb e]
    by_cases ca : Cont R a
    · rw [ho a ha b hb e ca]
    · have hemp : ∀ v, v ∉ avail R w b := by
        intro v hv
        rw [← h a ha b hb e] at hv
        exact ca ((avail_nonempty_iff R w a).1 ⟨v, hv⟩)
      ext q
      exact ⟨fun hq => (hemp q.2 hq.2).elim, fun hq => (hemp q.2 hq.2).elim⟩

end Source

/-! ## 2. The family of whole cases -/

section Whole

variable {X Y K W P : Type}

/-- **The whole cases**: a member of the reached set together with one of its continuations. -/
def Whole (A : Set X) (R : X → Y → Prop) : Set (X × Y) := {p | p.1 ∈ A ∧ R p.1 p.2}

/-- The value of a whole case. -/
def valueQ (w : Y → W) : X × Y → W := fun p => w p.2

/-- The origin of a whole case, as observed by `o`. -/
def originQ (o : X → P) : X × Y → P := fun p => o p.1

/-- Origin with value. -/
def jointQ (o : X → P) (w : Y → W) : X × Y → P × W := fun p => (o p.1, w p.2)

theorem Whole.mono {A B : Set X} (R : X → Y → Prop) (hBA : B ⊆ A) : Whole B R ⊆ Whole A R :=
  fun _ hp => ⟨hBA hp.1, hp.2⟩

/-- **The joint field is G20's joint support** (`prov_support_eq` read in Book I's terms): the pairs
(observation of the member, reading of a continuation from that member). -/
theorem joint_field_eq_prov (o : X → P) (A : Set X) (R : X → Y → Prop) (w : Y → W) :
    Field (Whole A R) (jointQ o w) = provRead w '' {q | ∃ x ∈ A, provR o R x q} := by
  ext ⟨p, v⟩
  constructor
  · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, e⟩
    exact ⟨(o x, u), ⟨x, hx, rfl, hu⟩, e⟩
  · rintro ⟨⟨p', u⟩, ⟨x, hx, hp, hu⟩, e⟩
    refine ⟨(x, u), ⟨hx, hu⟩, ?_⟩
    have hp' : p' = o x := hp
    rw [← e, hp']
    rfl

/-- The value field is the union of the available readings over the reached set. -/
theorem value_field_eq (A : Set X) (R : X → Y → Prop) (w : Y → W) :
    Field (Whole A R) (valueQ w) = {v | ∃ x ∈ A, v ∈ avail R w x} := by
  ext v
  constructor
  · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, e⟩
    exact ⟨x, hx, u, hu, e⟩
  · rintro ⟨x, hx, u, hu, e⟩
    exact ⟨(x, u), ⟨hx, hu⟩, e⟩

/-- The origin field is the observation of the continuing members. -/
theorem origin_field_eq (o : X → P) (A : Set X) (R : X → Y → Prop) :
    Field (Whole A R) (originQ o) = o '' {x | x ∈ A ∧ Cont R x} := by
  ext p
  constructor
  · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, e⟩
    exact ⟨x, ⟨hx, u, hu⟩, e⟩
  · rintro ⟨x, ⟨hx, u, hu⟩, e⟩
    exact ⟨(x, u), ⟨hx, hu⟩, e⟩

/-- **Representatives give the whole value field** (G18 `rep_support`). -/
theorem rep_support (k : X → K) {A B : Set X} (R : X → Y → Prop) (w : Y → W) (hBA : B ⊆ A)
    (hrep : ∀ a ∈ A, ∃ b ∈ B, k b = k a) (h : MergeExact k A R w) :
    Field (Whole B R) (valueQ w) = Field (Whole A R) (valueQ w) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, Whole.mono R hBA hp, rfl⟩
  · rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := hrep x hx
    have hm : w u ∈ avail R w b := by
      rw [h b (hBA hb) x hx e]
      exact ⟨u, hu, rfl⟩
    obtain ⟨u', hu', e'⟩ := hm
    exact ⟨(b, u'), ⟨hb, hu'⟩, e'⟩

/-- **Representatives keep origin with value when the key also refines the origin** (G20 `rep_joint`). -/
theorem rep_joint (k : X → K) {A B : Set X} (o : X → P) (R : X → Y → Prop) (w : Y → W) (hBA : B ⊆ A)
    (hrep : ∀ a ∈ A, ∃ b ∈ B, k b = k a) (h : MergeExact k A R w)
    (ho : ∀ a ∈ A, ∀ b ∈ A, k a = k b → Cont R a → o a = o b) :
    Field (Whole B R) (jointQ o w) = Field (Whole A R) (jointQ o w) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, Whole.mono R hBA hp, rfl⟩
  · rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := hrep x hx
    have hm : w u ∈ avail R w b := by
      rw [h b (hBA hb) x hx e]
      exact ⟨u, hu, rfl⟩
    obtain ⟨u', hu', e'⟩ := hm
    have hob : o x = o b := ho x hx b (hBA hb) e.symm ⟨u, hu⟩
    refine ⟨(b, u'), ⟨hb, hu'⟩, ?_⟩
    show (o b, w u') = (o x, w u)
    rw [hob, e']

/-- **The adverse half** (G20 `rep_joint_loses`): if no representative supplies a member's observation with
one of its values, that pair is lost from the joint field — whatever happens to the value field. -/
theorem rep_joint_loses {A B : Set X} (o : X → P) (R : X → Y → Prop) (w : Y → W) {x : X} (hx : x ∈ A)
    {u : Y} (hu : R x u) (hno : ∀ b ∈ B, ∀ u', R b u' → w u' = w u → o b ≠ o x) :
    Field (Whole B R) (jointQ o w) ≠ Field (Whole A R) (jointQ o w) := by
  intro e
  have hm : (o x, w u) ∈ Field (Whole B R) (jointQ o w) := by
    rw [e]
    exact ⟨(x, u), ⟨hx, hu⟩, rfl⟩
  obtain ⟨⟨b, u'⟩, ⟨hb, hu'⟩, e'⟩ := hm
  have e'' : (o b, w u') = (o x, w u) := e'
  exact hno b hb u' hu' (congrArg Prod.snd e'') (congrArg Prod.fst e'')

end Whole

/-! ## 3. Projection: the joint field gives both marginals -/

section Projection

variable {M W P B : Type}

/-- **The value field is the first projection of the field of (value, origin).** -/
theorem value_field_of_joint (Γ : Set M) (v : M → W) (o : M → P) :
    Field Γ v = Field (Field Γ (fun m => (v m, o m))) Prod.fst :=
  field_view (α := fun m => (v m, o m)) (q' := Prod.fst) (fun _ _ => rfl)

/-- **The origin field is the second projection of the field of (value, origin).** -/
theorem origin_field_of_joint (Γ : Set M) (v : M → W) (o : M → P) :
    Field Γ o = Field (Field Γ (fun m => (v m, o m))) Prod.snd :=
  field_view (α := fun m => (v m, o m)) (q' := Prod.snd) (fun _ _ => rfl)

/-- **Every question of the pair is answered on the joint field.** -/
theorem field_of_joint (Γ : Set M) (v : M → W) (o : M → P) (g : W × P → B) :
    Field Γ (fun m => g (v m, o m)) = Field (Field Γ (fun m => (v m, o m))) g :=
  field_view (α := fun m => (v m, o m)) (q' := g) (fun _ _ => rfl)

/-- **Equal joint fields give equal marginals.**  The converse is false:
`same_marginals_different_joint`. -/
theorem marginals_of_joint {Γ₁ Γ₂ : Set M} {v : M → W} {o : M → P}
    (h : Field Γ₁ (fun m => (v m, o m)) = Field Γ₂ (fun m => (v m, o m))) :
    Field Γ₁ v = Field Γ₂ v ∧ Field Γ₁ o = Field Γ₂ o := by
  rw [value_field_of_joint Γ₁ v o, value_field_of_joint Γ₂ v o, origin_field_of_joint Γ₁ v o,
    origin_field_of_joint Γ₂ v o, h]
  exact ⟨rfl, rfl⟩

/-! ## 4. The bridge back from the marginals, and exactly when it exists -/

/-- **Rectangular for two questions**: any value occurring in the family occurs with any origin occurring in
the family. -/
def Rect (Γ : Set M) (v : M → W) (o : M → P) : Prop :=
  ∀ m₁ ∈ Γ, ∀ m₂ ∈ Γ, ∃ m ∈ Γ, v m = v m₁ ∧ o m = o m₂

/-- **The joint field is the product of the marginals iff the family is rectangular.** -/
theorem joint_eq_prod_iff (Γ : Set M) (v : M → W) (o : M → P) :
    Field Γ (fun m => (v m, o m)) = Field Γ v ×ˢ Field Γ o ↔ Rect Γ v o := by
  constructor
  · intro h m₁ h₁ m₂ h₂
    have hin : (v m₁, o m₂) ∈ Field Γ v ×ˢ Field Γ o := ⟨⟨m₁, h₁, rfl⟩, ⟨m₂, h₂, rfl⟩⟩
    rw [← h] at hin
    obtain ⟨m, hm, e⟩ := hin
    have e' : (v m, o m) = (v m₁, o m₂) := e
    exact ⟨m, hm, congrArg Prod.fst e', congrArg Prod.snd e'⟩
  · intro h
    apply Set.Subset.antisymm (pair_field_sub Γ v o)
    rintro ⟨a, b⟩ ⟨⟨m₁, h₁, e₁⟩, ⟨m₂, h₂, e₂⟩⟩
    obtain ⟨m, hm, ev, eo⟩ := h m₁ h₁ m₂ h₂
    refine ⟨m, hm, ?_⟩
    show (v m, o m) = (a, b)
    have e₁' : v m₁ = a := e₁
    have e₂' : o m₂ = b := e₂
    rw [ev, eo, e₁', e₂']

/-- **Marginals give the joint between rectangular families.** -/
theorem joint_of_marginals_of_rect {Γ₁ Γ₂ : Set M} {v : M → W} {o : M → P} (h₁ : Rect Γ₁ v o)
    (h₂ : Rect Γ₂ v o) (hv : Field Γ₁ v = Field Γ₂ v) (ho : Field Γ₁ o = Field Γ₂ o) :
    Field Γ₁ (fun m => (v m, o m)) = Field Γ₂ (fun m => (v m, o m)) := by
  rw [(joint_eq_prod_iff Γ₁ v o).2 h₁, (joint_eq_prod_iff Γ₂ v o).2 h₂, hv, ho]

/-- **A family with one value is rectangular**: with a single later outcome the joint field is that outcome
with every origin.  (G20's thermal family after the erasing stage has the one outcome `zL`.) -/
theorem rect_of_value_determined {Γ : Set M} {v : M → W} {a : W} (o : M → P)
    (h : Field.Determined Γ v a) : Rect Γ v o :=
  fun m₁ h₁ m₂ h₂ => ⟨m₂, h₂, (h.2 m₂ h₂).trans (h.2 m₁ h₁).symm, rfl⟩

/-! ### Pooling the marginals (the field form of G21 `JointImage`)

G21's `splitOut W d t cl` — verdicts from a dew reading and a temperature reading drawn from possibly different
admissible configurations — is the field of the classifier over the PRODUCT of the two marginal fields;
`jointOut W d t cl` is its field over the joint field (`field_of_joint`).  The three statements below are
G21 `splitOut_eq_jointOut_of_rect`, `rect_of_splitOut_eq_jointOut` and `jointOut_eq_singleton_of_splitOut`. -/

/-- **Pooling is sound in one direction only**: every answer of a single case is a pooled answer. -/
theorem joint_sub_pooled (Γ : Set M) (v : M → W) (o : M → P) (g : W × P → B) :
    Field Γ (fun m => g (v m, o m)) ⊆ Field (Field Γ v ×ˢ Field Γ o) g := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨(v m, o m), ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩⟩, rfl⟩

/-- **On a rectangular family pooling is exact for every question of the pair.** -/
theorem pooled_eq_joint_of_rect {Γ : Set M} {v : M → W} {o : M → P} (h : Rect Γ v o) (g : W × P → B) :
    Field (Field Γ v ×ˢ Field Γ o) g = Field Γ (fun m => g (v m, o m)) := by
  rw [field_of_joint Γ v o g, (joint_eq_prod_iff Γ v o).2 h]

/-- **Necessity**: if pooling is exact for the question that reports the pair itself, the family is
rectangular. -/
theorem rect_of_pooled_id {Γ : Set M} {v : M → W} {o : M → P}
    (h : Field (Field Γ v ×ˢ Field Γ o) id = Field Γ (fun m => (v m, o m))) : Rect Γ v o := by
  refine (joint_eq_prod_iff Γ v o).1 ?_
  rw [← h]
  ext q
  exact ⟨fun ⟨q', hq', e⟩ => (show q' = q from e) ▸ hq', fun hq => ⟨q, hq, rfl⟩⟩

/-- **A pooled determined answer is retained** by any nonempty family, rectangular or not: when the two
marginals already force one answer, no shared witness is needed. -/
theorem joint_determined_of_pooled {Γ : Set M} {v : M → W} {o : M → P} {g : W × P → B} {r : B}
    (hs : Field (Field Γ v ×ˢ Field Γ o) g = {r}) (hne : Γ.Nonempty) :
    Field.Determined Γ (fun m => g (v m, o m)) r := by
  refine ⟨hne, fun m hm => ?_⟩
  have hin : g (v m, o m) ∈ Field (Field Γ v ×ˢ Field Γ o) g := joint_sub_pooled Γ v o g ⟨m, hm, rfl⟩
  rw [hs] at hin
  exact hin

end Projection

/-! ## 5. The witness lost: finite examples -/

section Examples

/-- Two junctions; from each, the one continuation with the junction's own label. -/
def Rsame : Bool → Bool → Prop := fun x u => u = x

/-- Two junctions; from each, the one continuation with the other label. -/
def Rflip : Bool → Bool → Prop := fun x u => u = !x

/-- **Equal value field, equal origin field, different joint field.**  Both families have value field and
origin field `{false, true}`.  In the first the value is always the origin; in the second never.  The pair of
marginals cannot tell them apart; origin with value does, and the question "does the value equal the
origin?" has opposite determined answers. -/
theorem same_marginals_different_joint :
    Field (Whole Set.univ Rsame) (valueQ id) = Field (Whole Set.univ Rflip) (valueQ id) ∧
      Field (Whole Set.univ Rsame) (originQ id) = Field (Whole Set.univ Rflip) (originQ id) ∧
      Field (Whole Set.univ Rsame) (jointQ id id) ≠ Field (Whole Set.univ Rflip) (jointQ id id) ∧
      Field.Determined (Whole Set.univ Rsame) (fun p : Bool × Bool => decide (p.2 = p.1)) true ∧
      Field.Determined (Whole Set.univ Rflip) (fun p : Bool × Bool => decide (p.2 = p.1)) false := by
  have hflip : ∀ b : Bool, Rflip (!b) b := fun b => (Bool.not_not b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext b
    exact ⟨fun _ => ⟨(!b, b), ⟨trivial, hflip b⟩, rfl⟩, fun _ => ⟨(b, b), ⟨trivial, rfl⟩, rfl⟩⟩
  · ext b
    exact ⟨fun _ => ⟨(b, !b), ⟨trivial, rfl⟩, rfl⟩, fun _ => ⟨(b, b), ⟨trivial, rfl⟩, rfl⟩⟩
  · intro h
    have hin : ((false, false) : Bool × Bool) ∈ Field (Whole Set.univ Rflip) (jointQ id id) := by
      rw [← h]
      exact ⟨(false, false), ⟨trivial, rfl⟩, rfl⟩
    obtain ⟨⟨x, u⟩, ⟨_, hu⟩, e⟩ := hin
    have e' : (x, u) = (false, false) := e
    have hu' : u = !x := hu
    have hx : x = false := congrArg Prod.fst e'
    have hu2 : u = false := congrArg Prod.snd e'
    rw [hx, hu2] at hu'
    exact absurd hu' (by decide)
  · refine ⟨⟨(false, false), trivial, rfl⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨_, hu⟩
    have hu' : u = x := hu
    simp [hu']
  · refine ⟨⟨(false, true), trivial, rfl⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨_, hu⟩
    have hu' : u = !x := hu
    cases x <;> simp [hu']

/-- **Pooling invents an answer.**  On the family in which the value always equals the origin, the question
"does the value equal the origin?" is determined true; asked of the pooled marginals it also admits `false`,
through a value from one case and an origin from the other.  (The finite shape of G21 `cp16_cross_witness`
against `cp16_no_joint`.) -/
theorem pooled_invents_answer :
    Field.Determined (Whole Set.univ Rsame) (fun p : Bool × Bool => decide (valueQ id p = originQ id p)) true ∧
      false ∈ Field (Field (Whole Set.univ Rsame) (valueQ id) ×ˢ Field (Whole Set.univ Rsame) (originQ id))
        (fun q : Bool × Bool => decide (q.1 = q.2)) ∧
      ¬ Rect (Whole Set.univ Rsame) (valueQ id) (originQ id) := by
  have hdet : Field.Determined (Whole Set.univ Rsame)
      (fun p : Bool × Bool => decide (valueQ id p = originQ id p)) true := by
    refine ⟨⟨(false, false), trivial, rfl⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨_, hu⟩
    have hu' : u = x := hu
    simp [valueQ, originQ, hu']
  have hpool : false ∈ Field (Field (Whole Set.univ Rsame) (valueQ id) ×ˢ
      Field (Whole Set.univ Rsame) (originQ id)) (fun q : Bool × Bool => decide (q.1 = q.2)) :=
    ⟨(true, false), ⟨⟨(true, true), ⟨trivial, rfl⟩, rfl⟩, ⟨(false, false), ⟨trivial, rfl⟩, rfl⟩⟩, by decide⟩
  refine ⟨hdet, hpool, fun hR => ?_⟩
  rw [pooled_eq_joint_of_rect hR (fun q : Bool × Bool => decide (q.1 = q.2))] at hpool
  obtain ⟨p, hp, e⟩ := hpool
  have e' : decide (valueQ id p = originQ id p) = false := e
  have ht : decide (valueQ id p = originQ id p) = true := hdet.2 p hp
  rw [ht] at e'
  exact absurd e' (by decide)

/-- Two junctions, one later outcome, available from both. -/
def Rone : Bool → Unit → Prop := fun _ _ => True

/-- **G20's adverse boundary, in two junctions and one outcome** (the finite shape of the source's
`EL_joint_rep_loses`, `returned_mixed_B`, `returned_rep_false`).  Under the trivial key the value is exact and
origin with value is not.  The representative `{false}` keeps the value field, loses the pair `(true, ())`, and
the question "did the outcome come through junction `true`?" goes from underdetermined to determined false.
Here the origin field itself changes: what is lost is the origin, and the origin marginal would show it. -/
theorem rep_loses_origin :
    MergeExact (fun _ : Bool => ()) Set.univ Rone id ∧
      ¬ MergeExact (fun _ : Bool => ()) Set.univ (provR id Rone) (provRead id) ∧
      Field (Whole {false} Rone) (valueQ id) = Field (Whole Set.univ Rone) (valueQ id) ∧
      Field (Whole {false} Rone) (jointQ id id) ≠ Field (Whole Set.univ Rone) (jointQ id id) ∧
      Field (Whole {false} Rone) (originQ id) ≠ Field (Whole Set.univ Rone) (originQ id) ∧
      Field.Underdetermined (Whole Set.univ Rone) (originQ id) ∧
      Field.Determined (Whole {false} Rone) (originQ id) false := by
  have hval : MergeExact (fun _ : Bool => ()) Set.univ Rone id := fun _ _ _ _ _ => rfl
  have hjoint : Field (Whole {false} Rone) (jointQ id id) ≠ Field (Whole Set.univ Rone) (jointQ id id) :=
    rep_joint_loses (B := {false}) id Rone id (x := true) trivial (u := ()) trivial
      (fun b hb _ _ _ => by
        have hb' : b = false := hb
        subst hb'
        decide)
  refine ⟨hval, ?_, ?_, hjoint, ?_, ?_, ?_⟩
  · intro h
    have ho := ((mergeExact_prov_iff (fun _ : Bool => ()) Set.univ id Rone id).1 h).2 true trivial false
      trivial rfl ⟨(), trivial⟩
    exact absurd ho (by decide)
  · exact rep_support (fun _ : Bool => ()) Rone id (Set.subset_univ _)
      (fun _ _ => ⟨false, rfl, rfl⟩) hval
  · intro h
    have hin : true ∈ Field (Whole {false} Rone) (originQ id) := by
      rw [h]
      exact ⟨(true, ()), ⟨trivial, trivial⟩, rfl⟩
    obtain ⟨⟨x, u⟩, ⟨hx, _⟩, e⟩ := hin
    have hx' : x = false := hx
    have e' : x = true := e
    rw [hx'] at e'
    exact absurd e' (by decide)
  · exact ⟨(true, ()), ⟨trivial, trivial⟩, (false, ()), ⟨trivial, trivial⟩, by decide⟩
  · refine ⟨⟨(false, ()), rfl, trivial⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨hx, _⟩
    exact hx

/-- **Exact for origin with value, not for the continuation witness.**  One key class, one origin label, one
reading; the two members have different continuations.  The joint consumer loses nothing; the particular
continuation is not recovered. -/
theorem prov_exact_not_whole :
    MergeExact (fun _ : Bool => ()) Set.univ (provR (fun _ : Bool => ()) Rsame)
        (provRead (fun _ : Bool => ())) ∧
      ¬ MergeExact (fun _ : Bool => ()) Set.univ Rsame id := by
  constructor
  · refine (mergeExact_prov_iff _ _ _ _ _).2 ⟨?_, fun _ _ _ _ _ _ => rfl⟩
    intro a _ b _ _
    ext v
    exact ⟨fun _ => ⟨b, rfl, rfl⟩, fun _ => ⟨a, rfl, rfl⟩⟩
  · intro h
    have e := h true trivial false trivial rfl
    have hm : true ∈ avail Rsame id true := ⟨true, rfl, rfl⟩
    rw [e] at hm
    obtain ⟨u, hu, e'⟩ := hm
    have hu' : u = false := hu
    have e'' : u = true := e'
    rw [hu'] at e''
    exact absurd e'' (by decide)

/-- **Exact for the continuation witness, not for origin with value.**  The two members have the same
continuations and different origin labels.  `MergeExact … id` recovers the continuation and says nothing
about which member it came through: the "whole witness" of the source's criterion is the continuation, and
does not contain the origin. -/
theorem whole_exact_not_prov :
    MergeExact (fun _ : Bool => ()) Set.univ Rone id ∧
      ¬ MergeExact (fun _ : Bool => ()) Set.univ (provR id Rone) (provRead id) :=
  ⟨rep_loses_origin.1, rep_loses_origin.2.1⟩

/-- Two continuations with one reading, from one member. -/
def Rleft : Unit → Bool → Prop := fun _ u => u = false
def Rright : Unit → Bool → Prop := fun _ u => u = true

/-- **Equal joint fields, different whole cases.**  Origin with value says the pair occurred in one case; it
does not say which case. -/
theorem same_joint_different_cases :
    Field (Whole Set.univ Rleft) (jointQ id (fun _ : Bool => ())) =
        Field (Whole Set.univ Rright) (jointQ id (fun _ : Bool => ())) ∧
      Whole Set.univ Rleft ≠ Whole Set.univ Rright := by
  constructor
  · ext q
    exact ⟨fun _ => ⟨((), true), ⟨trivial, rfl⟩, rfl⟩, fun _ => ⟨((), false), ⟨trivial, rfl⟩, rfl⟩⟩
  · intro h
    have hin : (((), false) : Unit × Bool) ∈ Whole Set.univ Rright := by
      rw [← h]
      exact ⟨trivial, rfl⟩
    have hu : false = true := hin.2
    exact absurd hu (by decide)

end Examples

/-! ## 6. Link to `Cascade.Procedure.marginals_lose_joint` -/

section Durations

open Cascade.Procedure

/-- Time with the first channel on, the second on, and both on, over `[0, 4]` from both off. -/
def dFirst (l : List (ℚ × Bool)) : ℚ := scanState step2 (fun s => s.1) (false, false) 0 4 l
def dSecond (l : List (ℚ × Bool)) : ℚ := scanState step2 (fun s => s.2) (false, false) 0 4 l
def dBoth (l : List (ℚ × Bool)) : ℚ := scanState step2 (fun s => s.1 && s.2) (false, false) 0 4 l

/-- **The pair of per-channel durations does not determine the joint duration**: on the family of the two
logs of `marginals_lose_joint`, the record (first, second) takes the single value `(2, 2)` and the joint
duration is underdetermined.  Here each CASE carries two aggregates and a third; in §5 each FAMILY carries two
fields and a third.  The loss is the same one: the correlation inside the case. -/
theorem durations_not_suff :
    Field ({together, apart} : Set (List (ℚ × Bool))) (fun l => (dFirst l, dSecond l)) = {(2, 2)} ∧
      Field.Underdetermined ({together, apart} : Set (List (ℚ × Bool))) dBoth := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := marginals_lose_joint
  constructor
  · ext q
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases hl with rfl | rfl
      · show (dFirst together, dSecond together) = (2, 2)
        simp only [dFirst, dSecond, h1, h3]
      · show (dFirst apart, dSecond apart) = (2, 2)
        simp only [dFirst, dSecond, h2, h4]
    · intro hq
      have hq' : q = (2, 2) := hq
      refine ⟨together, Or.inl rfl, ?_⟩
      show (dFirst together, dSecond together) = q
      simp only [dFirst, dSecond, h1, h3, hq']
  · refine ⟨together, Or.inl rfl, apart, Or.inr rfl, ?_⟩
    show dBoth together ≠ dBoth apart
    simp only [dBoth, h5, h6]
    norm_num

end Durations

end Cascade.Port.G20
