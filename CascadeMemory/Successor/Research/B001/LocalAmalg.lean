import Cascade.Assembly

/-!
# B001: local amalgamation for one question and an inside class (experimental, not adopted)

`FieldEqQ S q i o` is the field equation of `Cascade.Assembly.FieldEq` for the question
`q ∘ S.ins` (it agrees definitionally with `FieldEq` at `q = id`: `fieldEqQ_id`).

`LocalAmalg S q 𝓘` is amalgamation weakened twice: the glued member need only share the outside
part, satisfy the inside evidence and give the same answer to `q`.  It is the general construction
of this file: the release's `Amalg S` is its case `q = id`, `𝓘 = {True}` (T3) and its case of any
question with every inside point evidence in `𝓘` (T4); the constant and the identity question on
the diagonal are two settings of it that differ (T7); the dual condition for an outside class is
`LocalAmalg` of the exchanged pre-surgery `swapS S` at a constant question (T8).  The two are
not merged into one definition here because the special case is the release's: `Amalg` would have
to be restated there as `LocalAmalg` at `id` and `{True}`.  In the other direction the question
alone can be absorbed into the pre-surgery (`LocalAmalg S q {True}` is `Amalg` of the pre-surgery
with inside readout `m ↦ (S.ι (S.ins m), q (S.ins m))` and interface `Prod.fst`), but an inside
class cannot be absorbed by restricting the family to the evidence: the member `m'` that supplies
the outside part is not required to satisfy it.

* T1 `fieldEqQ_class_iff_localAmalg` : field locality over `𝓘 × all outsides` ↔ `LocalAmalg`.
* T2 `fieldEqQ_points_iff_all` : outside evidences reduce to the outside points of `Γ`.
* T3 `amalg_iff_localAmalg_id`, `amalg_of_localAmalg_fibreInj`.
* T4 `localAmalg_iff_amalg_of_points`, with `fieldEqQ_iff_amalg` (RR-14 `fieldEq_q_iff_amalg`)
  and `amalg_of_point_fieldEqQ` (RR-14 `amalg_of_point_fieldEq`, any question) as corollaries.
* T5 `localAmalg_of_amalg`.
* T6 `isolates_iff_forces` (corrected statement) and `isolates_everywhere_not_necessary`
  (the statement as first posed, `Isolates` with its second-inside-point clause withdrawn, is
  false: a counterexample).
* T7 `localAmalg_const`, `diag_const_local`, `diag_id_not_local`.
-/

namespace B001.Local
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- The field equation for the question `q ∘ ins` under evidences `i`, `o`
(first stated as RR-14's `RR14.FieldEqQ`, and restated by the RR-13 and RR-14 critics; those files,
`RECOVERIES/RR-14/AnyQuestion.lean`, `RECOVERIES/RR-14/Critic2.lean` and `CriticRR13/Ch10.lean`,
now import this one). -/
def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

/-- At the identity question `FieldEqQ` is the release's `FieldEq`, definitionally. -/
theorem fieldEqQ_id (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S id i o = FieldEq S i o := rfl

/-- Pointwise form of `FieldEqQ`: the left side is always contained in the right (by `compat`),
so the equation says exactly that every right-side witness has a left-side witness with the same
answer. -/
theorem fieldEqQ_iff (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S q i o ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, i (S.ins m) → o (S.out m') → S.ι (S.ins m) = S.κ (S.out m') →
        ∃ m'' ∈ Γ, i (S.ins m'') ∧ o (S.out m'') ∧ q (S.ins m'') = q (S.ins m) := by
  constructor
  · intro h m hm m' hm' hi ho he
    have hin : q (S.ins m) ∈ ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins) :=
      Set.mem_iUnion.2 ⟨S.κ (S.out m'),
        Set.mem_iUnion.2 ⟨⟨m', hm', ho, rfl⟩, ⟨m, ⟨hm, hi, he⟩, rfl⟩⟩⟩
    rw [FieldEqQ] at h
    rw [← h] at hin
    obtain ⟨m'', ⟨hm'', hi'', ho''⟩, e⟩ := hin
    exact ⟨m'', hm'', hi'', ho'', e⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro a ⟨m, ⟨hm, hi, ho⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨S.κ (S.out m),
        Set.mem_iUnion.2 ⟨⟨m, hm, ho, rfl⟩, ⟨m, ⟨hm, hi, S.compat m hm⟩, rfl⟩⟩⟩
    · intro a ha
      obtain ⟨v, hv⟩ := Set.mem_iUnion.1 ha
      obtain ⟨⟨m', hm', ho, rfl⟩, hmem⟩ := Set.mem_iUnion.1 hv
      obtain ⟨m, ⟨hm, hi, he⟩, rfl⟩ := hmem
      obtain ⟨m'', hm'', hi'', ho'', e⟩ := h m hm m' hm' hi ho he
      exact ⟨m'', ⟨hm'', hi'', ho''⟩, e⟩

/-- **Local amalgamation** for question `q` and inside class `𝓘`. -/
def LocalAmalg (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → ∀ i ∈ 𝓘, i (S.ins m) →
    ∃ m'' ∈ Γ, S.out m'' = S.out m' ∧ i (S.ins m'') ∧ q (S.ins m'') = q (S.ins m)

/-- Outside point evidences already give local amalgamation. -/
theorem localAmalg_of_points (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop))
    (h : ∀ i ∈ 𝓘, ∀ m' ∈ Γ, FieldEqQ S q i (· = S.out m')) : LocalAmalg S q 𝓘 := by
  intro m hm m' hm' he i hi him
  obtain ⟨m'', hm'', hi'', ho'', e⟩ :=
    (fieldEqQ_iff S q i _).1 (h i hi m' hm') m hm m' hm' him rfl he
  exact ⟨m'', hm'', ho'', hi'', e⟩

/-- **T1 (density).** Local amalgamation gives the field equation for every inside evidence of
the class and every outside evidence, and conversely. -/
theorem fieldEqQ_class_iff_localAmalg (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) :
    (∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘 := by
  refine ⟨fun h => localAmalg_of_points S q 𝓘 (fun i hi _ _ => h i hi _), fun h i hi o => ?_⟩
  rw [fieldEqQ_iff]
  intro m hm m' hm' him ho he
  obtain ⟨m'', hm'', ho', hi'', e⟩ := h m hm m' hm' he i hi him
  exact ⟨m'', hm'', hi'', by rw [ho']; exact ho, e⟩

/-- **T2 (outside reduces to points).** -/
theorem fieldEqQ_points_iff_all (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) :
    (∀ i ∈ 𝓘, ∀ m' ∈ Γ, FieldEqQ S q i (· = S.out m')) ↔
      (∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) :=
  ⟨fun h => (fieldEqQ_class_iff_localAmalg S q 𝓘).2 (localAmalg_of_points S q 𝓘 h),
    fun h i hi _ _ => h i hi _⟩

/-- **T5.** Amalgamation gives local amalgamation for every question and inside class. -/
theorem localAmalg_of_amalg (S : PreSurgery Γ X Y I) (hA : Amalg S) (q : X → A)
    (𝓘 : Set (X → Prop)) : LocalAmalg S q 𝓘 := by
  intro m hm m' hm' he i _ him
  obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
  exact ⟨m'', hm'', e2, by rw [e1]; exact him, by rw [e1]⟩

/-- **T3, general form.** If `q` separates points of each interface fibre and every member's
inside part has some evidence in `𝓘`, local amalgamation is amalgamation. -/
theorem amalg_of_localAmalg_fibreInj (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) (hq : ∀ x x', S.ι x = S.ι x' → q x = q x' → x = x')
    (h𝓘 : ∀ m ∈ Γ, ∃ i ∈ 𝓘, i (S.ins m)) (h : LocalAmalg S q 𝓘) : Amalg S := by
  intro m hm m' hm' he
  obtain ⟨i, hi, him⟩ := h𝓘 m hm
  obtain ⟨m'', hm'', ho, -, e⟩ := h m hm m' hm' he i hi him
  refine ⟨m'', hm'', hq _ _ ?_ e, ho⟩
  rw [S.compat m'' hm'', ho, ← he]

/-- **T3, trivial inside class.** -/
theorem amalg_of_localAmalg_true (S : PreSurgery Γ X Y I) (q : X → A)
    (hq : ∀ x x', S.ι x = S.ι x' → q x = q x' → x = x')
    (h : LocalAmalg S q {fun _ => True}) : Amalg S :=
  amalg_of_localAmalg_fibreInj S q _ hq (fun _ _ => ⟨_, rfl, trivial⟩) h

/-- **T3.** The identity question needs no inside evidence. -/
theorem amalg_iff_localAmalg_id (S : PreSurgery Γ X Y I) :
    Amalg S ↔ LocalAmalg S id {fun _ => True} :=
  ⟨fun h => localAmalg_of_amalg S h _ _,
    amalg_of_localAmalg_true S id (fun _ _ _ e => e)⟩

/-- **T4.** If `𝓘` contains every inside point evidence, local amalgamation is amalgamation,
for every question. -/
theorem localAmalg_iff_amalg_of_points (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) (h𝓘 : ∀ x, (· = x) ∈ 𝓘) : LocalAmalg S q 𝓘 ↔ Amalg S := by
  refine ⟨fun h => ?_, fun h => localAmalg_of_amalg S h q 𝓘⟩
  intro m hm m' hm' he
  obtain ⟨m'', hm'', ho, hi, -⟩ := h m hm m' hm' he (· = S.ins m) (h𝓘 _) rfl
  exact ⟨m'', hm'', hi, ho⟩

/-- **T4 corollary = RR-14 `fieldEq_q_iff_amalg`.** -/
theorem fieldEqQ_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ i o, FieldEqQ S q i o) ↔ Amalg S := by
  rw [← localAmalg_iff_amalg_of_points S q Set.univ (fun _ => trivial),
    ← fieldEqQ_class_iff_localAmalg]
  exact ⟨fun h i _ o => h i o, fun h i o => h i trivial o⟩

/-- **T4 corollary = RR-14 `amalg_of_point_fieldEq`, for any question.** -/
theorem amalg_of_point_fieldEqQ (S : PreSurgery Γ X Y I) (q : X → A)
    (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEqQ S q (· = S.ins m) (· = S.out m')) : Amalg S := by
  intro m hm m' hm' he
  obtain ⟨m'', hm'', hi, ho, -⟩ := (fieldEqQ_iff S q _ _).1 (h m hm m' hm') m hm m' hm' rfl rfl he
  exact ⟨m'', hm'', hi, ho⟩

/-! ## T6: the forcing criterion -/

/-- The pre-surgery on a family of pairs: `ins = fst`, `out = snd`. -/
def pairS (Γ : Set (X × Y)) (ι : X → I) (κ : Y → I) (hc : ∀ p ∈ Γ, ι p.1 = κ p.2) :
    PreSurgery Γ X Y I :=
  ⟨Prod.fst, Prod.snd, ι, κ, hc⟩

/-- The isolation condition: wherever two outside values lie over `ι x` and `need x` holds, some
evidence in `𝓘` holds at `x` and isolates `x` among the same-answer points of its fibre.

The clause `need` is by default the **corrected** one: the fibre of `x` also has a second inside
point (with a one-point inside fibre amalgamation is automatic).  With the clause withdrawn,
`Isolates ι κ q 𝓘 (fun _ => True)`, it is the condition **as first posed**, which is sufficient but
not necessary (`isolates_everywhere_not_necessary`). -/
def Isolates (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop))
    (need : X → Prop := fun x => ∃ x', x' ≠ x ∧ ι x' = ι x) : Prop :=
  ∀ x : X, (∃ y y₂ : Y, y ≠ y₂ ∧ κ y = ι x ∧ κ y₂ = ι x) → need x →
    ∃ i ∈ 𝓘, i x ∧ ∀ x', ι x' = ι x → q x' = q x → i x' → x' = x

/-- The condition as first posed gives the corrected one (as it gives the condition under any
clause). -/
theorem isolates_of_everywhere (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop))
    (need : X → Prop) (h : Isolates ι κ q 𝓘 (fun _ => True)) : Isolates ι κ q 𝓘 need :=
  fun x hy _ => h x hy trivial

/-- When every inside point has some evidence in `𝓘`, the second-inside-point clause is
redundant: the condition as first posed and the corrected one agree. -/
theorem isolates_everywhere_iff_of_cover (ι : X → I) (κ : Y → I) (q : X → A)
    (𝓘 : Set (X → Prop)) (h𝓘 : ∀ x, ∃ i ∈ 𝓘, i x) :
    Isolates ι κ q 𝓘 (fun _ => True) ↔ Isolates ι κ q 𝓘 := by
  refine ⟨isolates_of_everywhere ι κ q 𝓘 _, fun hI x hy _ => ?_⟩
  by_cases hx : ∃ x', x' ≠ x ∧ ι x' = ι x
  · exact hI x hy hx
  · obtain ⟨i, hi, hix⟩ := h𝓘 x
    refine ⟨i, hi, hix, fun x' hι _ _ => ?_⟩
    by_contra hne
    exact hx ⟨x', hne, hι⟩

/-- **T6, sufficiency, for an arbitrary carrier `M`.** -/
theorem amalg_of_isolates (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop))
    (hI : Isolates S.ι S.κ q 𝓘) (h : LocalAmalg S q 𝓘) : Amalg S := by
  intro m hm m' hm' he
  by_cases hx : ∃ x', x' ≠ S.ins m ∧ S.ι x' = S.ι (S.ins m)
  · by_cases hy : ∃ y y₂, y ≠ y₂ ∧ S.κ y = S.ι (S.ins m) ∧ S.κ y₂ = S.ι (S.ins m)
    · obtain ⟨i, hi, hix, hiso⟩ := hI _ hy hx
      obtain ⟨m'', hm'', ho, hi'', e⟩ := h m hm m' hm' he i hi hix
      refine ⟨m'', hm'', hiso _ ?_ e hi'', ho⟩
      rw [S.compat m'' hm'', ho, ← he]
    · refine ⟨m, hm, rfl, ?_⟩
      by_contra hne
      exact hy ⟨S.out m, S.out m', hne, (S.compat m hm).symm, he.symm⟩
  · refine ⟨m', hm', ?_, rfl⟩
    by_contra hne
    exact hx ⟨S.ins m', hne, (S.compat m' hm').trans he.symm⟩

/-- The necessity witness family. -/
def witnessΓ (ι : X → I) (x : X) (y y₂ : Y) : Set (X × Y) :=
  {p | ι p.1 = ι x ∧ ((p.1 ≠ x ∧ p.2 = y) ∨ p.2 = y₂)}

/-- **T6 (corrected forcing criterion).** Sufficiency is `amalg_of_isolates`; **necessity**
(families of pairs) is by the witness family `witnessΓ`. -/
theorem isolates_iff_forces (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop)) :
    Isolates ι κ q 𝓘 ↔
      ∀ (Γ : Set (X × Y)) (hc : ∀ p ∈ Γ, ι p.1 = κ p.2),
        LocalAmalg (pairS Γ ι κ hc) q 𝓘 → Amalg (pairS Γ ι κ hc) := by
  refine ⟨fun hI Γ hc => amalg_of_isolates (pairS Γ ι κ hc) q 𝓘 hI, fun h => ?_⟩
  rintro x ⟨y, y₂, hne, hy, hy₂⟩ ⟨x₀, hx₀, hx₀ι⟩
  by_contra hno
  push Not at hno
  have hc : ∀ p ∈ witnessΓ ι x y y₂, ι p.1 = κ p.2 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    show ι a = κ b
    rcases hb with ⟨-, hb⟩ | hb
    · rw [show b = y from hb]; exact ha.trans hy.symm
    · rw [show b = y₂ from hb]; exact ha.trans hy₂.symm
  have hL : LocalAmalg (pairS (witnessΓ ι x y y₂) ι κ hc) q 𝓘 := by
    intro m hm m' hm' _ i hi him
    obtain ⟨hmι, -⟩ := hm
    obtain ⟨-, hm'b⟩ := hm'
    rcases hm'b with ⟨-, hm'y⟩ | hm'y
    · by_cases hmx : m.1 = x
      · have hix : i x := by rw [← hmx]; exact him
        obtain ⟨x', hx'ι, hq, hix', hx'ne⟩ := hno i hi hix
        refine ⟨(x', y), ⟨hx'ι, Or.inl ⟨hx'ne, rfl⟩⟩, hm'y.symm, hix', ?_⟩
        show q x' = q m.1
        rw [hmx]; exact hq
      · exact ⟨(m.1, y), ⟨hmι, Or.inl ⟨hmx, rfl⟩⟩, hm'y.symm, him, rfl⟩
    · exact ⟨(m.1, y₂), ⟨hmι, Or.inr rfl⟩, hm'y.symm, him, rfl⟩
  obtain ⟨m'', hm'', e1, e2⟩ := h _ hc hL (x, y₂) ⟨rfl, Or.inr rfl⟩ (x₀, y)
    ⟨hx₀ι, Or.inl ⟨hx₀, rfl⟩⟩ (show ι x = κ y from hy.symm)
  obtain ⟨-, hb⟩ := hm''
  have e1' : m''.1 = x := e1
  have e2' : m''.2 = y := e2
  rcases hb with ⟨h1, -⟩ | h2
  · exact h1 e1'
  · exact hne (e2'.symm.trans h2)

/-- **T6, the statement as first posed is false.** `X = Unit`, `Y = Bool`, one-point interface,
`𝓘 = ∅`: local amalgamation forces amalgamation for every family (a one-point inside fibre
always amalgamates), yet `Isolates` with its second-inside-point clause withdrawn fails. -/
theorem isolates_everywhere_not_necessary :
    ¬ Isolates (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit)
        (∅ : Set (Unit → Prop)) (fun _ => True) ∧
      ∀ (Γ : Set (Unit × Bool)) (hc : ∀ p ∈ Γ, (fun _ : Unit => ()) p.1 = (fun _ : Bool => ()) p.2),
        LocalAmalg (pairS Γ (fun _ : Unit => ()) (fun _ : Bool => ()) hc) (id : Unit → Unit)
            (∅ : Set (Unit → Prop)) →
          Amalg (pairS Γ (fun _ : Unit => ()) (fun _ : Bool => ()) hc) := by
  refine ⟨fun h => ?_, (isolates_iff_forces (fun _ : Unit => ()) (fun _ : Bool => ())
    (id : Unit → Unit) (∅ : Set (Unit → Prop))).1 ?_⟩
  · obtain ⟨i, hi, -⟩ := h () ⟨true, false, by decide, rfl, rfl⟩ trivial
    exact hi
  · rintro x - ⟨x', hne, -⟩
    exact absurd (Subsingleton.elim x' x) hne

/-! ## T7: corollaries as examples -/

/-- A constant question is local for every family under the trivial inside class. -/
theorem localAmalg_const (S : PreSurgery Γ X Y I) (c : A) :
    LocalAmalg S (fun _ => c) {fun _ => True} := by
  intro _ _ m' hm' _ i hi _
  refine ⟨m', hm', rfl, ?_, rfl⟩
  rw [Set.mem_singleton_iff.1 hi]; trivial

theorem fieldEqQ_const (S : PreSurgery Γ X Y I) (c : A) (o : Y → Prop) :
    FieldEqQ S (fun _ => c) (fun _ => True) o :=
  (fieldEqQ_class_iff_localAmalg S _ _).2 (localAmalg_const S c) _ rfl o

theorem diag_not_amalg : ¬ Amalg diagS :=
  fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)

/-- Diagonal of `Bool × Bool`, one-point interface: the constant question is local. -/
theorem diag_const_local : LocalAmalg diagS (fun _ => ()) {fun _ => True} :=
  localAmalg_const diagS ()

/-- ... and the identity question is not. -/
theorem diag_id_not_local : ¬ LocalAmalg diagS id {fun _ => True} :=
  fun h => diag_not_amalg ((amalg_iff_localAmalg_id diagS).2 h)

/-- The same through T6 sufficiency: `id` on `Bool` with `𝓘 = {True}` isolates. -/
theorem diag_id_isolates :
    Isolates diagS.ι diagS.κ (id : Bool → Bool) {fun _ => True} :=
  fun _ _ _ => ⟨_, rfl, trivial, fun _ _ e _ => e⟩

/-- The constant question on `Bool` does not isolate (so by T6 some family is local for it
without amalgamating: the diagonal is one). -/
theorem const_not_isolates :
    ¬ Isolates diagS.ι diagS.κ (fun _ : Bool => ()) {fun _ => True} := by
  intro h
  obtain ⟨i, hi, -, hiso⟩ := h true ⟨true, false, by decide, rfl, rfl⟩ ⟨false, by decide, rfl⟩
  rw [Set.mem_singleton_iff.1 hi] at hiso
  exact absurd (hiso false rfl rfl trivial) (by decide)

/-! ## T8 (dual): all inside evidences, identity question, outside class `𝓞` -/

/-- Exchange the roles of inside and outside. -/
def swapS (S : PreSurgery Γ X Y I) : PreSurgery Γ Y X I :=
  ⟨S.out, S.ins, S.κ, S.ι, fun m hm => (S.compat m hm).symm⟩

theorem amalg_swapS_iff (S : PreSurgery Γ X Y I) : Amalg (swapS S) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    obtain ⟨m'', hm'', e1, e2⟩ := h m' hm' m hm he.symm
    exact ⟨m'', hm'', e2, e1⟩
  · intro h m hm m' hm' he
    obtain ⟨m'', hm'', e1, e2⟩ := h m' hm' m hm he.symm
    exact ⟨m'', hm'', e2, e1⟩

/-- Field locality for the identity question, all inside evidences and the outside evidences of
a class `𝓞` is local amalgamation of the exchanged pre-surgery for a constant question and the
class `𝓞`: every matching pair has a member with the inside part of the first and an outside part
satisfying the evidence the second satisfies. -/
theorem fieldEqQ_dual_iff (S : PreSurgery Γ X Y I) (𝓞 : Set (Y → Prop)) :
    (∀ i, ∀ o ∈ 𝓞, FieldEqQ S id i o) ↔ LocalAmalg (swapS S) (fun _ => ()) 𝓞 := by
  constructor
  · intro h m' hm' m hm he o ho hom'
    obtain ⟨m'', hm'', hi, ho'', -⟩ :=
      (fieldEqQ_iff S id _ o).1 (h (· = S.ins m) o ho) m hm m' hm' rfl hom' he.symm
    exact ⟨m'', hm'', hi, ho'', rfl⟩
  · intro h i o ho
    rw [fieldEqQ_iff]
    intro m hm m' hm' hi hom' he
    obtain ⟨m'', hm'', e, ho'', -⟩ := h m' hm' m hm he.symm o ho hom'
    have e' : S.ins m'' = S.ins m := e
    exact ⟨m'', hm'', by rw [e']; exact hi, ho'', e'⟩

/-- **T8, sufficiency (any carrier).** If `𝓞` isolates each outside point within its
interface fibre wherever both fibres have two points, outside-restricted field locality for the
identity question (all inside evidences) forces amalgamation. -/
theorem amalg_of_dual_isolates (S : PreSurgery Γ X Y I) (𝓞 : Set (Y → Prop))
    (hI : Isolates S.κ S.ι (fun _ => ()) 𝓞) (h : ∀ i, ∀ o ∈ 𝓞, FieldEqQ S id i o) :
    Amalg S :=
  (amalg_swapS_iff S).1 (amalg_of_isolates (swapS S) _ 𝓞 hI ((fieldEqQ_dual_iff S 𝓞).1 h))

/-- **T8 (dual forcing criterion), families of pairs.** -/
theorem dual_isolates_iff_forces (ι : X → I) (κ : Y → I) (𝓞 : Set (Y → Prop)) :
    Isolates κ ι (fun _ => ()) 𝓞 ↔
      ∀ (Γ : Set (X × Y)) (hc : ∀ p ∈ Γ, ι p.1 = κ p.2),
        (∀ i, ∀ o ∈ 𝓞, FieldEqQ (pairS Γ ι κ hc) id i o) → Amalg (pairS Γ ι κ hc) := by
  refine ⟨fun hI Γ hc => amalg_of_dual_isolates (pairS Γ ι κ hc) 𝓞 hI, fun h => ?_⟩
  apply (isolates_iff_forces _ _ _ _).2
  intro Γ hc hL
  let Γ' : Set (X × Y) := {p | (p.2, p.1) ∈ Γ}
  have hc' : ∀ p ∈ Γ', ι p.1 = κ p.2 := fun p hp => (hc _ hp).symm
  have hD : LocalAmalg (swapS (pairS Γ' ι κ hc')) (fun _ => ()) 𝓞 := by
    intro m' hm' m hm he o ho hom'
    obtain ⟨m'', hm'', e, ho'', -⟩ :=
      hL (m'.2, m'.1) hm' (m.2, m.1) hm (show κ m'.2 = ι m.1 from he) o ho hom'
    exact ⟨(m''.2, m''.1), hm'', e, ho'', rfl⟩
  have hA := h Γ' hc' ((fieldEqQ_dual_iff _ 𝓞).2 hD)
  intro m hm m' hm' he
  obtain ⟨c, hcΓ, e1, e2⟩ :=
    hA (m'.2, m'.1) hm' (m.2, m.1) hm (show ι m'.2 = κ m.1 from he.symm)
  exact ⟨(c.2, c.1), hcΓ, e2, e1⟩

end B001.Local
