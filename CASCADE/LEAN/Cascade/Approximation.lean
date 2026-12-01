import Cascade.Supply
import Cascade.Family.Hull
import Cascade.Agreement

/-!
# Cascade.Approximation — bounds on a family, and what they settle about its answer field

Often the family that a record warrants is not available as a set one can compute with.  What is
available are two families around it: an **inner** family `L` of situations established as admissible
(each one witnessed), and an **outer** family `U` of situations not excluded (a sound
over-approximation).  `Bounds L Γ U` says `L ⊆ Γ ⊆ U`.  What the bounds settle follows from one law —
the answer field is monotone in the family (`Cascade.Answer.Field.mono`); that nothing finer follows is
shown by constructing families between the bounds (`field_attained`); possibility over the compatible
families is the two-search theorem for intervals of sets (`Cascade.Family.interval_exact`); the language
form uses `Cascade.Agreement.image_eq_iff_fields`, and transport along traces the trace law.

1. **What bounds settle** (`field_bounds`, from `Cascade.Answer.Field.mono`).  Exclusion by the outer family is safe (`excluded`); a
   witness in the inner family establishes a possibility (`witnessed`) and that the target is nonempty
   (`nonempty_of_inner`); two different answers in the inner family establish underdetermination
   (`underdetermined_of_inner`).  Agreement of the outer family gives only "`a`, if anything is
   admissible" (`oneSided_of_outer`); it determines `a` once the target is known to be nonempty
   (`determined_of_outer`), in particular once the inner family has a member (`determined_of_bounds`).
2. **What bounds do not settle** (countermodels).  Outer possibility may be spurious
   (`outer_possibility_spurious`); absence from the inner family is not impossibility
   (`inner_absence_not_impossible`); outer agreement over an empty target is not a determined answer
   (`outer_agreement_empty_target`).
3. **The bounds are exact information.**  For `L ⊆ U`, a set of answers is the field of some family
   between them iff it lies between their fields (`field_attained`).  So nothing finer than the pair of
   fields follows from the bounds, and the target's field is settled iff the two fields coincide
   (`settled_iff`); over *every* question, iff `L = U` (`settled_all_iff`); over the questions of a
   question language, iff `L` and `U` have the same image under its joint view (`settled_language_iff`).
4. **Approximation is inquiry about the family.**  The families compatible with the bounds form the
   interval `between L U`.  "Is `a` possible?" is monotone along inclusion, so the two-search theorem
   decides it over that interval at its two ends (`possible_iff`); and the exact answer field of the
   question "what is the field?" over the interval is the interval of answer sets between the inner and
   the outer field (`field_of_fields`).  An approximate indication is therefore an exact answer about the
   bounds, not an answer about the target.
5. **Carriers, operations, supply.**  Bounds through traces when carriers differ (`witnessed_along`,
   `bounded_along`); bounds are kept by acceptance of evidence (`Bounds.restrict`), by expansion
   (`Bounds.expand`) and along traces (`Bounds.image`), and two bounds of one target combine
   (`Bounds.combine`).  On a premise record, the family under fewer premises is an outer family, and the
   family under added premises is an inner one (`famOf_bounds`): what added supply makes possible stays
   possible without it, while what added supply determines need not be determined without it
   (`added_supply_determines_not_record`).
6. **Listed bounds, executable.**  `evalBounds` first checks that the inner list lies in the outer one
   and reports `inconsistent` otherwise (`evalBounds_inconsistent_iff`); it then computes an exact verdict
   when the bounds settle it, a one-sided answer, or the established and the possible answers.  Each
   outcome is sound for every target between the lists (`evalBounds_sound`), and the verdict is exact iff
   the bounds settle the field (`evalBounds_exact_iff`); any other outcome comes with two families between
   the lists whose fields differ (`evalBounds_unsettled`, `evalBounds_between_unsettled`).

What establishes the bounds from a record — that every member of `L` is admissible, that `U` excludes
nothing admissible — is supply, not a theorem of this module.
-/

namespace Cascade.Approximation
open Cascade.Answer Cascade.Family

section Bounds
variable {M A : Type}

/-- `L` and `U` **bound** the family `Γ`: `L ⊆ Γ ⊆ U`. -/
def Bounds (L Γ U : Set M) : Prop := L ⊆ Γ ∧ Γ ⊆ U

variable {L Γ U : Set M} {q : M → A} {a : A}

/-! ## 1. What bounds settle -/

theorem field_bounds (h : Bounds L Γ U) (q : M → A) : Field L q ⊆ Field Γ q ∧ Field Γ q ⊆ Field U q :=
  ⟨Field.mono h.1 q, Field.mono h.2 q⟩

/-- **Exclusion by the outer family is safe.** -/
theorem excluded (h : Bounds L Γ U) (ha : a ∉ Field U q) : a ∉ Field Γ q :=
  fun h' => ha ((field_bounds h q).2 h')

/-- **A witness in the inner family establishes a possibility.** -/
theorem witnessed (h : Bounds L Γ U) (ha : a ∈ Field L q) : a ∈ Field Γ q := (field_bounds h q).1 ha

theorem nonempty_of_inner (h : Bounds L Γ U) (hL : L.Nonempty) : Γ.Nonempty := hL.mono h.1

/-- Two different realized answers in the inner family establish underdetermination. -/
theorem underdetermined_of_inner (h : Bounds L Γ U) (hL : Field.Underdetermined L q) :
    Field.Underdetermined Γ q := by
  obtain ⟨m₁, h₁, m₂, h₂, hne⟩ := hL; exact ⟨m₁, h.1 h₁, m₂, h.1 h₂, hne⟩

/-- **Agreement of the outer family is one-sided**: "`a`, if anything is admissible". -/
theorem oneSided_of_outer (h : Bounds L Γ U) (hU : ∀ m ∈ U, q m = a) : Field Γ q ⊆ {a} := by
  rintro _ ⟨m, hm, rfl⟩; exact hU m (h.2 hm)

theorem determined_of_outer (h : Bounds L Γ U) (hU : ∀ m ∈ U, q m = a) (hΓ : Γ.Nonempty) :
    Field.Determined Γ q a := ⟨hΓ, fun m hm => hU m (h.2 hm)⟩

/-- With one witness, outer agreement determines the answer. -/
theorem determined_of_bounds (h : Bounds L Γ U) (hU : ∀ m ∈ U, q m = a) (hL : L.Nonempty) :
    Field.Determined Γ q a := determined_of_outer h hU (nonempty_of_inner h hL)

/-- An empty outer family certifies that nothing is admissible. -/
theorem empty_of_outer (h : Bounds L Γ U) (hU : U = ∅) : Γ = ∅ :=
  Set.eq_empty_of_subset_empty (hU ▸ h.2)

/-! ## 2. What bounds do not settle -/

/-- **Outer possibility may be spurious.** -/
theorem outer_possibility_spurious :
    ∃ L Γ U : Set Bool, Bounds L Γ U ∧ true ∈ Field U id ∧ true ∉ Field Γ id := by
  refine ⟨∅, {false}, Set.univ, ⟨Set.empty_subset _, Set.subset_univ _⟩, ⟨true, trivial, rfl⟩, ?_⟩
  rintro ⟨m, hm, he⟩
  simp only [Set.mem_singleton_iff] at hm
  subst hm; exact absurd he (by decide)

/-- **Absence from the inner family is not impossibility.** -/
theorem inner_absence_not_impossible :
    ∃ L Γ U : Set Bool, Bounds L Γ U ∧ true ∉ Field L id ∧ true ∈ Field Γ id := by
  refine ⟨{false}, Set.univ, Set.univ, ⟨Set.subset_univ _, le_rfl⟩, ?_, ⟨true, trivial, rfl⟩⟩
  rintro ⟨m, hm, he⟩
  simp only [Set.mem_singleton_iff] at hm
  subst hm; exact absurd he (by decide)

/-- **Outer agreement over an empty target is not a determined answer**: the target's field is empty. -/
theorem outer_agreement_empty_target :
    ∃ L Γ U : Set Bool, Bounds L Γ U ∧ (∀ m ∈ U, (fun _ : Bool => true) m = true) ∧
      Field Γ (fun _ : Bool => true) = ∅ ∧ ¬ Field.Determined Γ (fun _ : Bool => true) true :=
  ⟨∅, ∅, Set.univ, ⟨le_rfl, Set.empty_subset _⟩, fun _ _ => rfl, Set.image_empty _,
    fun h => h.1.ne_empty rfl⟩

/-! ## 3. The bounds are exact information -/

/-- **Every field between the bounds' fields is attained.**  For `L ⊆ U`, a set of answers `F` is the
field of some family between `L` and `U` iff `Field L q ⊆ F ⊆ Field U q`. -/
theorem field_attained {L U : Set M} (hLU : L ⊆ U) (q : M → A) (F : Set A) :
    (∃ Γ, Bounds L Γ U ∧ Field Γ q = F) ↔ Field L q ⊆ F ∧ F ⊆ Field U q := by
  constructor
  · rintro ⟨Γ, h, rfl⟩; exact field_bounds h q
  · rintro ⟨hL, hU⟩
    refine ⟨L ∪ {m | m ∈ U ∧ q m ∈ F}, ⟨Set.subset_union_left, Set.union_subset hLU fun m hm => hm.1⟩, ?_⟩
    ext b
    constructor
    · rintro ⟨m, hm | hm, rfl⟩
      · exact hL ⟨m, hm, rfl⟩
      · exact hm.2
    · intro hb
      obtain ⟨m, hm, rfl⟩ := hU hb
      exact ⟨m, Or.inr ⟨hm, hb⟩, rfl⟩

/-- **The bounds settle the target's field iff the inner and the outer field coincide.** -/
theorem settled_iff {L U : Set M} (hLU : L ⊆ U) (q : M → A) :
    (∀ Γ, Bounds L Γ U → Field Γ q = Field U q) ↔ Field L q = Field U q := by
  constructor
  · intro h; exact h L ⟨le_rfl, hLU⟩
  · intro h Γ hΓ
    exact le_antisymm (field_bounds hΓ q).2 (h ▸ (field_bounds hΓ q).1)

/-- **Over every question, the bounds settle every field only when they coincide** (the identity
question sees the difference). -/
theorem settled_all_iff {L U : Set M} :
    (∀ (B : Type) (q : M → B), Field L q = Field U q) ↔ L = U := by
  constructor
  · intro h; simpa [Field] using h M id
  · rintro rfl B q; rfl

/-- **Over a question language** (observations `obs`), the bounds settle the field of every question
read through the language iff the inner and the outer family have the same image under its joint view
(`Cascade.Agreement.image_eq_iff_fields`). -/
theorem settled_language_iff {ι α : Type} (obs : ι → M → α) (L U : Set M) :
    (∀ g : (ι → α) → Prop, Field L (g ∘ Cascade.Agreement.view obs) =
        Field U (g ∘ Cascade.Agreement.view obs)) ↔
      Cascade.Agreement.view obs '' L = Cascade.Agreement.view obs '' U :=
  (Cascade.Agreement.image_eq_iff_fields obs L U).symm

/-! ## 4. Approximation is inquiry about the family -/

/-- The families compatible with bounds: the interval `[L, U]` of families. -/
def between (L U : Set M) : Set (Set M) := {Γ | Bounds L Γ U}

theorem between_eq_conc (L U : Set M) : between L U = conc (OrderDual.toDual L, U) := rfl

/-- **The two-search theorem over the interval of families.**  "Is `a` possible?" holds for some
compatible family iff it holds for the outer one, and fails for some compatible family iff it fails for
the inner one (`Cascade.Family.interval_exact` for the monotone question `Γ ↦ a ∈ Field Γ q`). -/
theorem possible_iff {L U : Set M} (hLU : L ⊆ U) (q : M → A) (a : A) :
    ((∃ Γ ∈ between L U, a ∈ Field Γ q) ↔ a ∈ Field U q) ∧
      ((∃ Γ ∈ between L U, a ∉ Field Γ q) ↔ a ∉ Field L q) :=
  interval_exact hLU (fun _ _ hXY ha => Field.mono hXY q ha)

/-- **The exact answer of "what is the field?" over the compatible families** is the interval of answer
sets between the inner and the outer field. -/
theorem field_of_fields {L U : Set M} (hLU : L ⊆ U) (q : M → A) :
    Field (between L U) (fun Γ => Field Γ q) = Set.Icc (Field L q) (Field U q) := by
  ext F
  rw [Field.mem_iff, Set.mem_Icc, ← field_attained hLU q F]
  rfl

/-! ## 5. Carriers, operations, supply -/

/-- **Witnesses on another carrier.**  If `f` carries the witnesses `L'` into the target, every answer
they realize through `f` is possible for the target. -/
theorem witnessed_along {M' : Type} {L' : Set M'} {f : M' → M} (h : f '' L' ⊆ Γ) (q : M → A) :
    Field L' (q ∘ f) ⊆ Field Γ q := by
  rw [Field.comp]; exact Field.mono h q

/-- **An outer family on another carrier.**  If `ρ` carries the target into `U'` and the question
factors through `ρ` on the target, the field of the factor over `U'` bounds the target's field. -/
theorem bounded_along {M' : Type} {U' : Set M'} {ρ : M → M'} {q' : M' → A}
    (h : ρ '' Γ ⊆ U') (hq : ∀ m ∈ Γ, q m = q' (ρ m)) : Field Γ q ⊆ Field U' q' := by
  rw [field_view hq]; exact Field.mono h q'

/-- Accepting evidence keeps bounds. -/
theorem Bounds.restrict (h : Bounds L Γ U) (e : M → Prop) :
    Bounds (Cascade.Family.restrict L e) (Cascade.Family.restrict Γ e) (Cascade.Family.restrict U e) :=
  ⟨fun _ hm => ⟨h.1 hm.1, hm.2⟩, fun _ hm => ⟨h.2 hm.1, hm.2⟩⟩

/-- Expansion by added vocabulary keeps bounds. -/
theorem Bounds.expand {X : Type} (h : Bounds L Γ U) (I : M → Set X) :
    Bounds (Cascade.Family.expand L I) (Cascade.Family.expand Γ I) (Cascade.Family.expand U I) :=
  ⟨fun _ hm => ⟨h.1 hm.1, hm.2⟩, fun _ hm => ⟨h.2 hm.1, hm.2⟩⟩

/-- Bounds are carried along a trace. -/
theorem Bounds.image {M' : Type} (h : Bounds L Γ U) (f : M → M') : Bounds (f '' L) (f '' Γ) (f '' U) :=
  ⟨Set.image_mono h.1, Set.image_mono h.2⟩

/-- Two bounds of one target combine into a tighter one. -/
theorem Bounds.combine {L' U' : Set M} (h : Bounds L Γ U) (h' : Bounds L' Γ U') :
    Bounds (L ∪ L') Γ (U ∩ U') :=
  ⟨Set.union_subset h.1 h'.1, Set.subset_inter h.2 h'.2⟩

/-- **Fewer premises give an outer family, more premises an inner one.**  On a premise record, the
family under a sublist `ps` of the premises `rs` bounds it from outside, and the family under added
premises `rs ++ hs` bounds it from inside. -/
theorem famOf_bounds (base : Set M) {ps rs : List (M → Prop)} (hs : List (M → Prop)) (hsub : ∀ p ∈ ps, p ∈ rs) :
    Bounds (Cascade.Supply.famOf base (rs ++ hs)) (Cascade.Supply.famOf base rs) (Cascade.Supply.famOf base ps) :=
  ⟨fun _ hm => ⟨hm.1, fun r hr => hm.2 r (List.mem_append_left _ hr)⟩,
    fun _ hm => ⟨hm.1, fun p hp => hm.2 p (hsub p hp)⟩⟩

/-- **What added supply determines need not be determined without it.**  Over two situations, the
recorded premises leave the question open, while one added premise determines it. -/
theorem added_supply_determines_not_record :
    ∃ (base : Set Bool) (rs hs : List (Bool → Prop)),
      Field.Determined (Cascade.Supply.famOf base (rs ++ hs)) id true ∧
        Field.Underdetermined (Cascade.Supply.famOf base rs) id := by
  refine ⟨Set.univ, [], [fun b => b = true], ⟨⟨true, trivial, ?_⟩, ?_⟩, ?_⟩
  · intro p hp; simp at hp; subst hp; rfl
  · intro m hm; exact hm.2 (fun b => b = true) (by simp)
  · exact ⟨true, ⟨trivial, by simp⟩, false, ⟨trivial, by simp⟩, by decide⟩

end Bounds

/-! ## 6. Listed bounds, executable -/

section Listed
variable {M A : Type} [DecidableEq A]

/-- What an inner and an outer list say about a question. -/
inductive Bounded (A : Type) where
  /-- the bounds settle the verdict -/
  | exact (v : Cascade.Listed.Verdict A)
  /-- "`a`, if anything is admissible": every outer situation answers `a`, and no inner witness -/
  | oneSided (a : A)
  /-- the answers established by the inner list and those not excluded by the outer list -/
  | between (established possible : List A)
  /-- the lists bound no family: some inner situation is not an outer one -/
  | inconsistent
  deriving Repr

/-- The evaluation of two lists already known to be nested. -/
def evalCore (Ls Us : List M) (q : M → A) : Bounded A :=
  if Us = [] then .exact .noAdmissible
  else if Ls ≠ [] ∧ ∀ b ∈ Cascade.Listed.answers Us q, b ∈ Cascade.Listed.answers Ls q then
    .exact (Cascade.Listed.eval Us q)
  else match Cascade.Listed.answers Us q with
    | [a] => .oneSided a
    | _ => .between (Cascade.Listed.answers Ls q) (Cascade.Listed.answers Us q)

/-- **Listed bounds.**  Check that the inner list lies in the outer one, then two listed evaluations: the
inner list's answers and the outer list's. -/
def evalBounds [DecidableEq M] (Ls Us : List M) (q : M → A) : Bounded A :=
  if Ls.all (fun m => decide (m ∈ Us)) then evalCore Ls Us q else .inconsistent

/-- The set of situations of a list. -/
def setOf (ws : List M) : Set M := {m | m ∈ ws}

theorem field_setOf (ws : List M) (q : M → A) : Field (setOf ws) q = {b | b ∈ Cascade.Listed.answers ws q} := by
  ext b; rw [Field.mem_iff, Set.mem_ofPred_eq, Cascade.Listed.mem_answers]; rfl

/-- What each outcome of `evalBounds` asserts about a target family. -/
def Bounded.Sound : Bounded A → Set M → (M → A) → Prop
  | .exact .noAdmissible, Γ, _ => Γ = ∅
  | .exact (.determined a), Γ, q => Field.Determined Γ q a
  | .exact (.underdetermined l), Γ, q => Field Γ q = {b | b ∈ l} ∧ Field.Underdetermined Γ q
  | .oneSided a, Γ, q => Field Γ q ⊆ {a}
  | .between e p, Γ, q => {b | b ∈ e} ⊆ Field Γ q ∧ Field Γ q ⊆ {b | b ∈ p}
  | .inconsistent, _, _ => False

theorem all_mem_iff [DecidableEq M] {Ls Us : List M} :
    Ls.all (fun m => decide (m ∈ Us)) = true ↔ ∀ m ∈ Ls, m ∈ Us := by
  simp [List.all_eq_true]

theorem evalCore_sound {Ls Us : List M} {Γ : Set M} (h : Bounds (setOf Ls) Γ (setOf Us)) (q : M → A) :
    (evalCore Ls Us q).Sound Γ q := by
  have hb := field_bounds h q
  rw [field_setOf, field_setOf] at hb
  unfold evalCore
  split_ifs with hU hLU
  · subst hU
    exact Set.eq_empty_of_subset_empty fun m hm => by
      have := h.2 hm; simp [setOf] at this
  · -- the inner and outer answers coincide
    obtain ⟨hLne, hsub⟩ := hLU
    have hF : Field Γ q = {b | b ∈ Cascade.Listed.answers Us q} :=
      le_antisymm hb.2 fun b hb' => hb.1 (hsub b hb')
    have hΓne : Γ.Nonempty := by
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil Ls hLne; exact ⟨m, h.1 hm⟩
    cases hv : Cascade.Listed.eval Us q with
    | noAdmissible => exact absurd ((Cascade.Listed.eval_noAdmissible_iff Us q).1 hv) hU
    | determined a =>
      rw [Cascade.Listed.eval_determined_iff] at hv
      refine ⟨hΓne, fun m hm => ?_⟩
      have : q m ∈ Field Γ q := ⟨m, hm, rfl⟩
      rw [hF, Set.mem_ofPred_eq, Cascade.Listed.mem_answers] at this
      obtain ⟨w, hw, he⟩ := this
      rw [← he]; exact hv.2 w hw
    | underdetermined l =>
      refine ⟨?_, ?_⟩
      · rw [hF, Cascade.Listed.eval_underdetermined_eq hv]
      · have hu : ∃ l, Cascade.Listed.eval Us q = .underdetermined l := ⟨l, hv⟩
        rw [Cascade.Listed.eval_underdetermined_iff] at hu
        obtain ⟨w₁, h₁, w₂, h₂, hne⟩ := hu
        have e₁ : q w₁ ∈ Field Γ q := by
          rw [hF, Set.mem_ofPred_eq, Cascade.Listed.mem_answers]; exact ⟨w₁, h₁, rfl⟩
        have e₂ : q w₂ ∈ Field Γ q := by
          rw [hF, Set.mem_ofPred_eq, Cascade.Listed.mem_answers]; exact ⟨w₂, h₂, rfl⟩
        obtain ⟨m₁, hm₁, he₁⟩ := e₁
        obtain ⟨m₂, hm₂, he₂⟩ := e₂
        exact ⟨m₁, hm₁, m₂, hm₂, by rw [he₁, he₂]; exact hne⟩
  · split
    · rename_i a hpa
      intro b hb'
      have := hb.2 hb'
      rw [Set.mem_ofPred_eq, hpa] at this
      simpa using this
    · exact ⟨hb.1, hb.2⟩

/-- **Every outcome is sound for every family between the lists**; in particular `inconsistent` is never
returned for lists that bound a family. -/
theorem evalBounds_sound [DecidableEq M] {Ls Us : List M} {Γ : Set M} (h : Bounds (setOf Ls) Γ (setOf Us))
    (q : M → A) : (evalBounds Ls Us q).Sound Γ q := by
  have hLU : ∀ m ∈ Ls, m ∈ Us := fun m hm => h.2 (h.1 hm)
  unfold evalBounds
  rw [ite_eq_left (all_mem_iff.2 hLU)]
  exact evalCore_sound h q

/-- `inconsistent` exactly when some inner situation is not an outer one. -/
theorem evalBounds_inconsistent_iff [DecidableEq M] {Ls Us : List M} (q : M → A) :
    evalBounds Ls Us q = .inconsistent ↔ ¬ ∀ m ∈ Ls, m ∈ Us := by
  unfold evalBounds
  by_cases hc : Ls.all (fun m => decide (m ∈ Us)) = true
  · rw [ite_eq_left hc]
    constructor
    · intro h; exfalso; revert h; unfold evalCore
      split_ifs
      · simp
      · simp
      · split <;> simp
    · intro h; exact absurd (all_mem_iff.1 hc) h
  · rw [ite_eq_right hc]; exact ⟨fun _ => fun h => hc (all_mem_iff.2 h), fun _ => rfl⟩

/-- Two lists whose answer sets differ, when the outer list is nonempty and its answers are not all
established by a nonempty inner list. -/
theorem answers_ne_of_unsettled {Ls Us : List M} {q : M → A} (hU : Us ≠ [])
    (hLs : ¬ (Ls ≠ [] ∧ ∀ b ∈ Cascade.Listed.answers Us q, b ∈ Cascade.Listed.answers Ls q)) :
    {b | b ∈ Cascade.Listed.answers Ls q} ≠ {b | b ∈ Cascade.Listed.answers Us q} := by
  intro hEq
  by_cases hL : Ls = []
  · subst hL
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil Us hU
    have : q m ∈ ({b | b ∈ Cascade.Listed.answers Us q} : Set A) := by
      simp only [Set.mem_ofPred_eq, Cascade.Listed.mem_answers]; exact ⟨m, hm, rfl⟩
    rw [← hEq] at this
    simp [Cascade.Listed.answers] at this
  · apply hLs
    refine ⟨hL, fun b hb => ?_⟩
    have : b ∈ ({b | b ∈ Cascade.Listed.answers Us q} : Set A) := hb
    rw [← hEq] at this; exact this

/-- **`evalBounds` returns an exact verdict iff the bounds settle the field** (for nested lists): any other
outcome comes with two families between the lists whose fields differ. -/
theorem evalBounds_exact_iff [DecidableEq M] {Ls Us : List M} (hLU : ∀ m ∈ Ls, m ∈ Us) (q : M → A) :
    (∃ v, evalBounds Ls Us q = .exact v) ↔ Field (setOf Ls) q = Field (setOf Us) q := by
  rw [field_setOf, field_setOf]
  unfold evalBounds
  rw [ite_eq_left (all_mem_iff.2 hLU)]
  unfold evalCore
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with hU hLs
    · subst hU
      have hL : Ls = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm => by simpa using hLU m hm
      subst hL; rfl
    · ext b; exact ⟨fun hb => by
          have := Cascade.Listed.mem_answers.1 hb
          obtain ⟨w, hw, rfl⟩ := this
          exact Cascade.Listed.mem_answers.2 ⟨w, hLU w hw, rfl⟩,
        fun hb => hLs.2 b hb⟩
    · split at hv <;> simp at hv
  · intro hEq
    by_cases hU : Us = []
    · exact ⟨_, ite_eq_left hU⟩
    · by_cases hLs : Ls ≠ [] ∧ ∀ b ∈ Cascade.Listed.answers Us q, b ∈ Cascade.Listed.answers Ls q
      · exact ⟨_, by rw [ite_eq_right hU, ite_eq_left hLs]⟩
      · exact absurd hEq (answers_ne_of_unsettled hU hLs)

/-- **Any outcome other than an exact verdict leaves the field unsettled**: two families between the lists
have different fields. -/
theorem evalBounds_unsettled [DecidableEq M] {Ls Us : List M} (hLU : ∀ m ∈ Ls, m ∈ Us) (q : M → A)
    (h : ∀ v, evalBounds Ls Us q ≠ .exact v) :
    ∃ Γ₁ Γ₂, Bounds (setOf Ls) Γ₁ (setOf Us) ∧ Bounds (setOf Ls) Γ₂ (setOf Us) ∧ Field Γ₁ q ≠ Field Γ₂ q :=
  ⟨setOf Ls, setOf Us, ⟨le_rfl, fun m hm => hLU m hm⟩, ⟨fun m hm => hLU m hm, le_rfl⟩,
    fun hEq => by obtain ⟨v, hv⟩ := (evalBounds_exact_iff hLU q).2 hEq; exact h v hv⟩

/-- In particular **answer lists are reported only when the bounds do not settle the field**. -/
theorem evalBounds_between_unsettled [DecidableEq M] {Ls Us : List M} (hLU : ∀ m ∈ Ls, m ∈ Us) (q : M → A)
    {e p : List A} (h : evalBounds Ls Us q = .between e p) :
    ∃ Γ₁ Γ₂, Bounds (setOf Ls) Γ₁ (setOf Us) ∧ Bounds (setOf Ls) Γ₂ (setOf Us) ∧ Field Γ₁ q ≠ Field Γ₂ q :=
  evalBounds_unsettled hLU q fun v hv => by rw [h] at hv; cases hv

end Listed

end Cascade.Approximation
