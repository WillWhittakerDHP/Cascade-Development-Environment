import CascadeMemory.Causation.Actual.MinimalEdits

/-!
# The Halpern–Pearl clauses in a model with roots only

The clauses are stated for a structural model given by its solutions under interventions.  In a model with
finitely many independent roots and one effect variable, a single root is a cause, minimality among sets of variables
included (AC3), exactly when it is an original, updated or modified cause of the effect at the actual values
(`flat_singleton_iff`).  Minimality is automatic for a single variable in every model where setting variables to
their actual values changes nothing (`minimal_singleton_iff`).

`Cascade.Causation.Actual.StructuralModel.Updated`, `Cascade.Causation.Actual.StructuralModel.Original` and
`Cascade.Causation.Actual.StructuralModel.Modified` state the clauses AC1 and AC2 of Definition 2.1 of SRC-0251
(Halpern 2015, arXiv 1505.00162v1, pp. 3-4) in the updated, original and modified version, for a model given by any
solution function; the minimality AC3 is stated separately.
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.StructuralModel

open MinimalEdits

section Clauses

variable {V : Type*} [DecidableEq V] {β : V → Type*}

/-- Set the variables in `S` to their values in `x`, over the intervention `I`. -/
def setTo (S : Finset V) (x : ∀ v, β v) (I : ∀ v, Option (β v)) : ∀ v, Option (β v) :=
  fun v => if v ∈ S then some (x v) else I v

variable (sol : (∀ v, Option (β v)) → ∀ v, β v) (φ : (∀ v, β v) → Prop)

/-- The values when nothing is set. -/
def actual : ∀ v, β v := sol fun _ => none

/-- AC1, AC2(a) and AC2(b) for the set `X` of variables at their actual values: `W` is set as a whole, and any other
variables are restored. -/
def Original (X : Finset V) : Prop :=
  φ (actual sol) ∧ ∃ W, Disjoint X W ∧ ∃ x w, ¬ φ (sol (setTo X x (setTo W w fun _ => none))) ∧
    ∀ Z, Disjoint Z (X ∪ W) →
      φ (sol (setTo X (actual sol) (setTo W w (setTo Z (actual sol) fun _ => none))))

/-- AC1, AC2(a) and AC2(bᵘ): as `Original`, for every part of `W`. -/
def Updated (X : Finset V) : Prop :=
  φ (actual sol) ∧ ∃ W, Disjoint X W ∧ ∃ x w, ¬ φ (sol (setTo X x (setTo W w fun _ => none))) ∧
    ∀ W' ⊆ W, ∀ Z, Disjoint Z (X ∪ W) →
      φ (sol (setTo X (actual sol) (setTo W' w (setTo Z (actual sol) fun _ => none))))

/-- AC1 and AC2(aᵐ): `W` is held at its actual values. -/
def Modified (X : Finset V) : Prop :=
  φ (actual sol) ∧ ∃ W, Disjoint X W ∧ ∃ x, ¬ φ (sol (setTo X x (setTo W (actual sol) fun _ => none)))

variable {sol φ}

theorem minimal_singleton_iff (v : V) :
    (Minimal (Original sol φ) {v} ↔ Original sol φ {v}) ∧ (Minimal (Updated sol φ) {v} ↔ Updated sol φ {v}) ∧
      ((∀ W, sol (setTo W (actual sol) fun _ => none) = actual sol) →
        (Minimal (Modified sol φ) {v} ↔ Modified sol φ {v})) := by
  have single {P : Finset V → Prop} (h : ¬ P ∅) : Minimal P {v} ↔ P {v} :=
    ⟨fun hv => hv.1, fun hv => ⟨hv, fun _ hS hSv =>
      ((Finset.subset_singleton_iff.1 hSv).resolve_left fun he => h (he ▸ hS)).ge⟩⟩
  have e0 (x : ∀ v, β v) (I) : setTo ∅ x I = I := by funext v; simp [setTo]
  refine ⟨single ?_, single ?_, fun hs => single ?_⟩
  · exact fun ⟨_, V, _, x, w, h, hall⟩ => h (by simpa only [e0] using hall ∅ (by simp))
  · exact fun ⟨_, V, _, x, w, h, hall⟩ => h (by simpa only [e0] using hall V subset_rfl ∅ (by simp))
  · exact fun ⟨ha, V, _, x, h⟩ => h (by rwa [e0, hs])

end Clauses

variable {ι : Type*} {α : ι → Type}

/-- The roots `some i` and the effect variable `none`. -/
def Val (α : ι → Type) : Option ι → Type
  | none => Prop
  | some i => α i

/-- Roots actually at `a`, and the effect variable with the equation `f`. -/
def flat (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (I : ∀ v, Option (Val α v)) : ∀ v, Val α v
  | none => (I none).getD (f fun i => (I (some i)).getD (a i))
  | some i => (I (some i)).getD (a i)

variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (α i)]

/-- The values of the roots. -/
def roots (y : ∀ v, Val α v) : ∀ i, α i := fun i => y (some i)

/-- The effect variable is true. -/
def Holds (y : ∀ v, Val α v) : Prop := y none

omit [Fintype ι] [∀ i, DecidableEq (α i)] in
theorem holds_flat (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) (W Z : Finset (Option ι)) (x w : ∀ v, Val α v) :
    let y := flat f a (setTo {some i} x (setTo W w (setTo Z (actual (flat f a)) fun _ => none)))
    (none ∈ W → (Holds y ↔ Holds w)) ∧ (none ∉ W → none ∈ Z → (Holds y ↔ f a)) ∧ (none ∉ W → none ∉ Z →
      (Holds y ↔ f (Function.update (patch a (roots w) W.eraseNone) i (roots x i)))) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · simp only [Holds, flat, setTo, Finset.mem_singleton, reduceCtorEq, h, if_true, if_false]; rfl
  · simp only [Holds, flat, setTo, Finset.mem_singleton, reduceCtorEq, h, h', if_true, if_false]; rfl
  · simp only [Holds, flat, setTo, Finset.mem_singleton, reduceCtorEq, h, h', if_false]
    refine iff_of_eq (congrArg f (funext fun j => ?_))
    by_cases h1 : j = i
    · subst h1; simp only [if_true, Function.update_self]; rfl
    · by_cases h2 : some j ∈ W <;> by_cases h3 : some j ∈ Z <;> simp only [Option.some.injEq, h1, h2, h3, if_true,
        if_false, ne_eq, not_false_eq_true, Function.update_of_ne, patch_apply, Finset.mem_eraseNone] <;> rfl

omit [Fintype ι] [∀ i, DecidableEq (α i)] in
theorem flat_setTo_actual (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (W : Finset (Option ι)) :
    flat f a (setTo W (actual (flat f a)) fun _ => none) = actual (flat f a) := by
  have e (i : ι) : (setTo W (actual (flat f a)) (fun _ => none) (some i)).getD (a i) = a i := by
    unfold setTo; split_ifs <;> rfl
  funext v
  cases v with
  | some i => exact e i
  | none =>
    simp only [flat, e]
    unfold setTo; split_ifs <;> rfl

theorem flat_singleton_iff (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    (Minimal (Original (flat f a) Holds) {some i} ↔ OriginalCause f a i) ∧
      (Minimal (Updated (flat f a) Holds) {some i} ↔ UpdatedCause f a i) ∧
      (Minimal (Modified (flat f a) Holds) {some i} ↔ ModifiedCause f a i) := by
  obtain ⟨hO, hU, hM⟩ := minimal_singleton_iff (sol := flat f a) (φ := Holds) (some i)
  rw [hO, hU, hM (flat_setTo_actual f a)]
  have e0 (x : ∀ v, Val α v) (I) : setTo ∅ x I = I := by funext v; simp [setTo]
  have run (W x w) := holds_flat f a i W ∅ x w
  simp only [e0, Finset.notMem_empty, not_false_eq_true, true_imp_iff, false_imp_iff, imp_true_iff, true_and] at run
  let ext (b : ∀ i, α i) : ∀ v, Val α v := fun | none => True | some i => b i
  have re (b : ∀ i, α i) : roots (ext b) = b := rfl
  let W : Finset (Option ι) := (Finset.univ.erase i).map .some
  have hW : Disjoint {some i} W := by simp [W]
  have hn : none ∉ W := by simp [W]
  have full (b : ∀ i, α i) (x : α i) : Function.update (patch a b W.eraseNone) i x = Function.update b i x := by
    funext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp [W, hj]
  have keep {V : Finset (Option ι)} (hV : Disjoint {some i} V) (w : ∀ i, α i) : patch a w V.eraseNone i = a i := by
    simpa using fun h => absurd h (Finset.disjoint_singleton_left.1 hV)
  have part {V : Finset (Option ι)} (hV : Disjoint {some i} V) (w : ∀ i, α i) :
      Function.update (patch a w V.eraseNone) i (a i) = patch a w V.eraseNone :=
    Function.update_eq_self_iff.2 (keep hV w).symm
  refine ⟨?_, ?_, ?_⟩
  · refine and_congr_right fun ha => ⟨fun ⟨V, hV, x, w, h, hall⟩ => ?_, fun ⟨b, x, hb, hf, h⟩ => ?_⟩
    · have hh := hall ∅ (by simp)
      rw [e0] at hh
      by_cases hv : none ∈ V
      · exact absurd (((run V _ w).1 hv).1 hh) (mt ((run V x w).1 hv).2 h)
      · exact ⟨_, _, keep hV _, (part hV _) ▸ ((run V _ w).2 hv).1 hh, mt ((run V x w).2 hv).2 h⟩
    · refine ⟨W, hW, ext (Function.update b i x), ext b, mt ((run W _ _).2 hn).1 ?_, fun Z _ => ?_⟩
      · rw [re, re, full, Function.update_self]; exact h
      · by_cases hz : none ∈ Z
        · exact ((holds_flat f a i W Z _ _).2.1 hn hz).2 ha
        · refine ((holds_flat f a i W Z _ _).2.2 hn hz).2 ?_
          rw [re, full, show roots (actual (flat f a)) i = b i from hb.symm, Function.update_eq_self]; exact hf
  · refine and_congr_right fun ha => ⟨fun ⟨V, hV, x, w, h, hall⟩ => ?_, fun ⟨b, x, hb, h, hall⟩ => ?_⟩
    · have hh (V') (h' : V' ⊆ V) := hall V' h' ∅ (by simp)
      simp only [e0] at hh
      by_cases hv : none ∈ V
      · exact absurd (((run V _ w).1 hv).1 (hh V subset_rfl)) (mt ((run V x w).1 hv).2 h)
      · refine ⟨_, _, keep hV _, mt ((run V x w).2 hv).2 h, fun S hS => ?_⟩
        have hSV : S ⊆ V.eraseNone := fun j hj => by
          by_contra hj'; exact mem_diff.1 (hS hj) (if_neg hj')
        have hSV' : S.map .some ⊆ V := fun v hv => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hv; exact Finset.mem_eraseNone.1 (hSV hj)
        have := ((run _ _ w).2 (by simp)).1 (hh _ hSV')
        have e := part (hV.mono_right hSV') (roots w)
        rw [patch_patch hSV]
        rw [Finset.eraseNone_map_some] at this e
        exact e ▸ this
    · refine ⟨W, hW, ext (Function.update b i x), ext b, mt ((run W _ _).2 hn).1 ?_, fun W' hW' Z _ => ?_⟩
      · rw [re, re, full, Function.update_self]; exact h
      · by_cases hz : none ∈ Z
        · exact ((holds_flat f a i W' Z _ _).2.1 (fun h => hn (hW' h)) hz).2 ha
        · refine ((holds_flat f a i W' Z _ _).2.2 (fun h => hn (hW' h)) hz).2 ?_
          have e : patch a b W'.eraseNone = patch a b (W'.eraseNone ∩ diff a b) := by
            funext j; by_cases hj : b j = a j <;> simp [hj]
          exact (part (hW.mono_right hW') b).symm ▸ e ▸ hall _ Finset.inter_subset_right
  · have stay (V : Finset (Option ι)) : patch a (roots (actual (flat f a))) V.eraseNone = a :=
      funext fun j => ite_self _
    have ha' : Holds (actual (flat f a)) ↔ f a := .rfl
    refine and_congr_right fun ha => ⟨fun ⟨V, hV, x, h⟩ => ?_, fun ⟨x, h⟩ => ?_⟩
    · by_cases hv : none ∈ V
      · exact absurd (((run V x _).1 hv).2 ha) h
      · exact ⟨_, stay V ▸ mt ((run V x _).2 hv).2 h⟩
    · exact ⟨∅, by simp, ext (Function.update a i x), mt ((run ∅ _ _).2 (by simp)).1 (by
        rw [stay, re, Function.update_self]; exact h)⟩

end Cascade.Causation.Actual.StructuralModel
