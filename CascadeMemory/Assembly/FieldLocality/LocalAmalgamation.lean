import Cascade.Assembly

/-!
# Local amalgamation for one question and a class of inside evidences

`FieldEqQ S q i o` is the field equation of `Cascade.Assembly.FieldEq` for the question `q ∘ S.ins`; at `q = id` it is
`FieldEq` (`fieldEqQ_id`).  `LocalAmalg S q 𝓘` is amalgamation weakened twice: the glued member need only share the
outside part, satisfy the inside evidence and give the same answer to `q`.

* The field equations for the inside evidences in `𝓘` and all outside evidences say `LocalAmalg`
  (`fieldEqQ_class_iff_localAmalg`), and the outside points of members suffice (`fieldEqQ_points_iff_all`).
* `LocalAmalg` is `Amalg` for the identity question under the trivial inside evidence (`amalg_iff_localAmalg_id`), for a
  question that separates the occurring inside parts of each interface fibre, if every member's inside part satisfies
  some evidence in `𝓘` (`amalg_of_localAmalg_fibreInj`), and for any question if `𝓘` contains the inside point evidences
  (`localAmalg_iff_amalg_of_points`, `fieldEqQ_iff_amalg`, `amalg_of_point_fieldEqQ`).  `Amalg` always gives
  `LocalAmalg` (`localAmalg_of_amalg`).
* `Isolates` says that `𝓘` isolates each inside part among the parts with its interface value and answer, wherever that
  fibre has a second inside part and two outside parts lie over it.  This characterizes the classes `𝓘` for which
  `LocalAmalg` forces `Amalg` (`FieldLocality.EvidencePairs.forces_inside_iff`).  Without the clause on a second inside
  part the condition is sufficient but not necessary (`isolates_everywhere_not_necessary`).
* If the inside evidence may only be a condition on the answer to `q`, the field equations say `LocalAmalg` under the
  trivial inside evidence (`fieldEqQ_answer_iff`).  Under the trivial inside evidence every constant question is local
  (`localAmalg_const`), while on the diagonal of `Bool × Bool`, which does not amalgamate, the identity is not
  (`diag_id_not_local`).  Under trivial evidences on both sides the field equation holds for every question
  (`fieldEqQ_trivial`).
* For the identity question and a class of outside evidences the field equations say `LocalAmalg` of the exchanged
  pre-surgery `swapS S` at a constant question (`fieldEqQ_dual_iff`).

Under the trivial inside evidence the question can be absorbed into the pre-surgery: `LocalAmalg` is `Amalg` of the
pre-surgery `answerS S q` with inside readout `m ↦ (S.ι (S.ins m), q (S.ins m))` (`localAmalg_true_iff_amalg_answerS`).
`LocalAmalg` for one inside evidence `i` is not `Amalg` of the family restricted to `i`: on the diagonal, for the
identity question and `i = (· = true)`, the first fails and the second holds (`diag_restrict_amalg_not_local`).
-/

namespace Cascade.Assembly.LocalAmalgamation
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- The field equation for the question `q ∘ ins` under evidences `i`, `o`. -/
def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

theorem fieldEqQ_id (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S id i o = FieldEq S i o := rfl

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

theorem localAmalg_of_points (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop))
    (h : ∀ i ∈ 𝓘, ∀ m' ∈ Γ, FieldEqQ S q i (· = S.out m')) : LocalAmalg S q 𝓘 := by
  intro m hm m' hm' he i hi him
  obtain ⟨m'', hm'', hi'', ho'', e⟩ :=
    (fieldEqQ_iff S q i _).1 (h i hi m' hm') m hm m' hm' him rfl he
  exact ⟨m'', hm'', ho'', hi'', e⟩

theorem fieldEqQ_class_iff_localAmalg (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) :
    (∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘 := by
  refine ⟨fun h => localAmalg_of_points S q 𝓘 (fun i hi _ _ => h i hi _), fun h i hi o => ?_⟩
  rw [fieldEqQ_iff]
  intro m hm m' hm' him ho he
  obtain ⟨m'', hm'', ho', hi'', e⟩ := h m hm m' hm' he i hi him
  exact ⟨m'', hm'', hi'', by rw [ho']; exact ho, e⟩

theorem fieldEqQ_answer_iff (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ (p : A → Prop) o, FieldEqQ S q (p ∘ q) o) ↔ LocalAmalg S q {fun _ => True} := by
  rw [← fieldEqQ_class_iff_localAmalg]
  refine ⟨by rintro h _ rfl o; exact h (fun _ => True) o, fun h p o => (fieldEqQ_iff ..).2 ?_⟩
  intro m hm m' hm' hp ho e
  obtain ⟨n, hn, -, ho', hq⟩ := (fieldEqQ_iff ..).1 (h _ rfl o) m hm m' hm' trivial ho e
  exact ⟨n, hn, (congrArg p hq).mpr hp, ho', hq⟩

theorem fieldEqQ_points_iff_all (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) :
    (∀ i ∈ 𝓘, ∀ m' ∈ Γ, FieldEqQ S q i (· = S.out m')) ↔
      (∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) :=
  ⟨fun h => (fieldEqQ_class_iff_localAmalg S q 𝓘).2 (localAmalg_of_points S q 𝓘 h),
    fun h i hi _ _ => h i hi _⟩

theorem localAmalg_of_amalg (S : PreSurgery Γ X Y I) (hA : Amalg S) (q : X → A)
    (𝓘 : Set (X → Prop)) : LocalAmalg S q 𝓘 := by
  intro m hm m' hm' he i _ him
  obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
  exact ⟨m'', hm'', e2, by rw [e1]; exact him, by rw [e1]⟩

theorem amalg_of_localAmalg_fibreInj (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop))
    (hq : ∀ m ∈ Γ, ∀ n ∈ Γ, S.ι (S.ins m) = S.ι (S.ins n) → q (S.ins m) = q (S.ins n) →
      S.ins m = S.ins n)
    (h𝓘 : ∀ m ∈ Γ, ∃ i ∈ 𝓘, i (S.ins m)) (h : LocalAmalg S q 𝓘) : Amalg S := by
  intro m hm m' hm' he
  obtain ⟨i, hi, him⟩ := h𝓘 m hm
  obtain ⟨m'', hm'', ho, -, e⟩ := h m hm m' hm' he i hi him
  refine ⟨m'', hm'', hq _ hm'' _ hm ?_ e, ho⟩
  rw [S.compat m'' hm'', ho, ← he]

theorem amalg_of_localAmalg_true (S : PreSurgery Γ X Y I) (q : X → A)
    (hq : ∀ x x', S.ι x = S.ι x' → q x = q x' → x = x')
    (h : LocalAmalg S q {fun _ => True}) : Amalg S :=
  amalg_of_localAmalg_fibreInj S q _ (fun _ _ _ _ => hq _ _) (fun _ _ => ⟨_, rfl, trivial⟩) h

theorem amalg_iff_localAmalg_id (S : PreSurgery Γ X Y I) :
    Amalg S ↔ LocalAmalg S id {fun _ => True} :=
  ⟨fun h => localAmalg_of_amalg S h _ _,
    amalg_of_localAmalg_true S id (fun _ _ _ e => e)⟩

theorem localAmalg_iff_amalg_of_points (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) (h𝓘 : ∀ x, (· = x) ∈ 𝓘) : LocalAmalg S q 𝓘 ↔ Amalg S := by
  refine ⟨fun h => ?_, fun h => localAmalg_of_amalg S h q 𝓘⟩
  intro m hm m' hm' he
  obtain ⟨m'', hm'', ho, hi, -⟩ := h m hm m' hm' he (· = S.ins m) (h𝓘 _) rfl
  exact ⟨m'', hm'', hi, ho⟩

theorem fieldEqQ_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ i o, FieldEqQ S q i o) ↔ Amalg S := by
  rw [← localAmalg_iff_amalg_of_points S q Set.univ (fun _ => trivial),
    ← fieldEqQ_class_iff_localAmalg]
  exact ⟨fun h i _ o => h i o, fun h i o => h i trivial o⟩

theorem amalg_of_point_fieldEqQ (S : PreSurgery Γ X Y I) (q : X → A)
    (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEqQ S q (· = S.ins m) (· = S.out m')) : Amalg S := by
  intro m hm m' hm' he
  obtain ⟨m'', hm'', hi, ho, -⟩ := (fieldEqQ_iff S q _ _).1 (h m hm m' hm') m hm m' hm' rfl rfl he
  exact ⟨m'', hm'', hi, ho⟩

/-- The pre-surgery whose inside part is the interface value with the answer to `q`. -/
def answerS (S : PreSurgery Γ X Y I) (q : X → A) : PreSurgery Γ (I × A) Y I :=
  ⟨fun m => (S.ι (S.ins m), q (S.ins m)), S.out, Prod.fst, S.κ, S.compat⟩

theorem localAmalg_true_iff_amalg_answerS (S : PreSurgery Γ X Y I) (q : X → A) :
    LocalAmalg S q {fun _ => True} ↔ Amalg (answerS S q) := by
  constructor
  · intro h m hm m' hm' e
    obtain ⟨n, hn, ho, -, hq⟩ := h m hm m' hm' e _ rfl trivial
    exact ⟨n, hn, Prod.ext ((S.compat n hn).trans ((congrArg S.κ ho).trans e.symm)) hq, ho⟩
  · rintro h m hm m' hm' e _ rfl -
    obtain ⟨n, hn, hi, ho⟩ := h m hm m' hm' e
    exact ⟨n, hn, ho, trivial, congrArg Prod.snd hi⟩

/-! ## Isolating inside classes -/

/-- The pre-surgery on a family of pairs: `ins = fst`, `out = snd`. -/
def pairS (Γ : Set (X × Y)) (ι : X → I) (κ : Y → I) (hc : ∀ p ∈ Γ, ι p.1 = κ p.2) :
    PreSurgery Γ X Y I :=
  ⟨Prod.fst, Prod.snd, ι, κ, hc⟩

/-- The isolation condition: wherever two outside values lie over `ι x` and `need x` holds, some
evidence in `𝓘` holds at `x` and isolates `x` among the same-answer points of its fibre.

The clause `need` says by default that the fibre of `x` has a second inside point: with a one-point inside
fibre amalgamation is automatic.  Without the clause, `Isolates ι κ q 𝓘 (fun _ => True)` is sufficient for forcing
but not necessary (`isolates_everywhere_not_necessary`). -/
def Isolates (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop))
    (need : X → Prop := fun x => ∃ x', x' ≠ x ∧ ι x' = ι x) : Prop :=
  ∀ x : X, (∃ y y₂ : Y, y ≠ y₂ ∧ κ y = ι x ∧ κ y₂ = ι x) → need x →
    ∃ i ∈ 𝓘, i x ∧ ∀ x', ι x' = ι x → q x' = q x → i x' → x' = x

theorem isolates_of_everywhere (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop))
    (need : X → Prop) (h : Isolates ι κ q 𝓘 (fun _ => True)) : Isolates ι κ q 𝓘 need :=
  fun x hy _ => h x hy trivial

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

theorem isolates_everywhere_not_necessary {𝓘 : Set (Unit → Prop)} (h𝓘 : ∀ i ∈ 𝓘, ¬ i ()) :
    ¬ Isolates (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit) 𝓘 (fun _ => True) ∧
      ∀ (Γ : Set (Unit × Bool)) (hc : ∀ p ∈ Γ, (fun _ : Unit => ()) p.1 = (fun _ : Bool => ()) p.2),
        LocalAmalg (pairS Γ (fun _ : Unit => ()) (fun _ : Bool => ()) hc) (id : Unit → Unit) 𝓘 →
          Amalg (pairS Γ (fun _ : Unit => ()) (fun _ : Bool => ()) hc) := by
  refine ⟨fun h => ?_, fun _ _ _ _ _ m' hm' _ => ⟨m', hm', rfl, rfl⟩⟩
  obtain ⟨i, hi, hix, -⟩ := h () ⟨true, false, by decide, rfl, rfl⟩ trivial
  exact h𝓘 i hi hix

/-! ## Constant questions, trivial evidences, and the diagonal -/

theorem localAmalg_const (S : PreSurgery Γ X Y I) (c : A) :
    LocalAmalg S (fun _ => c) {fun _ => True} := by
  intro _ _ m' hm' _ i hi _
  refine ⟨m', hm', rfl, ?_, rfl⟩
  rw [Set.mem_singleton_iff.1 hi]; trivial

theorem fieldEqQ_const (S : PreSurgery Γ X Y I) (c : A) (o : Y → Prop) :
    FieldEqQ S (fun _ => c) (fun _ => True) o :=
  (fieldEqQ_class_iff_localAmalg S _ _).2 (localAmalg_const S c) _ rfl o

theorem fieldEqQ_trivial (S : PreSurgery Γ X Y I) (q : X → A) :
    FieldEqQ S q (fun _ => True) (fun _ => True) :=
  (fieldEqQ_iff ..).2 fun m hm _ _ _ _ _ => ⟨m, hm, trivial, trivial, rfl⟩

theorem diag_not_amalg : ¬ Amalg diagS :=
  fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)

theorem diag_id_not_local : ¬ LocalAmalg diagS id {fun _ => True} :=
  fun h => diag_not_amalg ((amalg_iff_localAmalg_id diagS).2 h)

theorem diag_restrict_amalg_not_local :
    ¬ LocalAmalg diagS id {(· = true)} ∧
      Amalg (pairS (restrict diag (fun m => diagS.ins m = true)) diagS.ι diagS.κ
        (fun m hm => diagS.compat m hm.1)) := by
  constructor
  · intro h
    obtain ⟨n, hn, ho, hi, -⟩ := h (true, true) rfl (false, false) rfl rfl _ rfl rfl
    have e : n.1 = n.2 := hn
    have h1 : n.1 = true := hi
    have h2 : n.2 = false := ho
    simp [h1, h2] at e
  · rintro m ⟨hm, hi⟩ m' ⟨hm', hi'⟩ -
    exact ⟨m', ⟨hm', hi'⟩, Eq.trans hi' (Eq.symm hi), rfl⟩

theorem diag_id_isolates :
    Isolates diagS.ι diagS.κ (id : Bool → Bool) {fun _ => True} :=
  fun _ _ _ => ⟨_, rfl, trivial, fun _ _ e _ => e⟩

theorem const_not_isolates {ι : X → I} {κ : Y → I} (c : A) {x x' : X} {y y₂ : Y}
    (hx : x' ≠ x) (e : ι x' = ι x) (hy : y ≠ y₂) (h₁ : κ y = ι x) (h₂ : κ y₂ = ι x) :
    ¬ Isolates ι κ (fun _ => c) {fun _ => True} := by
  intro h
  obtain ⟨i, rfl, -, hiso⟩ := h x ⟨y, y₂, hy, h₁, h₂⟩ ⟨x', hx, e⟩
  exact hx (hiso x' e rfl trivial)

/-! ## The dual: all inside evidences, identity question, outside class `𝓞` -/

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

end Cascade.Assembly.LocalAmalgamation
