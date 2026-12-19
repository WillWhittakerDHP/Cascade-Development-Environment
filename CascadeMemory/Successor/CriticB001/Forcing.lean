import Cascade.Assembly
import Mathlib

/-!
# B001 critic-1: the forcing criterion of record 2026-12-08-field-locality-is-density-...

Research Lean, not adopted.  Cascade 1.0.1.

* The field equation for a question `q : X → A` is the adopted `Cascade.Assembly.FieldEqQ`
  (the statement of `B1B91.Ladder.fieldEq_q_iff_amalg`).
* `Forces ι κ q 𝓘`: for every family (any `M`, any `Γ`, any `PreSurgery` with these readouts),
  field locality for `q`, every inside evidence in `𝓘` and every outside evidence implies `Amalg`.
  That hypothesis is stated as the adopted `Cascade.Assembly.LocalAmalg S q 𝓘`, the definition under
  review.  That it is the record's hypothesis, written with the field equation
  (`∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o`), is checked here and not taken from the reviewed file:
  `forces_iff_fieldEq` unfolds `LocalAmalg` against this file's own unfolding of the field equation
  (`fieldEqQ_iff`).  This file imports nothing of the reviewed development.
* `CritRecord`: the criterion exactly as worded in item (4) of the record.
* The corrected criterion is the same restricted to `x` whose ι-fibre has a second point; it is not a
  second definition but the right-hand side of `forces_iff`.

Results: `forces_iff` (proved), with `forces_iff_fieldEq` it is item (4) in the record's own wording;
`critRecord_not_necessary` (the record's wording fails:
forcing holds, the literal criterion does not); the dual criterion `forcesO_iff`
(every inside evidence, restricted outside class 𝓞).
-/

namespace CriticB001
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {X Y I A : Type}

/-- Pointwise unfolding of the field equation (item (1) of the record). -/
theorem fieldEqQ_iff {M : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) (q : X → A)
    (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S q i o ↔ ∀ m₁ ∈ Γ, o (S.out m₁) → ∀ m₂ ∈ Γ, i (S.ins m₂) →
      S.ι (S.ins m₂) = S.κ (S.out m₁) →
        ∃ m₃ ∈ Γ, i (S.ins m₃) ∧ o (S.out m₃) ∧ q (S.ins m₃) = q (S.ins m₂) := by
  constructor
  · intro h m₁ hm₁ ho m₂ hm₂ hi he
    have hmem : q (S.ins m₂) ∈ (⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)) :=
      Set.mem_iUnion₂.2 ⟨S.κ (S.out m₁), ⟨m₁, hm₁, ho, rfl⟩, m₂, ⟨hm₂, hi, he⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨m₃, ⟨hm₃, hi₃, ho₃⟩, e⟩ := hmem
    exact ⟨m₃, hm₃, hi₃, ho₃, e⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨m, ⟨hm, hi, ho⟩, rfl⟩
      exact Set.mem_iUnion₂.2 ⟨S.κ (S.out m), ⟨m, hm, ho, rfl⟩, m, ⟨hm, hi, S.compat m hm⟩, rfl⟩
    · intro a ha
      obtain ⟨v, ⟨m₁, hm₁, ho, rfl⟩, m₂, ⟨hm₂, hi, he⟩, rfl⟩ := Set.mem_iUnion₂.1 ha
      obtain ⟨m₃, hm₃, hi₃, ho₃, e⟩ := h m₁ hm₁ ho m₂ hm₂ hi he
      exact ⟨m₃, ⟨hm₃, hi₃, ho₃⟩, e⟩

/-! ## Restricted inside class, every outside evidence (item (4)) -/

/-- Forcing: in every family with these readouts, field locality for `q` over the inside class `𝓘`
and every outside evidence (`LocalAmalg S q 𝓘`) implies amalgamation. -/
def Forces (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ → LocalAmalg S q 𝓘 → Amalg S

/-- **The hypothesis of `Forces` is the record's**: forcing, stated with `LocalAmalg`, is forcing
stated with the field equation for every inside evidence of the class and every outside evidence.
The two hypotheses are compared here from the definition of `LocalAmalg` and `fieldEqQ_iff` above:
an outside evidence is tested at the point evidences `· = S.out m'`. -/
theorem forces_iff_fieldEq {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)} :
    Forces ι κ q 𝓘 ↔
      ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ →
        (∀ i ∈ 𝓘, ∀ o : Y → Prop, FieldEqQ S q i o) → Amalg S := by
  have key : ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I),
      (∀ i ∈ 𝓘, ∀ o : Y → Prop, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘 := by
    intro M Γ S
    constructor
    · intro h m hm m' hm' he i hi hix
      obtain ⟨m₃, hm₃, hi₃, ho₃, e⟩ :=
        (fieldEqQ_iff S q i (fun y => y = S.out m')).1 (h i hi _) m' hm' rfl m hm hix he
      exact ⟨m₃, hm₃, ho₃, hi₃, e⟩
    · intro h i hi o
      rw [fieldEqQ_iff]
      intro m₁ hm₁ ho m₂ hm₂ hi₂ he
      obtain ⟨m₃, hm₃, ho₃, hi₃, e⟩ := h m₂ hm₂ m₁ hm₁ he i hi hi₂
      exact ⟨m₃, hm₃, hi₃, by rw [ho₃]; exact ho, e⟩
  exact ⟨fun hF M Γ S hι hκ hL => hF M Γ S hι hκ ((key M Γ S).1 hL),
    fun hF M Γ S hι hκ hL => hF M Γ S hι hκ ((key M Γ S).2 hL)⟩

def Isolated (ι : X → I) (q : X → A) (𝓘 : Set (X → Prop)) (x : X) : Prop :=
  ∃ i ∈ 𝓘, i x ∧ ∀ x', ι x' = ι x → q x' = q x → i x' → x' = x

def TwoOut (κ : Y → I) (v : I) : Prop := ∃ y y₂, y ≠ y₂ ∧ κ y = v ∧ κ y₂ = v

/-- Item (4) as worded. -/
def CritRecord (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ x, TwoOut κ (ι x) → Isolated ι q 𝓘 x

/-- The record's necessity family: `Γ = (F \ {x}) × {y} ∪ F × {y₂}`, `F` the ι-fibre of `x`. -/
def necFam (ι : X → I) (x : X) (y y₂ : Y) : Set (X × Y) :=
  {p | ι p.1 = ι x ∧ ((p.2 = y ∧ p.1 ≠ x) ∨ p.2 = y₂)}

def necS (ι : X → I) (κ : Y → I) (x : X) (y y₂ : Y) (hy : κ y = ι x) (hy₂ : κ y₂ = ι x) :
    PreSurgery (necFam ι x y y₂) X Y I where
  ins := Prod.fst
  out := Prod.snd
  ι := ι
  κ := κ
  compat := by
    rintro ⟨a, b⟩ ⟨h1, h2 | h2⟩
    · change ι a = ι x at h1
      change b = y ∧ a ≠ x at h2
      show ι a = κ b
      rw [h2.1, hy]; exact h1
    · change ι a = ι x at h1
      change b = y₂ at h2
      show ι a = κ b
      rw [h2, hy₂]; exact h1

/-- **Corrected item (4)**, proved: item (4) with the missing hypothesis that the ι-fibre of `x` has
a second point. -/
theorem forces_iff {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)} :
    Forces ι κ q 𝓘 ↔
      ∀ x, (∃ x', x' ≠ x ∧ ι x' = ι x) → TwoOut κ (ι x) → Isolated ι q 𝓘 x := by
  constructor
  · intro hF
    classical
    rintro x ⟨x', hx'ne, hx'ι⟩ ⟨y, y₂, hne, hy, hy₂⟩
    by_contra hiso
    have hni : ∀ i ∈ 𝓘, i x → ∃ x'', ι x'' = ι x ∧ q x'' = q x ∧ i x'' ∧ x'' ≠ x := by
      intro i hi hix
      by_contra h
      push_neg at h
      exact hiso ⟨i, hi, hix, fun x'' h1 h2 h3 => h x'' h1 h2 h3⟩
    have hA := hF (X × Y) (necFam ι x y y₂) (necS ι κ x y y₂ hy hy₂) rfl rfl ?_
    · obtain ⟨m'', hm'', h1, h2⟩ := (amalg_iff _).1 hA (x, y₂) ⟨rfl, Or.inr rfl⟩ (x', y)
        ⟨hx'ι, Or.inl ⟨rfl, hx'ne⟩⟩ hy.symm
      change m''.1 = x at h1
      change m''.2 = y at h2
      obtain ⟨-, h3 | h3⟩ := hm''
      · exact h3.2 h1
      · exact hne (h2.symm.trans h3)
    · rintro ⟨a₂, b₂⟩ ⟨h2a, -⟩ ⟨a₁, b₁⟩ ⟨-, h1b⟩ - i hi hi₂
      change i a₂ at hi₂
      change ∃ m₃ ∈ necFam ι x y y₂, m₃.2 = b₁ ∧ i m₃.1 ∧ q m₃.1 = q a₂
      rcases h1b with ⟨rfl, -⟩ | rfl
      · by_cases hax : a₂ = x
        · subst hax
          obtain ⟨x'', h1, h2, h3, h4⟩ := hni i hi hi₂
          exact ⟨(x'', b₁), ⟨h1, Or.inl ⟨rfl, h4⟩⟩, rfl, h3, h2⟩
        · exact ⟨(a₂, b₁), ⟨h2a, Or.inl ⟨rfl, hax⟩⟩, rfl, hi₂, rfl⟩
      · exact ⟨(a₂, b₁), ⟨h2a, Or.inr rfl⟩, rfl, hi₂, rfl⟩
  · intro hc
    intro M Γ S hι hκ hL
    rw [amalg_iff]
    intro m hm m' hm' he
    subst hι hκ
    by_contra hno
    push_neg at hno
    have hx' : S.ins m' ≠ S.ins m := fun h => hno m' hm' h rfl
    have hy : S.out m' ≠ S.out m := fun h => hno m hm rfl h.symm
    have hιx' : S.ι (S.ins m') = S.ι (S.ins m) := (S.compat m' hm').trans he.symm
    obtain ⟨i, hi, hix, hiso⟩ := hc (S.ins m) ⟨S.ins m', hx', hιx'⟩
      ⟨S.out m', S.out m, hy, he.symm, (S.compat m hm).symm⟩
    obtain ⟨m₃, hm₃, ho₃, hi₃, hq₃⟩ := hL m hm m' hm' he i hi hix
    have : S.ins m₃ = S.ins m :=
      hiso _ (by rw [S.compat m₃ hm₃, ho₃]; exact he.symm) hq₃ hi₃
    exact hno m₃ hm₃ this ho₃

/-- The record's wording is sufficient (it implies the corrected criterion). -/
theorem forces_of_critRecord {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)}
    (h : CritRecord ι κ q 𝓘) : Forces ι κ q 𝓘 := forces_iff.2 fun x _ h2 => h x h2

/-- **Item (4) as worded is not necessary.**  One inside part, two outside parts over a one-point
interface, empty inside class: every family amalgamates (so forcing holds), but the worded
criterion demands an inside evidence holding at the inside part. -/
theorem critRecord_not_necessary :
    Forces (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit) ∅ ∧
      ¬ CritRecord (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit) ∅ := by
  refine ⟨forces_iff.2 ?_, ?_⟩
  · rintro x ⟨x', hne, -⟩
    exact absurd (Subsingleton.elim x' x) hne
  · intro h
    obtain ⟨i, hi, -⟩ := h () ⟨true, false, by decide, rfl, rfl⟩
    exact hi

/-- Same gap with a nonempty class: the only inside evidence is never true at the lone point. -/
theorem critRecord_not_necessary' :
    Forces (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit) {fun _ => False} ∧
      ¬ CritRecord (fun _ : Unit => ()) (fun _ : Bool => ()) (id : Unit → Unit)
        {fun _ => False} := by
  refine ⟨forces_iff.2 ?_, ?_⟩
  · rintro x ⟨x', hne, -⟩
    exact absurd (Subsingleton.elim x' x) hne
  · intro h
    obtain ⟨i, hi, hix, -⟩ := h () ⟨true, false, by decide, rfl, rfl⟩
    rw [Set.mem_singleton_iff] at hi
    subst hi
    exact hix

/-- **The identity question forces amalgamation with no inside evidence at all** (record 2,
corollary (b)): this is the case record 1's sentence 'what forces amalgamation is that the point
evidences are allowed ... not the choice of question' does not cover. -/
theorem forces_id_trivial (ι : X → I) (κ : Y → I) :
    Forces ι κ (id : X → X) {fun _ => True} :=
  forces_iff.2 fun x _ _ =>
    ⟨fun _ => True, rfl, trivial, fun _ _ hq _ => hq⟩

/-! ## The dual: every inside evidence, restricted outside class 𝓞 (the record's open conjecture) -/

def LocO {M : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓞 : Set (Y → Prop)) : Prop :=
  ∀ i : X → Prop, ∀ o ∈ 𝓞, FieldEqQ S q i o

def ForcesO (ι : X → I) (κ : Y → I) (q : X → A) (𝓞 : Set (Y → Prop)) : Prop :=
  ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ → LocO S q 𝓞 → Amalg S

def IsolatedO (κ : Y → I) (𝓞 : Set (Y → Prop)) (y : Y) : Prop :=
  ∃ o ∈ 𝓞, o y ∧ ∀ y', κ y' = κ y → o y' → y' = y

def necFamO (κ : Y → I) (y : Y) (x x₂ : X) : Set (X × Y) :=
  {p | κ p.2 = κ y ∧ ((p.1 = x ∧ p.2 ≠ y) ∨ p.1 = x₂)}

def necSO (ι : X → I) (κ : Y → I) (y : Y) (x x₂ : X) (hx : ι x = κ y) (hx₂ : ι x₂ = κ y) :
    PreSurgery (necFamO κ y x x₂) X Y I where
  ins := Prod.fst
  out := Prod.snd
  ι := ι
  κ := κ
  compat := by
    rintro ⟨a, b⟩ ⟨h1, h2 | h2⟩
    · change κ b = κ y at h1
      change a = x ∧ b ≠ y at h2
      show ι a = κ b
      rw [h2.1, hx]; exact h1.symm
    · change κ b = κ y at h1
      change a = x₂ at h2
      show ι a = κ b
      rw [h2, hx₂]; exact h1.symm

/-- **The dual criterion**, proved (with the same two-point-fibre qualification on the other side).
The question `q` plays no role: point inside evidences are available. -/
theorem forcesO_iff {ι : X → I} {κ : Y → I} {q : X → A} {𝓞 : Set (Y → Prop)} :
    ForcesO ι κ q 𝓞 ↔
      ∀ y, (∃ y', y' ≠ y ∧ κ y' = κ y) → (∃ x x₂, x ≠ x₂ ∧ ι x = κ y ∧ ι x₂ = κ y) →
        IsolatedO κ 𝓞 y := by
  constructor
  · intro hF
    classical
    rintro y ⟨y', hy'ne, hy'κ⟩ ⟨x, x₂, hne, hx, hx₂⟩
    by_contra hiso
    have hni : ∀ o ∈ 𝓞, o y → ∃ y'', κ y'' = κ y ∧ o y'' ∧ y'' ≠ y := by
      intro o ho hoy
      by_contra h
      push_neg at h
      exact hiso ⟨o, ho, hoy, fun y'' h1 h2 => h y'' h1 h2⟩
    have hA := hF (X × Y) (necFamO κ y x x₂) (necSO ι κ y x x₂ hx hx₂) rfl rfl ?_
    · obtain ⟨m'', hm'', h1, h2⟩ := (amalg_iff _).1 hA (x, y') ⟨hy'κ, Or.inl ⟨rfl, hy'ne⟩⟩ (x₂, y)
        ⟨rfl, Or.inr rfl⟩ hx
      change m''.1 = x at h1
      change m''.2 = y at h2
      obtain ⟨-, h3 | h3⟩ := hm''
      · exact h3.2 h2
      · exact hne (h1.symm.trans h3)
    · intro i o ho
      rw [fieldEqQ_iff]
      rintro ⟨a₁, b₁⟩ ⟨h1a, h1b⟩ hob ⟨a₂, b₂⟩ ⟨h2a, h2b⟩ hi₂ he
      change o b₁ at hob
      change i a₂ at hi₂
      change κ b₁ = κ y at h1a
      change ∃ m₃ ∈ necFamO κ y x x₂, i m₃.1 ∧ o m₃.2 ∧ q m₃.1 = q a₂
      rcases h2b with ⟨rfl, -⟩ | rfl
      · by_cases hby : b₁ = y
        · subst hby
          obtain ⟨y'', h1, h2, h3⟩ := hni o ho hob
          exact ⟨(a₂, y''), ⟨h1, Or.inl ⟨rfl, h3⟩⟩, hi₂, h2, rfl⟩
        · exact ⟨(a₂, b₁), ⟨h1a, Or.inl ⟨rfl, hby⟩⟩, hi₂, hob, rfl⟩
      · exact ⟨(a₂, b₁), ⟨h1a, Or.inr rfl⟩, hi₂, hob, rfl⟩
  · intro hc
    intro M Γ S hι hκ hL
    rw [amalg_iff]
    intro m hm m' hm' he
    subst hι hκ
    by_contra hno
    push_neg at hno
    have hx' : S.ins m' ≠ S.ins m := fun h => hno m' hm' h rfl
    have hy : S.out m ≠ S.out m' := fun h => hno m hm rfl h
    obtain ⟨o, ho, hoy, hiso⟩ := hc (S.out m') ⟨S.out m, hy, (S.compat m hm).symm.trans he⟩
      ⟨S.ins m, S.ins m', hx'.symm, he, S.compat m' hm'⟩
    obtain ⟨m₃, hm₃, hi₃, ho₃, -⟩ :=
      (fieldEqQ_iff S q (fun x => x = S.ins m) o).1 (hL _ o ho) m' hm' hoy m hm rfl he
    have hi₃' : S.ins m₃ = S.ins m := hi₃
    have : S.out m₃ = S.out m' :=
      hiso _ (by rw [← S.compat m₃ hm₃, hi₃']; exact he) ho₃
    exact hno m₃ hm₃ hi₃' this

end CriticB001
