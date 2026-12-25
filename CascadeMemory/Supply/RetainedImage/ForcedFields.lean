import Cascade.Answer.Readings
import CascadeMemory.Supply.RetainedImage.Fields
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# Reading spaces as retained images

A reading space (`Cascade.Answer.Readings.Space`) is an instance of `Supply/RetainedImage/Fields.lean`: the sources are
the (member, reading) pairs within the contract, the view is `Prod.fst`, the retained image is the stratum, and
`R (x, σ) = {ans x σ}` if the constraints hold under `σ`, else `∅`.

* The field of a reading is the output of its graph (`outputs_graph`).  If `Sig` is nonempty and every relative
  reading whose graph lies in a given subfamily of `D S` with the full image has field `F`, the output of that
  subfamily is `F` (`outputs_eq_of_sections`).
* `forced_iff_mem_all`: the forced answers are the intersection of the fields of the relative readings, if there is
  any function from members to readings, relative or not.  `lower_unattained`: that intersection need not itself be a
  field.
-/

set_option autoImplicit false

/-! ## A reading space as an instance -/

namespace Cascade.Supply.RetainedImage.ForcedFields
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- Sources: (member, reading) pairs of the stratum, within the contract. -/
def D (S : Space X Sig A) : Set (X × Sig) := {p | S.base p.1 ∧ S.within p.1 p.2}
/-- The retained image: the stratum. -/
def St (S : Space X Sig A) : Set X := {x | S.base x}
/-- Outputs of a source: the answer under that reading, if the constraints hold. -/
def R (S : Space X Sig A) (p : X × Sig) : Set A := {a | S.cons p.1 p.2 ∧ S.ans p.1 p.2 = a}

theorem R_subsingleton (S : Space X Sig A) (p : X × Sig) : (R S p).Subsingleton := by
  rintro a ⟨-, ha⟩ b ⟨-, hb⟩
  exact ha.symm.trans hb

theorem possible_iff (S : Space X Sig A) (a : A) :
    S.Possible a ↔ ∃ m ∈ D S, Prod.fst m ∈ St S ∧ a ∈ R S m := by
  constructor
  · rintro ⟨x, hb, σ, hw, hc, he⟩
    exact ⟨(x, σ), ⟨hb, hw⟩, hb, hc, he⟩
  · rintro ⟨⟨x, σ⟩, ⟨hb, hw⟩, -, hc, he⟩
    exact ⟨x, hb, σ, hw, hc, he⟩

theorem forced_iff (S : Space X Sig A) (a : A) :
    S.Forced a ↔ ∃ v ∈ St S, ∀ n ∈ D S, Prod.fst n = v → a ∈ R S n := by
  constructor
  · rintro ⟨x, hb, h⟩
    refine ⟨x, hb, ?_⟩
    rintro ⟨y, σ⟩ ⟨-, hw⟩ rfl
    exact h σ hw
  · rintro ⟨x, hb, h⟩
    exact ⟨x, hb, fun σ hw => h (x, σ) ⟨hb, hw⟩ rfl⟩

/-- The graph of a reading over the stratum: a one-source-per-fibre subfamily. -/
def graph (S : Space X Sig A) (M : X → Sig) : Set (X × Sig) := {p | S.base p.1 ∧ p.2 = M p.1}

theorem mem_graph {S : Space X Sig A} {M : X → Sig} {x : X} (hb : S.base x) :
    (x, M x) ∈ graph S M := ⟨hb, rfl⟩

theorem graph_sub {S : Space X Sig A} {M : X → Sig} (hM : S.Relative M) : graph S M ⊆ D S := by
  rintro ⟨x, σ⟩ ⟨hb, h⟩
  simp only at h hb
  subst h
  exact ⟨hb, hM x hb⟩

theorem graph_image (S : Space X Sig A) (M : X → Sig) : Prod.fst '' graph S M = St S := by
  ext x
  constructor
  · rintro ⟨⟨y, σ⟩, ⟨hb, -⟩, rfl⟩
    exact hb
  · intro hb
    exact ⟨(x, M x), mem_graph hb, rfl⟩

theorem outputs_graph (S : Space X Sig A) (M : X → Sig) :
    Sufficiency.PointDetermination.ext (R S) (graph S M) = S.field M := by
  ext a
  rw [Space.field_mem_iff]
  constructor
  · rintro ⟨⟨x, σ⟩, ⟨hb, h⟩, hc, he⟩
    simp only at h hb hc he
    subst h
    exact ⟨x, hb, hc, he⟩
  · rintro ⟨x, hb, hc, he⟩
    exact ⟨(x, M x), mem_graph hb, hc, he⟩

open Classical in
theorem outputs_eq_of_sections {S : Space X Sig A} (hne : Nonempty Sig) {G : Set (X × Sig)}
    (hG : G ⊆ D S) (img : Prod.fst '' G = St S) {F : Set A}
    (h : ∀ M, S.Relative M → graph S M ⊆ G → S.field M = F) : Sufficiency.PointDetermination.ext (R S) G = F := by
  have sec : ∀ x, S.base x → ∃ σ, (x, σ) ∈ G := by
    intro x hb
    obtain ⟨⟨y, σ⟩, hp, hy⟩ := (show x ∈ Prod.fst '' G from img ▸ hb)
    simp only at hy
    subst hy
    exact ⟨σ, hp⟩
  let M0 : X → Sig := fun x =>
    if hb : S.base x then Classical.choose (sec x hb) else Classical.choice hne
  have g0 : graph S M0 ⊆ G := by
    rintro ⟨x, σ⟩ ⟨hb, h⟩
    simp only at h hb
    subst h
    have e : M0 x = Classical.choose (sec x hb) := by simp [M0, hb]
    rw [e]
    exact Classical.choose_spec (sec x hb)
  have r0 : S.Relative M0 := fun x hb => (hG (g0 (mem_graph hb))).2
  apply Set.Subset.antisymm
  · rintro a ⟨⟨x0, σ0⟩, hp0, ha⟩
    let M : X → Sig := fun x => if x = x0 then σ0 else M0 x
    have g : graph S M ⊆ G := by
      rintro ⟨x, σ⟩ ⟨hb, h⟩
      simp only at h hb
      subst h
      by_cases hx : x = x0
      · have e : M x = σ0 := by simp [M, hx]
        rw [e, hx]
        exact hp0
      · have e : M x = M0 x := by simp [M, hx]
        rw [e]
        exact g0 (mem_graph hb)
    have r : S.Relative M := fun x hb => (hG (g (mem_graph hb))).2
    rw [← h M r g, ← outputs_graph]
    have hb0 : S.base x0 := (hG hp0).1
    refine ⟨(x0, σ0), ⟨hb0, ?_⟩, ha⟩
    simp [M]
  · intro a ha
    rw [← h M0 r0 g0, ← outputs_graph] at ha
    obtain ⟨p, hp, hap⟩ := ha
    exact ⟨p, g0 hp, hap⟩

/-! ## The lower intersection -/

theorem forced_iff_mem_all [h : Nonempty (X → Sig)] {S : Space X Sig A} (a : A) :
    S.Forced a ↔ ∀ M, S.Relative M → a ∈ S.field M := by
  constructor
  · intro hf M hM
    exact Space.mem_of_forced hM hf
  · intro hall
    obtain ⟨M₀⟩ := h
    by_contra hf
    have hbad : ∀ x, ∃ σ, S.base x → S.within x σ ∧ ¬ (S.cons x σ ∧ S.ans x σ = a) := by
      intro x
      by_cases hb : S.base x
      · by_contra hn
        push Not at hn
        exact hf ⟨x, hb, fun σ hw => (hn σ).2 hw⟩
      · exact ⟨M₀ x, fun h => absurd h hb⟩
    choose M hM using hbad
    obtain ⟨x, hb, hc, he⟩ := S.field_mem_iff.mp (hall M fun x hb => (hM x hb).1)
    exact (hM x hb).2 ⟨hc, he⟩

/-- One member, two readings, answer = reading: the example of `RetainedImage.forced_lower_unattained`. -/
def exLower : Space Unit Bool Bool where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun _ _ => True
  ans := fun _ σ => σ

theorem exLower_R (b : Bool) : R exLower ((), b) = {b} := by
  ext a
  simp [R, exLower, eq_comm]

theorem lower_unattained :
    (∀ b : Bool, ∃ M, exLower.Relative M ∧ b ∉ exLower.field M) ∧
    {a | exLower.Forced a} = ∅ ∧
    ¬ ∃ M, exLower.Relative M ∧ exLower.field M = {a | exLower.Forced a} := by
  have empty : {a | exLower.Forced a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, -, hf⟩
    have := (hf (!a) trivial).2
    cases a <;> simp [exLower] at this
  refine ⟨fun b => ⟨fun _ => !b, fun _ _ => trivial, ?_⟩, empty, ?_⟩
  · intro h
    obtain ⟨x, -, -, he⟩ := exLower.field_mem_iff.mp h
    cases b <;> simp [exLower] at he
  · rintro ⟨M, -, hM⟩
    have hm : M () ∈ exLower.field M := exLower.field_mem_iff.mpr ⟨(), trivial, trivial, rfl⟩
    rw [hM, empty] at hm
    exact hm

end Cascade.Supply.RetainedImage.ForcedFields
