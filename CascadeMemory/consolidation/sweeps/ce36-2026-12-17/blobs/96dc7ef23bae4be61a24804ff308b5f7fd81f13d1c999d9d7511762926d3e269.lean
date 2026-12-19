import Cascade.Answer.Readings

/-!
# RR-91, A1: RR-06 supply-field forcing and the Chapter 8 invariance criterion

Retrospective adjudication. Nothing here is adopted or published.

* `RR06` restates, verbatim, the definitions and the three theorems of
  `RECOVERIES/RR-06/Fields.lean` at `exp:b5acb4c8f708eb3a3ba3028440ad2372c5b51c83` that are used
  (`outputs`, `forced_iff`, `fixed_image_exact_iff`, `forced_lower_unattained`).  They are re-elaborated
  here against Cascade 1.0.1 because the recovery file is not importable from this workspace.
* `T1` is the translation of a Chapter 8 reading space into an RR-06 instance:
  sources = (member, reading) pairs within the contract, view = `Prod.fst`, retained image = the
  stratum, `R (x, σ) = {ans x σ}` if the constraints hold under `σ`, else `∅`.
* `invariant_iff_via_RR06` derives Book I §8.2's `Space.invariant_iff` from RR-06's
  `fixed_image_exact_iff` through `T1` (plus the section lemmas below).  Hence Chapter 8's criterion
  is a specialization of RR-06's.
* `lower_unattained`, `forced_iff_mem_all`: the secondary question.
-/

set_option autoImplicit false

namespace RR91

/-! ## RR-06, restated verbatim -/
namespace RR06
variable {M V A : Type}

def outputs (R : M → Set A) (G : Set M) : Set A :=
  {a | ∃ m ∈ G, a ∈ R m}

theorem forced_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) (a : A) :
    (∀ G ⊆ D, view '' G = S → a ∈ outputs R G) ↔
      ∃ v ∈ S, ∀ m ∈ D, view m = v → a ∈ R m := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    let G : Set M := {m | m ∈ D ∧ view m ∈ S ∧ a ∉ R m}
    have p : view '' G = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨m, hm, rfl⟩
        exact hm.2.1
      · intro v hv
        obtain ⟨m, hm, eq, ha⟩ := hn v hv
        exact ⟨m, ⟨hm, eq ▸ hv, ha⟩, eq⟩
    obtain ⟨m, hm, ha⟩ := h G (fun _ hg => hg.1) p
    exact hm.2.2 ha
  · rintro ⟨v, hv, h⟩ G sub proj
    obtain ⟨m, hm, eq⟩ := proj.symm ▸ hv
    exact ⟨m, hm, h m (sub hm) eq⟩

theorem fixed_image_exact_iff (D : Set M) (view : M → V) (S : Set V) (R : M → Set A)
    (feasible : S ⊆ view '' D) :
    (∀ G ⊆ D, ∀ H ⊆ D, view '' G = S → view '' H = S → outputs R G = outputs R H) ↔
      ∀ m ∈ D, view m ∈ S → ∀ a ∈ R m, ∃ v ∈ S, ∀ n ∈ D, view n = v → a ∈ R n := by
  constructor
  · intro same m hm hv a ha
    apply (forced_iff D view S R a).1
    intro G hG proj
    let H : Set M := {n | n ∈ D ∧ view n ∈ S}
    have img : view '' H = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, hn, rfl⟩
        exact hn.2
      · intro v mem
        obtain ⟨n, hn, eq⟩ := feasible mem
        exact ⟨n, ⟨hn, eq ▸ mem⟩, eq⟩
    have heq := same H (fun _ h => h.1) G hG img proj
    exact heq ▸ (show a ∈ outputs R H from ⟨m, ⟨hm, hv⟩, ha⟩)
  · intro forces G hG H hH pG pH
    have incl : ∀ X ⊆ D, ∀ Y ⊆ D, view '' X = S → view '' Y = S → outputs R X ⊆ outputs R Y := by
      rintro X hX Y hY pX pY a ⟨m, hm, ha⟩
      apply (forced_iff D view S R a).2 _ Y hY pY
      exact forces m (hX hm) (pX ▸ Set.mem_image_of_mem _ hm) a ha
    exact Set.Subset.antisymm (incl G hG H hH pG pH) (incl H hH G hG pH pG)

theorem forced_lower_unattained :
    let v : Bool → Unit := fun _ => ()
    let R : Bool → Set Bool := fun b => {b}
    (∀ b, ∃ G : Set Bool, v '' G = Set.univ ∧ b ∉ outputs R G) ∧
    ¬ ∃ G : Set Bool, v '' G = Set.univ ∧ outputs R G = ∅ := by
  intro v R
  constructor
  · intro b
    refine ⟨{!b}, ?_, ?_⟩
    · ext u
      cases u
      simp [v]
    · cases b <;> simp [outputs, R]
  · rintro ⟨G, img, empty⟩
    have hu : () ∈ v '' G := img.symm ▸ Set.mem_univ ()
    obtain ⟨b, hb, _⟩ := hu
    have h : b ∈ outputs R G := ⟨b, hb, rfl⟩
    exact Set.notMem_empty b (empty ▸ h)

end RR06

/-! ## T1: a reading space as an RR-06 instance -/
namespace A1
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- Sources: (member, reading) pairs of the stratum, within the contract. -/
def D (S : Space X Sig A) : Set (X × Sig) := {p | S.base p.1 ∧ S.within p.1 p.2}
/-- The retained image: the stratum. -/
def St (S : Space X Sig A) : Set X := {x | S.base x}
/-- Outputs of a source: the answer under that reading, if the constraints hold. -/
def R (S : Space X Sig A) (p : X × Sig) : Set A := {a | S.cons p.1 p.2 ∧ S.ans p.1 p.2 = a}

/-- Under T1 every source has at most one output: this is the special shape of Chapter 8. -/
theorem R_subsingleton (S : Space X Sig A) (p : X × Sig) : (R S p).Subsingleton := by
  rintro a ⟨-, ha⟩ b ⟨-, hb⟩
  exact ha.symm.trans hb

/-- Possible = RR-06's "a ∈ R m at a represented m". -/
theorem possible_iff (S : Space X Sig A) (a : A) :
    S.Possible a ↔ ∃ m ∈ D S, Prod.fst m ∈ St S ∧ a ∈ R S m := by
  constructor
  · rintro ⟨x, hb, σ, hw, hc, he⟩
    exact ⟨(x, σ), ⟨hb, hw⟩, hb, hc, he⟩
  · rintro ⟨⟨x, σ⟩, ⟨hb, hw⟩, -, hc, he⟩
    exact ⟨x, hb, σ, hw, hc, he⟩

/-- Forced = RR-06's "inevitable in at least one represented fibre". -/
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

/-- **A reading's field is the RR-06 output of its graph.** -/
theorem outputs_graph (S : Space X Sig A) (M : X → Sig) :
    RR06.outputs (R S) (graph S M) = S.field M := by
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
/-- **A full-image subfamily is covered by the graphs of its sections**: if every relative reading
whose graph lies in `G` has field `F`, then `G`'s output is `F`.  This is where RR-06's subsets and
Chapter 8's one-meaning-per-member choices meet: outputs are unions, and a union of equal fields
is that field. -/
theorem outputs_eq_of_sections {S : Space X Sig A} (hne : Nonempty Sig) {G : Set (X × Sig)}
    (hG : G ⊆ D S) (img : Prod.fst '' G = St S) {F : Set A}
    (h : ∀ M, S.Relative M → graph S M ⊆ G → S.field M = F) : RR06.outputs (R S) G = F := by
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

/-- **Chapter 8's invariance criterion derived from RR-06's fixed-image criterion** through `T1`.
The statement is exactly `Cascade.Answer.Readings.Space.invariant_iff`; the proof uses
`RR06.fixed_image_exact_iff` and the section lemmas, and not the adopted proof. -/
theorem invariant_iff_via_RR06 (S : Space X Sig A) :
    S.Invariant ↔ ∀ a, S.Possible a → S.Forced a := by
  classical
  by_cases hne : Nonempty Sig
  swap
  · -- No readings at all: nothing is possible, and any two readings have empty fields.
    constructor
    · rintro - a ⟨x, -, σ, -⟩
      exact absurd ⟨σ⟩ hne
    · intro _ M M' _ _
      ext a
      rw [Space.field_mem_iff, Space.field_mem_iff]
      constructor
      · rintro ⟨x, -⟩; exact absurd ⟨M x⟩ hne
      · rintro ⟨x, -⟩; exact absurd ⟨M' x⟩ hne
  by_cases hfeas : ∀ x, S.base x → ∃ σ, S.within x σ
  swap
  · -- Some member has an empty contract: both sides hold vacuously.
    push Not at hfeas
    obtain ⟨x0, hb0, hno⟩ := hfeas
    constructor
    · intro _ a _
      exact ⟨x0, hb0, fun σ hw => absurd hw (hno σ)⟩
    · intro _ M M' hM _
      exact absurd (hM x0 hb0) (hno (M x0))
  -- The feasible case: RR-06 applies.
  have feas : St S ⊆ Prod.fst '' D S := by
    intro x hb
    obtain ⟨σ, hw⟩ := hfeas x hb
    exact ⟨(x, σ), ⟨hb, hw⟩, rfl⟩
  have key := RR06.fixed_image_exact_iff (D S) Prod.fst (St S) (R S) feas
  have rhs : (∀ m ∈ D S, Prod.fst m ∈ St S → ∀ a ∈ R S m,
      ∃ v ∈ St S, ∀ n ∈ D S, Prod.fst n = v → a ∈ R S n) ↔ ∀ a, S.Possible a → S.Forced a := by
    constructor
    · intro h a hp
      obtain ⟨m, hm, hv, ha⟩ := (possible_iff S a).1 hp
      exact (forced_iff S a).2 (h m hm hv a ha)
    · intro h m hm hv a ha
      exact (forced_iff S a).1 (h a ((possible_iff S a).2 ⟨m, hm, hv, ha⟩))
  rw [← rhs, ← key]
  constructor
  · intro hi G hG H hH pG pH
    let Ms : X → Sig := fun x =>
      if hb : S.base x then Classical.choose (hfeas x hb) else Classical.choice hne
    have rs : S.Relative Ms := by
      intro x hb
      have e : Ms x = Classical.choose (hfeas x hb) := by simp [Ms, hb]
      rw [e]
      exact Classical.choose_spec (hfeas x hb)
    rw [outputs_eq_of_sections hne hG pG (F := S.field Ms) (fun M hM _ => hi M Ms hM rs),
      outputs_eq_of_sections hne hH pH (F := S.field Ms) (fun M hM _ => hi M Ms hM rs)]
  · intro same M M' hM hM'
    rw [← outputs_graph, ← outputs_graph]
    exact same _ (graph_sub hM) _ (graph_sub hM') (graph_image S M) (graph_image S M')

/-- Sanity check: the derived statement is literally the adopted one. -/
example (S : Space X Sig A) :
    (S.Invariant ↔ ∀ a, S.Possible a → S.Forced a) := Space.invariant_iff

/-! ## Secondary question: the lower intersection -/

/-- **With some relative reading, the forced answers are exactly the intersection of all relative
fields** (the Chapter 8 counterpart of RR-06's `forced_iff`). -/
theorem forced_iff_mem_all {S : Space X Sig A} (h : ∃ M, S.Relative M) (a : A) :
    S.Forced a ↔ ∀ M, S.Relative M → a ∈ S.field M := by
  constructor
  · intro hf M hM
    exact Space.mem_of_forced hM hf
  · intro hall
    obtain ⟨M, hM⟩ := h
    by_contra hf
    obtain ⟨M1, M2, -, h2, -, hn⟩ := Space.contested (Space.possible_of_mem hM (hall M hM)) hf
    exact hn (hall M2 h2)

/-- RR-06's Boolean example read back through `T1`: one member, two readings, answer = reading. -/
def exLower : Space Unit Bool Bool where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun _ _ => True
  ans := fun _ σ => σ

/-- Under `T1`, `exLower`'s sources output singletons, exactly RR-06's `R b = {b}`. -/
theorem exLower_R (b : Bool) : R exLower ((), b) = {b} := by
  ext a
  simp [R, exLower, eq_comm]

/-- **The secondary question, formally.**  In a Chapter 8 space, every single answer can be
avoided by some relative reading (`contested`'s per-answer separation), the forced set is empty,
and yet no relative reading has the forced set as its field.  Per-answer avoidance (∀ a ∃ M) does
not give simultaneous avoidance (∃ M ∀ a). -/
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

end A1
end RR91
