import Mathlib.Data.Set.Image
import Mathlib.Tactic.FinCases

/-!
# Organization.Grain — correspondences between grains, with seams and overlap

A **correspondence** is a relation `R f c`: fine portion `f` participates in coarse portion `c`.
It may be many-to-many: a *seam* is a fine portion related to two coarse portions; overlapping
coarse scopes share fine portions.  No total coverage, no partition and no function is assumed.
Predicates at the two grains are related only by **separately supplied laws**:

* `ExT R Pf Pc` — *existential transport*: a coarse portion has `P` iff some participating fine
  portion has it;
* `Inh R Kf Kc` — *downward inheritance*: a classification of a coarse portion holds of every
  participating fine portion;
* `Homog R Kf Kc` — *pointwise homogeneity* (both directions along every pair of `R`);
* `Covers R` — every fine portion participates somewhere.

## Results
* **Polarity.**  Existential claims are exact under `ExT` and `Covers` (`ex_exact`).  A fine
  co-witness gives a coarse one (`co_fine_to_coarse`); the converse fails (`co_not_lift`) and
  holds when one of the two predicates is inherited (`co_lift_of_inh`).  Universal inclusions go
  coarse → fine under `ExT`, `Inh` and `Covers` (`incl_coarse_to_fine`) and fine → coarse under
  `ExT` and `Homog` (`incl_fine_to_coarse`), not otherwise (`incl_not_up`).
* **Seams.**  Homogeneity along a seam forces the two coarse classifications to agree
  (`seam_homog_forces`), so incompatible coarse classifications at a seam admit **no** homogeneous
  fine classification (`seam_no_homog`).  The existential classification `exClass` is always
  inherited (`exClass_inh`), but a fine label at a seam does not give the label to every scope
  through the seam (`seam_label_not_every_scope`).
* **Composition.**  `ExT`, `Inh`, `Homog` and `Covers` are closed under relational composition
  (`exT_comp`, `inh_comp`, `homog_comp`, `covers_comp`); without coverage of the middle grain a
  coarse universal claim no longer transports (`comp_needs_mid_cover`).  `ExT` is not symmetric
  (`exT_not_converse`).
* **Old-grain claims by translation.**  A coarse claim is preserved by translating it through
  `coarsen` (`translate_co`), not by reading its names on fine portions
  (`relabel_not_translation`); the fine co-witness is not a function of the coarsened world
  (`fine_cowitness_not_coarse`).
-/

namespace Organization.Grain

variable {F C D : Type}

/-! ## Laws -/

def Covers (R : F → C → Prop) : Prop := ∀ f, ∃ c, R f c
def ExT (R : F → C → Prop) (Pf : F → Prop) (Pc : C → Prop) : Prop := ∀ c, Pc c ↔ ∃ f, R f c ∧ Pf f
def Inh (R : F → C → Prop) (Kf : F → Prop) (Kc : C → Prop) : Prop := ∀ f c, R f c → Kc c → Kf f
def Homog (R : F → C → Prop) (Kf : F → Prop) (Kc : C → Prop) : Prop := ∀ f c, R f c → (Kf f ↔ Kc c)

theorem homog_inh {R : F → C → Prop} {Kf : F → Prop} {Kc : C → Prop} (h : Homog R Kf Kc) :
    Inh R Kf Kc := fun f c hr hk => (h f c hr).2 hk

/-! ## Polarity -/

theorem ex_exact {R : F → C → Prop} {Pf : F → Prop} {Pc : C → Prop} (h : ExT R Pf Pc)
    (hc : Covers R) : (∃ c, Pc c) ↔ ∃ f, Pf f := by
  constructor
  · rintro ⟨c, hp⟩; obtain ⟨f, -, hf⟩ := (h c).1 hp; exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩; obtain ⟨c, hr⟩ := hc f; exact ⟨c, (h c).2 ⟨f, hr, hf⟩⟩

theorem co_fine_to_coarse {R : F → C → Prop} {Af Bf : F → Prop} {Ac Bc : C → Prop}
    (hA : ExT R Af Ac) (hB : ExT R Bf Bc) (hc : Covers R) :
    (∃ f, Af f ∧ Bf f) → ∃ c, Ac c ∧ Bc c := by
  rintro ⟨f, ha, hb⟩; obtain ⟨c, hr⟩ := hc f
  exact ⟨c, (hA c).2 ⟨f, hr, ha⟩, (hB c).2 ⟨f, hr, hb⟩⟩

/-- **A coarse co-witness does not lift**: one coarse portion, two fine portions, `A` at one and
`B` at the other; both laws are existential transport and coverage holds. -/
theorem co_not_lift :
    ∃ (R : Fin 2 → Unit → Prop) (Af Bf : Fin 2 → Prop) (Ac Bc : Unit → Prop),
      ExT R Af Ac ∧ ExT R Bf Bc ∧ Covers R ∧ (∃ c, Ac c ∧ Bc c) ∧ ¬ ∃ f, Af f ∧ Bf f := by
  refine ⟨fun _ _ => True, fun f => f = 0, fun f => f = 1, fun _ => True, fun _ => True,
    fun c => ?_, fun c => ?_, fun f => ⟨(), trivial⟩, ⟨(), trivial, trivial⟩, ?_⟩
  · exact ⟨fun _ => ⟨0, trivial, rfl⟩, fun _ => trivial⟩
  · exact ⟨fun _ => ⟨1, trivial, rfl⟩, fun _ => trivial⟩
  · rintro ⟨f, h0, h1⟩; rw [h0] at h1; exact absurd h1 (by decide)

/-- **Supply changes the transport**: if one predicate is a classification inherited downward,
a coarse co-witness does lift . -/
theorem co_lift_of_inh {R : F → C → Prop} {Af Bf : F → Prop} {Ac Bc : C → Prop}
    (hA : ExT R Af Ac) (hB : Inh R Bf Bc) : (∃ c, Ac c ∧ Bc c) → ∃ f, Af f ∧ Bf f := by
  rintro ⟨c, ha, hb⟩; obtain ⟨f, hr, hf⟩ := (hA c).1 ha; exact ⟨f, hf, hB f c hr hb⟩

theorem incl_coarse_to_fine {R : F → C → Prop} {Af Kf : F → Prop} {Ac Kc : C → Prop}
    (hA : ExT R Af Ac) (hK : Inh R Kf Kc) (hc : Covers R) :
    (∀ c, Ac c → Kc c) → ∀ f, Af f → Kf f := by
  intro h f ha; obtain ⟨c, hr⟩ := hc f; exact hK f c hr (h c ((hA c).2 ⟨f, hr, ha⟩))

theorem incl_fine_to_coarse {R : F → C → Prop} {Af Kf : F → Prop} {Ac Kc : C → Prop}
    (hA : ExT R Af Ac) (hK : Homog R Kf Kc) :
    (∀ f, Af f → Kf f) → ∀ c, Ac c → Kc c := by
  intro h c ha; obtain ⟨f, hr, hf⟩ := (hA c).1 ha; exact (hK f c hr).1 (h f hf)

/-- Without homogeneity a fine universal claim does not go up. -/
theorem incl_not_up :
    ∃ (R : Unit → Unit → Prop) (Af Kf : Unit → Prop) (Ac Kc : Unit → Prop),
      ExT R Af Ac ∧ Inh R Kf Kc ∧ Covers R ∧ (∀ f, Af f → Kf f) ∧ ¬ ∀ c, Ac c → Kc c :=
  ⟨fun _ _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => False,
    fun _ => ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩, fun _ _ _ h => h.elim,
    fun _ => ⟨(), trivial⟩, fun _ _ => trivial, fun h => h () trivial⟩

/-! ## Seams -/

theorem seam_homog_forces {R : F → C → Prop} {Kf : F → Prop} {Kc : C → Prop}
    (h : Homog R Kf Kc) {f : F} {c₁ c₂ : C} (h₁ : R f c₁) (h₂ : R f c₂) : Kc c₁ ↔ Kc c₂ :=
  (h f c₁ h₁).symm.trans (h f c₂ h₂)

/-- **Incompatible coarse classifications at a seam admit no homogeneous fine classification.** -/
theorem seam_no_homog {R : F → C → Prop} {Kc : C → Prop} {f : F} {c₁ c₂ : C}
    (h₁ : R f c₁) (h₂ : R f c₂) (hk₁ : Kc c₁) (hk₂ : ¬ Kc c₂) : ¬ ∃ Kf, Homog R Kf Kc :=
  fun ⟨_, h⟩ => hk₂ ((seam_homog_forces h h₁ h₂).1 hk₁)

/-- The existential classification: a fine portion takes every label of a scope it touches. -/
def exClass (R : F → C → Prop) (Kc : C → Prop) (f : F) : Prop := ∃ c, R f c ∧ Kc c

theorem exClass_inh (R : F → C → Prop) (Kc : C → Prop) : Inh R (exClass R Kc) Kc :=
  fun f c hr hk => ⟨c, hr, hk⟩

/-- At a seam the fine label does not give the label to every scope through the seam. -/
theorem seam_label_not_every_scope :
    let R : Unit → Bool → Prop := fun _ _ => True
    let Kc : Bool → Prop := fun c => c = true
    exClass R Kc () ∧ ¬ ∀ c, R () c → Kc c :=
  ⟨⟨true, trivial, rfl⟩, fun h => absurd (h false trivial) (by decide)⟩

/-! ## Composition and converse -/

def comp (R₁ : F → D → Prop) (R₂ : D → C → Prop) (f : F) (c : C) : Prop := ∃ d, R₁ f d ∧ R₂ d c

theorem exT_comp {R₁ : F → D → Prop} {R₂ : D → C → Prop} {Pf : F → Prop} {Pd : D → Prop}
    {Pc : C → Prop} (h₁ : ExT R₁ Pf Pd) (h₂ : ExT R₂ Pd Pc) : ExT (comp R₁ R₂) Pf Pc := by
  intro c; rw [h₂ c]; constructor
  · rintro ⟨d, hr, hp⟩; obtain ⟨f, hr', hf⟩ := (h₁ d).1 hp; exact ⟨f, ⟨d, hr', hr⟩, hf⟩
  · rintro ⟨f, ⟨d, hr', hr⟩, hf⟩; exact ⟨d, hr, (h₁ d).2 ⟨f, hr', hf⟩⟩

theorem inh_comp {R₁ : F → D → Prop} {R₂ : D → C → Prop} {Kf : F → Prop} {Kd : D → Prop}
    {Kc : C → Prop} (h₁ : Inh R₁ Kf Kd) (h₂ : Inh R₂ Kd Kc) : Inh (comp R₁ R₂) Kf Kc := by
  rintro f c ⟨d, hr₁, hr₂⟩ hk; exact h₁ _ d hr₁ (h₂ d c hr₂ hk)

theorem homog_comp {R₁ : F → D → Prop} {R₂ : D → C → Prop} {Kf : F → Prop} {Kd : D → Prop}
    {Kc : C → Prop} (h₁ : Homog R₁ Kf Kd) (h₂ : Homog R₂ Kd Kc) : Homog (comp R₁ R₂) Kf Kc := by
  rintro f c ⟨d, hr₁, hr₂⟩; exact (h₁ f d hr₁).trans (h₂ d c hr₂)

theorem covers_comp {R₁ : F → D → Prop} {R₂ : D → C → Prop} (h₁ : Covers R₁) (h₂ : Covers R₂) :
    Covers (comp R₁ R₂) := by
  intro f; obtain ⟨d, hd⟩ := h₁ f; obtain ⟨c, hc⟩ := h₂ d; exact ⟨c, d, hd, hc⟩

/-- **Composition fails when the middle grain is not covered**: a coarse universal claim holds
and its fine counterpart fails, although every law holds step by step. -/
theorem comp_needs_mid_cover :
    ∃ (R₁ : Unit → Unit → Prop) (R₂ : Unit → Unit → Prop) (Af Kf : Unit → Prop)
      (Ad Kd : Unit → Prop) (Ac Kc : Unit → Prop),
      Covers R₁ ∧ ¬ Covers R₂ ∧ ExT R₁ Af Ad ∧ ExT R₂ Ad Ac ∧ Inh R₁ Kf Kd ∧ Inh R₂ Kd Kc ∧
        (∀ c, Ac c → Kc c) ∧ ¬ ∀ f, Af f → Kf f := by
  refine ⟨fun _ _ => True, fun _ _ => False, fun _ => True, fun _ => False, fun _ => True,
    fun _ => False, fun _ => False, fun _ => False, fun _ => ⟨(), trivial⟩,
    fun h => (h ()).elim fun _ h => h, ?_, ?_, fun _ _ _ h => h, fun _ _ h => h.elim,
    fun _ h => h.elim, fun h => h () trivial⟩
  · exact fun _ => ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩
  · exact fun _ => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩

/-- **Existential transport is not symmetric.** -/
theorem exT_not_converse :
    ∃ (R : Fin 2 → Unit → Prop) (Pf : Fin 2 → Prop) (Pc : Unit → Prop),
      ExT R Pf Pc ∧ ¬ ExT (fun c f => R f c) Pc Pf :=
  ⟨fun _ _ => True, fun f => f = 0, fun _ => True,
    fun _ => ⟨fun _ => ⟨0, trivial, rfl⟩, fun _ => trivial⟩,
    fun h => absurd ((h 1).2 ⟨(), trivial, trivial⟩) (by decide)⟩

/-! ## Old-grain claims, worlds and information -/

/-- The coarse reading of a fine predicate along `R` (existential transport, by construction). -/
def coarsen (R : F → C → Prop) (Pf : F → Prop) (c : C) : Prop := ∃ f, R f c ∧ Pf f

theorem coarsen_exT (R : F → C → Prop) (Pf : F → Prop) : ExT R Pf (coarsen R Pf) := fun _ => Iff.rfl

/-- **Translation preserves an old-grain claim exactly.** -/
theorem translate_co (R : F → C → Prop) (Af Bf : F → Prop) :
    (∃ c, coarsen R Af c ∧ coarsen R Bf c) ↔
      ∃ c, (∃ f, R f c ∧ Af f) ∧ (∃ f, R f c ∧ Bf f) := Iff.rfl

/-- **Relabeling is not translation**: reading the old co-witness claim on fine portions gives a
different claim. -/
theorem relabel_not_translation :
    ∃ (R : Fin 2 → Unit → Prop) (Af Bf : Fin 2 → Prop),
      (∃ c, coarsen R Af c ∧ coarsen R Bf c) ∧ ¬ ∃ f, Af f ∧ Bf f := by
  obtain ⟨R, Af, Bf, Ac, Bc, hA, hB, -, ⟨c, ha, hb⟩, hno⟩ := co_not_lift
  exact ⟨R, Af, Bf, ⟨c, (hA c).1 ha, (hB c).1 hb⟩, hno⟩

/-- **The fine co-witness is not a function of the coarsened world.** -/
theorem fine_cowitness_not_coarse :
    let R : Fin 2 → Unit → Prop := fun _ _ => True
    ∃ (A₁ B₁ A₂ B₂ : Fin 2 → Prop),
      coarsen R A₁ = coarsen R A₂ ∧ coarsen R B₁ = coarsen R B₂ ∧
        (∃ f, A₁ f ∧ B₁ f) ∧ ¬ ∃ f, A₂ f ∧ B₂ f := by
  intro R
  refine ⟨fun f => f = 0, fun f => f = 0, fun f => f = 0, fun f => f = 1, ?_, ?_, ⟨0, rfl, rfl⟩, ?_⟩
  · rfl
  · funext c; apply propext; exact ⟨fun _ => ⟨1, trivial, rfl⟩, fun _ => ⟨0, trivial, rfl⟩⟩
  · rintro ⟨f, h0, h1⟩; rw [h0] at h1; exact absurd h1 (by decide)

end Organization.Grain
