import Research.A005.SchemaResolves
import Research.B003.Refinement
import Research.B006.ExperimentOrder

open B003.Refinement (Confused)
open B006.ExperimentOrder (cell)


/-!
# A005 follow-up — schema flags against the residual pair catalogue

`Confused` is `B003.Refinement.Confused` (Research/B003/Refinement.lean), imported.
Of the three senses of the record 2026-12-08-consequential-refinement-residual-pair-catalogue,
*contributes* and *needed* are defined here from its prose.  *Completes* has no definition of its
own: `(s, o)` completes `q` on `Γ` when the paired observation resolves it,
`Resolves Γ (fun m => (s m, o m)) q` (the adopted `Cascade.Observation.Resolves`; written out by
`B003.Refinement.resolves_pair_iff_kernel`).  Likewise "`s` is constant on `Γ`" ("nothing yet known")
is `Resolves Γ (fun _ => ()) s`: the observation that sees nothing resolves `s`.
-/

namespace SchemaBridge

open Cascade.Observation (Resolves)

/-! ## Semantic flags, abstract relational setting -/

namespace Rel

variable {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A)

def PossibleAns (a : A) : Prop := ∃ w, Adm w ∧ ans w = a
def Feasible (c : O) : Prop := ∃ w, Adm w ∧ P w c
/-- Semantic `someSplit` (as in `Inquiry.analysis_sound`). -/
def SomeSplit : Prop := ∃ c, Feasible Adm P c ∧ ∃ a, PossibleAns Adm ans a ∧ ¬ Fld Adm P ans a c
/-- Semantic `allReduce`. -/
def AllReduce : Prop := ∀ c, Feasible Adm P c → ∃ a, PossibleAns Adm ans a ∧ ¬ Fld Adm P ans a c

variable {Adm P ans}

theorem feasible_iff_fld (c : O) : Feasible Adm P c ↔ ∃ a, Fld Adm P ans a c :=
  ⟨fun ⟨w, h1, h2⟩ => ⟨_, w, h1, rfl, h2⟩, fun ⟨_, w, h1, _, h2⟩ => ⟨w, h1, h2⟩⟩

/-- (c) reduce ⇒ split, when some outcome is feasible. -/
theorem someSplit_of_allReduce (h : AllReduce Adm P ans) (hf : ∃ c, Feasible Adm P c) :
    SomeSplit Adm P ans :=
  let ⟨c, hc⟩ := hf; ⟨c, hc, h c hc⟩

/-- (c) resolve with two possible answers ⇒ reduce. -/
theorem allReduce_of_allResolve (h : AllResolve Adm P ans) {a₁ a₂ : A}
    (h₁ : PossibleAns Adm ans a₁) (h₂ : PossibleAns Adm ans a₂) (hne : a₁ ≠ a₂) :
    AllReduce Adm P ans := by
  intro c hc
  obtain ⟨a₀, h₀⟩ := (feasible_iff_fld (ans := ans) c).mp hc
  by_cases e : a₁ = a₀
  · exact ⟨a₂, h₂, fun hf => hne (e.trans (h c a₀ a₂ h₀ hf))⟩
  · exact ⟨a₁, h₁, fun hf => e (h c a₁ a₀ hf h₀)⟩

/-- reduce with a feasible outcome ⇒ two possible answers. -/
theorem two_answers_of_allReduce (h : AllReduce Adm P ans) (hf : ∃ c, Feasible Adm P c) :
    ∃ a a', PossibleAns Adm ans a ∧ PossibleAns Adm ans a' ∧ a ≠ a' := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨a₀, w, hw, rfl, hp⟩ := (feasible_iff_fld (ans := ans) c).mp hc
  obtain ⟨a, ha, hna⟩ := h c hc
  exact ⟨ans w, a, ⟨w, hw, rfl⟩, ha, fun e => hna (e ▸ ⟨w, hw, rfl, hp⟩)⟩

end Rel

/-! ## The residual pair catalogue (B003) -/

namespace Residual

variable {M B C A : Type}


/-- contributes: `o` separates some confused pair. -/
def Contributes (Γ : Set M) (s : M → B) (q : M → A) (o : M → C) : Prop :=
  ∃ x y, Confused Γ s q x y ∧ o x ≠ o y

/-- needed (in context `s`): `s` does not resolve `q`, the pair `(s, o)` does (`o` completes `s`). -/
def Needed (Γ : Set M) (s : M → B) (q : M → A) (o : M → C) : Prop :=
  ¬ Resolves Γ s q ∧ Resolves Γ (fun m => (s m, o m)) q

/-- Relational contribution (my definition): some confused pair is separated by the schema, in
that one of them predicts an outcome the other does not. -/
def RContributes (Γ : Set M) (s : M → B) (q : M → A) (P : M → C → Prop) : Prop :=
  ∃ x y, Confused Γ s q x y ∧ ∃ c, P x c ∧ ¬ P y c

/-- The graph of a map as a relation: the functional observation as a schema. -/
abbrev graph {M C : Type*} (o : M → C) : M → C → Prop := fun w c => o w = c

theorem rcontributes_graph_iff {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    RContributes Γ s q (graph o) ↔ Contributes Γ s q o := by
  constructor
  · rintro ⟨x, y, hc, c, hx, hy⟩
    exact ⟨x, y, hc, fun e => hy (e.symm.trans hx)⟩
  · rintro ⟨x, y, hc, hne⟩
    exact ⟨x, y, hc, o x, rfl, fun e => hne e.symm⟩

/-! Below, `s` constant on `Γ` ("nothing yet known") is the hypothesis `Resolves Γ (fun _ => ()) s`. -/

/-! ### (b) split ⇒ contributes (relational, hence functional) -/

theorem rcontributes_of_someSplit {Γ : Set M} {s : M → B} {q : M → A} {P : M → C → Prop}
    (hs : Resolves Γ (fun _ => ()) s) (h : Rel.SomeSplit (· ∈ Γ) P q) : RContributes Γ s q P := by
  obtain ⟨c, ⟨x, hx, hpx⟩, a, ⟨y, hy, rfl⟩, hn⟩ := h
  refine ⟨x, y, ⟨hx, hy, hs x hx y hy rfl, fun e => hn ⟨x, hx, e, hpx⟩⟩, c, hpx,
    fun hpy => hn ⟨y, hy, rfl, hpy⟩⟩

theorem contributes_of_someSplit {Γ : Set M} {s : M → B} {q : M → A} {o : M → C}
    (hs : Resolves Γ (fun _ => ()) s) (h : Rel.SomeSplit (· ∈ Γ) (graph o) q) : Contributes Γ s q o :=
  rcontributes_graph_iff.mp (rcontributes_of_someSplit hs h)

/-! ### (a) resolve ⇔ completes (functional, `s` constant) -/

/-- With `s` constant on `Γ`, the pair `(s, o)` resolves `q` exactly when `o` alone does. -/
theorem resolves_pair_iff_of_const {Γ : Set M} {s : M → B} {q : M → A} {o : M → C}
    (hs : Resolves Γ (fun _ => ()) s) :
    Resolves Γ (fun m => (s m, o m)) q ↔ Resolves Γ o q := by
  constructor
  · intro h x hx y hy he
    exact h x hx y hy (Prod.ext (hs x hx y hy rfl) he)
  · intro h x hx y hy he
    exact h x hx y hy (congrArg Prod.snd he)

theorem allResolve_iff_resolves_pair {Γ : Set M} {s : M → B} {q : M → A} {o : M → C}
    (hs : Resolves Γ (fun _ => ()) s) :
    Rel.AllResolve (· ∈ Γ) (graph o) q ↔ Resolves Γ (fun m => (s m, o m)) q := by
  rw [resolves_pair_iff_of_const hs]
  exact Rel.allResolve_iff_resolves_of_exact _ _ q o (fun _ _ => rfl) (fun _ _ _ h => h.symm)

/-! ### (d) needed = allResolve ∧ allReduce on a nonempty family (functional, `s` constant) -/

theorem not_resolves_const_iff {Γ : Set M} {s : M → B} {q : M → A} (hs : Resolves Γ (fun _ => ()) s) :
    ¬ Resolves Γ s q ↔ ∃ a a', Rel.PossibleAns (· ∈ Γ) q a ∧ Rel.PossibleAns (· ∈ Γ) q a' ∧ a ≠ a' := by
  constructor
  · intro h
    by_contra hc
    exact h fun x hx y hy _ => by
      by_contra hne
      exact hc ⟨q x, q y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩
  · rintro ⟨_, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩ h
    exact hne (h x hx y hy (hs x hx y hy rfl))

theorem needed_iff {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} (hs : Resolves Γ (fun _ => ()) s) :
    Needed Γ s q o ↔
      Rel.AllResolve (· ∈ Γ) (graph o) q ∧ Rel.AllReduce (· ∈ Γ) (graph o) q ∧ Γ.Nonempty := by
  unfold Needed
  rw [← allResolve_iff_resolves_pair hs, not_resolves_const_iff hs]
  constructor
  · rintro ⟨⟨a, a', ha, ha', hne⟩, hr⟩
    have ⟨x, hx, _⟩ := ha
    exact ⟨hr, Rel.allReduce_of_allResolve hr ha ha' hne, x, hx⟩
  · rintro ⟨hr, hred, x, hx⟩
    exact ⟨Rel.two_answers_of_allReduce hred ⟨o x, x, hx, rfl⟩, hr⟩

/-- With `s` constant, contribution is a property of the answer–outcome field: two field points
differing in both coordinates. -/
theorem contributes_iff_field {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} (hs : Resolves Γ (fun _ => ()) s) :
    Contributes Γ s q o ↔
      ∃ a c a' c', Rel.Fld (· ∈ Γ) (graph o) q a c ∧ Rel.Fld (· ∈ Γ) (graph o) q a' c' ∧
        a ≠ a' ∧ c ≠ c' := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, -, hq⟩, ho⟩
    exact ⟨q x, o x, q y, o y, ⟨x, hx, rfl, rfl⟩, ⟨y, hy, rfl, rfl⟩, hq, ho⟩
  · rintro ⟨_, _, _, _, ⟨x, hx, rfl, rfl⟩, ⟨y, hy, rfl, rfl⟩, hq, ho⟩
    exact ⟨x, y, ⟨hx, hy, hs x hx y hy rfl, hq⟩, ho⟩

/-! ### (e) nonconstant `s`: cellwise -/


/-- The pair `(s, o)` resolves `q` on `Γ` exactly when `o` resolves it on every `s`-cell. -/
theorem resolves_pair_iff_cells {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b, Resolves (cell Γ s b) o q := by
  constructor
  · rintro h b x ⟨hx, rfl⟩ y ⟨hy, hys⟩ he
    exact h x hx y hy (Prod.ext hys.symm he)
  · intro h x hx y hy he
    exact h (s x) x ⟨hx, rfl⟩ y ⟨hy, (congrArg Prod.fst he).symm⟩ (congrArg Prod.snd he)

/-- Completion relative to `s` = semantic `allResolve` of `o` on *every* accepted `s`-cell. -/
theorem resolves_pair_iff_allResolve_cells {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b, Rel.AllResolve (· ∈ cell Γ s b) (graph o) q := by
  rw [resolves_pair_iff_cells]
  refine forall_congr' fun b => ?_
  exact (Rel.allResolve_iff_resolves_of_exact _ _ q o (fun _ _ => rfl)
    (fun _ _ _ h => h.symm)).symm

/-- Contribution relative to `s` = contribution (with nothing known) on *some* `s`-cell. -/
theorem contributes_iff_cells {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Contributes Γ s q o ↔ ∃ b, Contributes (cell Γ s b) (fun _ => ()) q o := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, ho⟩
    exact ⟨s x, x, y, ⟨⟨hx, rfl⟩, ⟨hy, hs.symm⟩, rfl, hq⟩, ho⟩
  · rintro ⟨b, x, y, ⟨⟨hx, hxs⟩, ⟨hy, hys⟩, -, hq⟩, ho⟩
    exact ⟨x, y, ⟨hx, hy, hxs.trans hys.symm, hq⟩, ho⟩

/-- A split on one accepted cell contributes relative to `s`. -/
theorem contributes_of_someSplit_cell {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} (b : B)
    (h : Rel.SomeSplit (· ∈ cell Γ s b) (graph o) q) : Contributes Γ s q o :=
  contributes_iff_cells.mpr ⟨b, contributes_of_someSplit (fun _ _ _ _ _ => rfl) h⟩

/-- Neededness relative to `s` is *not* cellwise `allResolve ∧ allReduce`: `s` may already
resolve on some cells. Needed iff completes and some cell has two answers. -/
theorem needed_iff_cells {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Needed Γ s q o ↔ (∀ b, Rel.AllResolve (· ∈ cell Γ s b) (graph o) q) ∧
      ∃ b, ¬ Resolves (cell Γ s b) s q := by
  unfold Needed
  rw [resolves_pair_iff_allResolve_cells, and_comm]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h fun x hx y hy he => hc (s x) x ⟨hx, rfl⟩ y ⟨hy, he.symm⟩ he
  · rintro ⟨b, hb⟩ h
    exact hb fun x hx y hy he => h x hx.1 y hy.1 he

end Residual

/-! ## Counterexamples (lead's four-point family): `Bool × Bool`, `q = fst` -/

namespace ResidualExample

open Rel Residual

abbrev Γ : Set (Bool × Bool) := Set.univ
abbrev s : Bool × Bool → Unit := fun _ => ()
abbrev q : Bool × Bool → Bool := Prod.fst
/-- `o₁ = snd`: x₁=(ff,ff), x₂=(ff,tt), y₁=(tt,ff), y₂=(tt,tt); o(x₁)=o(y₁)=ff, o(x₂)=o(y₂)=tt. -/
abbrev o₁ : Bool × Bool → Bool := Prod.snd
abbrev o₂ : Bool × Bool → Bool := fun _ => false

theorem fld₁ (a c : Bool) : Fld (· ∈ Γ) (graph o₁) q a c := ⟨(a, c), trivial, rfl, rfl⟩
theorem fld₂ (a : Bool) : Fld (· ∈ Γ) (graph o₂) q a false := ⟨(a, false), trivial, rfl, rfl⟩

/-- (b) The converse fails: `o₁` contributes, yet no outcome splits. -/
theorem contributes_not_split :
    Contributes Γ s q o₁ ∧ ¬ SomeSplit (· ∈ Γ) (graph o₁) q :=
  ⟨⟨(false, false), (true, true), ⟨trivial, trivial, rfl, by decide⟩, by decide⟩,
   fun ⟨c, _, a, _, hn⟩ => hn (fld₁ a c)⟩

/-- (d) The four flags do not determine contribution: `o₁` and `o₂` agree on all four flags
(no split, no reduce, no resolve, covers), but only `o₁` contributes. -/
theorem flags_do_not_determine_contributes :
    (¬ SomeSplit (· ∈ Γ) (graph o₁) q ∧ ¬ AllReduce (· ∈ Γ) (graph o₁) q ∧
      ¬ AllResolve (· ∈ Γ) (graph o₁) q ∧ Covers (· ∈ Γ) (graph o₁) q) ∧
    (¬ SomeSplit (· ∈ Γ) (graph o₂) q ∧ ¬ AllReduce (· ∈ Γ) (graph o₂) q ∧
      ¬ AllResolve (· ∈ Γ) (graph o₂) q ∧ Covers (· ∈ Γ) (graph o₂) q) ∧
    Contributes Γ s q o₁ ∧ ¬ Contributes Γ s q o₂ := by
  have f₂ : ∀ c, Feasible (· ∈ Γ) (graph o₂) c → c = false := fun c ⟨_, _, h⟩ => h.symm
  refine ⟨⟨contributes_not_split.2, fun h => ?_, fun h => absurd (h false false true
      (fld₁ false false) (fld₁ true false)) (by decide),
      fun a _ => ⟨false, fld₁ a false⟩⟩,
    ⟨fun ⟨c, hc, a, _, hn⟩ => hn (f₂ c hc ▸ fld₂ a), fun h => ?_,
      fun h => absurd (h false false true (fld₂ false) (fld₂ true)) (by decide),
      fun a _ => ⟨false, fld₂ a⟩⟩,
    contributes_not_split.1, fun ⟨_, _, _, hne⟩ => hne rfl⟩
  · obtain ⟨a, _, hn⟩ := h false ⟨(false, false), trivial, rfl⟩
    exact hn (fld₁ a false)
  · obtain ⟨a, _, hn⟩ := h false ⟨(false, false), trivial, rfl⟩
    exact hn (fld₂ a)

end ResidualExample

/-! ## (e) Cascade: a schema on a conditioned input is the abstract field on the accepted cell -/

open Cascade Inquiry in
theorem predicts_cond_iff (I : Input) (φ : Fml) (m : Obs) (W : World) (o : Nat) :
    m.Predicts (cond I φ) W o ↔ m.Predicts I W o := by
  unfold Obs.Predicts
  exact and_congr_right fun _ => fsem_congr I (cond I φ) rfl rfl W _ _ _

open Cascade Inquiry in
theorem field_cond_iff (I : Input) (φ : Fml) (q : Question) (m : Obs) (a : Ans) (o : Nat) :
    Inquiry.Field (cond I φ) q m a o ↔
      Rel.Fld (fun W => Admissible I W ∧ fsem I W I.laws [] φ) (m.Predicts I) (answerOf I q) a o := by
  constructor
  · rintro ⟨W, hW, ha, hp⟩
    exact ⟨W, (admissible_cond_iff I φ W).mp hW, (answerOf_cond I φ q W).symm.trans ha,
      (predicts_cond_iff I φ m W o).mp hp⟩
  · rintro ⟨W, hW, ha, hp⟩
    exact ⟨W, (admissible_cond_iff I φ W).mpr hW, (answerOf_cond I φ q W).trans ha,
      (predicts_cond_iff I φ m W o).mpr hp⟩

end SchemaBridge
