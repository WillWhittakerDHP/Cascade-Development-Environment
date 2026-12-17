import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Attribution
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Summaries

/-!
# Book I · Listed, unlisted and absent bearers under register growth (1March06, Inquiry C)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. Imports
`Attribution` and `Summaries`; neither is modified.

## Question

r6 represents an attribution by `subject : Occ → Option Cand`. `none` then merges two different
accounts: a bearer outside the current register, and no bearer at the stated grain (r6 handoff,
item 8). How are a listed bearer, an unlisted bearer and an absent bearer kept apart, how do the r6
candidate-set results read once they are, and what survives when the register grows?

## Account

* **World-relative and register-relative.** An account `s` gives each occurrence a *world* bearer,
  `bear s o : Option B` over the type `B` of possible bearers at the grain; `none` is "no bearer at
  this grain". A *register* is an injective listing `reg : C → B`. Three register-relative slots
  are defined from these two: `ListedAs reg bear s o c` (`bear s o = some (reg c)`), `Unlisted`
  (a bearer outside the range of `reg`) and `Absent` (`none`). Absence is world-relative
  (independent of `reg`); listing and unlisting are register-relative.
* **Five states, kept apart.** Listed attribution, unlisted bearer, no bearer, an unopened inquiry
  (r6 `Records.Inquiry.unopened`) and an opened inquiry with an inconsistent (empty) family are
  distinct; `five_states_distinct` exhibits each with a different extended summary or verdict.
* **The r6 view.** `r6view reg (bear s o)` is the r6 subject: `some c` for a listed bearer, `none`
  otherwise. It merges `Unlisted` and `Absent` (`r6view_merges`).
* **What survives unchanged.** Attribution to a listed candidate and exclusion of a listed
  candidate mean the same in both readings (`listed_attribution_same`, `listed_exclusion_same`):
  r6 `AttributedOn` already demands coverage, so the merge does not bite there.
* **What needs the extended summary.** The listed candidate set alone does not settle attribution:
  a singleton listed set with a surviving unlisted bearer is the control
  (`singleton_listed_unlisted_open`). The extended summary `ExtCands` (listed set, unlisted
  possible, absent possible) is certified for listed attribution on inhabited families
  (`ext_adequate_listed`), and the listed set alone is not (`listed_not_adequate`). "Some bearer"
  is a world query that the r6 view cannot answer (`some_bearer_not_r6`).
* **Sameness and the r6 view.** Two occurrences with the same unlisted bearer are the same in the
  world and not the same in the r6 view (`sameness_hidden_by_unlisted`). So register sameness can miss
  world sameness when an unlisted bearer survives; with an injective register and `RegisterExhaustive`
  the two coincide (not stated as a theorem here). The world reading is one way to answer sameness,
  not the only one.
* **Admitted-class premise.** Under `RegisterExhaustive` (every compatible bearer is listed),
  r6 coverage coincides with world coverage (`covered_iff_of_exhaustive`). Without exhaustiveness
  the two can differ in one direction only: register coverage implies world coverage with no premise
  (a listed bearer is a bearer), while world coverage can hold when register coverage fails because an
  unlisted bearer survives (`register_coverage_not_world`). What is unsound without exhaustiveness is
  inferring non-coverage, absence or "no bearer" from register silence.
* **Register growth.** A new register `reg'` with an explicit correspondence `j : C → C'`,
  `reg' ∘ j = reg`. Listed attributions and listed exclusions survive under `j`
  (`listed_survives_growth`, `excluded_survives_growth`); absence and every world query are
  untouched (`absent_register_free`). A formerly unlisted bearer can become listed
  (`growth_names_unlisted`), which changes register-relative verdicts while the world family is
  unchanged. Without a correspondence, a silent substitution of the register sends an existing
  name to another bearer and the attribution is not carried (`silent_substitution_breaks`).

No axiom, `sorry` or placeholder is used.
-/

universe u v w x

namespace CascadeGen9.BookI.Register

open Cascade.QuestionStatus CascadeGen9.BookI.Summaries

variable {σ : Type u} {Occ : Type v} {B : Type w} {C : Type x}

/-! ## §1 Slots -/

/-- Register-relative: the world bearer is the listed candidate `c`. -/
abbrev ListedAs (reg : C → B) (bear : σ → Occ → Option B) (s : σ) (o : Occ) (c : C) : Prop :=
  bear s o = some (reg c)

/-- Register-relative: the world bearer exists and is outside the register. -/
abbrev Unlisted (reg : C → B) (bear : σ → Occ → Option B) (s : σ) (o : Occ) : Prop :=
  ∃ x, bear s o = some x ∧ x ∉ Set.range reg

/-- World-relative: no bearer at the stated grain. -/
abbrev Absent (bear : σ → Occ → Option B) (s : σ) (o : Occ) : Prop := bear s o = none

/-- World-relative: some bearer. -/
abbrev HasBearer (bear : σ → Occ → Option B) (s : σ) (o : Occ) : Prop := (bear s o).isSome

/-- Every account is in exactly one slot. -/
theorem slot_trichotomy (reg : C → B) (bear : σ → Occ → Option B) (s : σ) (o : Occ) :
    (∃ c, ListedAs reg bear s o c) ∨ Unlisted reg bear s o ∨ Absent bear s o := by
  rcases h : bear s o with _ | x
  · exact Or.inr (Or.inr h)
  · by_cases hx : x ∈ Set.range reg
    · obtain ⟨c, rfl⟩ := hx; exact Or.inl ⟨c, h⟩
    · exact Or.inr (Or.inl ⟨x, h, hx⟩)

theorem slots_exclusive (reg : C → B) (bear : σ → Occ → Option B) (s : σ) (o : Occ) :
    (∀ c, ListedAs reg bear s o c → ¬ Unlisted reg bear s o ∧ ¬ Absent bear s o) ∧
      (Unlisted reg bear s o → ¬ Absent bear s o) := by
  refine ⟨fun c hc => ⟨fun ⟨x, hx, hn⟩ => ?_, fun ha => ?_⟩, fun ⟨x, hx, _⟩ ha => ?_⟩
  · simp only [ListedAs] at hc; rw [hx] at hc; exact hn ⟨c, (Option.some.inj hc).symm⟩
  · simp only [ListedAs] at hc; rw [ha] at hc; cases hc
  · simp only [Absent] at ha; rw [hx] at ha; cases ha

/-! ## §2 The r6 view merges unlisted and absent -/

open Classical in
/-- The r6 subject: the listed candidate, or `none`. -/
noncomputable def r6view (reg : C → B) : Option B → Option C
  | none => none
  | some x => if h : x ∈ Set.range reg then some (Classical.choose h) else none

theorem r6view_listed {reg : C → B} (hinj : Function.Injective reg) (c : C) :
    r6view reg (some (reg c)) = some c := by
  have h : reg c ∈ Set.range reg := ⟨c, rfl⟩
  simp only [r6view, dite_cond_eq_true (eq_true h)]
  exact congrArg some (hinj (Classical.choose_spec h))

theorem r6view_eq_some {reg : C → B} (hinj : Function.Injective reg) {b : Option B} {c : C} :
    r6view reg b = some c ↔ b = some (reg c) := by
  constructor
  · intro h
    cases b with
    | none => cases h
    | some x =>
      by_cases hx : x ∈ Set.range reg
      · simp only [r6view, dite_cond_eq_true (eq_true hx), Option.some.injEq] at h
        rw [← h, Classical.choose_spec hx]
      · simp [r6view, hx] at h
  · rintro rfl; exact r6view_listed hinj c

/-- **The r6 view merges unlisted and absent.** -/
theorem r6view_merges (reg : C → B) {x : B} (hx : x ∉ Set.range reg) :
    r6view reg (some x) = r6view reg none := by
  simp [r6view, hx]

/-- Register-relative candidate set (the r6 `Cands` through the view). -/
def ListedCands (reg : C → B) (bear : σ → Occ → Option B) (F : σ → Prop) (o : Occ) : Set C :=
  {c | ∃ s, F s ∧ ListedAs reg bear s o c}

/-- The extended candidate summary: listed candidates, an unlisted bearer possible, no bearer
possible. -/
def ExtCands (reg : C → B) (bear : σ → Occ → Option B) (F : σ → Prop) (o : Occ) :
    Set C × Prop × Prop :=
  (ListedCands reg bear F o, ∃ s, F s ∧ Unlisted reg bear s o, ∃ s, F s ∧ Absent bear s o)

/-! ## §3 What survives unchanged -/

/-- **Listed attribution means the same in both readings.** -/
theorem listed_attribution_same {reg : C → B} (hinj : Function.Injective reg)
    {bear : σ → Occ → Option B} {F : σ → Prop} {o : Occ} {c : C} :
    Entailed F (fun s => r6view reg (bear s o) = some c) ↔
      Entailed F (fun s => ListedAs reg bear s o c) := by
  simp only [ListedAs, r6view_eq_some hinj]

/-- **Listed exclusion means the same in both readings.** -/
theorem listed_exclusion_same {reg : C → B} (hinj : Function.Injective reg)
    {bear : σ → Occ → Option B} {F : σ → Prop} {o : Occ} {c : C} :
    Excluded F (fun s => r6view reg (bear s o) = some c) ↔
      Excluded F (fun s => ListedAs reg bear s o c) := by
  simp only [ListedAs, r6view_eq_some hinj]

/-- **Listed attribution from the extended summary.** On an inhabited family, `c` is attributed
exactly when the extended summary is `({c}, no unlisted, no absent)`. -/
theorem listed_attributed_iff_ext {reg : C → B} {bear : σ → Occ → Option B} {F : σ → Prop}
    {o : Occ} {c : C} (hinj : Function.Injective reg) (hne : ∃ s, F s) :
    Entailed F (fun s => ListedAs reg bear s o c) ↔
      ExtCands reg bear F o = ({c}, False, False) := by
  constructor
  · intro h
    simp only [ExtCands, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · ext d; constructor
      · rintro ⟨s, hs, hd⟩
        have := h.2 s hs; simp only [ListedAs] at this hd; rw [hd] at this
        exact hinj (Option.some.inj this)
      · rintro rfl; obtain ⟨s, hs⟩ := hne; exact ⟨s, hs, h.2 s hs⟩
    · apply propext; constructor
      · rintro ⟨s, hs, x, hx, hn⟩; have := h.2 s hs; simp only [ListedAs] at this; rw [hx] at this
        exact hn ⟨c, (Option.some.inj this).symm⟩
      · intro f; exact f.elim
    · apply propext; constructor
      · rintro ⟨s, hs, ha⟩; have := h.2 s hs; simp only [ListedAs, Absent] at this ha; rw [ha] at this; cases this
      · intro f; exact f.elim
  · intro h
    simp only [ExtCands, Prod.mk.injEq] at h
    obtain ⟨hL, hU, hA⟩ := h
    refine ⟨hne, fun s hs => ?_⟩
    rcases slot_trichotomy reg bear s o with ⟨d, hd⟩ | hu | ha
    · have : d ∈ ListedCands reg bear F o := ⟨s, hs, hd⟩
      rw [hL] at this; rw [Set.mem_singleton_iff.1 this] at hd; exact hd
    · exact (hU ▸ ⟨s, hs, hu⟩ : False).elim
    · exact (hA ▸ ⟨s, hs, ha⟩ : False).elim

/-- **The extended summary is certified for listed attribution on inhabited families.** -/
theorem ext_adequate_listed {reg : C → B} (hinj : Function.Injective reg)
    (bear : σ → Occ → Option B) (o : Occ) (c : C) :
    Adequate {F : σ → Prop | ∃ s, F s} (fun F => ExtCands reg bear F o)
      (fun F => Entailed F (fun s => ListedAs reg bear s o c)) := by
  intro F hF G hG he
  show Entailed F _ ↔ Entailed G _
  rw [listed_attributed_iff_ext hinj hF, listed_attributed_iff_ext hinj hG]
  have he' : ExtCands reg bear F o = ExtCands reg bear G o := he
  rw [he']

/-! ## §4 Controls: singleton listed set, bearerless accounts, sameness -/

/-- Control setting: possible bearers `Fin 2` (bearer `0` is listed as `()`, bearer `1` is not),
one occurrence. -/
def reg1 : Unit → Fin 2 := fun _ => 0

theorem reg1_inj : Function.Injective reg1 := fun _ _ _ => rfl

/-- Accounts of the control: `0` listed bearer, `1` unlisted bearer, `2` no bearer. -/
def bear3 : Fin 3 → Unit → Option (Fin 2)
  | 0, _ => some 0
  | 1, _ => some 1
  | 2, _ => none

theorem one_not_listed : (1 : Fin 2) ∉ Set.range reg1 := by
  rintro ⟨_, h⟩; simp [reg1] at h

/-- **A singleton listed set with a surviving unlisted bearer.** The listed set is `{()}`, yet the
listed attribution is mixed, because the unlisted bearer survives. -/
theorem singleton_listed_unlisted_open :
    let F : Fin 3 → Prop := fun s => s ≠ 2
    ListedCands reg1 bear3 F () = {()} ∧ (∃ s, F s ∧ Unlisted reg1 bear3 s ()) ∧
      MixedAnswers F (fun s => ListedAs reg1 bear3 s () ()) := by
  intro F
  refine ⟨Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, by decide, rfl⟩, fun _ _ => rfl⟩,
    ⟨1, by decide, 1, rfl, one_not_listed⟩, ⟨0, by decide, rfl⟩, ⟨1, by decide, ?_⟩⟩
  simp [ListedAs, bear3, reg1]

/-- **The listed set alone is not certified for listed attribution** (inhabited families): the
family `{0}` and the family `{0, 1}` have the same listed set and differ on attribution. -/
theorem listed_not_adequate :
    ¬ Adequate {F : Fin 3 → Prop | ∃ s, F s} (fun F => ListedCands reg1 bear3 F ())
      (fun F => Entailed F (fun s => ListedAs reg1 bear3 s () ())) := by
  intro h
  have hL : ListedCands reg1 bear3 (fun s => s = 0) () =
      ListedCands reg1 bear3 (fun s => s ≠ 2) () := by
    rw [singleton_listed_unlisted_open.1]
    exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, rfl, rfl⟩, fun _ _ => rfl⟩
  have h1 : Entailed (fun s : Fin 3 => s = 0) (fun s => ListedAs reg1 bear3 s () ()) :=
    ⟨⟨0, rfl⟩, fun s hs => by subst hs; rfl⟩
  have h2 := (h (fun s : Fin 3 => s = 0) ⟨0, rfl⟩ (fun s : Fin 3 => s ≠ 2) ⟨0, by decide⟩ hL).1 h1
  exact absurd (h2.2 1 (by decide)) (by simp [ListedAs, bear3, reg1])

/-- **"Some bearer" is a world query the r6 view cannot answer.** The all-unlisted family and the
all-absent family have the same r6 view at every account and differ on "some bearer". -/
theorem some_bearer_not_r6 :
    (∀ s : Fin 3, s = 1 → ∀ t : Fin 3, t = 2 → r6view reg1 (bear3 s ()) = r6view reg1 (bear3 t ())) ∧
      Entailed (fun s : Fin 3 => s = 1) (fun s => HasBearer bear3 s ()) ∧
      Excluded (fun s : Fin 3 => s = 2) (fun s => HasBearer bear3 s ()) := by
  refine ⟨?_, ⟨⟨1, rfl⟩, fun s hs => by subst hs; rfl⟩, ⟨⟨2, rfl⟩, fun s hs => by subst hs; simp [HasBearer, bear3]⟩⟩
  rintro s rfl t rfl
  exact r6view_merges reg1 one_not_listed

/-- r6-style sameness through the register view. -/
def SameListed (reg : C → B) (bear : σ → Occ → Option B) (o₁ o₂ : Occ) (s : σ) : Prop :=
  ∃ c, ListedAs reg bear s o₁ c ∧ ListedAs reg bear s o₂ c

/-- World sameness. -/
def SameWorld (bear : σ → Occ → Option B) (o₁ o₂ : Occ) (s : σ) : Prop :=
  ∃ x, bear s o₁ = some x ∧ bear s o₂ = some x

/-- **Sameness hidden by an unlisted bearer.** Both occurrences have the same unlisted bearer:
world sameness is entailed and register sameness is excluded. -/
theorem sameness_hidden_by_unlisted :
    let bear : Unit → Bool → Option (Fin 2) := fun _ _ => some 1
    Entailed (fun _ : Unit => True) (SameWorld bear false true) ∧
      Excluded (fun _ : Unit => True) (SameListed reg1 bear false true) := by
  intro bear
  refine ⟨⟨⟨(), trivial⟩, fun _ _ => ⟨1, rfl, rfl⟩⟩, ⟨⟨(), trivial⟩, ?_⟩⟩
  rintro _ _ ⟨c, h1, -⟩
  simp [ListedAs, bear, reg1] at h1

/-! ## §5 Coverage and the exhaustive-register premise -/

/-- r6 coverage through the view: every account has a listed bearer. -/
def RegCovered (reg : C → B) (bear : σ → Occ → Option B) (F : σ → Prop) (o : Occ) : Prop :=
  ∀ s, F s → ∃ c, ListedAs reg bear s o c

/-- World coverage: every account has some bearer. -/
def WorldCovered (bear : σ → Occ → Option B) (F : σ → Prop) (o : Occ) : Prop :=
  ∀ s, F s → HasBearer bear s o

/-- The admitted-class premise that the register is exhaustive for the family. -/
def RegisterExhaustive (reg : C → B) (bear : σ → Occ → Option B) (F : σ → Prop) (o : Occ) : Prop :=
  ∀ s, F s → ∀ x, bear s o = some x → x ∈ Set.range reg

theorem covered_iff_of_exhaustive {reg : C → B} {bear : σ → Occ → Option B} {F : σ → Prop}
    {o : Occ} (hex : RegisterExhaustive reg bear F o) :
    RegCovered reg bear F o ↔ WorldCovered bear F o := by
  constructor
  · intro h s hs; obtain ⟨c, hc⟩ := h s hs; simp only [ListedAs] at hc; simp [HasBearer, hc]
  · intro h s hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h s hs)
    obtain ⟨c, rfl⟩ := hex s hs x hx
    exact ⟨c, hx⟩

/-- **World coverage without register coverage.** The world is covered, the register is not, and the
register is not exhaustive: register silence does not show non-coverage. (The converse direction,
register coverage giving world coverage, needs no premise.) -/
theorem register_coverage_not_world :
    let F : Fin 3 → Prop := fun s => s ≠ 2
    WorldCovered bear3 F () ∧ ¬ RegCovered reg1 bear3 F () ∧ ¬ RegisterExhaustive reg1 bear3 F () := by
  intro F
  refine ⟨fun s hs => ?_, fun h => ?_, fun h => one_not_listed (h 1 (by decide) 1 rfl)⟩
  · fin_cases s
    · rfl
    · rfl
    · exact absurd rfl hs
  · obtain ⟨c, hc⟩ := h 1 (by decide); simp [ListedAs, bear3, reg1] at hc

/-! ## §6 Five states -/

open CascadeGen9.BookI.Records in
/-- **Five states, kept apart.** Listed attribution (family `{0}`), unlisted bearer (`{1}`), no
bearer (`{2}`), an unopened inquiry and an opened inconsistent inquiry. The first three have
different extended summaries; the last two have the r6 verdicts `unopened` and `inconsistent`. -/
theorem five_states_distinct :
    ExtCands reg1 bear3 (fun s => s = 0) () = ({()}, False, False) ∧
      ExtCands reg1 bear3 (fun s => s = 1) () = (∅, True, False) ∧
      ExtCands reg1 bear3 (fun s => s = 2) () = (∅, False, True) ∧
      HasVerdict (Inquiry.unopened : Inquiry (Fin 3)) (fun s => ListedAs reg1 bear3 s () ()) .unopened ∧
      HasVerdict (Inquiry.opened (fun _ : Fin 3 => False)) (fun s => ListedAs reg1 bear3 s () ())
        .inconsistent := by
  refine ⟨(listed_attributed_iff_ext (reg := reg1) (bear := bear3) (F := fun s : Fin 3 => s = 0)
      (o := ()) (c := ()) reg1_inj ⟨0, rfl⟩).1
      ⟨⟨0, rfl⟩, fun s hs => by subst hs; exact (rfl : bear3 0 () = some (reg1 ()))⟩,
    ?_, ?_, rfl, fun ⟨_, h⟩ => h⟩
  · simp only [ExtCands, Prod.mk.injEq]
    refine ⟨?_, propext ⟨fun _ => trivial, fun _ => ⟨1, rfl, 1, rfl, one_not_listed⟩⟩, ?_⟩
    · ext c; simp only [ListedCands, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, rfl, h⟩; simp [ListedAs, bear3, reg1] at h
    · apply propext; simp only [iff_false]; rintro ⟨s, rfl, h⟩; simp [Absent, bear3] at h
  · simp only [ExtCands, Prod.mk.injEq]
    refine ⟨?_, ?_, propext ⟨fun _ => trivial, fun _ => ⟨2, rfl, rfl⟩⟩⟩
    · ext c; simp only [ListedCands, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, rfl, h⟩; simp [ListedAs, bear3, reg1] at h
    · apply propext; simp only [iff_false]; rintro ⟨s, rfl, x, h, -⟩; simp [bear3] at h

/-! ## §7 Register growth and correspondence -/

/-- An explicit correspondence from the old register into the new one. -/
def Corresponds {C' : Type x} (reg : C → B) (reg' : C' → B) (j : C → C') : Prop :=
  ∀ c, reg' (j c) = reg c

theorem listed_survives_growth {C' : Type x} {reg : C → B} {reg' : C' → B} {j : C → C'}
    (hj : Corresponds reg reg' j) {bear : σ → Occ → Option B} {F : σ → Prop} {o : Occ} {c : C}
    (h : Entailed F (fun s => ListedAs reg bear s o c)) :
    Entailed F (fun s => ListedAs reg' bear s o (j c)) :=
  ⟨h.1, fun s hs => by show bear s o = some (reg' (j c)); rw [hj c]; exact h.2 s hs⟩

theorem excluded_survives_growth {C' : Type x} {reg : C → B} {reg' : C' → B} {j : C → C'}
    (hj : Corresponds reg reg' j) {bear : σ → Occ → Option B} {F : σ → Prop} {o : Occ} {c : C}
    (h : Excluded F (fun s => ListedAs reg bear s o c)) :
    Excluded F (fun s => ListedAs reg' bear s o (j c)) :=
  ⟨h.1, fun s hs => by show ¬ bear s o = some (reg' (j c)); rw [hj c]; exact h.2 s hs⟩

/-- **Absence and every world query are register-free.** (Stated as definitional independence:
`Absent` and `HasBearer` do not mention a register.) -/
theorem absent_register_free (bear : σ → Occ → Option B) (s : σ) (o : Occ) :
    Absent bear s o ↔ ¬ HasBearer bear s o := by
  simp [Absent, HasBearer, Option.isNone_iff_eq_none]

/-- The grown register: `false` keeps the old entry, `true` names the formerly unlisted bearer. -/
def reg2 : Bool → Fin 2 := fun b => if b then 1 else 0

/-- **Growth names a formerly unlisted bearer.** Under `reg1` the account `1` is unlisted; under
`reg2` with correspondence `fun _ => false` it is listed as `true`, the old listed attribution of
account `0` survives as `false`, and the world family is unchanged. -/
theorem growth_names_unlisted :
    Corresponds reg1 reg2 (fun _ => false) ∧ Unlisted reg1 bear3 1 () ∧
      ListedAs reg2 bear3 1 () true ∧ ListedAs reg2 bear3 0 () false ∧
      MixedAnswers (fun s : Fin 3 => s ≠ 2) (fun s => ListedAs reg1 bear3 s () ()) ∧
      ExtCands reg2 bear3 (fun s : Fin 3 => s ≠ 2) () = (Set.univ, False, False) := by
  refine ⟨fun _ => rfl, ⟨1, rfl, one_not_listed⟩, rfl, rfl, singleton_listed_unlisted_open.2.2, ?_⟩
  simp only [ExtCands, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext b; simp only [Set.mem_univ, iff_true]
    cases b
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · apply propext; simp only [iff_false]
    rintro ⟨s, hs, x, hx, hn⟩
    apply hn
    fin_cases s
    · simp [bear3] at hx; subst hx; exact ⟨false, rfl⟩
    · simp [bear3] at hx; subst hx; exact ⟨true, rfl⟩
    · exact absurd rfl hs
  · apply propext; simp only [iff_false]
    rintro ⟨s, hs, ha⟩; fin_cases s <;> simp_all [Absent, bear3]

/-- **Silent substitution breaks an existing reference.** A new register `regS` reuses the name
`()` for the other bearer, with no correspondence. The listed attribution of account `0` to `()`
holds under `reg1` and fails under `regS`; no correspondence `j` exists. -/
theorem silent_substitution_breaks :
    let regS : Unit → Fin 2 := fun _ => 1
    Entailed (fun s : Fin 3 => s = 0) (fun s => ListedAs reg1 bear3 s () ()) ∧
      Excluded (fun s : Fin 3 => s = 0) (fun s => ListedAs regS bear3 s () ()) ∧
      ¬ ∃ j : Unit → Unit, Corresponds reg1 regS j := by
  intro regS
  refine ⟨⟨⟨0, rfl⟩, fun s hs => by subst hs; rfl⟩, ⟨⟨0, rfl⟩, fun s hs => by subst hs; simp [ListedAs, bear3, regS]⟩, ?_⟩
  rintro ⟨j, hj⟩
  exact absurd (hj ()) (by simp [regS, reg1])

end CascadeGen9.BookI.Register
