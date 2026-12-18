import COMMISSIONS.«B3-A01».preparation.Stages
import Mathlib.Tactic.FinCases

/-!
# BookIII.State.Accounts — four accounts of a present, read on the same questions

One socket between two endpoints, over three stages.  At a stage the socket is `absent` (nothing installed),
or holds one of two bodies, `closed` or `opened`.  A **world** is a stage-indexed assignment (`World`).  Nothing
here says which account is "the" present: each is a DESCRIPTION of a world, and the results say which of four
questions each description answers, which differences survive a change of description, and under what named
condition two descriptions are equivalent.

The questions: `installed s` (is a link installed), `connects s` (does it connect the endpoints now),
`sameBody s s'` (do two dated observations concern the same installed body), and whether different changes
yield the same later observation.

**(A) Equipped and mode** (`descA`: per stage, what is equipped and whether it is open; the first return's
`Present`, with `effective` as a projection).  STARTS WITH a fixed equipped relation and a mode on it.  DERIVES
present connectivity.  Answers `installed` and `connects` (`A_answers_installed`, `A_answers_connects`); does not
see a replacement (`replacement_invisible_to_A`).

**(B) Stage-indexed effective organization** (`flip connects`: per stage, the relation in effect).  STARTS WITH the
organization in effect at each stage.  Answers `connects`; collapses closed and absent
(`closed_absent_collapse_B`); on the worlds with no installed-and-closed stage it is equivalent to (A)
(`B_determines_A_of_noClosed`).

**(B⁺) Stage-indexed with installation** (`descRich`: per stage, the occupant if any and its mode).  This is the
stage-indexed account "rich enough to describe installation, replacement and operating mode".  It answers all
three questions; (A) is equivalent to it exactly when the body is not a variable (`A_determines_rich_of_oneBody`).

**(C) Item 38: states from records and distinctions.**  STARTS WITH a set of records and which of them are
distinguished.  DERIVES candidate states as maximal coherent sets of records.
* `profile_coherent`, `profile_eq_iff_agree` — what a world yields is its record profile, and two worlds have
  one profile exactly when no record tells them apart: the derived states are observational classes.
* `profile_maximal_of_negations`, `maximal_is_profile` — when the account keeps JOINT coherence and the record
  language has a contrary for each record, the maximal coherent sets are exactly the realized profiles.
* `Triangle.pairwise_same_joint_differs` — with PAIRWISE distinctions only, two accounts with the same records
  and the same pairwise incidences differ in joint coherence; the pairwise construction derives a candidate
  state no world realizes (`Triangle.unrealized_candidate`).
* `sameBody_free_beyond_profile` — a question no record separates is free beyond the derived state.  What
  would license reading a profile as a physical state is exactly that the records separate the worlds of the
  family (`profile_injective_iff_separates`): a supplied completeness of the record language, not something the
  construction derives.

**(D) Item 40: members, entry conditions, order.**  Read as: coordinates with values (members), an admission
condition on joint assignments (entry), and the stage order on occurrences (order).
* `admitted_not_product` — admission couples the coordinates: "absent" has no mode, so the admitted
  configurations are not a product of coordinate values.  (A jointly constrained whole from the sources:
  `BookIII.State.star_whole_iff`; from Gen 8: `BookIII.Ports.Gen8Modes`.)
* `occurrences_do_not_give_sameBody` — two families of worlds with the same time-indexed occurrences (the same
  field of configurations at every stage) and different answers to `sameBody`: stage-wise candidates are
  marginals; the question needs compatible histories.
* `no_order_on_states` — the order is on occurrences: a world that returns to a configuration is monotone for
  no order on configurations.

**Law against silence** — `constant_by_law_determined`, `unobserved_between_open`: "open at stage 0 and at stage
2" determines "open at stage 1" on the family whose law keeps the mode between inspections, and leaves it open
on the family without that law.

**Different changes, the same later observation** — `different_changes_same_later`: closing and reopening, and
doing nothing, are different worlds with the same observation at the last stage under every description here;
replacing the body and doing nothing are the SAME world under (A) and (B) and different under (B⁺).

**On the adopted foundation.**  This module was written over the Second Assembly and is archived unchanged as
`sources/BookIII-preparation/lean/BookIII/State/Accounts.lean`.  It elaborates here against the adopted
foundation, which is the transfer check B3-A10 first made on a copy of its body (`histories/TransferAccounts.lean`,
now this file): every declaration holds at its stated scope.  Against the archived text: account (B), `descB`
there, was the question `connects` with its two arguments exchanged and is written `flip connects`; the theorem
`B_answers_connects` that equated the two is gone with it.
-/

set_option autoImplicit false

namespace Cascade.State.Accounts

open Cascade.Answer Cascade.Family

/-- The two bodies that can occupy the socket. -/
abbrev Body := Fin 2

/-- What is at the socket at a stage. -/
inductive Slot where
  | absent
  | closed (b : Body)
  | opened (b : Body)
  deriving DecidableEq

/-- A world: the socket at each of three stages. -/
abbrev World := Fin 3 → Slot

/-- The occupant, if any. -/
def Slot.body : Slot → Option Body
  | Slot.absent => none
  | Slot.closed b => some b
  | Slot.opened b => some b

/-- Is a link installed? -/
def Slot.inst : Slot → Bool
  | Slot.absent => false
  | _ => true

/-- Does it connect the endpoints now? -/
def Slot.conn : Slot → Bool
  | Slot.opened _ => true
  | _ => false

/-- "Is a link installed at stage `s`?" -/
def installed (s : Fin 3) (w : World) : Bool := (w s).inst

/-- "Does it connect the endpoints at stage `s`?" -/
def connects (s : Fin 3) (w : World) : Bool := (w s).conn

/-- "Do the observations at `s` and `s'` concern the same installed body?" -/
def sameBody (s s' : Fin 3) (w : World) : Bool := decide ((w s).body ≠ none ∧ (w s).body = (w s').body)

/-! ## (A), (B), (B⁺) as descriptions -/

/-- (A): what is equipped, and its mode. -/
def descA (w : World) : Fin 3 → Bool × Bool := fun s => ((w s).inst, (w s).conn)

/-! (B), the relation in effect, is the question `connects` read as a description:
`flip connects w : Fin 3 → Bool`.  (The archived preparation named it `descB`; it is not a second
definition here.) -/

/-- (B⁺): the occupant, if any, and its mode. -/
def descRich (w : World) : Fin 3 → Option Body × Bool := fun s => ((w s).body, (w s).conn)

theorem A_answers_installed (s : Fin 3) (w : World) : installed s w = (descA w s).1 := rfl
theorem A_answers_connects (s : Fin 3) (w : World) : connects s w = (descA w s).2 := rfl

/-- (B) is a projection of (A): present connectivity is derived from equipment and mode. -/
theorem B_of_A (w : World) : flip connects w = fun s => (descA w s).2 := rfl

/-- (B⁺) is the world itself: nothing is forgotten. -/
theorem rich_injective : Function.Injective descRich := by
  intro w w' h
  funext s
  have hs := congrFun h s
  simp only [descRich, Prod.mk.injEq] at hs
  cases hw : w s <;> cases hw' : w' s <;> simp_all [Slot.body, Slot.conn]

/-- A world whose socket holds body `0`, closed, at every stage. -/
def allClosed : World := fun _ => Slot.closed 0

/-- A world with nothing installed. -/
def allAbsent : World := fun _ => Slot.absent

/-- **Closed and absent collapse under (B)**, and (A) separates them. -/
theorem closed_absent_collapse_B :
    flip connects allClosed = flip connects allAbsent ∧ installed 0 allClosed ≠ installed 0 allAbsent ∧
      descA allClosed ≠ descA allAbsent :=
  ⟨rfl, by decide, fun h => absurd (congrFun h 0) (by decide)⟩

/-- No stage has a link installed and closed. -/
def NoClosed (w : World) : Prop := ∀ s, ∀ b, w s ≠ Slot.closed b

/-- **(A) and (B) are equivalent on the worlds with no installed-and-closed stage**: there the relation in effect
determines what is equipped. -/
theorem B_determines_A_of_noClosed {w w' : World} (hw : NoClosed w) (hw' : NoClosed w') (h : flip connects w = flip connects w') :
    descA w = descA w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [flip, connects] at hs
  simp only [descA]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn]

/-- Body `0` open throughout. -/
def kept : World := fun _ => Slot.opened 0

/-- Body `0` open at stage `0`; replaced by body `1`, open, from stage `1`. -/
def replaced : World := fun s => if s = 0 then Slot.opened 0 else Slot.opened 1

/-- **A replacement at the same socket is invisible to (A)** (and so to (B)); (B⁺) sees it. -/
theorem replacement_invisible_to_A :
    descA kept = descA replaced ∧ sameBody 0 2 kept = true ∧ sameBody 0 2 replaced = false ∧
      descRich kept ≠ descRich replaced := by
  refine ⟨?_, by decide, by decide, fun h => absurd (congrFun h 2) (by decide)⟩
  funext s
  fin_cases s <;> rfl

/-- Only body `0` ever occupies the socket. -/
def OneBody (w : World) : Prop := ∀ s, (w s).body = none ∨ (w s).body = some 0

/-- **(A) is equivalent to (B⁺) when the body is not a variable.** -/
theorem A_determines_rich_of_oneBody {w w' : World} (hw : OneBody w) (hw' : OneBody w') (h : descA w = descA w') :
    descRich w = descRich w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [descA, Prod.mk.injEq] at hs
  simp only [descRich]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn, Slot.body]

/-! ## Law against silence -/

/-- The law "the mode does not change between inspections": the socket is the same at all three stages. -/
def keptByLaw : Set World := {w | w 1 = w 0 ∧ w 2 = w 0}

/-- The record: connected at stage `0` and at stage `2`. -/
def openAtEnds (w : World) : Prop := connects 0 w = true ∧ connects 2 w = true

/-- **A mode constant by law**: on that family the two inspections determine the stage between them. -/
theorem constant_by_law_determined : Field.Determined (restrict keptByLaw openAtEnds) (connects 1) true := by
  refine ⟨⟨kept, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro w ⟨⟨h1, -⟩, h0, -⟩
  show (w 1).conn = true
  rw [h1]; exact h0

/-- Open, closed, open. -/
def cycled : World := fun s => if s = 1 then Slot.closed 0 else Slot.opened 0

/-- **A mode merely unobserved between inspections**: without the law the same record leaves it open. -/
theorem unobserved_between_open :
    Field.Underdetermined (restrict (Set.univ : Set World) openAtEnds) (connects 1) :=
  ⟨kept, ⟨trivial, rfl, rfl⟩, cycled, ⟨trivial, by decide, by decide⟩, by decide⟩

/-- **Different changes, the same later observation.**  Closing and reopening against doing nothing: different
worlds under (A) and (B), the same reading at the last stage.  Replacing the body against doing nothing: the
same world under (A), different under (B⁺), the same reading at the last stage under (A). -/
theorem different_changes_same_later :
    descA cycled ≠ descA kept ∧ flip connects cycled ≠ flip connects kept ∧ descA cycled 2 = descA kept 2 ∧
      descA replaced = descA kept ∧ descRich replaced 2 ≠ descRich kept 2 :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide), rfl,
    replacement_invisible_to_A.1.symm, by decide⟩

/-! ## (C) Item 38: states from records and distinctions -/

section Records
variable {W R : Type}

/-- The records a world satisfies. -/
def profile (sem : R → W → Prop) (w : W) : Set R := {r | sem r w}

/-- A set of records is **jointly coherent** on a family when one world of the family satisfies them all. -/
def JointCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∃ w ∈ Γ, ∀ r ∈ S, sem r w

/-- Two records are **distinguished** on a family when no world of it satisfies both. -/
def Dist (sem : R → W → Prop) (Γ : Set W) (r r' : R) : Prop := ¬ ∃ w ∈ Γ, sem r w ∧ sem r' w

/-- A set of records is **pairwise coherent** when no two of its records are distinguished. -/
def PairCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∀ r ∈ S, ∀ r' ∈ S, ¬ Dist sem Γ r r'

/-- A **derived candidate state**: a maximal coherent set of records (for either notion of coherence). -/
def Maximal (Coh : Set R → Prop) (S : Set R) : Prop := Coh S ∧ ∀ T, Coh T → S ⊆ T → T = S

/-- The profile of an admitted world is jointly coherent. -/
theorem profile_coherent (sem : R → W → Prop) {Γ : Set W} {w : W} (hw : w ∈ Γ) :
    JointCoh sem Γ (profile sem w) := ⟨w, hw, fun _ hr => hr⟩

/-- Joint coherence gives pairwise coherence. -/
theorem pairCoh_of_jointCoh {sem : R → W → Prop} {Γ : Set W} {S : Set R} (h : JointCoh sem Γ S) :
    PairCoh sem Γ S := by
  obtain ⟨w, hw, hall⟩ := h
  exact fun r hr r' hr' hd => hd ⟨w, hw, hall r hr, hall r' hr'⟩

/-- **Derived states are observational classes**: two worlds have one profile exactly when no record tells
them apart. -/
theorem profile_eq_iff_agree (sem : R → W → Prop) (w w' : W) :
    profile sem w = profile sem w' ↔ ∀ r, sem r w ↔ sem r w' := by
  constructor
  · intro h r
    exact ⟨fun hr => (h ▸ (show r ∈ profile sem w from hr) : r ∈ profile sem w'),
      fun hr => (h.symm ▸ (show r ∈ profile sem w' from hr) : r ∈ profile sem w)⟩
  · intro h
    ext r
    exact h r

/-- **With a contrary for every record, a realized profile is a maximal jointly coherent set.** -/
theorem profile_maximal_of_negations (sem : R → W → Prop) {Γ : Set W} (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {w : W} (hw : w ∈ Γ) :
    Maximal (JointCoh sem Γ) (profile sem w) := by
  refine ⟨profile_coherent sem hw, fun T hT hsub => ?_⟩
  obtain ⟨w', -, hall⟩ := hT
  refine Set.Subset.antisymm (fun r hr => ?_) hsub
  by_contra hnot
  have h1 : sem (neg r) w := (hneg r w).2 hnot
  have h2 : sem (neg r) w' := hall _ (hsub h1)
  exact (hneg r w').1 h2 (hall r hr)

/-- **Every maximal jointly coherent set is a realized profile.** -/
theorem maximal_is_profile (sem : R → W → Prop) {Γ : Set W} {S : Set R} (hS : Maximal (JointCoh sem Γ) S) :
    ∃ w ∈ Γ, S = profile sem w := by
  obtain ⟨⟨w, hw, hall⟩, hmax⟩ := hS
  exact ⟨w, hw, (hmax _ (profile_coherent sem hw) fun r hr => hall r hr).symm⟩

/-- **What licenses reading a profile as a state of the world**: that the records separate the worlds of the
family.  It is a property of the record language relative to the family; the construction does not supply it. -/
theorem profile_injective_iff_separates (sem : R → W → Prop) (Γ : Set W) :
    (∀ w ∈ Γ, ∀ w' ∈ Γ, profile sem w = profile sem w' → w = w') ↔
      ∀ w ∈ Γ, ∀ w' ∈ Γ, w ≠ w' → ∃ r, ¬ (sem r w ↔ sem r w') := by
  constructor
  · intro h w hw w' hw' hne
    by_contra hno
    refine hne (h w hw w' hw' ((profile_eq_iff_agree sem w w').2 fun r => ?_))
    by_contra hr
    exact hno ⟨r, hr⟩
  · intro h w hw w' hw' hp
    by_contra hne
    obtain ⟨r, hr⟩ := h w hw w' hw' hne
    exact hr ((profile_eq_iff_agree sem w w').1 hp r)

end Records

/-- Dated records about the socket that do not name the body: "installed at `s`", "connected at `s`". -/
inductive SocketRec where
  | inst (s : Fin 3)
  | conn (s : Fin 3)

/-- What such a record says of a world. -/
def socketSem : SocketRec → World → Prop
  | SocketRec.inst s, w => installed s w = true
  | SocketRec.conn s, w => connects s w = true

/-- **A question no record separates is free beyond the derived state.**  The kept world and the replaced world
have one profile under the body-blind records and answer `sameBody 0 2` differently. -/
theorem sameBody_free_beyond_profile :
    profile socketSem kept = profile socketSem replaced ∧ sameBody 0 2 kept ≠ sameBody 0 2 replaced := by
  refine ⟨(profile_eq_iff_agree socketSem kept replaced).2 fun r => ?_, by decide⟩
  cases r with
  | inst s => fin_cases s <;> exact Iff.rfl
  | conn s => fin_cases s <;> exact Iff.rfl

/-! ### Pairwise distinctions against joint coherence -/

namespace Triangle

/-- Three records. -/
abbrev Rc := Fin 3

/-- Three worlds; world `i` satisfies every record except record `i`. -/
def sem3 : Rc → Fin 3 → Prop := fun r w => r ≠ w

/-- Four worlds: the same three, and one satisfying all three records. -/
def sem4 : Rc → Fin 4 → Prop := fun r w => (r : ℕ) ≠ (w : ℕ)

/-- **The same records and the same pairwise incidences; different joint coherence.**  In both accounts no two
records are distinguished.  All three records are jointly coherent in the second and not in the first. -/
theorem pairwise_same_joint_differs :
    (∀ r r' : Rc, ¬ Dist sem3 Set.univ r r') ∧ (∀ r r' : Rc, ¬ Dist sem4 Set.univ r r') ∧
      ¬ JointCoh sem3 Set.univ Set.univ ∧ JointCoh sem4 Set.univ Set.univ := by
  refine ⟨fun r r' hd => hd ?_, fun r r' hd => hd ⟨3, trivial, ?_, ?_⟩, ?_, ⟨3, trivial, fun r _ => ?_⟩⟩
  · have key : ∀ r r' : Fin 3, ∃ w : Fin 3, r ≠ w ∧ r' ≠ w := by decide
    obtain ⟨w, h1, h2⟩ := key r r'
    exact ⟨w, trivial, h1, h2⟩
  · show (r : ℕ) ≠ 3; omega
  · show (r' : ℕ) ≠ 3; omega
  · rintro ⟨w, -, hall⟩
    exact hall w trivial rfl
  · show (r : ℕ) ≠ 3; omega

/-- **The pairwise construction derives a candidate no world realizes**: in the three-world account the set of
all three records is pairwise coherent and maximal, and it is the profile of no world. -/
theorem unrealized_candidate :
    Maximal (PairCoh sem3 Set.univ) Set.univ ∧ ∀ w : Fin 3, profile sem3 w ≠ Set.univ := by
  refine ⟨⟨fun r _ r' _ => pairwise_same_joint_differs.1 r r', fun T _ hsub => Set.Subset.antisymm
    (fun _ _ => trivial) hsub⟩, fun w h => ?_⟩
  have : w ∈ profile sem3 w := h ▸ trivial
  exact this rfl

end Triangle

/-! ## (D) Item 40: members, entry conditions, order -/

/-- The coordinates (members read as degrees of freedom): an occupant coordinate and a mode coordinate. -/
abbrev Config := Option Body × Bool

/-- **The entry condition**: a mode is admitted only with an occupant. -/
def Admitted (c : Config) : Prop := c.1 = none → c.2 = false

/-- **Admission couples the coordinates.**  Each coordinate value occurs in some admitted configuration, and
their combination (no occupant, open) is not admitted: the admitted configurations are not a product. -/
theorem admitted_not_product :
    Admitted (none, false) ∧ Admitted (some 0, true) ∧ ¬ Admitted (none, true) :=
  ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd (h rfl) (by decide)⟩

/-- Every world's rich description is admitted at every stage. -/
theorem descRich_admitted (w : World) (s : Fin 3) : Admitted (descRich w s) := by
  intro h
  simp only [descRich] at h ⊢
  cases e : w s <;> simp_all [Slot.body, Slot.conn]

/-- Body `1` open at stage `0`; replaced by body `0`, open, from stage `1`. -/
def replacedBack : World := fun s => if s = 0 then Slot.opened 1 else Slot.opened 0

/-- Body `1` open throughout. -/
def keptOne : World := fun _ => Slot.opened 1

/-- **Time-indexed occurrences do not give compatible histories.**  Two families of worlds have the same field
of configurations at every stage, and `sameBody 0 2` is determined true on one and false on the other. -/
theorem occurrences_do_not_give_sameBody :
    (∀ s, Field ({kept, keptOne} : Set World) (fun w => descRich w s) =
        Field ({replaced, replacedBack} : Set World) (fun w => descRich w s)) ∧
      Field.Determined ({kept, keptOne} : Set World) (sameBody 0 2) true ∧
      Field.Determined ({replaced, replacedBack} : Set World) (sameBody 0 2) false := by
  refine ⟨fun s => ?_, ⟨⟨kept, Or.inl rfl⟩, ?_⟩, ⟨⟨replaced, Or.inl rfl⟩, ?_⟩⟩
  · ext c
    constructor
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
  · rintro w (rfl | rfl) <;> decide
  · rintro w (rfl | rfl) <;> decide

/-- **The order is on occurrences, not on states.**  A world that leaves a configuration and returns to it is
monotone for no partial order on configurations. -/
theorem no_order_on_states {S : Type} (σ : Fin 3 → S) (h02 : σ 0 = σ 2) (h01 : σ 0 ≠ σ 1)
    (le : S → S → Prop) (antisymm : ∀ x y, le x y → le y x → x = y) : ¬ (le (σ 0) (σ 1) ∧ le (σ 1) (σ 2)) := by
  rintro ⟨h1, h2⟩
  exact h01 (antisymm _ _ h1 (h02 ▸ h2))

/-- The cycled world is such a return. -/
theorem cycled_returns : cycled 0 = cycled 2 ∧ cycled 0 ≠ cycled 1 := by decide

end Cascade.State.Accounts
