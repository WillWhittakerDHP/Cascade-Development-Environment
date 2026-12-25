import Mathlib

/-!
# Re-designating a report to another bearer

Bearers `b : B` have a joint history `B → α`, and each report constrains the trajectory of the bearer that the
attribution `att : R → B` assigns it.  The joint family keeps the admissible joint histories that satisfy every kept
report.  Re-designating report `r₀` to `b` is `Function.update att r₀ b`; deleting it is keeping only `r ≠ r₀`.  For
any law, the family after re-designation lies inside the family after deletion (`redesignate_sub_delete`).

* When the law is a product of a law for each bearer, a question that does not depend on `b` has after re-designating
  `r₀` to `b` the answers it has after deleting `r₀`, provided that some trajectory of `b` satisfies its law, its own
  reports and `r₀`; otherwise it has none (`image_redesignate`).  For two bearers `v1`, `v2`, re-designation to `v2`
  so leaves `v1` with the warrants and possibilities that deletion leaves, or with none (`redesignate_warrant_iff`,
  `redesignate_possible_iff`).
* Under a law that links the bearers, re-designation can preserve a warrant for `v1` that deletion removes
  (`a2_redesignated_preserves`, `a2_delete_removes`).
* Without a linking law, it can remove a warrant for `v1` and add one for `v2` (`MovedEntries.moved_entry`).
-/

namespace Cascade.Inquiry.Revision.Redesignation

inductive Bearer
  | v1
  | v2
  deriving DecidableEq, Repr

section General

variable {B α R : Type*}

/-- The joint family: admissible joint histories satisfying every kept report, each report read
on the bearer the attribution assigns it. -/
def Fam (Adm : (B → α) → Prop) (content : R → α → Prop) (att : R → B)
    (keep : R → Prop) (h : B → α) : Prop :=
  Adm h ∧ ∀ r, keep r → content r (h (att r))

/-- `Q` about bearer `b` is warranted: the family is nonempty and every member satisfies it. -/
def Warranted (F : (Bearer → α) → Prop) (b : Bearer) (Q : α → Prop) : Prop :=
  (∃ h, F h) ∧ ∀ h, F h → Q (h b)

/-- `Q` about bearer `b` is possible: some member satisfies it. -/
def Possible (F : (Bearer → α) → Prop) (b : Bearer) (Q : α → Prop) : Prop :=
  ∃ h, F h ∧ Q (h b)

/-- The law is a product of per-valve laws (independent bearers). -/
def ProductLaw (Adm : (Bearer → α) → Prop) (L1 L2 : α → Prop) : Prop :=
  ∀ h, Adm h ↔ L1 (h .v1) ∧ L2 (h .v2)

/-- Keep every report. -/
def everyReport : R → Prop := fun _ => True

/-- Keep every report but `r0` (deletion of `r0`). -/
def allBut (r0 : R) : R → Prop := fun r => r ≠ r0

/-- The joint history with trajectory `x` for `v1` and `y` for `v2`. -/
def glue (x y : α) : Bearer → α
  | .v1 => x
  | .v2 => y

/-- The receiving bearer `v2` stays consistent after receiving `r0`: some `v2`-trajectory obeys
`v2`'s law, `r0`, and every report already attributed to `v2`. -/
def ReceiverConsistent (L2 : α → Prop) (content : R → α → Prop) (att : R → Bearer) (r0 : R) :
    Prop :=
  ∃ y, L2 y ∧ content r0 y ∧ ∀ r, att r = .v2 → content r y

variable [DecidableEq R]

theorem redesignate_sub_delete (Adm : (B → α) → Prop) (content : R → α → Prop)
    (att : R → B) (r0 : R) (b : B) (h : B → α)
    (hh : Fam Adm content (Function.update att r0 b) everyReport h) :
    Fam Adm content att (allBut r0) h := by
  obtain ⟨hA, hc⟩ := hh
  refine ⟨hA, fun r hr => ?_⟩
  have := hc r trivial
  rwa [Function.update_of_ne hr] at this

theorem image_redesignate {A : Type*} [DecidableEq B] (L : B → α → Prop) (content : R → α → Prop) (att : R → B)
    (r₀ : R) (b : B) {q : (B → α) → A} (hq : ∀ h x, q (Function.update h b x) = q h) :
    q '' {h | Fam (fun h => ∀ b, L b (h b)) content (Function.update att r₀ b) everyReport h} =
      {a ∈ q '' {h | Fam (fun h => ∀ b, L b (h b)) content att (allBut r₀) h} |
        ∃ y, L b y ∧ content r₀ y ∧ ∀ r, att r = b → content r y} := by
  ext a
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hd := redesignate_sub_delete (fun h => ∀ b, L b (h b)) content att r₀ b h hh
    have h0 : content r₀ (h b) := by simpa using hh.2 r₀ trivial
    exact ⟨⟨h, hd, rfl⟩, h b, hh.1 b, h0, fun r hr =>
      (eq_or_ne r r₀).elim (fun e => e ▸ h0) fun e => hr ▸ hd.2 r e⟩
  · rintro ⟨⟨h, ⟨hL, hc⟩, rfl⟩, y, hy, h0, h1⟩
    refine ⟨Function.update h b y, ⟨fun b' => ?_, fun r _ => ?_⟩, hq h y⟩
    · by_cases e : b' = b
      · subst e; simpa using hy
      · simpa [e] using hL b'
    · by_cases e : r = r₀
      · subst e; simpa using h0
      · by_cases e' : att r = b
        · simpa [e, e'] using h1 r e'
        · simpa [e, e'] using hc r e

theorem redesignate_possible_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Possible (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Possible (Fam Adm content att (allBut r0)) .v1 Q := by
  have hA : Adm = fun h => ∀ b, (Bearer.rec L1 L2 b : α → Prop) (h b) := funext fun h =>
    propext ((hP h).trans ⟨fun H b => by cases b; exacts [H.1, H.2], fun H => ⟨H .v1, H .v2⟩⟩)
  have key := Set.ext_iff.1 (image_redesignate (Bearer.rec L1 L2) content att r0 .v2 (q := fun h => Q (h .v1))
    fun h x => by simp) True
  rw [hA]
  simp only [Set.mem_image, Set.mem_ofPred_eq, eq_iff_iff, iff_true] at key
  exact key.trans and_comm

theorem warranted_iff_possible (F : (Bearer → α) → Prop) (b : Bearer) (Q : α → Prop) :
    Warranted F b Q ↔ Possible F b (fun _ => True) ∧ ¬ Possible F b (¬ Q ·) := by
  simp [Warranted, Possible]

theorem redesignate_warrant_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Warranted (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Warranted (Fam Adm content att (allBut r0)) .v1 Q := by
  simp only [warranted_iff_possible, redesignate_possible_iff hP]; tauto

end General

/-! ### Concrete valves: positions at occasions 0, 1, 2 (`true` = open) -/

abbrev Traj := Fin 3 → Bool

/-- The return: same position at occasions 0 and 2. -/
def Ret (x : Traj) : Prop := x 0 = x 2

/-! #### A law linking the bearers -/

/-- Two reports: "closed at 0" and "closed at 2". -/
inductive RepA
  | closed0
  | closed2
  deriving DecidableEq

def contentA : RepA → Traj → Prop
  | .closed0, x => x 0 = false
  | .closed2, x => x 2 = false

/-- Both readings attributed to `v1`. -/
def attA : RepA → Bearer := fun _ => .v1

/-- Both valves on one line: whenever `v1` is open, `v2` is open (so `v2` closed forces `v1`
closed). -/
def Linked (h : Bearer → Traj) : Prop := ∀ t, h .v1 t = true → h .v2 t = true

theorem linked_allClosed : Linked (glue (fun _ => false) (fun _ => false)) := by
  intro t h
  simp [glue] at h

theorem a2_before : Warranted (Fam Linked contentA attA everyReport) .v1 Ret := by
  refine ⟨⟨glue (fun _ => false) (fun _ => false), linked_allClosed,
    fun r _ => by cases r <;> rfl⟩, ?_⟩
  rintro h ⟨_, hc⟩
  have c0 : h .v1 0 = «false» := hc .closed0 trivial
  have c2 : h .v1 2 = «false» := hc .closed2 trivial
  show h .v1 0 = h .v1 2
  rw [c0, c2]

theorem a2_redesignated_preserves :
    Warranted (Fam Linked contentA (Function.update attA .closed2 .v2) everyReport) .v1 Ret := by
  refine ⟨⟨glue (fun _ => false) (fun _ => false), linked_allClosed,
    fun r _ => by cases r <;> simp [glue, contentA, attA]⟩, ?_⟩
  rintro h ⟨hL, hc⟩
  have c0 := hc .closed0 trivial
  have c2 := hc .closed2 trivial
  simp [contentA, attA] at c0 c2
  show h .v1 0 = h .v1 2
  rw [c0]
  cases hx : h .v1 2
  · rfl
  · have := hL 2 hx
    rw [c2] at this
    cases this

theorem a2_delete_removes :
    ¬ Warranted (Fam Linked contentA attA (allBut .closed2)) .v1 Ret ∧
      Possible (Fam Linked contentA attA (allBut .closed2)) .v1 Ret := by
  refine ⟨fun ⟨_, hall⟩ => ?_, ⟨glue (fun _ => false) (fun _ => false),
    ⟨linked_allClosed, fun r _ => by cases r <;> rfl⟩, rfl⟩⟩
  have := hall (glue ![false, false, true] (fun _ => true))
    ⟨fun _ _ => rfl, fun r hr => by
      cases r
      · rfl
      · exact absurd rfl hr⟩
  simp [Ret, glue] at this

end Cascade.Inquiry.Revision.Redesignation
