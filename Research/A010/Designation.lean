import Mathlib

/-!
# A010: re-designation with two bearers; revising which events are shared

Self-contained (imports Mathlib only).

Target A. Two bearers (valves `v1`, `v2`), joint histories `Bearer → α`, reports each carrying a
content constraint on ONE bearer's trajectory, and an attribution map `att : R → Bearer`.
The joint family keeps the admissible joint histories satisfying every kept report under the
attribution. Re-designating report `r0` to `v2` is `Function.update att r0 .v2`; deleting it is
keeping only `r ≠ r0`.

Target B. Deterministic labelled transition systems, untimed synchronous composition over Boolean
alphabets `A`, `B`, projections, and the joint present at a prefix of a joint word.
-/

namespace Research.A010.Designation

/-! ## Target A: re-designation as a finding -/

inductive Bearer
  | v1
  | v2
  deriving DecidableEq, Repr

section General

variable {α R : Type*}

/-- The joint family: admissible joint histories satisfying every kept report, each report read
on the bearer the attribution assigns it. -/
def Fam (Adm : (Bearer → α) → Prop) (content : R → α → Prop) (att : R → Bearer)
    (keep : R → Prop) (h : Bearer → α) : Prop :=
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

/-- For any law: the family after re-designating `r0` (to any bearer) is contained in the family
after deleting `r0`. -/
theorem redesignate_sub_delete (Adm : (Bearer → α) → Prop) (content : R → α → Prop)
    (att : R → Bearer) (r0 : R) (b : Bearer) (h : Bearer → α)
    (hh : Fam Adm content (Function.update att r0 b) everyReport h) :
    Fam Adm content att (allBut r0) h := by
  obtain ⟨hA, hc⟩ := hh
  refine ⟨hA, fun r hr => ?_⟩
  have := hc r trivial
  rwa [Function.update_of_ne hr] at this

/-- Product law: every member of the deletion family has a member of the re-designation family
with the same `v1` trajectory, provided the receiver stays consistent. -/
theorem delete_sub_redesignate_v1 {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) {content : R → α → Prop} {att : R → Bearer} {r0 : R}
    (hrecv : ReceiverConsistent L2 content att r0) (h : Bearer → α)
    (hh : Fam Adm content att (allBut r0) h) :
    ∃ h', Fam Adm content (Function.update att r0 .v2) everyReport h' ∧ h' .v1 = h .v1 := by
  obtain ⟨y, hy2, hy0, hyr⟩ := hrecv
  obtain ⟨hA, hc⟩ := hh
  refine ⟨glue (h .v1) y, ⟨(hP _).2 ⟨((hP h).1 hA).1, hy2⟩, fun r _ => ?_⟩, rfl⟩
  by_cases hr : r = r0
  · subst hr
    simpa [glue] using hy0
  · rw [Function.update_of_ne hr]
    cases hb : att r with
    | v1 =>
      have := hc r hr
      rw [hb] at this
      exact this
    | v2 => exact hyr r hb

/-- Product law: if the re-designation family is nonempty, the receiver is consistent. -/
theorem receiverConsistent_of_redesignate {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) {content : R → α → Prop} {att : R → Bearer} {r0 : R}
    (h : Bearer → α) (hh : Fam Adm content (Function.update att r0 .v2) everyReport h) :
    ReceiverConsistent L2 content att r0 := by
  obtain ⟨hA, hc⟩ := hh
  refine ⟨h .v2, ((hP h).1 hA).2, ?_, fun r hr => ?_⟩
  · simpa using hc r0 trivial
  · have := hc r trivial
    by_cases e : r = r0
    · subst e
      simpa using this
    · rwa [Function.update_of_ne e, hr] at this

/-- (A1) Independent bearers: re-designating `r0` to `v2` leaves `v1` with exactly the warrant
deletion of `r0` would, conjoined with the receiver's consistency (without which the joint family is
empty and nothing is warranted). -/
theorem redesignate_warrant_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Warranted (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Warranted (Fam Adm content att (allBut r0)) .v1 Q := by
  constructor
  · rintro ⟨⟨h, hh⟩, hall⟩
    have hrecv := receiverConsistent_of_redesignate hP h hh
    refine ⟨hrecv, ⟨h, redesignate_sub_delete _ _ _ _ _ _ hh⟩, fun h' hh' => ?_⟩
    obtain ⟨h'', hh'', he⟩ := delete_sub_redesignate_v1 hP hrecv h' hh'
    rw [← he]
    exact hall h'' hh''
  · rintro ⟨hrecv, ⟨h, hh⟩, hall⟩
    obtain ⟨h'', hh'', _⟩ := delete_sub_redesignate_v1 hP hrecv h hh
    exact ⟨⟨h'', hh''⟩, fun h' hh' => hall h' (redesignate_sub_delete _ _ _ _ _ _ hh')⟩

/-- (A1, possibility) Independent bearers: the same for possibility. -/
theorem redesignate_possible_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Possible (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Possible (Fam Adm content att (allBut r0)) .v1 Q := by
  constructor
  · rintro ⟨h, hh, hq⟩
    exact ⟨receiverConsistent_of_redesignate hP h hh, h, redesignate_sub_delete _ _ _ _ _ _ hh, hq⟩
  · rintro ⟨hrecv, h, hh, hq⟩
    obtain ⟨h'', hh'', he⟩ := delete_sub_redesignate_v1 hP hrecv h hh
    exact ⟨h'', hh'', by rw [he]; exact hq⟩

/-- (A1) With the receiver consistent: re-designation to `v2` acts on `v1`'s warrant exactly as
deletion. -/
theorem redesignate_eq_delete_of_product {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (hrecv : ReceiverConsistent L2 content att r0) (Q : α → Prop) :
    (Warranted (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      Warranted (Fam Adm content att (allBut r0)) .v1 Q) ∧
    (Possible (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      Possible (Fam Adm content att (allBut r0)) .v1 Q) :=
  ⟨(redesignate_warrant_iff hP content att r0 Q).trans (and_iff_right hrecv),
   (redesignate_possible_iff hP content att r0 Q).trans (and_iff_right hrecv)⟩

end General

/-! ### Concrete valves: positions at occasions 0, 1, 2 (`true` = open) -/

abbrev Traj := Fin 3 → Bool

/-- The return: same position at occasions 0 and 2. -/
def Ret (x : Traj) : Prop := x 0 = x 2

/-! #### (A2) a law linking the bearers -/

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

/-- Both valves closed throughout is admissible under the linking law. -/
theorem linked_allClosed : Linked (glue (fun _ => false) (fun _ => false)) := by
  intro t h
  simp [glue] at h

theorem linked_not_product : ¬ ∃ L1 L2 : Traj → Prop, ProductLaw Linked L1 L2 := by
  rintro ⟨L1, L2, hP⟩
  have h1 := (hP (glue (fun _ => true) (fun _ => true))).1 (fun _ _ => rfl)
  have h2 := (hP (glue (fun _ => false) (fun _ => false))).1 linked_allClosed
  have h3 := (hP (glue (fun _ => true) (fun _ => false))).2 ⟨h1.1, h2.2⟩
  exact absurd (h3 0 rfl) (by simp [glue])

/-- Original attribution: `v1`'s return is warranted. -/
theorem a2_before : Warranted (Fam Linked contentA attA everyReport) .v1 Ret := by
  refine ⟨⟨glue (fun _ => false) (fun _ => false), linked_allClosed,
    fun r _ => by cases r <;> rfl⟩, ?_⟩
  rintro h ⟨_, hc⟩
  have c0 : h .v1 0 = false := hc .closed0 trivial
  have c2 : h .v1 2 = false := hc .closed2 trivial
  show h .v1 0 = h .v1 2
  rw [c0, c2]

/-- (A2) Re-designating "closed at 2" from `v1` to `v2` under the linking law PRESERVES the
warrant for `v1`'s return. -/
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

/-- (A2) whereas deleting "closed at 2" from `v1`'s evidence removes the warrant (the return stays
possible). So under a linking law re-designation is not withdrawal. -/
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

/-! #### (A3) independent bearers: removal for `v1`, addition for `v2` -/

/-- Reports: `v1` closed at 0, closed at 2, and `v2` closed at 0. -/
inductive RepB
  | c0v1
  | c2
  | c0v2
  deriving DecidableEq

def contentB : RepB → Traj → Prop
  | .c0v1, x => x 0 = false
  | .c2, x => x 2 = false
  | .c0v2, x => x 0 = false

def attB : RepB → Bearer
  | .c0v1 => .v1
  | .c2 => .v1
  | .c0v2 => .v2

/-- No law linking the valves. -/
def Free : (Bearer → Traj) → Prop := fun _ => True

theorem free_product : ProductLaw Free (fun _ => True) (fun _ => True) := fun _ => by
  simp [Free]

theorem a3_before :
    Warranted (Fam Free contentB attB everyReport) .v1 Ret ∧
      ¬ Warranted (Fam Free contentB attB everyReport) .v2 Ret := by
  refine ⟨⟨⟨glue (fun _ => false) (fun _ => false), trivial, fun r _ => by cases r <;> rfl⟩, ?_⟩,
    fun ⟨_, hall⟩ => ?_⟩
  · rintro h ⟨_, hc⟩
    have c0 : h .v1 0 = false := hc .c0v1 trivial
    have c2 : h .v1 2 = false := hc .c2 trivial
    show h .v1 0 = h .v1 2
    rw [c0, c2]
  · have := hall (glue (fun _ => false) ![false, false, true])
      ⟨trivial, fun r _ => by cases r <;> rfl⟩
    simp [Ret, glue] at this

/-- (A3) Re-attributing "closed at 2" from `v1` to `v2`: `v1`'s return is no longer warranted
(still possible) and `v2`'s return becomes warranted. -/
theorem a3_after :
    ¬ Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ∧
      Possible (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ∧
      Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v2 Ret := by
  have mem0 : Fam Free contentB (Function.update attB .c2 .v2) everyReport
      (glue (fun _ => false) (fun _ => false)) :=
    ⟨trivial, fun r _ => by cases r <;> simp [glue, contentB, attB]⟩
  refine ⟨fun ⟨_, hall⟩ => ?_, ⟨_, mem0, rfl⟩, ⟨_, mem0⟩, ?_⟩
  · have := hall (glue ![false, false, true] (fun _ => false))
      ⟨trivial, fun r _ => by cases r <;> simp [glue, contentB, attB]⟩
    simp [Ret, glue] at this
  · rintro h ⟨_, hc⟩
    have c0 := hc .c0v2 trivial
    have c2 := hc .c2 trivial
    simp [contentB, attB] at c0 c2
    show h .v2 0 = h .v2 2
    rw [c0, c2]

/-- (A3 as an instance of A1) For `v1`, this re-attribution is exactly deletion of the report. -/
theorem a3_v1_is_deletion :
    (Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ↔
      Warranted (Fam Free contentB attB (allBut .c2)) .v1 Ret) ∧
    (Possible (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ↔
      Possible (Fam Free contentB attB (allBut .c2)) .v1 Ret) :=
  redesignate_eq_delete_of_product free_product contentB attB .c2
    ⟨fun _ => false, trivial, rfl, fun r _ => by cases r <;> rfl⟩ Ret

/-! ## Target B: revising which events are shared -/

section Sync

variable {L σ τ : Type*}

/-- A deterministic labelled transition system (partial transition function). -/
structure DLTS (σ L : Type*) where
  init : σ
  δ : σ → L → Option σ

def DLTS.exec (S : DLTS σ L) : σ → List L → Option σ
  | s, [] => some s
  | s, l :: w => (S.δ s l).bind fun s' => S.exec s' w

/-- Projection of a word onto an alphabet. -/
def proj (A : L → Bool) (w : List L) : List L := w.filter A

/-- The component's present after the first `k` labels of its run `u`. -/
def present (S : DLTS σ L) (u : List L) (k : ℕ) : Option σ := S.exec S.init (u.take k)

/-- The component revisits a present along its run `u`. -/
def CompReturns (S : DLTS σ L) (u : List L) : Prop :=
  ∃ a1 a2, a1 < a2 ∧ a2 ≤ u.length ∧ (present S u a1).isSome ∧ present S u a1 = present S u a2

/-- Untimed synchronous composition over alphabets `A`, `B`: a label in both moves both, a label
in one moves that one, a label in neither is refused. -/
def sync (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) : DLTS (σ × τ) L where
  init := (S.init, T.init)
  δ := fun st l =>
    match A l, B l with
    | true, true => (S.δ st.1 l).bind fun s => (T.δ st.2 l).map fun t => (s, t)
    | true, false => (S.δ st.1 l).map fun s => (s, st.2)
    | false, true => (T.δ st.2 l).map fun t => (st.1, t)
    | false, false => none

/-- The joint present after a joint prefix `p`: the pair of component presents at the cut. -/
def jointPresent (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (p : List L) : Option (σ × τ) :=
  (S.exec S.init (proj A p)).bind fun s => (T.exec T.init (proj B p)).map fun t => (s, t)

theorem bn {β γ : Type*} (x : Option β) : (x.bind fun _ => (none : Option γ)) = none := by
  cases x <;> rfl

/-- Bridge: the composite's execution is the pair of component executions on the projections. -/
theorem sync_exec (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) :
    ∀ (w : List L), (∀ l ∈ w, A l = true ∨ B l = true) → ∀ s t,
      (sync A B S T).exec (s, t) w =
        (S.exec s (proj A w)).bind fun s' => (T.exec t (proj B w)).map fun t' => (s', t') := by
  intro w
  induction w with
  | nil => intro _ s t; simp [DLTS.exec, proj]
  | cons l w ih =>
    intro hw s t
    have ih' := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    have hl := hw l List.mem_cons_self
    have hstep : (sync A B S T).exec (s, t) (l :: w) =
        ((sync A B S T).δ (s, t) l).bind fun st => (sync A B S T).exec st w := rfl
    rw [hstep]
    cases hA : A l <;> cases hB : B l
    · simp [hA, hB] at hl
    · have hδ : (sync A B S T).δ (s, t) l = (T.δ t l).map fun t' => (s, t') := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = l :: proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hT : T.δ t l <;> cases hX : S.exec s (proj A w) <;>
        simp [DLTS.exec, hT, hX, ih', bn]
    · have hδ : (sync A B S T).δ (s, t) l = (S.δ s l).map fun s' => (s', t) := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = l :: proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hS : S.δ s l <;> simp [DLTS.exec, hS, ih']
    · have hδ : (sync A B S T).δ (s, t) l =
          (S.δ s l).bind fun s' => (T.δ t l).map fun t' => (s', t') := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = l :: proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = l :: proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hS : S.δ s l with
      | none => simp [DLTS.exec, hS]
      | some s1 =>
        cases hT : T.δ t l with
        | none =>
          cases hX : S.exec s1 (proj A w) <;> simp [DLTS.exec, hS, hT, hX, bn]
        | some t1 => simp [DLTS.exec, hS, hT, ih']

theorem jointPresent_eq_sync (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (p : List L)
    (hp : ∀ l ∈ p, A l = true ∨ B l = true) :
    jointPresent A B S T p = (sync A B S T).exec (sync A B S T).init p :=
  (sync_exec A B S T p hp S.init T.init).symm

/-- `w` is a joint word for component runs `u`, `v`. -/
def JointWord (A B : L → Bool) (u v w : List L) : Prop :=
  proj A w = u ∧ proj B w = v ∧ ∀ l ∈ w, A l = true ∨ B l = true

/-- The joint present returns along `w`: it is defined and the same at two prefix positions. -/
def JointReturns (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (w : List L) : Prop :=
  ∃ i j, i < j ∧ j ≤ w.length ∧ (jointPresent A B S T (w.take i)).isSome ∧
    jointPresent A B S T (w.take i) = jointPresent A B S T (w.take j)

theorem jointPresent_eq_some {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {p : List L}
    {st : σ × τ} :
    jointPresent A B S T p = some st ↔
      S.exec S.init (proj A p) = some st.1 ∧ T.exec T.init (proj B p) = some st.2 := by
  obtain ⟨s, t⟩ := st
  unfold jointPresent
  cases S.exec S.init (proj A p) <;> cases T.exec T.init (proj B p) <;> simp

/-- Cut lemma: a joint return along a joint word yields two distinct, ordered, consistent cuts
`(a1, b1) ≤ (a2, b2)` of the component runs at which both component presents coincide. -/
theorem cuts_of_jointReturns {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {u v w : List L}
    (hw : JointWord A B u v w) (hr : JointReturns A B S T w) :
    ∃ a1 < u.length + 1, ∃ a2 < u.length + 1, ∃ b1 < v.length + 1, ∃ b2 < v.length + 1,
      a1 ≤ a2 ∧ b1 ≤ b2 ∧ (a1 ≠ a2 ∨ b1 ≠ b2) ∧
      proj B (u.take a1) = proj A (v.take b1) ∧ proj B (u.take a2) = proj A (v.take b2) ∧
      (present S u a1).isSome ∧ present S u a1 = present S u a2 ∧
      (present T v b1).isSome ∧ present T v b1 = present T v b2 := by
  obtain ⟨hA, hB, hcov⟩ := hw
  obtain ⟨i, j, hij, hj, hsome, heq⟩ := hr
  have hpre : w.take i <+: w.take j := by
    have e : w.take i = (w.take j).take i := by rw [List.take_take, Nat.min_eq_left hij.le]
    rw [e]
    exact List.take_prefix _ _
  obtain ⟨seg, hseg⟩ := hpre
  have hlen : seg ≠ [] := by
    intro hnil
    have := congrArg List.length hseg
    simp [hnil, List.length_take] at this
    omega
  have hsegw : ∀ l ∈ seg, l ∈ w := fun l hl =>
    List.mem_of_mem_take (hseg ▸ List.mem_append_right _ hl)
  have key : ∀ (C : L → Bool) (x : List L), proj C w = x → ∀ k,
      proj C (w.take k) = x.take (proj C (w.take k)).length ∧
        (proj C (w.take k)).length ≤ x.length := by
    intro C x hx k
    have hp : proj C (w.take k) <+: x := hx ▸ (List.take_prefix k w).filter C
    exact ⟨List.prefix_iff_eq_take.mp hp, hp.length_le⟩
  obtain ⟨kA1, lA1⟩ := key A u hA i
  obtain ⟨kA2, lA2⟩ := key A u hA j
  obtain ⟨kB1, lB1⟩ := key B v hB i
  obtain ⟨kB2, lB2⟩ := key B v hB j
  have hpA : proj A (w.take j) = proj A (w.take i) ++ proj A seg := by
    rw [← hseg]; simp [proj, List.filter_append]
  have hpB : proj B (w.take j) = proj B (w.take i) ++ proj B seg := by
    rw [← hseg]; simp [proj, List.filter_append]
  have comm : ∀ p : List L, proj B (proj A p) = proj A (proj B p) := by
    intro p
    simp only [proj, List.filter_filter]
    congr 1
    funext a
    exact Bool.and_comm _ _
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hsome
  have hst2 := heq ▸ hst
  rw [jointPresent_eq_some] at hst hst2
  refine ⟨_, Nat.lt_succ_of_le lA1, _, Nat.lt_succ_of_le lA2, _, Nat.lt_succ_of_le lB1, _,
    Nat.lt_succ_of_le lB2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpA, List.length_append]; omega
  · rw [hpB, List.length_append]; omega
  · by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    obtain ⟨e1, e2⟩ := hc
    rw [hpA, List.length_append] at e1
    rw [hpB, List.length_append] at e2
    have z1 : proj A seg = [] := List.eq_nil_of_length_eq_zero (by omega)
    have z2 : proj B seg = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil seg hlen
    rcases hcov l (hsegw l hl) with h | h
    · have : l ∈ proj A seg := List.mem_filter.mpr ⟨hl, h⟩
      rw [z1] at this; simp at this
    · have : l ∈ proj B seg := List.mem_filter.mpr ⟨hl, h⟩
      rw [z2] at this; simp at this
  · rw [← kA1, ← kB1, comm]
  · rw [← kA2, ← kB2, comm]
  · simp only [present, ← kA1, hst.1, Option.isSome_some]
  · simp only [present, ← kA1, ← kA2, hst.1, hst2.1]
  · simp only [present, ← kB1, hst.2, Option.isSome_some]
  · simp only [present, ← kB1, ← kB2, hst.2, hst2.2]

/-- (B, general, no shared labels) If the alphabets share no label, `u` lies in `A` and `v` in
`B`, and `S` returns along `u`, then the joint word `u ++ v` projects to `u` and `v` and the joint
present returns along it (`T` idles at its initial present). -/
theorem jointReturns_of_disjoint {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {u v : List L}
    (hdisj : ∀ l, A l = true → B l = false) (hu : ∀ l ∈ u, A l = true)
    (hv : ∀ l ∈ v, B l = true) (hS : CompReturns S u) :
    JointWord A B u v (u ++ v) ∧ JointReturns A B S T (u ++ v) := by
  have hBu : ∀ l ∈ u, ¬ B l = true := fun l hl => by simp [hdisj l (hu l hl)]
  have hAv : ∀ l ∈ v, ¬ A l = true := fun l hl hA => by
    have := hdisj l hA
    rw [hv l hl] at this
    cases this
  have pAu : proj A u = u := List.filter_eq_self.mpr hu
  have pBv : proj B v = v := List.filter_eq_self.mpr hv
  have pBu : proj B u = [] := List.filter_eq_nil_iff.mpr hBu
  have pAv : proj A v = [] := List.filter_eq_nil_iff.mpr hAv
  have pre : ∀ a, a ≤ u.length →
      jointPresent A B S T ((u ++ v).take a) = (present S u a).map fun s => (s, T.init) := by
    intro a ha
    rw [List.take_append_of_le_length ha]
    have h1 : proj A (u.take a) = u.take a :=
      List.filter_eq_self.mpr fun l hl => hu l (List.mem_of_mem_take hl)
    have h2 : proj B (u.take a) = [] :=
      List.filter_eq_nil_iff.mpr fun l hl => hBu l (List.mem_of_mem_take hl)
    unfold jointPresent present
    rw [h1, h2]
    cases S.exec S.init (u.take a) <;> simp [DLTS.exec]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [proj] at pAu pAv ⊢; rw [List.filter_append, pAu, pAv, List.append_nil]
  · simp only [proj] at pBu pBv ⊢; rw [List.filter_append, pBu, pBv, List.nil_append]
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact Or.inl (hu l h)
    · exact Or.inr (hv l h)
  · obtain ⟨a1, a2, h12, h2, hsome, heq⟩ := hS
    refine ⟨a1, a2, h12, by simp; omega, ?_, ?_⟩
    · rw [pre a1 (by omega)]; simpa using hsome
    · rw [pre a1 (by omega), pre a2 h2, heq]

end Sync

/-! ### The witness -/

inductive Lab
  | s
  | s'
  | x
  | y
  | y'
  deriving DecidableEq

/-- `S`: 0 -s-> 1 -x-> 2 -s-> 0. -/
def Sc : DLTS ℕ Lab where
  init := 0
  δ := fun q l =>
    match q, l with
    | 0, .s => some 1
    | 1, .x => some 2
    | 2, .s => some 0
    | _, _ => none

/-- `T` with synchronizing label `k`: 0 -y-> 1 -k-> 0 -y'-> 2 -k-> 3. -/
def Tc (k : Lab) : DLTS ℕ Lab where
  init := 0
  δ := fun q l =>
    if l = k then
      match q with
      | 1 => some 0
      | 2 => some 3
      | _ => none
    else
      match q, l with
      | 0, .y => some 1
      | 0, .y' => some 2
      | _, _ => none

def uS : List Lab := [.s, .x, .s]

def vT (k : Lab) : List Lab := [.y, k, .y', k]

/-- `S`'s alphabet. -/
def AS : Lab → Bool
  | .s => true
  | .x => true
  | _ => false

/-- `T`'s alphabet when `s` is shared. -/
def BShared : Lab → Bool
  | .s => true
  | .y => true
  | .y' => true
  | _ => false

/-- `T`'s alphabet with its own private label `s'` in place of `s`. -/
def BPrivate : Lab → Bool
  | .s' => true
  | .y => true
  | .y' => true
  | _ => false

theorem S_returns : CompReturns Sc uS := ⟨0, 3, by decide, by decide, rfl, rfl⟩

theorem T_returns_shared : CompReturns (Tc .s) (vT .s) := ⟨0, 2, by decide, by decide, rfl, rfl⟩

theorem T_returns_private : CompReturns (Tc .s') (vT .s') :=
  ⟨0, 2, by decide, by decide, rfl, rfl⟩

/-- Private labels: some joint word projects to `u` and `v` and the joint present returns. -/
theorem private_joint_returns :
    ∃ w, JointWord AS BPrivate uS (vT .s') w ∧ JointReturns AS BPrivate Sc (Tc .s') w :=
  ⟨_, jointReturns_of_disjoint (by intro l; cases l <;> decide) (by decide) (by decide) S_returns⟩

/-- Shared label: joint words for `u` and `v` exist (the next theorem is not vacuous). -/
theorem shared_joint_word : JointWord AS BShared uS (vT .s) [.y, .s, .x, .y', .s] := by
  refine ⟨rfl, rfl, by decide⟩

/-- Shared label `s`: no joint word projecting to `u` and `v` has the joint present at two prefix
positions, although each component returns along its own run. -/
theorem shared_no_joint_return (w : List Lab) (hw : JointWord AS BShared uS (vT .s) w) :
    ¬ JointReturns AS BShared Sc (Tc .s) w := by
  intro hr
  have hc := cuts_of_jointReturns hw hr
  revert hc
  decide +kernel

end Research.A010.Designation
