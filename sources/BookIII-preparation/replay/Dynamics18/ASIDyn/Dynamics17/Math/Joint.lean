import ASIDyn.Dynamics17.Math.TimeTransport

/-!
# ASIDyn.Dynamics17.Math.Joint — time spent in two conditions together

STATUS: Private candidate of the isolated ASI extension (Dynamics17; not accepted, not promoted; Cascade unchanged).
Real time.  Generic.  No physics.

## Two readings of "both, at time `t`" on one history

For one actual history `h` and conditions `P`, `Q` on presents:

* **joint**: `t ∈ h.timesAny (P ∧ Q)` — ONE present visited at `t` satisfies both;
* **overlap**: `t ∈ h.timesAny P ∩ h.timesAny Q` — some visited present satisfies `P` and some (perhaps another)
  satisfies `Q`.

Joint implies overlap (`joint_sub_overlap`).  At an operation stamp several presents are visited, so the overlap
can use opposite sides of an operation (`overlap_at_step`: the pre-side satisfies `P`, the post-side `Q`, neither
both).  Away from operation stamps the history visits one present (Dynamics14 `visits_unique_of_no_step`), so the
two readings agree there (`mem_joint_iff_overlap`).  The stamps are finitely many, so by Dynamics16's
finite-exception law (`Dur.modify_list`) the two time sets have the same duration on every window (no coverage premise: outside the span both are empty)
(`timeIn_joint_iff_overlap`): **the distinction lives at event stamps and disappears from elapsed duration.**

## Separate histories

For two histories `h₁`, `h₂` on one clock there is no shared visited present; the only joint reading is the common
clock: `jointTimes h₁ P h₂ Q = h₁.timesAny P ∩ h₂.timesAny Q`.  The separate amounts do not determine it:
`Interp/Basin.lean` (`separate_same_joint_differs`) has two admissible pairs on one declared joint family with the
same separate durations `2` and `2` and joint durations `2` and `0`.  What recovers the joint duration:

* **a common-clock time-indexed record** (`jointTimes_congr_seen`, `jointAtLeast_congr_seen`): two pairs whose
  at-time retained readings agree on the open window have the same joint time set there, hence the same joint
  duration and the same `AtLeast` answers;
* **a shared witness**: when the two histories are the images of ONE actual history under two maps (two projections
  of a connected history), the common-clock overlap is, off the stamps of that history, its joint time set
  (`proj_overlap_iff_joint`), with the same duration on every window (`timeIn_proj_overlap_iff_joint`).

The general bound `jointTimes ⊆ each` gives `joint ≤ min` (`jointTime_le_left`, `jointTime_le_right`).  The
discriminator in `Interp/Basin.lean` is on an UNCOUPLED product family.  A law relating the two conditions can make
separate amounts determine a joint amount; the checked instance is on ONE history (`Interp/Furnace.lean`,
`callNotFiring_eq_diff`, law F); no two-history coupling version is stated here.

`Dur.diff_of_sub` (a pure duration law: a contained set's difference occupies the difference of the amounts) is
declared in this file, in the `ASIMath.Duration` namespace, because the Dynamics16 duration file is frozen.

**The overlap at a stamp is blind to order as well as to sides.**  It pairs any two presents visited at the instant,
whichever operations they belong to and in whichever order those operations ran (`Interp/Furnace.lean`,
`relThenFire_overlap_at_four`, where the call is released BEFORE ignition).

## Joint time from an exact typed log

`Hist.logScanS` generalizes Dynamics16's two-valued `logScan` to an abstraction `α : V → σ` into any type, a step law
`g` on `σ` and a two-valued question `q` on `σ`.  `Hist.timeIn_logScanS`: if `α` is constant on every closed segment
and `α w = g o (α u)` for every typed step, the time with `q (α v) = true` is the scan of the exact log from
`α x`.  With `σ` a product this computes a JOINT duration of two channels on one history from the start value and
the exact ordered log (`Interp/Furnace.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Duration

universe v v₁ v₂ w z

section Joint
variable {V : Type v} {O : Type z} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

namespace Hist

/-! ## One history -/

/-- **Joint implies overlap.** -/
theorem joint_sub_overlap {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {t : ℝ}
    (ht : t ∈ h.timesAny (fun v => P v ∧ Q v)) : t ∈ h.timesAny P ∩ h.timesAny Q := by
  obtain ⟨v, hv, hp, hq⟩ := ht
  exact ⟨⟨v, hv, hp⟩, ⟨v, hv, hq⟩⟩

/-- **At an operation stamp the overlap can use opposite sides.**  If an operation of the history takes `u` to `w`
at `t`, `u` satisfies `P`, `w` satisfies `Q`, and no present visited at `t` satisfies both, then `t` is in the
overlap and not in the joint time set. -/
theorem overlap_at_step {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {t : ℝ} {o : O} {u w : V}
    (hs : h.Steps t o u w) (hu : P u) (hw : Q w) (hnone : ∀ v, h.Visits t v → ¬ (P v ∧ Q v)) :
    t ∈ h.timesAny P ∩ h.timesAny Q ∧ t ∉ h.timesAny (fun v => P v ∧ Q v) := by
  have hv := Hist.steps_visits h hs
  exact ⟨⟨⟨u, hv.1, hu⟩, ⟨w, hv.2, hw⟩⟩, fun ⟨v, hv', hpq⟩ => hnone v hv' hpq⟩

/-- **Away from operation stamps the two readings agree** (outside the span both are empty, so no coverage premise
is needed, unlike the any/all-side comparison). -/
theorem mem_joint_iff_overlap {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {t : ℝ}
    (hn : ¬ h.StepAt t) :
    t ∈ h.timesAny (fun v => P v ∧ Q v) ↔ t ∈ h.timesAny P ∩ h.timesAny Q := by
  refine ⟨joint_sub_overlap h P Q, ?_⟩
  rintro ⟨⟨v, hv, hp⟩, ⟨v', hv', hq⟩⟩
  have e := visits_unique_of_no_step h hn hv hv'
  exact ⟨v, hv, hp, e ▸ hq⟩

/-- **On every window the joint and overlap time sets have the same duration** (they differ only at the finitely
many stamps). -/
theorem timeIn_joint_iff_overlap {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {s e d : ℝ} :
    h.TimeIn (fun v => P v ∧ Q v) s e d ↔ Dur (h.timesAny P ∩ h.timesAny Q) s e d := by
  have hc : ∀ t, s < t → t < e → t ∉ h.stamps →
      (t ∈ h.timesAny (fun v => P v ∧ Q v) ↔ t ∈ h.timesAny P ∩ h.timesAny Q) := fun t _ _ hl =>
    mem_joint_iff_overlap h P Q fun hst => hl ((mem_stamps_iff h t).2 hst)
  exact ⟨fun hd => hd.modify_list _ hc, fun hd => hd.modify_list _ fun t h1 h2 hl => (hc t h1 h2 hl).symm⟩

/-- The joint time is at most the time in either condition. -/
theorem timeIn_joint_le {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {s e d dP : ℝ}
    (hd : h.TimeIn (fun v => P v ∧ Q v) s e d) (hP : h.TimeIn P s e dP) : d ≤ dP :=
  hP.mono hd fun _ _ _ ht => (joint_sub_overlap h P Q ht).1

/-- **A condition that never holds jointly** (no visited present satisfies both) has joint time `0` on every
window, whatever the overlap does at stamps. -/
theorem timeIn_joint_zero_of_never {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P Q : V → Prop) {s e : ℝ}
    (hse : s ≤ e) (hnone : ∀ t v, h.Visits t v → ¬ (P v ∧ Q v)) : h.TimeIn (fun v => P v ∧ Q v) s e 0 :=
  Dur.empty hse fun t _ _ ⟨v, hv, hpq⟩ => hnone t v hv hpq

/-! ## Joint time from an exact typed log -/

/-- An abstraction into `σ` is constant on every closed segment. -/
def SegConstS {σ : Type w} (α : V → σ) : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, done _ _ _ => True
  | a, _, _, _, seg (b := b) p _ _ _ rest => (∀ t, a ≤ t → t ≤ b → α (p t) = α (p a)) ∧ SegConstS α rest
  | _, _, _, _, evt _ _ rest => SegConstS α rest

/-- **The state log scan.**  From the abstract state `σ₀` at time `t`, the stop time `c` and the remaining timed
log: each gap during which `q` holds adds its length; each entry updates the state by `g`. -/
def logScanS {σ : Type w} (g : O → σ → σ) (q : σ → Bool) : σ → ℝ → ℝ → List (ℝ × O) → ℝ
  | σ₀, t, c, [] => if q σ₀ = true then c - t else 0
  | σ₀, t, c, (s, o) :: l => (if q σ₀ = true then s - t else 0) + logScanS g q (g o σ₀) s c l

theorem logScanS_shift {σ : Type w} (g : O → σ → σ) (q : σ → Bool) (σ₀ : σ) (a b c : ℝ) (l : List (ℝ × O)) :
    logScanS g q σ₀ a c l = (if q σ₀ = true then b - a else 0) + logScanS g q σ₀ b c l := by
  cases l with
  | nil => simp only [logScanS]; split_ifs <;> ring
  | cons e l => obtain ⟨s, o⟩ := e; simp only [logScanS]; split_ifs <;> ring

/-- **Exact accumulation of a state question from the exact typed log.** -/
theorem timeIn_logScanS {σ : Type w} (α : V → σ) (g : O → σ → σ) (q : σ → Bool)
    (hg : ∀ o u w, Ev o u w → α w = g o (α u)) :
    ∀ {a c : ℝ} {x y : V} (h : Hist D Ev a c x y), h.SegConstS α →
      h.TimeIn (fun v => q (α v) = true) a c (logScanS g q (α x) a c h.ops)
  | _, _, _, _, done a x _, _ => by
    show Dur _ a a (logScanS g q (α x) a a [])
    simp only [logScanS, sub_self, ite_self]
    exact Dur.point _ a
  | a, _, x, _, seg (b := b) p hab hp hx rest, hc => by
    have ih := timeIn_logScanS α g q hg rest hc.2
    have hb : α (p b) = α x := (hc.1 b hab (le_refl b)).trans (congrArg α hx)
    rw [hb] at ih
    show Dur _ a _ (logScanS g q (α x) a _ rest.ops)
    rw [logScanS_shift g q (α x) a b]
    have hseg : ∀ t, a ≤ t → t ≤ b → α (p t) = α x := fun t h1 h2 => (hc.1 t h1 h2).trans (congrArg α hx)
    have head : Dur ((seg p hab hp hx rest).timesAny fun v => q (α v) = true) a b
        (if q (α x) = true then b - a else 0) := by
      by_cases hqa : q (α x) = true
      · rw [ite_eq_left hqa]
        exact Dur.full hab fun t h1 h2 => (mem_timesAny_seg_head h1 h2).2
          (by rw [hseg t (le_of_lt h1) (le_of_lt h2)]; exact hqa)
      · rw [ite_eq_right hqa]
        exact Dur.empty hab fun t h1 h2 ht => hqa
          (by have := (mem_timesAny_seg_head h1 h2).1 ht; rwa [hseg t (le_of_lt h1) (le_of_lt h2)] at this)
    exact Dur.cat head (ih.congr fun t h1 _ => (mem_timesAny_seg_tail h1).symm)
  | a, _, x, _, evt (z := z) o hE rest, hc => by
    have ih := timeIn_logScanS α g q hg rest hc
    show Dur _ a _ (logScanS g q (α x) a _ ((a, o) :: rest.ops))
    simp only [logScanS, sub_self, ite_self, zero_add]
    rw [← hg o x z hE]
    exact ih.congr fun t h1 _ => (mem_timesAny_evt (ne_of_gt h1)).symm

/-- **From a record**: the start state and the exact timed log determine the time in a state question. -/
theorem timeIn_of_logS {σ : Type w} (α : V → σ) (g : O → σ → σ) (q : σ → Bool)
    (hg : ∀ o u w, Ev o u w → α w = g o (α u)) {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (hc : h.SegConstS α)
    {σ₀ : σ} (h0 : α x = σ₀) {l : List (ℝ × O)} (hl : h.ops = l) :
    h.TimeIn (fun v => q (α v) = true) a c (logScanS g q σ₀ a c l) := by
  rw [← h0, ← hl]
  exact timeIn_logScanS α g q hg h hc

/-- The state scan on `Bool` with `q = id` is Dynamics16's `logScan`. -/
theorem logScanS_bool (g : O → Bool → Bool) :
    ∀ (β : Bool) (t c : ℝ) (l : List (ℝ × O)), logScanS g id β t c l = logScan g β t c l
  | β, t, c, [] => rfl
  | β, t, c, (s, o) :: l => by
    simp only [logScanS, logScan, id]
    rw [logScanS_bool g (g o β) s c l]

/-- **Difference of a contained set.**  If `B ⊆ A` on the open window, `A \ B` occupies `dA − dB`.  (Adopted from
the separated review, `REVIEW_DYN17_A`, probe `P2`.) -/
theorem _root_.ASIMath.Duration.Dur.diff_of_sub {A B : Set ℝ} {s e dA : ℝ} (hA : Dur A s e dA) :
    ∀ {dB : ℝ}, Dur B s e dB → (∀ t, s < t → t < e → t ∈ B → t ∈ A) →
      Dur {t | t ∈ A ∧ t ∉ B} s e (dA - dB) := by
  induction hA with
  | @full s e hse hS =>
    intro dB hB _
    exact hB.compl.congr fun t h1 h2 => ⟨fun ht => ⟨hS t h1 h2, ht⟩, fun ht => ht.2⟩
  | @empty s e hse hS =>
    intro dB hB hsub
    have : dB = 0 := hB.eq_zero_of_empty fun t h1 h2 ht => hS t h1 h2 (hsub t h1 h2 ht)
    rw [this, sub_zero]
    exact Dur.empty hse fun t h1 h2 ht => hS t h1 h2 ht.1
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    intro dB hB hsub
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := hB.split m h₁.le h₂.le
    have i₁ := ih₁ hb₁ fun t x y ht => hsub t x (lt_of_lt_of_le y h₂.le) ht
    have i₂ := ih₂ hb₂ fun t x y ht => hsub t (lt_of_le_of_lt h₁.le x) y ht
    exact (Dur.cat i₁ i₂).of_eq (by rw [hb]; ring)

end Hist

/-! ## Separate histories on one clock -/

section Separate
variable {V₁ : Type v₁} {V₂ : Type v₂} {O : Type z} {D₁ : Dyn ℝ V₁} {Ev₁ : O → V₁ → V₁ → Prop}
  {D₂ : Dyn ℝ V₂} {Ev₂ : O → V₂ → V₂ → Prop}

/-- **The common-clock joint time set of two separate histories.** -/
def jointTimes {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁) (P : V₁ → Prop)
    (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) : Set ℝ :=
  h₁.timesAny P ∩ h₂.timesAny Q

/-- The joint time is at most the time of the first history in its condition. -/
theorem jointTime_le_left {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁)
    (P : V₁ → Prop) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) {s e d d₁ : ℝ}
    (hd : Dur (jointTimes h₁ P h₂ Q) s e d) (hd₁ : h₁.TimeIn P s e d₁) : d ≤ d₁ :=
  hd₁.mono hd fun _ _ _ ht => ht.1

theorem jointTime_le_right {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁)
    (P : V₁ → Prop) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) {s e d d₂ : ℝ}
    (hd : Dur (jointTimes h₁ P h₂ Q) s e d) (hd₂ : h₂.TimeIn Q s e d₂) : d ≤ d₂ :=
  hd₂.mono hd fun _ _ _ ht => ht.2

/-- **A common-clock time-indexed record recovers the joint duration.**  If the at-time retained readings of two
pairs agree on the open window (keys `π₁`, `π₂`; conditions factoring through the keys), the two pairs have the
same joint duration there. -/
theorem jointTimes_congr_seen {K₁ K₂ : Type w} (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) {P : V₁ → Prop} {Q : V₂ → Prop}
    {P' : K₁ → Prop} {Q' : K₂ → Prop} (hP : ∀ v, P v ↔ P' (π₁ v)) (hQ : ∀ v, Q v ↔ Q' (π₂ v))
    {a₁ c₁ a₂ c₂ a₁' c₁' a₂' c₂' : ℝ} {x₁ y₁ x₁' y₁' : V₁} {x₂ y₂ x₂' y₂' : V₂}
    (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂)
    (h₁' : Hist D₁ Ev₁ a₁' c₁' x₁' y₁') (h₂' : Hist D₂ Ev₂ a₂' c₂' x₂' y₂') {s e d : ℝ}
    (hs₁ : ∀ t, s < t → t < e → ∀ k, (h₁.retained π₁).Sees (Window.at t) k ↔ (h₁'.retained π₁).Sees (Window.at t) k)
    (hs₂ : ∀ t, s < t → t < e → ∀ k, (h₂.retained π₂).Sees (Window.at t) k ↔ (h₂'.retained π₂).Sees (Window.at t) k)
    (hd : Dur (jointTimes h₁ P h₂ Q) s e d) : Dur (jointTimes h₁' P h₂' Q) s e d := by
  unfold jointTimes at hd ⊢
  rw [Hist.timesAny_eq_seen π₁ h₁ hP, Hist.timesAny_eq_seen π₂ h₂ hQ] at hd
  rw [Hist.timesAny_eq_seen π₁ h₁' hP, Hist.timesAny_eq_seen π₂ h₂' hQ]
  refine hd.congr fun t h1 h2 => ?_
  constructor
  · rintro ⟨⟨k, hk, hp⟩, ⟨k', hk', hq⟩⟩
    exact ⟨⟨k, (hs₁ t h1 h2 k).1 hk, hp⟩, ⟨k', (hs₂ t h1 h2 k').1 hk', hq⟩⟩
  · rintro ⟨⟨k, hk, hp⟩, ⟨k', hk', hq⟩⟩
    exact ⟨⟨k, (hs₁ t h1 h2 k).2 hk, hp⟩, ⟨k', (hs₂ t h1 h2 k').2 hk', hq⟩⟩

/-- **`AtLeast` reads only the open window.**  (Adopted from the separated review, `REVIEW_DYN17_A`, probe
`P3(a)`.) -/
theorem atLeast_congr_open {S S' : Set ℝ} {s e τ : ℝ} (hc : ∀ t, s < t → t < e → (t ∈ S ↔ t ∈ S'))
    (h : AtLeast S s e τ) : AtLeast S' s e τ := by
  obtain ⟨S₀, d, hsub, hd, hτ⟩ := h
  exact ⟨S₀, d, fun t h1 h2 ht => (hc t h1 h2).1 (hsub t h1 h2 ht), hd, hτ⟩

/-- **The same `AtLeast` answers from a common-clock record**, with or without a certificate.  (Adopted from the
separated review, `REVIEW_DYN17_A`: built on probe `P3(a)`.) -/
theorem jointAtLeast_congr_seen {K₁ K₂ : Type w} (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) {P : V₁ → Prop} {Q : V₂ → Prop}
    {P' : K₁ → Prop} {Q' : K₂ → Prop} (hP : ∀ v, P v ↔ P' (π₁ v)) (hQ : ∀ v, Q v ↔ Q' (π₂ v))
    {a₁ c₁ a₂ c₂ a₁' c₁' a₂' c₂' : ℝ} {x₁ y₁ x₁' y₁' : V₁} {x₂ y₂ x₂' y₂' : V₂}
    (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂)
    (h₁' : Hist D₁ Ev₁ a₁' c₁' x₁' y₁') (h₂' : Hist D₂ Ev₂ a₂' c₂' x₂' y₂') {s e τ : ℝ}
    (hs₁ : ∀ t, s < t → t < e → ∀ k, (h₁.retained π₁).Sees (Window.at t) k ↔ (h₁'.retained π₁).Sees (Window.at t) k)
    (hs₂ : ∀ t, s < t → t < e → ∀ k, (h₂.retained π₂).Sees (Window.at t) k ↔ (h₂'.retained π₂).Sees (Window.at t) k)
    (h : AtLeast (jointTimes h₁ P h₂ Q) s e τ) : AtLeast (jointTimes h₁' P h₂' Q) s e τ := by
  refine atLeast_congr_open (fun t h1 h2 => ?_) h
  unfold jointTimes
  rw [Hist.timesAny_eq_seen π₁ h₁ hP, Hist.timesAny_eq_seen π₂ h₂ hQ, Hist.timesAny_eq_seen π₁ h₁' hP,
    Hist.timesAny_eq_seen π₂ h₂' hQ]
  constructor
  · rintro ⟨⟨k, hk, hp⟩, ⟨k', hk', hq⟩⟩
    exact ⟨⟨k, (hs₁ t h1 h2 k).1 hk, hp⟩, ⟨k', (hs₂ t h1 h2 k').1 hk', hq⟩⟩
  · rintro ⟨⟨k, hk, hp⟩, ⟨k', hk', hq⟩⟩
    exact ⟨⟨k, (hs₁ t h1 h2 k).2 hk, hp⟩, ⟨k', (hs₂ t h1 h2 k').2 hk', hq⟩⟩

end Separate

/-! ## A shared witness: two projections of one history -/

section Shared
variable {V : Type v} {V₁ : Type v₁} {V₂ : Type v₂} {O : Type z} {D : Dyn ℝ V} {Ev : O → V → V → Prop}
  {D₁ : Dyn ℝ V₁} {Ev₁ : O → V₁ → V₁ → Prop} {D₂ : Dyn ℝ V₂} {Ev₂ : O → V₂ → V₂ → Prop}

/-- **The common-clock overlap of two projections of one actual history** is the overlap on that history of the
pulled-back conditions. -/
theorem proj_jointTimes (F₁ : HistMap D Ev D₁ Ev₁) (F₂ : HistMap D Ev D₂ Ev₂) {a c : ℝ} {x y : V}
    (H : Hist D Ev a c x y) (P : V₁ → Prop) (Q : V₂ → Prop) :
    jointTimes (F₁.hist H) P (F₂.hist H) Q = H.timesAny (fun v => P (F₁.f v)) ∩ H.timesAny (fun v => Q (F₂.f v)) := by
  unfold jointTimes
  rw [F₁.timesAny_hist H P, F₂.timesAny_hist H Q]

/-- **Off the stamps of the shared history, the common-clock overlap of its two projections is its joint time
set.** -/
theorem proj_overlap_iff_joint (F₁ : HistMap D Ev D₁ Ev₁) (F₂ : HistMap D Ev D₂ Ev₂) {a c : ℝ} {x y : V}
    (H : Hist D Ev a c x y) (P : V₁ → Prop) (Q : V₂ → Prop) {t : ℝ} (hn : ¬ H.StepAt t) :
    t ∈ jointTimes (F₁.hist H) P (F₂.hist H) Q ↔ t ∈ H.timesAny (fun v => P (F₁.f v) ∧ Q (F₂.f v)) := by
  rw [proj_jointTimes]
  exact (Hist.mem_joint_iff_overlap H _ _ hn).symm

/-- **A shared witness recovers the joint duration exactly**, on every window. -/
theorem timeIn_proj_overlap_iff_joint (F₁ : HistMap D Ev D₁ Ev₁) (F₂ : HistMap D Ev D₂ Ev₂) {a c : ℝ} {x y : V}
    (H : Hist D Ev a c x y) (P : V₁ → Prop) (Q : V₂ → Prop) {s e d : ℝ} :
    Dur (jointTimes (F₁.hist H) P (F₂.hist H) Q) s e d ↔ H.TimeIn (fun v => P (F₁.f v) ∧ Q (F₂.f v)) s e d := by
  rw [proj_jointTimes]
  exact (Hist.timeIn_joint_iff_overlap H _ _).symm

end Shared

end Joint

end ASIMath.Inquiry
