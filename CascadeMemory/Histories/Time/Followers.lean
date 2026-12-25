import CascadeMemory.Histories.Time.AnsweringHistories
import CascadeMemory.Histories.Time.CoupledSegments

/-!
# A part that follows another without acting on it

A system with values in `V` offers the output `out x`.  A follower has values `z` with a bearer `β z`, which it keeps,
and a reference `ref z`, which equals the output at every instant; `Φ'` says which of its values are formed.  It is a
part coupled to the system by this equation (`SegmentLaw.follow`).  At a step of the system it takes any formed value
with its own bearer and the new output (`followStep`); if the steps of the system lead from formed values to formed
values, this is the step of the two coupled parts between formed pairs (`followStep_eq_pairStep`).  The follower can
meet the reference `r` on the bearer `b` if some formed value has both (`Completes`).

* Let the operations of the system lead from formed values to formed values.  Every history of the system can be
  accompanied from every formed value of the follower that fits its start, the system keeping all its values, exactly
  when the follower can meet each change of output that a segment or a step makes, from each formed value that fits
  before it, on the bearer that it has there (`accompanied_iff`).  So a follower that is formed at every reference on
  every bearer constrains nothing (`exists_accompanied`).
* Let the readout of the follower after a change be determined by its readout before and the new reference.  If the step
  of the system lifts, the joint step lifts exactly when the two readouts settle whether the follower can meet, on its
  bearer, each output that the system can move to (`stepLifts_followStep_iff_completes`).  For a follower that
  has formed values, at every reference on every bearer, the joint step lifts exactly when the step of the system does
  (`stepLifts_followStep_iff`).
* If some bearer is limited to part of the references, the step of the system may lift and the joint step not
  (`Examples.LimitedFollower.alone_lifts_joint_not`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

section Defs
variable {T : Type u} {V : Type v} {O : Type w} {Z B X : Type*}

/-- The follower is a part whose segments keep its bearer, coupled to the system by the condition that its reference is
the output. -/
def SegmentLaw.follow [LinearOrder T] (D : SegmentLaw T V) (out : V → X) (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) :
    SegmentLaw T (V × Z) :=
  D.couple (.ofFormed Φ' (.const β) fun _ _ _ _ _ _ => rfl) fun x z => ref z = out x

/-- The system takes a step in `R`, and the follower meets the new output on its own bearer. -/
def followStep (R : V → V → Prop) (out : V → X) (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) : V × Z → V × Z → Prop :=
  pairStep (fun x => Φ' x.2 ∧ ref x.2 = out x.1) R fun z w => β w = β z

/-- Some formed value of the follower has the bearer `b` and the reference `r`. -/
def Completes (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) (b : B) (r : X) : Prop := ∃ z, Φ' z ∧ β z = b ∧ ref z = r

/-- A segment that starts at `x` has the value `y` at some instant, or a step leads from `x` to `y`. -/
def Moves [LE T] (D : SegmentLaw T V) (Ev : O → V → V → Prop) (x y : V) : Prop :=
  (∃ a t p, a ≤ t ∧ D.L.Adm a t p ∧ p a = x ∧ p t = y) ∨ ∃ o, Ev o x y

theorem followStep_eq_pairStep {Φ : V → Prop} {R : V → V → Prop} (hR : ∀ x y, R x y → Φ x ∧ Φ y) (out : V → X)
    (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) :
    followStep R out Φ' β ref =
      pairStep (fun x => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out x.1) R fun z w => β w = β z := by
  funext x y
  exact propext ⟨fun h => ⟨h.1, h.2.1, ⟨(hR _ _ h.1).1, h.2.2.1⟩, (hR _ _ h.1).2, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2.2⟩⟩

end Defs

section Accompanied
variable {T : Type u} {V : Type v} {O : Type w} {Z B X : Type*} [LinearOrder T] {D : SegmentLaw T V}
  {Ev : O → V → V → Prop} {out : V → X} {Φ' : Z → Prop} {β : Z → B} {ref : Z → X}

theorem accompanied_iff [Nonempty T] (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (z : Z), Φ' z → ref z = out x →
      ∃ z', ∃ h' : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c (x, z) (y, z'),
        h'.ops = h.ops ∧ ∀ n t v, h.VisitsAfter n t v ↔ ∃ u, h'.VisitsAfter n t (v, u)) ↔
      ∀ x y, Moves D Ev x y → ∀ z, Φ' z → ref z = out x → Completes Φ' β ref (β z) (out y) := by
  have key := hist_answers_iff (E := D.follow out Φ' β ref) (Ev' := fun o => followStep (Ev o) out Φ' β ref)
    (R := fun w v => w.1 = v) hD fun o x y h => ⟨⟨(hD o _ _ h.1).1, h.2.2.1⟩, (hD o _ _ h.1).2, h.2.2.2⟩
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := key.1 fun a c x y h w hw hx => by
      obtain ⟨x', z⟩ := w
      obtain rfl : x' = x := hx
      obtain ⟨z', h', e, hv⟩ := H a c x' y h z hw.2.1 hw.2.2
      exact ⟨_, rfl, h', e, fun n t => ⟨fun v hv' => let ⟨u, hu⟩ := (hv n t v).1 hv'; ⟨_, hu, rfl⟩,
        fun u hu => ⟨u.1, (hv n t u.1).2 ⟨u.2, hu⟩, rfl⟩⟩⟩
    rintro x y (⟨a, t, p, hat, hp, rfl, rfl⟩ | ⟨o, ho⟩) z hz hr
    · obtain ⟨q, hq, hqa, e⟩ := h1 hat hp (p a, z) ⟨D.formed hp a le_rfl hat, hz, hr⟩ rfl
      have h4 := hq.1.2.2 t hat le_rfl
      simp only [hqa] at h4
      exact ⟨(q t).2, hq.1.2.1 t hat le_rfl, h4, (hq.2 t hat le_rfl).trans (congrArg out (e t hat le_rfl))⟩
    · obtain ⟨⟨y', z'⟩, h3, -, rfl⟩ := h2 o ho (x, z) ⟨(hD o x y ho).1, hz, hr⟩ rfl
      exact ⟨z', h3.2.2.2.1, h3.2.1, h3.2.2.2.2⟩
  · intro H a c x y h z hz hr
    have hx : D.Φ x := h.start_formed fun o x y ho => (hD o x y ho).1
    have hS : SegAnswers D.L.Adm (D.follow out Φ' β ref).Φ (D.follow out Φ' β ref).L.Adm fun w v => w.1 = v := by
      intro a c p hac hp w hw hR
      classical
      obtain ⟨x, z⟩ := w
      obtain rfl : x = p a := hR
      have hf (t : T) : ∃ z', a ≤ t → t ≤ c → Φ' z' ∧ β z' = β z ∧ ref z' = out (p t) := by
        by_cases ht : a ≤ t ∧ t ≤ c
        · obtain ⟨z', h⟩ := H _ _ (.inl ⟨a, t, p, ht.1, D.L.mono le_rfl ht.1 ht.2 hp, rfl, rfl⟩) z hw.2.1 hw.2.2
          exact ⟨z', fun _ _ => h⟩
        · exact ⟨z, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
      choose f hf using hf
      -- the follower starts at `z` itself
      let g : T → Z := Function.update f a z
      have hg (t : T) (h1 : a ≤ t) (h2 : t ≤ c) : Φ' (g t) ∧ β (g t) = β z ∧ ref (g t) = out (p t) := by
        by_cases e : t = a
        · subst e
          simpa [g] using ⟨hw.2.1, hw.2.2⟩
        · simpa [g, e] using hf t h1 h2
      exact ⟨fun t => (p t, g t), ⟨⟨hp, fun t h1 h2 => (hg t h1 h2).1, fun t h1 h2 =>
        (hg t h1 h2).2.1.trans (hg a le_rfl hac).2.1.symm⟩, fun t h1 h2 => (hg t h1 h2).2.2⟩, by simp [g],
        fun _ _ _ => rfl⟩
    have hE o : StepAnswers (Ev o) (D.follow out Φ' β ref).Φ (followStep (Ev o) out Φ' β ref) fun w v => w.1 = v := by
      intro x y ho w hw hR
      obtain ⟨x', z⟩ := w
      obtain rfl : x' = x := hR
      obtain ⟨z', h1, h2, h3⟩ := H _ _ (.inr ⟨o, ho⟩) z hw.2.1 hw.2.2
      exact ⟨(y, z'), ⟨ho, h2, hw.2, h1, h3⟩, ⟨(hD o _ _ ho).2, h1, h3⟩, rfl⟩
    obtain ⟨⟨y', z'⟩, rfl, h', e, hv⟩ := key.2 ⟨hS, hE⟩ a c x y h (x, z) ⟨hx, hz, hr⟩ rfl
    refine ⟨z', h', e, fun n t v => ⟨fun hv' => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
    · obtain ⟨⟨_, u⟩, hu, rfl⟩ := (hv n t).1 v hv'
      exact ⟨u, hu⟩
    · obtain ⟨_, hv', rfl⟩ := (hv n t).2 _ hu
      exact hv'

theorem exists_accompanied (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hs : ∀ z, Φ' z → ∀ r, Completes Φ' β ref (β z) r) {a c : T} {x y : V} (h : Hist D Ev a c x y) {z : Z}
    (hz : Φ' z) (hr : ref z = out x) :
    ∃ z', ∃ h' : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c (x, z) (y, z'),
      h'.ops = h.ops ∧ ∀ n t v, h.VisitsAfter n t v ↔ ∃ u, h'.VisitsAfter n t (v, u) :=
  have : Nonempty T := ⟨a⟩
  (accompanied_iff hD).2 (fun _ y _ z hz _ => hs z hz (out y)) a c x y h z hz hr

end Accompanied

section Lifting
variable {V Z B X K K' : Type*} {Φ : V → Prop} {R : V → V → Prop} {Φ' : Z → Prop} {β : Z → B} {ref : Z → X}
  {κ : V → K} {out : K → X} {π : Z → K'}

theorem stepLifts_followStep_iff_completes (H : StepLifts Φ R κ)
    (hπ : ∀ z y z' y', Φ' z → Φ' y → Φ' z' → Φ' y' → β y = β z → β y' = β z' → π z' = π z → ref y' = ref y →
      π y' = π y) :
    StepLifts (fun x : V × Z => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out (κ x.1))
        (followStep R (fun x => out (κ x)) Φ' β ref) (Prod.map κ π) ↔
      ∀ x y z z', Φ x → R x y → Φ' z → Φ' z' → ref z = out (κ x) → ref z' = out (κ x) → π z' = π z →
        Completes Φ' β ref (β z) (out (κ y)) → Completes Φ' β ref (β z') (out (κ y)) := by
  constructor
  · rintro L x y z z' hx hR hz hz' hr hr' e ⟨w, hw, hb, hrw⟩
    obtain ⟨⟨y', w'⟩, ⟨-, h3, -, h1, h2⟩, -, h4⟩ := L (x := (x, z)) (y := (y, w)) ⟨hR, hb, ⟨hz, hr⟩, hw, hrw⟩
      (x, z') ⟨hx, hz', hr'⟩ (Prod.ext rfl e)
    exact ⟨w', h1, h3, h2.trans (congrArg out (congrArg Prod.fst h4))⟩
  · rintro C ⟨x, z⟩ ⟨y, w⟩ ⟨hR, hb, ⟨hz, hr⟩, hw, hrw⟩ ⟨x', z'⟩ ⟨hx', hz', hr'⟩ e
    have e₁ : κ x' = κ x := congrArg Prod.fst e
    obtain ⟨y', h1, h2, h3⟩ := H hR x' hx' e₁
    have h3' : out (κ y') = out (κ y) := congrArg out h3
    obtain ⟨w', hw', hb', hrw'⟩ := C x' y' z z' hx' h1 hz hz' (hr.trans (congrArg out e₁.symm)) hr'
      (congrArg Prod.snd e) ⟨w, hw, hb, hrw.trans h3'.symm⟩
    exact ⟨(y', w'), ⟨h1, hb', ⟨hz', hr'⟩, hw', hrw'⟩, ⟨h2, hw', hrw'⟩,
      Prod.ext h3 (hπ z w z' w' hz hw hz' hw' hb hb' (congrArg Prod.snd e) (hrw'.trans (h3'.trans hrw.symm)))⟩

theorem stepLifts_followStep_iff (h0 : ∃ z, Φ' z) (hs : ∀ z, Φ' z → ∀ r, Completes Φ' β ref (β z) r)
    (hπ : ∀ z y z' y', Φ' z → Φ' y → Φ' z' → Φ' y' → β y = β z → β y' = β z' → π z' = π z → ref y' = ref y →
      π y' = π y) :
    StepLifts (fun x : V × Z => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out (κ x.1))
        (followStep R (fun x => out (κ x)) Φ' β ref) (Prod.map κ π) ↔ StepLifts Φ R κ := by
  refine ⟨fun H x y hR x' hx' e => ?_, fun H =>
    (stepLifts_followStep_iff_completes H hπ).2 fun _ _ _ _ _ _ _ hz' _ _ _ _ => hs _ hz' _⟩
  obtain ⟨z₀, hz₀⟩ := h0
  obtain ⟨z, hz, -, hr⟩ := hs z₀ hz₀ (out (κ x))
  obtain ⟨w, hw, hb, hr'⟩ := hs z hz (out (κ y))
  obtain ⟨y', h1, h2, h3⟩ := H (x := (x, z)) (y := (y, w)) ⟨hR, hb, ⟨hz, hr⟩, hw, hr'⟩ (x', z)
    ⟨hx', hz, hr.trans (congrArg out e.symm)⟩ (Prod.ext e rfl)
  exact ⟨y'.1, h1.1, h2.1, congrArg Prod.fst h3⟩

end Lifting

namespace Examples.LimitedFollower

/-- A follower is a bearer and a reference; the bearer `true` is formed at the reference `false` only. -/
def Formed (z : Bool × Bool) : Prop := z.1 = true → z.2 = false

instance : DecidablePred Formed := fun _ => inferInstanceAs (Decidable (_ → _))

theorem alone_lifts_joint_not : StepLifts (fun _ => True) (fun x y : Bool => x = false ∧ y = true) id ∧
    ¬ StepLifts (fun x : Bool × (Bool × Bool) => True ∧ Formed x.2 ∧ x.2.2 = x.1)
      (followStep (fun x y => x = false ∧ y = true) id Formed Prod.fst Prod.snd) (Prod.map id Prod.snd) := by
  refine ⟨?_, fun H => ?_⟩
  · rintro x y ⟨rfl, rfl⟩ x' - rfl
    exact ⟨true, ⟨rfl, rfl⟩, trivial, rfl⟩
  · obtain ⟨⟨y, b, r⟩, ⟨⟨-, hy⟩, hb, -, hF, hr⟩, -⟩ := H (x := (false, false, false)) (y := (true, false, true))
      ⟨⟨rfl, rfl⟩, rfl, ⟨by decide, rfl⟩, by decide, rfl⟩ (false, true, false) ⟨trivial, by decide, rfl⟩ rfl
    simp_all [Formed]

end Examples.LimitedFollower

end Cascade.Histories.Time
