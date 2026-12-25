import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# The timed histories of a readout

Let `π` read the values of timed histories, and let the segments of the law `D` lift along `π`.  Then the readouts have
a segment law of their own, whose segments are the readouts of segments of `D` (`SegmentLaw.image`), and the steps of an
operation between readouts are the readouts of its steps (`Relation.Map (Ev o) π π`).

Every history has a history of readouts, which has its steps and visits read by `π` (`Hist.exists_image`).  Conversely
let a history of readouts be given, each segment and each step of it taken from some segment or step of its own.  If
the steps of the operations that occur lift, one history from any formed value with the first readout has all of it
(`Hist.exists_of_image`).  So if all steps lift, the readouts of the histories from a formed value are the histories of
readouts from its readout (`exists_hist_iff_image`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u v w

variable {T : Type u} {V K : Type*} {O : Type w}

/-- The segment law of the readouts: a segment is the readout of a segment of `D`, a formed readout that of a formed
value. -/
def SegmentLaw.image [LinearOrder T] (D : SegmentLaw T V) (π : V → K) (hs : SegLifts D.Φ D.L.Adm π) :
    SegmentLaw T K where
  L :=
    { Adm := fun a b q => ∃ p, D.L.Adm a b p ∧ ∀ t, a ≤ t → t ≤ b → π (p t) = q t
      ext := fun h ⟨p, hp, e⟩ => ⟨p, hp, fun t h1 h2 => (e t h1 h2).trans (h t h1 h2)⟩
      glue := by
        rintro a b c q hab hbc ⟨p, hp, e⟩ ⟨r, hr, e'⟩
        obtain ⟨r', hr', hb, e''⟩ := hs hbc hr (p b) (D.formed hp b hab le_rfl)
          ((e b hab le_rfl).trans (e' b le_rfl hbc).symm)
        classical
        refine ⟨(Iic b).piecewise p r', (D.L.adm_piecewise_iff hab hbc hb.symm).2 ⟨hp, hr'⟩, fun t h1 h2 => ?_⟩
        by_cases ht : t ≤ b
        · exact (congrArg π (piecewise_eq_of_mem _ _ _ ht)).trans (e t h1 ht)
        · have hb' := le_of_not_ge ht
          exact (congrArg π (piecewise_eq_of_notMem _ _ _ ht)).trans ((e'' t hb' h2).trans (e' t hb' h2))
      mono := fun h1 h2 h3 ⟨p, hp, e⟩ => ⟨p, D.L.mono h1 h2 h3 hp, fun t h4 h5 => e t (h1.trans h4) (h5.trans h3)⟩ }
  Φ k := ∃ x, D.Φ x ∧ π x = k
  formed := fun ⟨p, hp, e⟩ t h1 h2 => ⟨p t, D.formed hp t h1 h2, e t h1 h2⟩
  unit := fun a _ ⟨x, hx, e⟩ => ⟨fun _ => x, D.unit a x hx, fun _ _ _ => e⟩

variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {π : V → K} {a c : T}

theorem Hist.exists_image (hs : SegLifts D.Φ D.L.Adm π) {x y : V} (h : Hist D Ev a c x y) :
    ∃ g : Hist (D.image π hs) (fun o => Relation.Map (Ev o) π π) a c (π x) (π y),
      g.stepList = h.stepList.map (Step.map π) ∧ ∀ t k, g.Visits t k ↔ ∃ v, h.Visits t v ∧ π v = k := by
  obtain ⟨_, rfl, g, h1, h2⟩ := h.exists_same_readouts (E := D.image π hs) (Ev' := fun o => Relation.Map (Ev o) π π)
    (Φ := fun _ => True) (σ := id) (fun _ _ => trivial) (fun _ v _ e hv => ⟨v, hv, e.symm⟩)
    (fun _ _ p _ hp _ _ e => ⟨fun t => π (p t), ⟨p, hp, fun _ _ _ => rfl⟩, e.symm, fun _ _ _ => rfl⟩)
    (fun _ _ x y ho _ _ e => ⟨π y, ⟨x, y, ho, e.symm, rfl⟩, trivial, rfl⟩) (w := π x) trivial rfl
  exact ⟨g, (List.map_id _).symm.trans h1, fun t k => by simpa using Hist.visits_readout_iff h2 t k⟩

theorem image_segAnswers (hs : SegLifts D.Φ D.L.Adm π) :
    SegAnswers (D.image π hs).L.Adm D.Φ D.L.Adm fun v k => π v = k := by
  rintro a c q hac ⟨p, hp, e⟩ v hv hk
  obtain ⟨p', hp', h0, e'⟩ := hs hac hp v hv (hk.trans (e a le_rfl hac).symm)
  exact ⟨p', hp', h0, fun t t1 t2 => (e' t t1 t2).trans (e t t1 t2)⟩

omit [LinearOrder T] in
theorem map_stepAnswers {Φ : V → Prop} {o : O} (hE : StepLifts Φ (Ev o) π) :
    StepAnswers (Relation.Map (Ev o) π π) Φ (Ev o) fun v k => π v = k := by
  rintro _ _ ⟨v, z, ho, rfl, rfl⟩ v' hv' e
  exact hE ho v' hv' e

theorem Hist.exists_of_image {hs : SegLifts D.Φ D.L.Adm π} {k l : K}
    (g : Hist (D.image π hs) (fun o => Relation.Map (Ev o) π π) a c k l)
    (hE : ∀ e ∈ g.ops, StepLifts D.Φ (Ev e.2) π) {x : V} (hx : D.Φ x) (hk : π x = k) :
    ∃ y, π y = l ∧ ∃ h : Hist D Ev a c x y, h.stepList.map (Step.map π) = g.stepList ∧
      ∀ t k, (∃ v, h.Visits t v ∧ π v = k) ↔ g.Visits t k := by
  obtain ⟨y, hy, h, h1, h2⟩ := g.exists_same_readouts (E := D) (Ev' := Ev) (ρ := id) (σ := π) (fun _ h => h)
    (fun _ _ h _ _ => h) (image_segAnswers hs) (fun e he => map_stepAnswers (hE e he)) hx hk
  exact ⟨y, hy, h, h1.trans (List.map_id _), fun t k => by simpa using Hist.visits_readout_iff h2 t k⟩

theorem exists_hist_iff_image (hs : SegLifts D.Φ D.L.Adm π) (hE : ∀ o, StepLifts D.Φ (Ev o) π) {x : V} (hx : D.Φ x)
    {l : K} {s : List (Step T O K)} {R : T → K → Prop} :
    (∃ y, π y = l ∧ ∃ h : Hist D Ev a c x y, h.stepList.map (Step.map π) = s ∧
        ∀ t k, (∃ v, h.Visits t v ∧ π v = k) ↔ R t k) ↔
      ∃ g : Hist (D.image π hs) (fun o => Relation.Map (Ev o) π π) a c (π x) l,
        g.stepList = s ∧ ∀ t k, g.Visits t k ↔ R t k := by
  constructor
  · rintro ⟨y, rfl, h, rfl, hR⟩
    obtain ⟨g, h1, h2⟩ := h.exists_image hs
    exact ⟨g, h1, fun t k => (h2 t k).trans (hR t k)⟩
  · rintro ⟨g, rfl, hR⟩
    obtain ⟨y, hy, h, h1, h2⟩ := g.exists_of_image (fun e _ => hE e.2) hx rfl
    exact ⟨y, hy, h, h1, fun t k => (h2 t k).trans (hR t k)⟩

end Cascade.Histories.Time
