import ASIMath.Contextual

/-!
# ASIMath.Trace — composition through a changing retained trace: specified-trace fitting

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  The read-only `Cascade` 3.0.0 reference (through `ASIMath.Formed`; Cascade imports Mathlib); no direct Mathlib import.

## The question

`ASIMath.Contextual` gives continuation sufficiency of a *constant* boundary by **resting**
(`contSufficient_within_of_rest`) and exact replacement of the context-constrained whole for outer relations
on boundary *cuts* (`cutJoint_replace_bmach`).  Its segment case substitutes a constant history, so it does
not preserve a changing interior or a specified external profile, and it cannot apply to a context that
forbids rest.  Here the retained description `π : V → K` may *change* along a segment (a reference profile,
a channel trace) and the realization must preserve that very trace.

## Objects

* `SegFit D π` (**specified-trace segment fitting**): a `D`-segment `p` and any formed `x'` with the same
  retained value `π x' = π (p a)` at the start admit a `D`-segment `p'` from `x'` with *the same retained
  trace* `π ∘ p' = π ∘ p` on the interval.  `EvFit D π` is the corresponding event transfer.
  They are *realization hypotheses*: they say that the lossy description fits specified pieces; they are not
  consequences of `π` being a function and are false for some `π` (see `ASIInterp.BearingTrace.bearing_segfit_fails_outside_class`).
  (R07 `IfaceDet`/`fits_transfer` is the faithful case where the key *pins* the terminal interface; here
  the key need not pin it, and fitting is *realized* by re-assembly from the starting present's own data.)
* `D.tmach π hs`: the **trace machine** — presents are retained values of formed presents, segments are
  *exactly* the traces of `D`-segments, events are the projected events.  It is a `Dyn` (its segment law
  glues) *under* `SegFit` (`tmachL`'s `glue` uses it; only sufficiency is proved).

## Results (all proved here, generic)

* `run_tmach` (soundness; `SegFit` is needed only to define the machine): a run of `D` projects to a run of
  the machine through the traces of its pieces.
* `tmach_lift` / `krun_lift` (**realization**): under `SegFit`/`EvFit`, a run of the machine lifts to a run
  of `D` from *every* formed present with the right retained start, and `krun_lift` keeps each supplied
  segment profile and event readout *exactly* (the realized pieces have the supplied traces; nothing is
  replaced by rest).
* `traceFit_contSufficient`: `SegFit ∧ EvFit` gives continuation sufficiency of `π`; the converse is not
  claimed (`π`-continuation sufficiency need not preserve interiors).
* `bRun_tmach_iff`, `cutJoint_replace_trace`: exact replacement at cuts in every outer context with at least one
  step (the cut-level consequence; the profile-level content is `krun_lift`).
* `segFit_of_rest`: the segment half of the constant-boundary-and-rest mechanism of `Contextual` is the special
  case in which the transferred segment is rest (`π` constant on segments); that `contSufficient_within_of_rest`
  is `segFit_of_rest` plus event fitting is by inspection of the premises, not a stated theorem.
* `KChain`, `realizes_run`: a realization of supplied pieces that are chained in time is an actual `Run` of `D`.
* `segFit_within`, `evFit_within`: a context whose point condition and interval law read *only the retained
  trace* (and a propagating class condition) preserves fitting without any rest premise, so it may forbid rest.

Scope.  `SegFit`/`EvFit` are hypotheses.  Nothing here claims they hold for a given whole or that they are
necessary.  The outer-relation replacement reads boundary cuts; the interval profile is preserved by
`krun_lift`, not by an outer relation on cuts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v w

noncomputable section

section TraceMachine
variable {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]

/-- **Specified-trace segment fitting.** -/
def SegFit (D : Dyn T V) (π : V → K) : Prop :=
  ∀ {a c : T} {p : T → V}, a ≤ c → D.L.Adm a c p → ∀ x' : V, D.Φ x' → π x' = π (p a) →
    ∃ p' : T → V, D.L.Adm a c p' ∧ p' a = x' ∧ Agree a c (fun t => π (p' t)) (fun t => π (p t))

/-- **Event fitting along the retained value.** -/
def EvFit (D : Dyn T V) (π : V → K) : Prop :=
  ∀ {x y x' : V}, D.E x y → D.Φ x' → π x' = π x → ∃ y', D.E x' y' ∧ π y' = π y

/-- The segment law of the trace machine: the traces of `D`-segments.  It glues because of `SegFit`. -/
def Dyn.tmachL (D : Dyn T V) (π : V → K) (hs : SegFit D π) : ILaw T K where
  Adm a c k := ∃ p : T → V, D.L.Adm a c p ∧ Agree a c (fun t => π (p t)) k
  ext := by
    intro a b k k' h hk
    obtain ⟨p, hp, hag⟩ := hk
    exact ⟨p, hp, fun t h1 h2 => (hag t h1 h2).trans (h t h1 h2)⟩
  glue := by
    intro a b c k hab hbc h₁ h₂
    obtain ⟨p₁, hp₁, g₁⟩ := h₁
    obtain ⟨p₂, hp₂, g₂⟩ := h₂
    have hx : π (p₁ b) = π (p₂ b) :=
      (g₁ b hab (tle_refl b)).trans (g₂ b (tle_refl b) hbc).symm
    obtain ⟨p₂', hp₂', e, g₂'⟩ := hs hbc hp₂ (p₁ b) (D.formed hp₁ b hab (tle_refl b)) hx
    refine ⟨join p₁ p₂' b, (D.L.join_adm_iff hab hbc e.symm).2 ⟨hp₁, hp₂'⟩, ?_⟩
    intro t h1 h2
    by_cases ht : t ≤ b
    · show π (join p₁ p₂' b t) = k t
      rw [join_le ht]
      exact g₁ t h1 ht
    · have hbt := tle_of_not ht
      show π (join p₁ p₂' b t) = k t
      rw [join_gt ht]
      exact (g₂' t hbt h2).trans (g₂ t hbt h2)
  mono := by
    intro a b a' b' k h1 h2 h3 hk
    obtain ⟨p, hp, hag⟩ := hk
    exact ⟨p, D.L.mono h1 h2 h3 hp, fun t t1 t2 => hag t (tle_trans h1 t1) (tle_trans t2 h3)⟩

/-- **The trace machine of `D` through `π`.**  Presents: retained values of formed presents.  Segments:
exactly the `π`-traces of `D`-segments (changing interiors are kept).  Events: projected events. -/
def Dyn.tmach (D : Dyn T V) (π : V → K) (hs : SegFit D π) : Dyn T K where
  L := D.tmachL π hs
  Φ := fun k => ∃ x, D.Φ x ∧ π x = k
  E := fun k l => ∃ x y, D.E x y ∧ π x = k ∧ π y = l
  formed := by
    intro a b k hk t h1 h2
    obtain ⟨p, hp, hag⟩ := hk
    exact ⟨p t, D.formed hp t h1 h2, hag t h1 h2⟩
  unit := by
    intro a k hk
    obtain ⟨x, hx, hxk⟩ := hk
    refine ⟨fun _ => x, D.unit a x hx, ?_⟩
    intro t h1 h2
    have : t = a := tle_antisymm h2 h1
    subst this
    exact hxk
  ev_valid := by
    intro k l h
    obtain ⟨x, y, hE, hx, hy⟩ := h
    exact ⟨⟨x, (D.ev_valid hE).1, hx⟩, ⟨y, (D.ev_valid hE).2, hy⟩⟩

variable {D : Dyn T V} {π : V → K}

/-- **Soundness**: a run of `D` projects to a run of the machine, through the traces of its pieces. -/
theorem run_tmach (hs : SegFit D π) {a c : T} {x y : V} (r : Run D a c x y) :
    Run (D.tmach π hs) a c (π x) (π y) := by
  induction r with
  | @seg a b p hab h =>
    exact Run.seg (p := fun t => π (p t)) hab ⟨p, h, fun _ _ _ => rfl⟩
  | @ev a x y h => exact Run.ev ⟨x, y, h, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Realization**: under `SegFit` and `EvFit`, a run of the machine lifts to a run of `D` from every
formed present with the right retained start. -/
theorem tmach_lift (hs : SegFit D π) (he : EvFit D π) {a c : T} {k l : K}
    (r : Run (D.tmach π hs) a c k l) :
    ∀ x' : V, D.Φ x' → π x' = k → ∃ y' : V, Run D a c x' y' ∧ π y' = l := by
  induction r with
  | @seg a b q hab h =>
    intro x' hx' hπ
    obtain ⟨p, hp, hag⟩ := h
    have hπ' : π x' = π (p a) := hπ.trans (hag a (tle_refl a) hab).symm
    obtain ⟨p', hp', hpa, hag'⟩ := hs hab hp x' hx' hπ'
    refine ⟨p' b, ?_, (hag' b hab (tle_refl b)).trans (hag b hab (tle_refl b))⟩
    have := Run.seg hab hp'
    rwa [hpa] at this
  | @ev a k l h =>
    intro x' hx' hπ
    obtain ⟨x, y, hE, hx, hy⟩ := h
    obtain ⟨y', hE', hy'⟩ := he hE hx' (hπ.trans hx.symm)
    exact ⟨y', Run.ev hE', hy'.trans hy⟩
  | @seq a b c k m l r₁ r₂ ih₁ ih₂ =>
    intro x' hx' hπ
    obtain ⟨y', ry, hy⟩ := ih₁ x' hx' hπ
    obtain ⟨z', rz, hz⟩ := ih₂ y' (Run.valid ry).2 hy
    exact ⟨z', Run.seq ry rz, hz⟩

/-- **Specified-trace fitting gives continuation sufficiency of `π`** (the converse is not claimed). -/
theorem traceFit_contSufficient (hs : SegFit D π) (he : EvFit D π) : ContSufficient D π := by
  intro a c x x' y hΦ hb r
  exact tmach_lift hs he (run_tmach hs r) x' hΦ hb.symm

/-- The boundary-run relation of `D` through `π` is the run relation of the trace machine. -/
theorem bRun_tmach_iff (hs : SegFit D π) (he : EvFit D π) (a c : T) (k l : K) :
    BRun D π a c k l ↔ BRun (D.tmach π hs) (fun k => k) a c k l := by
  constructor
  · rintro ⟨x, y, hx, hy, r⟩
    exact ⟨k, l, rfl, rfl, hx ▸ hy ▸ run_tmach hs r⟩
  · rintro ⟨_, _, rfl, rfl, r⟩
    obtain ⟨x, hx, hxk⟩ := (Run.valid r).1
    obtain ⟨y, ry, hy⟩ := tmach_lift hs he r x hx hxk
    exact ⟨x, y, hxk, hy, ry⟩

/-- **The constant-boundary-and-rest mechanism of `Contextual` is the special case in which the transferred
segment is rest.**  If `π` is constant along `D`-segments and rest is admitted, `SegFit` holds. -/
theorem segFit_of_rest
    (hconst : ∀ {a c : T} {p : T → V}, D.L.Adm a c p → ∀ t, a ≤ t → t ≤ c → π (p t) = π (p a))
    (hrest : ∀ (a c : T) (x : V), D.Φ x → a ≤ c → D.L.Adm a c (fun _ => x)) : SegFit D π := by
  intro a c p hac hp x' hx' hπ
  refine ⟨fun _ => x', hrest a c x' hx' hac, rfl, ?_⟩
  intro t h1 h2
  exact hπ.trans (hconst hp t h1 h2).symm

end TraceMachine

/-! ## Profile-preserving realization -/

section Profile
variable {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]

/-- A supplied piece of retained description: a segment profile `q` over `[a,b]`, or an event with its
two retained readouts. -/
inductive KPiece (T : Type u) (K : Type w) : Type (max u w)
  | seg (a b : T) (q : T → K) : KPiece T K
  | evt (a : T) (k l : K) : KPiece T K

/-- **A run of supplied retained pieces** at the level of the retained description: each segment profile
is the `π`-trace of some `D`-segment, each event readout the projection of some `D`-event, consecutive
pieces share one retained value. -/
def KRun (D : Dyn T V) (π : V → K) : List (KPiece T K) → K → K → Prop
  | [], k, l => k = l ∧ ∃ x, D.Φ x ∧ π x = k
  | KPiece.seg a b q :: ms, k, l =>
      a ≤ b ∧ (∃ p : T → V, D.L.Adm a b p ∧ Agree a b (fun t => π (p t)) q) ∧ q a = k ∧
        KRun D π ms (q b) l
  | KPiece.evt _ k₁ l₁ :: ms, k, l =>
      k = k₁ ∧ (∃ x y, D.E x y ∧ π x = k₁ ∧ π y = l₁) ∧ KRun D π ms l₁ l

/-- **A realization of supplied retained pieces by `D`**: each segment piece is a `D`-segment whose
`π`-trace is the supplied profile (not rest, not an endpoint substitute), each event piece a `D`-event with
the supplied readouts; consecutive pieces share ONE present. -/
def Realizes (D : Dyn T V) (π : V → K) : List (KPiece T K) → V → V → Prop
  | [], x, y => x = y ∧ D.Φ x
  | KPiece.seg a b q :: ms, x, y =>
      ∃ p : T → V, a ≤ b ∧ D.L.Adm a b p ∧ p a = x ∧ Agree a b (fun t => π (p t)) q ∧
        Realizes D π ms (p b) y
  | KPiece.evt _ k l :: ms, x, y =>
      ∃ z : V, D.E x z ∧ π x = k ∧ π z = l ∧ Realizes D π ms z y

/-- **Profile-preserving realization from every formed start.**  Under `SegFit` and `EvFit`, a run of
supplied retained pieces is realized by `D` from every formed present with the right retained start, with
every supplied segment profile and event readout kept exactly. -/
theorem krun_lift {D : Dyn T V} {π : V → K} (hs : SegFit D π) (he : EvFit D π) :
    ∀ (ms : List (KPiece T K)) (k l : K) (x' : V), KRun D π ms k l → D.Φ x' → π x' = k →
      ∃ y' : V, Realizes D π ms x' y' ∧ π y' = l
  | [], k, l, x', hr, hx', hπ => ⟨x', ⟨rfl, hx'⟩, hπ.trans hr.1⟩
  | KPiece.seg a b q :: ms, k, l, x', hr, hx', hπ => by
    obtain ⟨hab, ⟨p, hp, hag⟩, hqa, hr'⟩ := hr
    have hπ' : π x' = π (p a) := by
      rw [hπ, ← hqa]
      exact (hag a (tle_refl a) hab).symm
    obtain ⟨p', hp', hpa, hag'⟩ := hs hab hp x' hx' hπ'
    have hb : π (p' b) = q b := (hag' b hab (tle_refl b)).trans (hag b hab (tle_refl b))
    obtain ⟨y', hR, hy'⟩ := krun_lift hs he ms (q b) l (p' b) hr' (D.formed hp' b hab (tle_refl b)) hb
    exact ⟨y', ⟨p', hab, hp', hpa, fun t h1 h2 => (hag' t h1 h2).trans (hag t h1 h2), hR⟩, hy'⟩
  | KPiece.evt a k₁ l₁ :: ms, k, l, x', hr, hx', hπ => by
    obtain ⟨hk, ⟨x, y, hE, hx, hy⟩, hr'⟩ := hr
    have hπ' : π x' = π x := by rw [hπ, hk, hx]
    obtain ⟨z, hEz, hz⟩ := he hE hx' hπ'
    obtain ⟨y', hR, hy'⟩ := krun_lift hs he ms l₁ l z hr' (D.ev_valid hEz).2 (hz.trans hy)
    exact ⟨y', ⟨z, hEz, hπ'.trans hx, hz.trans hy, hR⟩, hy'⟩

/-- **Time chaining of supplied pieces.**  `KChain a ms c`: the pieces follow one another in time from `a` to `c`
(a segment piece starts where the previous one ended; an event piece is at the current instant). -/
def KChain : T → List (KPiece T K) → T → Prop
  | a, [], c => a = c
  | a, KPiece.seg a' b _ :: ms, c => a = a' ∧ KChain b ms c
  | a, KPiece.evt a' _ _ :: ms, c => a = a' ∧ KChain a ms c

/-- **A realization of time-chained pieces is a run of `D`.**  The profile-level statement `Realizes` (each
segment piece a `D`-segment with the supplied trace, each event piece a `D`-event, shared presents) becomes an
actual `Run` from `a` to `c` once the pieces are chained in time. -/
theorem realizes_run {D : Dyn T V} {π : V → K} :
    ∀ (ms : List (KPiece T K)) (a c : T) (x y : V), KChain a ms c → Realizes D π ms x y → Run D a c x y
  | [], a, c, x, y, hc, h => by
    obtain ⟨hxy, hΦ⟩ := h
    subst hxy
    have : a = c := hc
    subst this
    exact Run.seg (p := fun _ => x) (tle_refl a) (D.unit a x hΦ)
  | KPiece.seg a' b q :: ms, a, c, x, y, hc, h => by
    obtain ⟨hca, hcb⟩ := hc
    subst hca
    obtain ⟨p, hab, hp, hpa, _, hR⟩ := h
    have r1 : Run D a b x (p b) := by
      have := Run.seg hab hp
      rwa [hpa] at this
    exact Run.seq r1 (realizes_run ms b c (p b) y hcb hR)
  | KPiece.evt a' k l :: ms, a, c, x, y, hc, h => by
    obtain ⟨hca, hcb⟩ := hc
    subst hca
    obtain ⟨z, hE, _, _, hR⟩ := h
    exact Run.seq (Run.ev hE) (realizes_run ms a c z y hcb hR)

/-- **Soundness of the profile level**: a realization has the retained run through its own traces. -/
theorem realizes_krun {D : Dyn T V} {π : V → K} :
    ∀ (ms : List (KPiece T K)) (x y : V), Realizes D π ms x y → KRun D π ms (π x) (π y)
  | [], x, y, h => ⟨congrArg π h.1, ⟨x, h.2, rfl⟩⟩
  | KPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
    have hqa : q a = π x := by
      rw [← hpa]
      exact (hag a (tle_refl a) hab).symm
    have ih := realizes_krun ms (p b) y hR
    have hb : π (p b) = q b := hag b hab (tle_refl b)
    rw [hb] at ih
    exact ⟨hab, ⟨p, hp, hag⟩, hqa, ih⟩
  | KPiece.evt a k l :: ms, x, y, h => by
    obtain ⟨z, hE, hx, hz, hR⟩ := h
    exact ⟨hx, ⟨x, z, hE, hx, hz⟩, by simpa [hz] using realizes_krun ms z y hR⟩

end Profile

/-! ## Contexts that read only the retained trace -/

section Within
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {K : Type w}
  {D : Dyn T V} {π : V → K}

/-- **A context that reads the retained trace preserves specified-trace segment fitting, with no rest
premise.**  `hκ`: the point condition is carried along a fitting segment (it reads the trace, or is a
condition constant on segments that holds at the start); `hJ'`: the interval law reads only the retained
trace.  Such a context may forbid rest. -/
theorem segFit_within {κ : V → Prop} {J : ILaw T V} {hJ} (hs : SegFit D π)
    (hκ : ∀ {a c : T} {p p' : T → V}, D.L.Adm a c p' →
      Agree a c (fun t => π (p' t)) (fun t => π (p t)) → (∀ t, a ≤ t → t ≤ c → κ (p t)) →
        κ (p' a) → ∀ t, a ≤ t → t ≤ c → κ (p' t))
    (hJ' : ∀ {a c : T} {p p' : T → V}, Agree a c (fun t => π (p' t)) (fun t => π (p t)) →
      J.Adm a c p → J.Adm a c p') :
    SegFit (D.within κ J hJ) π := by
  intro a c p hac hp x' hx' hπ
  obtain ⟨p', hp', hpa, hag⟩ := hs hac hp.1 x' hx'.1 hπ
  refine ⟨p', ⟨hp', ?_, hJ' hag hp.2.2⟩, hpa, hag⟩
  refine hκ hp' hag hp.2.1 ?_
  rw [hpa]
  exact hx'.2

/-- Event fitting survives a context whose point condition is carried along the retained value. -/
theorem evFit_within {κ : V → Prop} {J : ILaw T V} {hJ} (he : EvFit D π)
    (hκπ : ∀ {x y : V}, π x = π y → κ x → κ y) : EvFit (D.within κ J hJ) π := by
  intro x y x' hE hx' hπ
  obtain ⟨y', hE', hy⟩ := he hE.1 hx'.1 hπ
  exact ⟨y', ⟨hE', hx'.2, hκπ hy.symm hE.2.2⟩, hy⟩

end Within

/-! ## Exact replacement at cuts (the cut-level consequence) -/

section Replace
variable {T V K : Type u} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {π : V → K}

/-- **Exact replacement at cuts by the trace machine**, in every outer context with at least one step. -/
theorem cutJoint_replace_trace (hs : SegFit D π) (he : EvFit D π) {Y : Type u}
    (Ro : Y → Y → Prop) (at' : Y → T × K) (o₀ o₁ : Y) (os : List Y) :
    CutJoint D π Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint (D.tmach π hs) (fun k => k) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace (traceFit_contSufficient hs he)
    (contSufficient_of_injOn _ _ (fun _ _ _ _ h => h)) (bRun_tmach_iff hs he) Ro at' o₀ o₁ os

end Replace

end

end ASIMath
