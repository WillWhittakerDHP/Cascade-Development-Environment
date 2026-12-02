import ASIDyn.Dynamics03.Math.Mixed
import ASIDyn.Dynamics03.Math.PassiveEdit

/-!
# ASIDyn.Dynamics03.Math.Exchange — when a passive-side edit and a shared operation can change places

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 construction.  Real time.  Generic.  No physics.

## The question

On a mixed pair (`Mixed`) whose passive-alone operations are bearer edits (`Mixed.EditLaw E`, `BEdit`), take ONE
shared operation `o` and ONE passive-side edit `j`, and two formed joint presents `x`, `y`.  There are two ordered
routes from `x` to `y` at one instant:

* **idle first** (`IdleFirst`): `x —pass j→ m —shared o→ y`;
* **shared first** (`SharedFirst`): `x —shared o→ n —pass j→ y`.

Write `β` for the passive bearer at `x`, `r` for the passive reference at `x` (the value the initiating part supplies
there) and `r'` for the value it supplies at `y`.

## The two characterizations (both directions proved from the constituent laws)

`idleFirst_iff`: an idle-first route from `x` to `y` exists **iff**
  the initiating part's local operation `Op o x.1 y.1` holds, `x` and `y` are formed joint presents,
  the edit's guard holds at the ORIGINAL reference (`guard j β r`),
  the passive law has a completion of the EDITED bearer at the original reference (`Solv (upd j β) r`),
  and the passive bearer at `y` is the edited one (`bearer y.2 = upd j β`).

`sharedFirst_iff`: a shared-first route from `x` to `y` exists **iff**
  the same local operation `Op o x.1 y.1` holds, `x` and `y` are formed joint presents,
  the passive law has a completion of the ORIGINAL bearer at the new reference (`Solv β r'`),
  the edit's guard holds at the NEW reference (`guard j β r'`),
  and `bearer y.2 = upd j β`.

So the two routes share the initiating step's local witness, both endpoints and the bearer equation, and differ in
exactly one guard instance and one existence statement each.  The intermediate presents are forced up to the
passive completion: `IdleFirst.mid` (`m.1 = x.1`, edited bearer, reference `r`) and `SharedFirst.mid` (`n.1 = y.1`,
original bearer, reference `r'`).

## Exchange

* `exchange_to_sharedFirst`: an idle-first route, `Solv β r'` and `guard j β r'` give a shared-first route to the
  SAME final present.  The proof takes the initiating step's unchanged local witness out of the given route, takes a
  completion of the original bearer at `r'` as the alternate intermediate, and checks the edit there.
* `exchange_to_idleFirst`: a shared-first route, `guard j β r` and `Solv (upd j β) r` give an idle-first route.
* `exchange_iff`: under the four premises the two routes exist together.
* **The premises are exact** (`exchange_premises_exact`, `exchange_premises_exact'`): given the source route, the
  two added premises hold IF AND ONLY IF the other route exists.  The exchange theorems therefore carry no slack and
  no hidden generality.  `exchange_premises_iff_passive_path`: the two premises are equivalent to the passive part's
  OWN alternate two-step path (re-form at the new reference, then the edit, ending at `y.2`).  So the exchange
  theorems lift a component path to a joint path; they do not derive the alternate intermediate from a law.
* Law-level conditions.  `exchange_to_sharedFirst_of_frame`, `exchange_to_idleFirst_of_frame`: if the guard does not
  read the reference (`BEdit.GuardFrame`), the guard premise is supplied by the given route; the solvability premise
  for the particular instance remains.  `exchange_of_laws`, `exchange_of_laws'`: if in addition the edit does not
  ENLARGE (respectively does not SHRINK) the set of references at which the bearer OF THE START can be formed, every
  route of one order from that start has a counterpart of the other, with no premise about the particular alternate
  intermediate.
* `sharedFirst_blocked`, `sharedFirst_blocked_guard`, `idleFirst_blocked`, `idleFirst_blocked_guard`: each premise
  is NECESSARY for its route; `order_sensitive`; `no_sharedFirst_of_blocked` (no shared step at all, to any endpoint).
* `IdleFirst.enables`: on an idle-first route the edited bearer is solvable at the new reference.
* `mid_ne`, `mid_key_ne`: when the operation moves the initiating part (its key), the two intermediates (their
  readouts) differ.  `IdleFirst.mid_unique`, `SharedFirst.mid_unique`: under determinate passive formation each
  intermediate is unique.

## At word level

* `sees_exchange_to_sharedFirst`, `sees_exchange_to_idleFirst`: a realized two-event history with the two events at
  one scheduled instant is turned into a realized history with the events in the other order — the same segments,
  the same supplied time, the same actual endpoints, both whole profiles — with the alternate intermediate present
  and its own readout explicit.  `sees_exchanged_word` states it as a realization of the exchanged word and a timed
  run.  `exchanged_replay`: the exchanged history is then replayed from any formed joint start with the same key.

## Assumptions, exactly

* `EditLaw E` is an IFF between the passive-alone operations and the edit steps of `E`, and both directions are
  used: one to read the given route, the other to build the alternate one.
* Frame in the TYPE of the edit: `BEdit.upd : J → B → B` cannot read the reference.  This is what makes the final
  bearer `upd j β` on both routes although the edit acts at reference `r` on one and at `r'` on the other.  An
  update that read the reference would end at `upd j β r` and `upd j β r'`, and the theorems would not apply.
* Frame in `Mixed.conn`: the passive-alone step keeps the initiating part's whole present, and the shared step
  reads the passive part only through its bearer and its formation law.
* No determinacy is assumed in any exchange theorem.  `Reform.Det` enters only the two uniqueness lemmas.
* Permissiveness: `Reform.Re` and `BEdit.Rel` accept EVERY formed completion with the right bearer and reference.
  That is what lets one final passive present serve both routes.  Without `Reform.Det` each route in fact reaches
  every formed completion of the final bearer at the final reference (`idleFirst_any_completion`,
  `sharedFirst_any_completion`), so "the same final present" is as strong as the passive law is determinate.  A
  passive law that carried state outside the bearer across an event would need that state in the bearer.
* No theorem that concludes the existence of a route has that route among its premises.  By family:
  the characterizations `idleFirst_iff`, `sharedFirst_iff` take only `EditLaw`, and their right-hand sides are a
  local operation, formation of the two joint presents, a guard instance, a solvability statement of the passive law
  and a bearer equation; `exchange_to_sharedFirst`, `exchange_to_idleFirst` and the `sees_exchange_*` forms take the
  GIVEN route (as `IdleFirst`, `SharedFirst` or a realized `SEESReal`), one guard instance and one solvability
  statement; the `_of_frame` variants take the given route, `BEdit.GuardFrame` and the solvability statement;
  `exchange_of_laws` takes the given route, `BEdit.GuardFrame` and a domain law at the bearer of the start;
  `exchange_iff` takes no route and the four premises; `mid_ne`, `mid_key_ne` and the uniqueness lemmas take both
  routes and compare them; `exchanged_replay` also takes the fitting premises `SegFit`, `OpFitAt`, `PFit`.

Scope.  One shared operation and one passive-side edit at one scheduled instant.  No general rearrangement, no
concurrency, no initiator-side idle operation in the exchange, no two-way coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

namespace Mixed

variable {V₁ V₂ K₁ K₂ O I J B R : Type} (M : Mixed V₁ V₂ K₁ K₂ O I J B R) (E : BEdit B R J)

/-- **The passive-alone operations of `M` are the bearer edits of `E`.** -/
def EditLaw : Prop := ∀ (j : J) (x y : V₂), M.L₂ j x y ↔ E.Rel M.W.F M.W.D₂.Φ j x y

/-- **The idle-first route** from `x` to `y` through `m`: the passive-side edit `j`, then the shared operation `o`. -/
def IdleFirst (o : O) (j : J) (x y m : V₁ × V₂) : Prop :=
  M.conn.SEv (MOp.pass j) x m ∧ M.conn.SEv (MOp.shared o) m y

/-- **The shared-first route** from `x` to `y` through `n`: the shared operation `o`, then the passive-side edit
`j`. -/
def SharedFirst (o : O) (j : J) (x y n : V₁ × V₂) : Prop :=
  M.conn.SEv (MOp.shared o) x n ∧ M.conn.SEv (MOp.pass j) n y

variable {M E}

/-! ### The intermediate presents -/

/-- **The intermediate of an idle-first route**: the initiating present of `x`, the edited bearer, the original
reference. -/
theorem IdleFirst.mid (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m) :
    m.1 = x.1 ∧ M.W.F.bearer m.2 = E.upd j (M.W.F.bearer x.2) ∧ M.W.F.ref m.2 = M.W.F.ref x.2 := by
  obtain ⟨⟨hL, hm1⟩, -, -⟩ := (M.sev_pass_iff j x m).1 h.1
  have hR := (hE j x.2 m.2).1 hL
  exact ⟨hm1, hR.bearer, hR.ref⟩

/-- **The intermediate of a shared-first route**: the initiating present of `y`, the original bearer, the newly
supplied reference. -/
theorem SharedFirst.mid {o : O} {j : J} {x y n : V₁ × V₂} (h : M.SharedFirst o j x y n) :
    n.1 = y.1 ∧ M.W.F.bearer n.2 = M.W.F.bearer x.2 ∧ M.W.F.ref n.2 = M.W.sup y.1 := by
  have hy1 : y.1 = n.1 := M.sev_pass_keeps h.2
  refine ⟨hy1.symm, M.sev_shared_bearer h.1, ?_⟩
  rw [M.Φ_ref h.1.post, hy1]

/-- Each route is a zero-span run of the mixed dynamics at any instant. -/
theorem IdleFirst.run {o : O} {j : J} {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m) (b : ℝ) :
    Run M.conn.dyn b b x y :=
  Run.seq (Run.ev (M.conn.labels _ _ _ h.1)) (Run.ev (M.conn.labels _ _ _ h.2))

theorem SharedFirst.run {o : O} {j : J} {x y n : V₁ × V₂} (h : M.SharedFirst o j x y n) (b : ℝ) :
    Run M.conn.dyn b b x y :=
  Run.seq (Run.ev (M.conn.labels _ _ _ h.1)) (Run.ev (M.conn.labels _ _ _ h.2))

/-! ### The two characterizations -/

/-- **Exactly when an idle-first route exists**, in constituent terms: the initiating part's local operation, the
two formed joint presents, the edit's guard at the original reference, a completion of the edited bearer at the
original reference, and the edited bearer at the end. -/
theorem idleFirst_iff (hE : M.EditLaw E) (o : O) (j : J) (x y : V₁ × V₂) :
    (∃ m, M.IdleFirst o j x y m) ↔
      M.W.Op o x.1 y.1 ∧ M.conn.Φ x ∧ M.conn.Φ y ∧ E.guard j (M.W.F.bearer x.2) (M.W.F.ref x.2) ∧
        M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2) ∧
        M.W.F.bearer y.2 = E.upd j (M.W.F.bearer x.2) := by
  constructor
  · rintro ⟨m, hp, hs⟩
    obtain ⟨⟨hL, hm1⟩, hx, -⟩ := (M.sev_pass_iff j x m).1 hp
    have hR := (hE j x.2 m.2).1 hL
    have hs' : M.W.conn.SEv o m y := (M.sev_shared o m y).1 hs
    have hop : M.W.Op o m.1 y.1 := hs'.1
    rw [hm1] at hop
    have hby : M.W.F.bearer y.2 = M.W.F.bearer m.2 := M.W.sev_bearer hs'
    exact ⟨hop, hx, hs.post, hR.guarded, ⟨m.2, hR.post, hR.bearer, hR.ref⟩, hby.trans hR.bearer⟩
  · rintro ⟨hop, hx, hy, hg, ⟨m₂, hm₂, hb, hr⟩, hby⟩
    obtain ⟨hx1, hx2, hxc⟩ := (M.W.Φ_iff x).1 ((M.conn_Φ x).1 hx)
    obtain ⟨-, hy2, hyc⟩ := (M.W.Φ_iff y).1 ((M.conn_Φ y).1 hy)
    have hmW : M.W.conn.Φ (x.1, m₂) := (M.W.Φ_iff (x.1, m₂)).2 ⟨hx1, hm₂, hr.trans hxc⟩
    have hm : M.conn.Φ (x.1, m₂) := (M.conn_Φ (x.1, m₂)).2 hmW
    have hL : M.L₂ j x.2 m₂ := (hE j x.2 m₂).2 ⟨hx2, hm₂, hg, hb, hr⟩
    have hp : M.conn.SEv (MOp.pass j) x (x.1, m₂) := (M.sev_pass_iff j x (x.1, m₂)).2 ⟨⟨hL, rfl⟩, hx, hm⟩
    have hs : M.W.conn.SEv o (x.1, m₂) y :=
      (M.W.sev_iff o (x.1, m₂) y).2 ⟨hop, ⟨hm₂, hy2, hby.trans hb.symm⟩, hr.trans hxc, hyc⟩
    exact ⟨(x.1, m₂), hp, (M.sev_shared o (x.1, m₂) y).2 hs⟩

/-- **Exactly when a shared-first route exists**, in constituent terms: the same local operation, the two formed
joint presents, a completion of the ORIGINAL bearer at the newly supplied reference, the edit's guard at that new
reference, and the edited bearer at the end. -/
theorem sharedFirst_iff (hE : M.EditLaw E) (o : O) (j : J) (x y : V₁ × V₂) :
    (∃ n, M.SharedFirst o j x y n) ↔
      M.W.Op o x.1 y.1 ∧ M.conn.Φ x ∧ M.conn.Φ y ∧
        M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1) ∧
        E.guard j (M.W.F.bearer x.2) (M.W.sup y.1) ∧ M.W.F.bearer y.2 = E.upd j (M.W.F.bearer x.2) := by
  constructor
  · rintro ⟨n, hs, hp⟩
    obtain ⟨hn1, hbn, hrn⟩ := SharedFirst.mid (M := M) ⟨hs, hp⟩
    have hs' : M.W.conn.SEv o x n := (M.sev_shared o x n).1 hs
    obtain ⟨⟨hL, -⟩, -, hy⟩ := (M.sev_pass_iff j n y).1 hp
    have hR := (hE j n.2 y.2).1 hL
    have hop : M.W.Op o x.1 n.1 := hs'.1
    rw [hn1] at hop
    have hg := hR.guarded
    rw [hbn, hrn] at hg
    have hb := hR.bearer
    rw [hbn] at hb
    exact ⟨hop, hs.pre, hy, ⟨n.2, hR.pre, hbn, hrn⟩, hg, hb⟩
  · rintro ⟨hop, hx, hy, ⟨n₂, hn₂, hbn, hrn⟩, hg, hby⟩
    obtain ⟨-, hx2, hxc⟩ := (M.W.Φ_iff x).1 ((M.conn_Φ x).1 hx)
    obtain ⟨hy1, hy2, hyc⟩ := (M.W.Φ_iff y).1 ((M.conn_Φ y).1 hy)
    have hnW : M.W.conn.Φ (y.1, n₂) := (M.W.Φ_iff (y.1, n₂)).2 ⟨hy1, hn₂, hrn⟩
    have hn : M.conn.Φ (y.1, n₂) := (M.conn_Φ (y.1, n₂)).2 hnW
    have hs : M.W.conn.SEv o x (y.1, n₂) :=
      (M.W.sev_iff o x (y.1, n₂)).2 ⟨hop, ⟨hx2, hn₂, hbn⟩, hxc, hrn⟩
    have hg' : E.guard j (M.W.F.bearer n₂) (M.W.F.ref n₂) := by
      rw [hbn, hrn]
      exact hg
    have hb' : M.W.F.bearer y.2 = E.upd j (M.W.F.bearer n₂) := by
      rw [hbn]
      exact hby
    have hr' : M.W.F.ref y.2 = M.W.F.ref n₂ := by
      rw [hrn]
      exact hyc
    have hL : M.L₂ j n₂ y.2 := (hE j n₂ y.2).2 ⟨hn₂, hy2, hg', hb', hr'⟩
    have hp : M.conn.SEv (MOp.pass j) (y.1, n₂) y := (M.sev_pass_iff j (y.1, n₂) y).2 ⟨⟨hL, rfl⟩, hn, hy⟩
    exact ⟨(y.1, n₂), (M.sev_shared o x (y.1, n₂)).2 hs, hp⟩

/-! ### Exchange -/

/-- **Exchange to the shared-first order.**  Given an idle-first route from `x` to `y`: if the passive law has a
completion of the ORIGINAL bearer at the newly supplied reference, and the SAME edit is valid at that reference, then
there is a shared-first route from `x` to the SAME final present `y`.  Its intermediate has the initiating present
of `y`, the original passive bearer and the new reference.  The initiating step's local witness `Op o x.1 y.1` is
the one of the given route. -/
theorem exchange_to_sharedFirst (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂}
    (h : M.IdleFirst o j x y m)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1))
    (hg : E.guard j (M.W.F.bearer x.2) (M.W.sup y.1)) :
    ∃ n, M.SharedFirst o j x y n ∧ n.1 = y.1 ∧ M.W.F.bearer n.2 = M.W.F.bearer x.2 ∧
      M.W.F.ref n.2 = M.W.sup y.1 := by
  obtain ⟨hop, hx, hy, -, -, hby⟩ := (idleFirst_iff hE o j x y).1 ⟨m, h⟩
  obtain ⟨n, hn⟩ := (sharedFirst_iff hE o j x y).2 ⟨hop, hx, hy, hsolv, hg, hby⟩
  exact ⟨n, hn, hn.mid⟩

/-- **Exchange to the idle-first order.**  Given a shared-first route from `x` to `y`: if the SAME edit is valid at
the ORIGINAL reference, and the passive law has a completion of the EDITED bearer at the original reference, then
there is an idle-first route from `x` to the SAME final present `y`.  Its intermediate has the initiating present
of `x`, the edited passive bearer and the original reference. -/
theorem exchange_to_idleFirst (hE : M.EditLaw E) {o : O} {j : J} {x y n : V₁ × V₂}
    (h : M.SharedFirst o j x y n)
    (hg : E.guard j (M.W.F.bearer x.2) (M.W.F.ref x.2))
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2)) :
    ∃ m, M.IdleFirst o j x y m ∧ m.1 = x.1 ∧ M.W.F.bearer m.2 = E.upd j (M.W.F.bearer x.2) ∧
      M.W.F.ref m.2 = M.W.F.ref x.2 := by
  obtain ⟨hop, hx, hy, -, -, hby⟩ := (sharedFirst_iff hE o j x y).1 ⟨n, h⟩
  obtain ⟨m, hm⟩ := (idleFirst_iff hE o j x y).2 ⟨hop, hx, hy, hg, hsolv, hby⟩
  exact ⟨m, hm, hm.mid hE⟩

/-- **The two orders exist together** between `x` and `y` when the edit is valid at both references and both
intermediate completions exist. -/
theorem exchange_iff (hE : M.EditLaw E) {o : O} {j : J} {x y : V₁ × V₂}
    (hg : E.guard j (M.W.F.bearer x.2) (M.W.F.ref x.2))
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2))
    (hg' : E.guard j (M.W.F.bearer x.2) (M.W.sup y.1))
    (hsolv' : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1)) :
    (∃ m, M.IdleFirst o j x y m) ↔ ∃ n, M.SharedFirst o j x y n := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨n, hn, -⟩ := exchange_to_sharedFirst hE h hsolv' hg'
    exact ⟨n, hn⟩
  · rintro ⟨n, h⟩
    obtain ⟨m, hm, -⟩ := exchange_to_idleFirst hE h hg hsolv
    exact ⟨m, hm⟩

/-- **The exchange premises are exact.**  Given an idle-first route from `x` to `y`, a shared-first route to `y`
exists if and only if the original bearer has a completion at the newly supplied reference and the edit's guard
holds there.  (Adopted from the separated review, probe P2.) -/
theorem exchange_premises_exact (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂}
    (h : M.IdleFirst o j x y m) :
    (∃ n, M.SharedFirst o j x y n) ↔
      (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1) ∧
        E.guard j (M.W.F.bearer x.2) (M.W.sup y.1)) := by
  constructor
  · intro hn
    obtain ⟨-, -, -, hs, hg, -⟩ := (sharedFirst_iff hE o j x y).1 hn
    exact ⟨hs, hg⟩
  · rintro ⟨hs, hg⟩
    obtain ⟨n, hn, -⟩ := exchange_to_sharedFirst hE h hs hg
    exact ⟨n, hn⟩

/-- **What the two premises amount to.**  Given an idle-first route, the two premises of `exchange_to_sharedFirst`
together are equivalent to the passive part's own alternate two-step path: a re-formation of `x.2` to some `n₂` at
the newly supplied reference, followed by the edit `j` from `n₂` to `y.2`.  The exchange theorem lifts this component
path to a joint path.  (Adopted from the separated review, probe P2.) -/
theorem exchange_premises_iff_passive_path (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂}
    (h : M.IdleFirst o j x y m) :
    (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1) ∧
        E.guard j (M.W.F.bearer x.2) (M.W.sup y.1)) ↔
      ∃ n₂, M.W.F.Re M.W.D₂.Φ x.2 n₂ ∧ M.W.F.ref n₂ = M.W.sup y.1 ∧ M.L₂ j n₂ y.2 := by
  obtain ⟨-, hx, hy, -, -, hby⟩ := (idleFirst_iff hE o j x y).1 ⟨m, h⟩
  constructor
  · rintro ⟨⟨n₂, hn, hb, hr⟩, hg⟩
    refine ⟨n₂, ⟨hx.2.1, hn, hb⟩, hr, (hE j n₂ y.2).2 ⟨hn, hy.2.1, ?_, ?_, ?_⟩⟩
    · rw [hb, hr]
      exact hg
    · rw [hb]
      exact hby
    · rw [hr]
      exact M.Φ_ref hy
  · rintro ⟨n₂, hre, hr, hL⟩
    have hR := (hE j n₂ y.2).1 hL
    refine ⟨⟨n₂, hre.2.1, hre.2.2, hr⟩, ?_⟩
    have hg := hR.guarded
    rw [hre.2.2, hr] at hg
    exact hg

/-- The same in the other direction: given a shared-first route, an idle-first route to `y` exists if and only if
the edit's guard holds at the original reference and the edited bearer has a completion there. -/
theorem exchange_premises_exact' (hE : M.EditLaw E) {o : O} {j : J} {x y n : V₁ × V₂}
    (h : M.SharedFirst o j x y n) :
    (∃ m, M.IdleFirst o j x y m) ↔
      (E.guard j (M.W.F.bearer x.2) (M.W.F.ref x.2) ∧
        M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2)) := by
  constructor
  · intro hm
    obtain ⟨-, -, -, hg, hs, -⟩ := (idleFirst_iff hE o j x y).1 hm
    exact ⟨hg, hs⟩
  · rintro ⟨hg, hs⟩
    obtain ⟨m, hm, -⟩ := exchange_to_idleFirst hE h hg hs
    exact ⟨m, hm⟩

/-- With a guard that does not read the reference, the guard premise of the exchange is supplied by the given
idle-first route; only the alternate intermediate completion is asked for. -/
theorem exchange_to_sharedFirst_of_frame (hE : M.EditLaw E) {o : O} {j : J} (hfr : E.GuardFrame j)
    {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1)) :
    ∃ n, M.SharedFirst o j x y n ∧ n.1 = y.1 ∧ M.W.F.bearer n.2 = M.W.F.bearer x.2 ∧
      M.W.F.ref n.2 = M.W.sup y.1 :=
  exchange_to_sharedFirst hE h hsolv (hfr _ _ _ ((idleFirst_iff hE o j x y).1 ⟨m, h⟩).2.2.2.1)

/-- With a guard that does not read the reference, the guard premise of the exchange is supplied by the given
shared-first route. -/
theorem exchange_to_idleFirst_of_frame (hE : M.EditLaw E) {o : O} {j : J} (hfr : E.GuardFrame j)
    {x y n : V₁ × V₂} (h : M.SharedFirst o j x y n)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2)) :
    ∃ m, M.IdleFirst o j x y m ∧ m.1 = x.1 ∧ M.W.F.bearer m.2 = E.upd j (M.W.F.bearer x.2) ∧
      M.W.F.ref m.2 = M.W.F.ref x.2 :=
  exchange_to_idleFirst hE h (hfr _ _ _ ((sharedFirst_iff hE o j x y).1 ⟨n, h⟩).2.2.2.2.1) hsolv

/-- **Each route reaches every formed completion of the final passive bearer at the final reference.**  Without
determinate passive formation the final present is fixed only up to that completion. -/
theorem idleFirst_any_completion {o : O} {j : J} {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m) {y₂' : V₂}
    (hy : M.W.D₂.Φ y₂') (hb : M.W.F.bearer y₂' = M.W.F.bearer y.2) (hr : M.W.F.ref y₂' = M.W.F.ref y.2) :
    M.IdleFirst o j x (y.1, y₂') m := by
  refine ⟨h.1, ?_⟩
  have hs : M.W.conn.SEv o m (y.1, y.2) := h.2
  exact M.W.sev_any_completion hs hy (hb.trans (M.W.sev_bearer hs)) (hr.trans (M.W.Φ_ref hs.post))

/-- A shared-first route does too. -/
theorem sharedFirst_any_completion (hE : M.EditLaw E) {o : O} {j : J} {x y n : V₁ × V₂}
    (h : M.SharedFirst o j x y n) {y₂' : V₂}
    (hy : M.W.D₂.Φ y₂') (hb : M.W.F.bearer y₂' = M.W.F.bearer y.2) (hr : M.W.F.ref y₂' = M.W.F.ref y.2) :
    M.SharedFirst o j x (y.1, y₂') n := by
  refine ⟨h.1, ?_⟩
  obtain ⟨⟨hL, h1⟩, hn, hyΦ⟩ := (M.sev_pass_iff j n y).1 h.2
  have hR := (hE j n.2 y.2).1 hL
  have hL' : M.L₂ j n.2 y₂' :=
    (hE j n.2 y₂').2 (BEdit.rel_any_completion hR hy (hb.trans hR.bearer) (hr.trans hR.ref))
  have hΦ' : M.conn.Φ (y.1, y₂') := by
    refine (M.conn_Φ (y.1, y₂')).2 ((M.W.Φ_iff (y.1, y₂')).2 ⟨hyΦ.1, hy, ?_⟩)
    exact hr.trans (M.Φ_ref hyΦ)
  exact (M.sev_pass_iff j n (y.1, y₂')).2 ⟨⟨hL', h1⟩, hn, hΦ'⟩

/-! ### Failure of exchange -/

/-- **Blocked by formation.**  If the passive law has no completion of the original bearer at the newly supplied
reference, there is no shared-first route from `x` to `y`. -/
theorem sharedFirst_blocked (hE : M.EditLaw E) {o : O} {j : J} {x y : V₁ × V₂}
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1)) : ¬ ∃ n, M.SharedFirst o j x y n :=
  fun h => hns ((sharedFirst_iff hE o j x y).1 h).2.2.2.1

/-- **Blocked by the edit's guard** at the newly supplied reference. -/
theorem sharedFirst_blocked_guard (hE : M.EditLaw E) {o : O} {j : J} {x y : V₁ × V₂}
    (hng : ¬ E.guard j (M.W.F.bearer x.2) (M.W.sup y.1)) : ¬ ∃ n, M.SharedFirst o j x y n :=
  fun h => hng ((sharedFirst_iff hE o j x y).1 h).2.2.2.2.1

/-- Blocked by formation of the edited bearer at the original reference. -/
theorem idleFirst_blocked (hE : M.EditLaw E) {o : O} {j : J} {x y : V₁ × V₂}
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.F.ref x.2)) :
    ¬ ∃ m, M.IdleFirst o j x y m :=
  fun h => hns ((idleFirst_iff hE o j x y).1 h).2.2.2.2.1

/-- Blocked by the edit's guard at the original reference. -/
theorem idleFirst_blocked_guard (hE : M.EditLaw E) {o : O} {j : J} {x y : V₁ × V₂}
    (hng : ¬ E.guard j (M.W.F.bearer x.2) (M.W.F.ref x.2)) : ¬ ∃ m, M.IdleFirst o j x y m :=
  fun h => hng ((idleFirst_iff hE o j x y).1 h).2.2.2.1

/-- **No shared-first route to any endpoint.**  If the passive law is unsolvable at its bearer for the value
supplied after every local `o`-step of the initiating part, the shared operation has no event from `x`, so no
shared-first route leaves `x`, whatever the second operation and the endpoint (through `OneWay.blocked`). -/
theorem no_sharedFirst_of_blocked {o : O} {j : J} {x : V₁ × V₂}
    (h : ∀ y₁, M.W.Op o x.1 y₁ → ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y₁)) :
    ¬ ∃ n y, M.SharedFirst o j x y n := by
  rintro ⟨n, y, hs, -⟩
  exact M.W.blocked h ⟨n, (M.sev_shared o x n).1 hs⟩

/-- **The idle-side edit enabled the shared operation.**  On an idle-first route the EDITED bearer is solvable at
the newly supplied reference. -/
theorem IdleFirst.enables (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m) :
    M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.sup y.1) := by
  obtain ⟨-, -, hy, -, -, hby⟩ := (idleFirst_iff hE o j x y).1 ⟨m, h⟩
  obtain ⟨-, hy2, hyc⟩ := (M.W.Φ_iff y).1 ((M.conn_Φ y).1 hy)
  exact ⟨y.2, hy2, hby, hyc⟩

/-- **Order sensitivity.**  An idle-first route whose original bearer is unsolvable at the newly supplied reference
has no shared-first counterpart: the edit must come first, and the cause is the passive formation law. -/
theorem order_sensitive (hE : M.EditLaw E) {o : O} {j : J} {x y m : V₁ × V₂} (h : M.IdleFirst o j x y m)
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) (M.W.sup y.1)) :
    (∃ m, M.IdleFirst o j x y m) ∧ (¬ ∃ n, M.SharedFirst o j x y n) ∧
      M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) (M.W.sup y.1) :=
  ⟨⟨m, h⟩, sharedFirst_blocked hE hns, h.enables hE⟩

/-! ### Law-level exchange -/

/-- **Exchange from two laws, to the shared-first order.**  If the guard of `j` does not read the reference and the
edit never ENLARGES the set of references at which the bearer of `x` can be formed, every idle-first route from `x`
has a shared-first counterpart; no premise about the particular alternate intermediate is needed.  (Adopted from the
separated review, probe P2.) -/
theorem exchange_of_laws (hE : M.EditLaw E) {o : O} {j : J} (hfr : E.GuardFrame j) {x y m : V₁ × V₂}
    (hdom : ∀ r, M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) r →
      M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) r)
    (h : M.IdleFirst o j x y m) : ∃ n, M.SharedFirst o j x y n := by
  obtain ⟨n, hn, -⟩ := exchange_to_sharedFirst_of_frame hE hfr h (hdom _ (h.enables hE))
  exact ⟨n, hn⟩

/-- **Exchange from two laws, to the idle-first order**: the guard does not read the reference and the edit never
SHRINKS the set of references at which the bearer of `x` can be formed. -/
theorem exchange_of_laws' (hE : M.EditLaw E) {o : O} {j : J} (hfr : E.GuardFrame j) {x y n : V₁ × V₂}
    (hdom : ∀ r, M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x.2) r →
      M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer x.2)) r)
    (h : M.SharedFirst o j x y n) : ∃ m, M.IdleFirst o j x y m := by
  have hx2 : M.W.D₂.Φ x.2 := h.1.pre.2.1
  obtain ⟨m, hm, -⟩ := exchange_to_idleFirst_of_frame hE hfr h (hdom _ ⟨x.2, hx2, rfl, rfl⟩)
  exact ⟨m, hm⟩

/-! ### The two intermediates -/

/-- If the operation moves the initiating part, the intermediates of the two orders are different presents. -/
theorem mid_ne (hE : M.EditLaw E) {o : O} {j : J} {x y m n : V₁ × V₂} (hi : M.IdleFirst o j x y m)
    (hs : M.SharedFirst o j x y n) (hne : y.1 ≠ x.1) : m ≠ n := by
  intro e
  apply hne
  rw [← hs.mid.1, ← e, (hi.mid hE).1]

/-- If the operation changes the initiating part's key, the two intermediate READOUTS differ: the exchanged history
is a different word. -/
theorem mid_key_ne (hE : M.EditLaw E) {o : O} {j : J} {x y m n : V₁ × V₂} (hi : M.IdleFirst o j x y m)
    (hs : M.SharedFirst o j x y n) (hne : M.W.π₁ y.1 ≠ M.W.π₁ x.1) : M.conn.key m ≠ M.conn.key n := by
  intro e
  apply hne
  have e1 : M.W.π₁ m.1 = M.W.π₁ n.1 := congrArg Prod.fst e
  rw [← hs.mid.1, ← e1, (hi.mid hE).1]

/-- Under determinate passive formation the idle-first intermediate is unique. -/
theorem IdleFirst.mid_unique (hE : M.EditLaw E) (hdet : M.W.F.Det M.W.D₂.Φ) {o : O} {j : J}
    {x y m m' : V₁ × V₂} (h : M.IdleFirst o j x y m) (h' : M.IdleFirst o j x y m') : m' = m := by
  obtain ⟨a1, b1, c1⟩ := h.mid hE
  obtain ⟨a2, b2, c2⟩ := h'.mid hE
  have f : M.W.D₂.Φ m.2 := h.1.post.2.1
  have f' : M.W.D₂.Φ m'.2 := h'.1.post.2.1
  exact Prod.ext (a2.trans a1.symm) (hdet m.2 m'.2 f f' (b2.trans b1.symm) (c2.trans c1.symm))

/-- Under determinate passive formation the shared-first intermediate is unique. -/
theorem SharedFirst.mid_unique (hdet : M.W.F.Det M.W.D₂.Φ) {o : O} {j : J} {x y n n' : V₁ × V₂}
    (h : M.SharedFirst o j x y n) (h' : M.SharedFirst o j x y n') : n' = n := by
  obtain ⟨a1, b1, c1⟩ := h.mid
  obtain ⟨a2, b2, c2⟩ := h'.mid
  have f : M.W.D₂.Φ n.2 := h.1.post.2.1
  have f' : M.W.D₂.Φ n'.2 := h'.1.post.2.1
  exact Prod.ext (a2.trans a1.symm) (hdet n.2 n'.2 f f' (b2.trans b1.symm) (c2.trans c1.symm))

/-! ### At word level: two events at one scheduled instant -/

/-- Fitting premises for the two-event word "edit, then shared operation". -/
theorem branchFit_sees_ps {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {km : K₁ × K₂} {o : O} {j : J}
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j) :
    M.BranchFit (seesWord a b c q₁ q₂ (MOp.pass j) (MOp.shared o) km) := by
  refine ⟨fun a' o' k l hm => ?_, fun a' i k l hm => ?_, fun a' j' k l hm => ?_⟩
  · rcases seesWord_evt_mem hm with e | e
    · cases e
    · cases e
      exact hfo
  · rcases seesWord_evt_mem hm with e | e <;> cases e
  · rcases seesWord_evt_mem hm with e | e
    · cases e
      exact hfj
    · cases e

/-- Fitting premises for the two-event word "shared operation, then edit". -/
theorem branchFit_sees_sp {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {km : K₁ × K₂} {o : O} {j : J}
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j) :
    M.BranchFit (seesWord a b c q₁ q₂ (MOp.shared o) (MOp.pass j) km) := by
  refine ⟨fun a' o' k l hm => ?_, fun a' i k l hm => ?_, fun a' j' k l hm => ?_⟩
  · rcases seesWord_evt_mem hm with e | e
    · cases e
      exact hfo
    · cases e
  · rcases seesWord_evt_mem hm with e | e <;> cases e
  · rcases seesWord_evt_mem hm with e | e
    · cases e
    · cases e
      exact hfj

/-- **Exchange in a realized history, to the shared-first order.**  A realized history "segment, edit `j`, shared
operation `o`, segment" with both events at the scheduled instant `b` gives, under the two exchange premises read at
the actual event endpoints, a realized history "segment, shared operation `o`, edit `j`, segment" with the SAME
segments `p₁`, `p₂` (hence the same supplied time, the same actual endpoints `p₁ b`, `p₂ b` and both whole
profiles).  The intermediate present is the alternate one, made explicit. -/
theorem sees_exchange_to_sharedFirst (hE : M.EditLaw E) {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {o : O} {j : J}
    {x' : V₁ × V₂} {p₁ p₂ : ℝ → V₁ × V₂} {m : V₁ × V₂}
    (h : SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.pass j) (MOp.shared o) x' p₁ p₂ m)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1))
    (hg : E.guard j (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1)) :
    ∃ n, SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.shared o) (MOp.pass j) x' p₁ p₂ n ∧
      n.1 = (p₂ b).1 ∧ M.W.F.bearer n.2 = M.W.F.bearer (p₁ b).2 ∧ M.W.F.ref n.2 = M.W.sup (p₂ b).1 := by
  obtain ⟨n, hn, hmid⟩ := exchange_to_sharedFirst hE (M := M) (m := m) ⟨h.ev₁, h.ev₂⟩ hsolv hg
  exact ⟨n, h.swap hn.1 hn.2, hmid⟩

/-- **Exchange in a realized history, to the idle-first order.** -/
theorem sees_exchange_to_idleFirst (hE : M.EditLaw E) {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {o : O} {j : J}
    {x' : V₁ × V₂} {p₁ p₂ : ℝ → V₁ × V₂} {n : V₁ × V₂}
    (h : SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.shared o) (MOp.pass j) x' p₁ p₂ n)
    (hg : E.guard j (M.W.F.bearer (p₁ b).2) (M.W.F.ref (p₁ b).2))
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer (p₁ b).2)) (M.W.F.ref (p₁ b).2)) :
    ∃ m, SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.pass j) (MOp.shared o) x' p₁ p₂ m ∧
      m.1 = (p₁ b).1 ∧ M.W.F.bearer m.2 = E.upd j (M.W.F.bearer (p₁ b).2) ∧
      M.W.F.ref m.2 = M.W.F.ref (p₁ b).2 := by
  obtain ⟨m, hm, hmid⟩ := exchange_to_idleFirst hE (M := M) (n := n) ⟨h.ev₁, h.ev₂⟩ hg hsolv
  exact ⟨m, h.swap hm.1 hm.2, hmid⟩

/-- **The exchanged history as a word and as a timed run.**  The exchanged word has the same segment pieces and
the same event time; its two event pieces are in the other order and its intermediate readout is the readout of the
alternate intermediate.  It is realized from the same start to the same end, and it is a timed run over `[a, c]`. -/
theorem sees_exchanged_word (hE : M.EditLaw E) {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {o : O} {j : J}
    {x' : V₁ × V₂} {p₁ p₂ : ℝ → V₁ × V₂} {m : V₁ × V₂}
    (h : SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.pass j) (MOp.shared o) x' p₁ p₂ m)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1))
    (hg : E.guard j (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1)) :
    ∃ n, OpRealizes M.conn.dyn M.conn.SEv M.conn.key
        (seesWord a b c q₁ q₂ (MOp.shared o) (MOp.pass j) (M.conn.key n)) x' (p₂ c) ∧
      Run M.conn.dyn a c x' (p₂ c) ∧ n.1 = (p₂ b).1 := by
  obtain ⟨n, hn, hn1, -, -⟩ := sees_exchange_to_sharedFirst hE h hsolv hg
  exact ⟨n, hn.realizes, hn.run M.conn.labels, hn1⟩

/-- **Exchange, then replay from another start.**  The exchanged history of a realized "edit, then shared
operation" history is realized from EVERY formed joint start with the same retained start: same profiles, same
event time, the two operations in the exchanged order, the alternate intermediate readout, the same retained end. -/
theorem exchanged_replay (hE : M.EditLaw E) (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {o : O} {j : J} {x : V₁ × V₂} {p₁ p₂ : ℝ → V₁ × V₂} {m : V₁ × V₂}
    (h : SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.pass j) (MOp.shared o) x p₁ p₂ m)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1))
    (hg : E.guard j (M.W.F.bearer (p₁ b).2) (M.W.sup (p₂ b).1))
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (x' : V₁ × V₂) (hx' : M.conn.Φ x') (hπ : M.conn.key x' = M.conn.key x) :
    ∃ (n : V₁ × V₂) (p₁' p₂' : ℝ → V₁ × V₂) (n' : V₁ × V₂),
      SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.shared o) (MOp.pass j) x p₁ p₂ n ∧
        SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ (MOp.shared o) (MOp.pass j) x' p₁' p₂' n' ∧
        M.conn.key n' = M.conn.key n ∧ M.conn.key (p₂' c) = M.conn.key (p₂ c) ∧
        Run M.conn.dyn a c x' (p₂' c) := by
  obtain ⟨n, hn, -, -, -⟩ := sees_exchange_to_sharedFirst hE h hsolv hg
  have hstart : M.conn.key x = q₁ a := by
    rw [← hn.start]
    exact hn.prof₁ a (le_refl a) hn.le₁
  have hk := opRealizes_kRun _ _ _ hn.realizes
  rw [hstart] at hk
  obtain ⟨p₁', p₂', n', hs', hkn, hend, hrun⟩ :=
    M.sees_replay hs₁ hs₂ (branchFit_sees_sp hfo hfj) hk x' hx' (hπ.trans hstart)
  exact ⟨n, p₁', p₂', n', hn, hs', hkn, hend, hrun⟩

end Mixed

end

end ASIMath.Dynamics
