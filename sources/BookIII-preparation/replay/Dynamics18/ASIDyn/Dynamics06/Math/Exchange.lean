import ASIDyn.Dynamics06.Math.Assemble

/-!
# ASIDyn.Dynamics06.Math.Exchange — exchanging the two events of an assembled history, and recutting

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  Real time.  A mixed pair `M : Mixed …` of Dynamics03 whose passive-alone operations are the
bearer edits of `E` (`Mixed.EditLaw`).  Namespace `ASIMath.Dynamics.TwoEvent`.

## What is compared

A joined history `Ev2Join … X Y N Z U` has two outer presents `X`, `U`, two block-junction presents
`Y` (the actual end of the first block) and `Z` (the actual start of the second) and one intermediate
`N`.  An EXCHANGE keeps `X`, `Y`, `Z`, `U` and both blocks, puts the two events in the other order and
passes through an alternate intermediate `N'`.  Dynamics03's exchange conditions are read at `Y` and
`Z` only.  Recutting changes neither `Y` nor `Z`.  That is the whole reason the two operations commute.

## Results

* `exchange_join_to_sharedFirst`, `exchange_join_to_idleFirst`: under Dynamics03's EXACT alternate-order
  premises at the actual junction presents (one completion of the passive law and one guard instance),
  the exchanged history is joined through the same `X`, `Y`, `Z`, `U`; the alternate intermediate has the
  forced initiating part, the forced passive bearer and the forced reference.
  `exchange_join_at_sharedFirst`, `exchange_join_at_idleFirst`: the same with the alternate intermediate
  NAMED: `(Z.1, n₂)` respectively `(Y.1, m₂)` for a supplied formed passive completion.
* `exchanged_join_iff_route`, `exchanged_join_exists_iff`, `exchanged_join_exists_iff'`: given the
  supplied order, the exchanged joined histories through `N'` are exactly Dynamics03's routes of the other
  order between `Y` and `Z` through `N'`, and one exists iff the two premises hold.  No slack.
* Law-level sufficient forms: `exchange_join_of_frame`, `exchange_join_of_laws` and their converses.
* `mid_readouts`, `exchanged_mid_ne`, `exchanged_mid_key_ne`, `exchanged_word_ne`: the two intermediates,
  their retained readouts, and the two labelled words.
* **Exchange and recutting.**  `exchanged_iff_routes`: the pair "supplied order through `N`, other order
  through `N'`" is the supplied joined history together with the other route at `Y`, `Z`.
  `exchange_then_recut`, `recut_then_exchange`, `exchange_recut_same_witnesses`: for subdivisions of
  either block both compositions yield the same pairs `(N, N')` between the same `X`, `Y`, `Z`, `U`.
  `exchanged_recut_exists_iff`: an exchange exists after recutting iff it exists before, iff the two
  premises hold.  `exchanged_parts_iff`, `exchanged_component_recut_iff`: the same in terms of the four
  component presentations.  `exchanged_mid_unique`: under determinate passive formation the alternate
  intermediate is the same whichever composition produced it.  WITHOUT that premise nothing identifies
  intermediates obtained from separate existential statements, and two distinct completions give two
  distinct alternate intermediates (`exchanged_mid_two_completions`).
* **Blocked order.**  `sharedFirst_join_blocked`, `sharedFirst_join_blocked_guard`,
  `no_sharedFirst_join_from`, `recut_cannot_enable`, `order_sensitive_join`: if the passive law has no
  completion of the ORIGINAL bearer at the newly supplied reference (or the guard fails there), no
  shared-first joined history passes through the junction presents `Y`, `Z` — for ANY two blocks, hence
  for every recut.  The claim is about that typed order through those junction presents.

Scope.  One shared operation and one passive-side edit at one instant, between event-free blocks.  No
determinacy is assumed outside `exchanged_mid_unique` and `fixed_mid_unique`.  `exchange_then_recut` and
`recut_then_exchange` are one proposition with two proofs.  The obstruction to the shared-first order
holds for all blocks, so the `Refines` hypotheses of `recut_cannot_enable` and of the SECOND conjunct of
`order_sensitive_join` are not used; its first conjunct (the lawful order survives every recut) does use
them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TwoEvent

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly

noncomputable section

variable {V₁ V₂ K₁ K₂ O I J B R : Type} {M : Mixed V₁ V₂ K₁ K₂ O I J B R} {E : BEdit B R J}
variable {a b : ℝ} {J₁ J₂ J₁' J₂' : SegWord (K₁ × K₂)} {o : O} {j : J}
variable {X Y N N' Z U : V₁ × V₂}

/-! ## The routes inside a joined history -/

/-- The two events of a joined history with the edit first are Dynamics03's idle-first route between
the actual junction presents, through the actual intermediate. -/
theorem Ev2Join.idleFirst
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U) :
    M.IdleFirst o j Y Z N :=
  ⟨h.ev₁, h.ev₂⟩

/-- The two events of a joined history with the shared operation first are Dynamics03's shared-first
route between the actual junction presents, through the actual intermediate. -/
theorem Ev2Join.sharedFirst
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U) :
    M.SharedFirst o j Y Z N :=
  ⟨h.ev₁, h.ev₂⟩

/-! ## Exchange under Dynamics03's exact premises -/

/-- **Exchange to the shared-first order in an assembled history.**  Given the joined history with the
edit first: if the passive law has a completion of the ORIGINAL bearer (that of the actual pre-event
present `Y`) at the reference supplied at the actual post-event present `Z`, and the same edit is valid
at that reference, the two blocks are joined with the shared operation first through the SAME `X`, `Y`,
`Z`, `U`.  The alternate intermediate has the initiating present of `Z`, the original passive bearer and
the new reference. -/
theorem exchange_join_to_sharedFirst (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1))
    (hg : E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1)) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
        X Y N' Z U ∧
      N'.1 = Z.1 ∧ M.W.F.bearer N'.2 = M.W.F.bearer Y.2 ∧ M.W.F.ref N'.2 = M.W.sup Z.1 := by
  obtain ⟨n, hn, hmid⟩ := Mixed.exchange_to_sharedFirst hE h.idleFirst hsolv hg
  exact ⟨n, h.swap hn.1 hn.2, hmid⟩

/-- **Exchange to the idle-first order in an assembled history.**  Given the joined history with the
shared operation first: if the edit is valid at the ORIGINAL reference and the passive law has a
completion of the EDITED bearer there, the two blocks are joined with the edit first through the same
`X`, `Y`, `Z`, `U`.  The alternate intermediate has the initiating present of `Y`, the edited bearer and
the original reference. -/
theorem exchange_join_to_idleFirst (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U)
    (hg : E.guard j (M.W.F.bearer Y.2) (M.W.F.ref Y.2))
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) (M.W.F.ref Y.2)) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
        X Y N' Z U ∧
      N'.1 = Y.1 ∧ M.W.F.bearer N'.2 = E.upd j (M.W.F.bearer Y.2) ∧
      M.W.F.ref N'.2 = M.W.F.ref Y.2 := by
  obtain ⟨m, hm, hmid⟩ := Mixed.exchange_to_idleFirst hE h.sharedFirst hg hsolv
  exact ⟨m, h.swap hm.1 hm.2, hmid⟩

/-- **The exchanged history through a NAMED alternate intermediate.**  For a supplied formed passive
present `n₂` with the original bearer at the newly supplied reference, the shared-first history passes
through `(Z.1, n₂)`. -/
theorem exchange_join_at_sharedFirst (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    {n₂ : V₂} (hn : M.W.D₂.Φ n₂) (hb : M.W.F.bearer n₂ = M.W.F.bearer Y.2)
    (hr : M.W.F.ref n₂ = M.W.sup Z.1) (hg : E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1)) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
      X Y (Z.1, n₂) Z U := by
  obtain ⟨-, hop, hy, hz, -, -, -, -, hbz⟩ := (idleFirst_at_iff hE).1 h.idleFirst
  have hS := sharedFirst_at hE hop hy hz hn hb hr hg hbz
  exact h.swap hS.1 hS.2

/-- The exchanged history through a NAMED alternate intermediate, to the idle-first order: for a
supplied formed passive present `m₂` with the edited bearer at the original reference it passes through
`(Y.1, m₂)`. -/
theorem exchange_join_at_idleFirst (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U)
    (hg : E.guard j (M.W.F.bearer Y.2) (M.W.F.ref Y.2)) {m₂ : V₂} (hm : M.W.D₂.Φ m₂)
    (hb : M.W.F.bearer m₂ = E.upd j (M.W.F.bearer Y.2)) (hr : M.W.F.ref m₂ = M.W.F.ref Y.2) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
      X Y (Y.1, m₂) Z U := by
  obtain ⟨-, hop, hy, hz, -, -, -, -, hbz⟩ := (sharedFirst_at_iff hE).1 h.sharedFirst
  have hI := idleFirst_at hE hop hy hz hg hm hb hr hbz
  exact h.swap hI.1 hI.2

/-- **The exchanged joined histories are exactly the routes of the other order at the junction.**
Given the joined history with the edit first, the blocks are joined with the shared operation first
through `N'` iff `N'` is the intermediate of a shared-first route from `Y` to `Z`. -/
theorem exchanged_join_iff_route
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N' Z U ↔
      M.SharedFirst o j Y Z N' :=
  ⟨fun h' => h'.sharedFirst, fun hS => h.swap hS.1 hS.2⟩

/-- The same from the shared-first order. -/
theorem exchanged_join_iff_route'
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N' Z U ↔
      M.IdleFirst o j Y Z N' :=
  ⟨fun h' => h'.idleFirst, fun hI => h.swap hI.1 hI.2⟩

/-- **The premises are exact.**  Given the joined history with the edit first, an exchanged joined
history through the same `X`, `Y`, `Z`, `U` exists if and only if the original bearer has a completion
at the newly supplied reference and the edit's guard holds there. -/
theorem exchanged_join_exists_iff (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U) :
    (∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
        X Y N' Z U) ↔
      (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1) ∧
        E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1)) := by
  refine Iff.trans ?_ (Mixed.exchange_premises_exact hE h.idleFirst)
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.sharedFirst⟩, fun ⟨n, hn⟩ => ⟨n, h.swap hn.1 hn.2⟩⟩

/-- The same from the shared-first order. -/
theorem exchanged_join_exists_iff' (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U) :
    (∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
        X Y N' Z U) ↔
      (E.guard j (M.W.F.bearer Y.2) (M.W.F.ref Y.2) ∧
        M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) (M.W.F.ref Y.2)) := by
  refine Iff.trans ?_ (Mixed.exchange_premises_exact' hE h.sharedFirst)
  exact ⟨fun ⟨m, hm⟩ => ⟨m, hm.idleFirst⟩, fun ⟨m, hm⟩ => ⟨m, h.swap hm.1 hm.2⟩⟩

/-! ### Law-level sufficient forms -/

/-- With a guard that does not read the reference, only the alternate intermediate completion is asked
for: the guard instance is supplied by the given history. -/
theorem exchange_join_of_frame (hE : M.EditLaw E) (hfr : E.GuardFrame j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1)) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
        X Y N' Z U ∧
      N'.1 = Z.1 ∧ M.W.F.bearer N'.2 = M.W.F.bearer Y.2 ∧ M.W.F.ref N'.2 = M.W.sup Z.1 := by
  obtain ⟨n, hn, hmid⟩ := Mixed.exchange_to_sharedFirst_of_frame hE hfr h.idleFirst hsolv
  exact ⟨n, h.swap hn.1 hn.2, hmid⟩

/-- The converse direction with a guard that does not read the reference. -/
theorem exchange_join_of_frame' (hE : M.EditLaw E) (hfr : E.GuardFrame j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U)
    (hsolv : M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) (M.W.F.ref Y.2)) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
        X Y N' Z U ∧
      N'.1 = Y.1 ∧ M.W.F.bearer N'.2 = E.upd j (M.W.F.bearer Y.2) ∧
      M.W.F.ref N'.2 = M.W.F.ref Y.2 := by
  obtain ⟨m, hm, hmid⟩ := Mixed.exchange_to_idleFirst_of_frame hE hfr h.sharedFirst hsolv
  exact ⟨m, h.swap hm.1 hm.2, hmid⟩

/-- **Exchange from two laws.**  If the guard of `j` does not read the reference and the edit never
ENLARGES the set of references at which the bearer of the actual pre-event present can be formed, every
joined history with the edit first has a shared-first counterpart through the same `X`, `Y`, `Z`, `U`. -/
theorem exchange_join_of_laws (hE : M.EditLaw E) (hfr : E.GuardFrame j)
    (hdom : ∀ r, M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) r →
      M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) r)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
      X Y N' Z U := by
  obtain ⟨n, hn⟩ := Mixed.exchange_of_laws hE hfr hdom h.idleFirst
  exact ⟨n, h.swap hn.1 hn.2⟩

/-- The converse: the guard does not read the reference and the edit never SHRINKS that set. -/
theorem exchange_join_of_laws' (hE : M.EditLaw E) (hfr : E.GuardFrame j)
    (hdom : ∀ r, M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) r →
      M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) r)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N Z U) :
    ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
      X Y N' Z U := by
  obtain ⟨m, hm⟩ := Mixed.exchange_of_laws' hE hfr hdom h.sharedFirst
  exact ⟨m, h.swap hm.1 hm.2⟩

/-! ## The two intermediates and their readouts -/

/-- **What the two intermediates retain.**  For the two orders between the same junction presents: the
idle-first intermediate has the initiating key of the pre-event present and its passive reference is
still the one supplied there; the shared-first intermediate has the initiating key of the post-event
present and its passive reference is the newly supplied one. -/
theorem mid_readouts (hE : M.EditLaw E) (hI : M.IdleFirst o j Y Z N) (hS : M.SharedFirst o j Y Z N') :
    ((M.conn.key N).1 = M.W.π₁ Y.1 ∧ M.W.rin (M.conn.key N).2 = M.W.sup Y.1) ∧
      ((M.conn.key N').1 = M.W.π₁ Z.1 ∧ M.W.rin (M.conn.key N').2 = M.W.sup Z.1) := by
  obtain ⟨hm1, -, -⟩ := hI.mid hE
  obtain ⟨hn1, -, hnr⟩ := hS.mid
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show M.W.π₁ N.1 = M.W.π₁ Y.1
    rw [hm1]
  · show M.W.rin (M.W.π₂ N.2) = M.W.sup Y.1
    rw [M.W.rin_ref, M.Φ_ref hI.1.post, hm1]
  · show M.W.π₁ N'.1 = M.W.π₁ Z.1
    rw [hn1]
  · show M.W.rin (M.W.π₂ N'.2) = M.W.sup Z.1
    rw [M.W.rin_ref, hnr]

/-- If the shared operation moves the initiating part, the intermediates of the two orders differ. -/
theorem exchanged_mid_ne (hE : M.EditLaw E)
    (h : Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
      X Y N N' Z U) (hne : Z.1 ≠ Y.1) : N ≠ N' :=
  Mixed.mid_ne hE h.1.idleFirst h.2.sharedFirst hne

/-- If it changes the initiating part's key, the two intermediate READOUTS differ. -/
theorem exchanged_mid_key_ne (hE : M.EditLaw E)
    (h : Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
      X Y N N' Z U) (hne : M.W.π₁ Z.1 ≠ M.W.π₁ Y.1) : M.conn.key N ≠ M.conn.key N' :=
  Mixed.mid_key_ne hE h.1.idleFirst h.2.sharedFirst hne

/-- **The two orders are different labelled words**, whatever the readouts: their operation lists
differ. -/
theorem exchanged_word_ne (k km km' l : K₁ × K₂) :
    blockWord2 a J₁ b (MOp.pass j : MOp O I J) (MOp.shared o) k km l J₂ ≠
      blockWord2 a J₁ b (MOp.shared o) (MOp.pass j) k km' l J₂ := by
  intro e
  have e' := congrArg opsOf e
  rw [opsOf_blockWord2, opsOf_blockWord2] at e'
  have e₁ : (MOp.pass j : MOp O I J) = MOp.shared o := (Prod.mk.inj (List.cons.inj e').1).2
  cases e₁

/-! ## Exchange and recutting -/

/-- **The pair of orders at fixed presents.**  The edit-first history through `N` and the
shared-first history through `N'`, between the same `X`, `Y`, `Z`, `U`, hold together iff the
edit-first history is joined through `N` and `N'` is the intermediate of a shared-first route at the
junction presents. -/
theorem exchanged_iff_routes :
    Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N N' Z U ↔
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U ∧
        M.SharedFirst o j Y Z N' :=
  exchanged_iff.trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Exchange, then recut.**  An exchange obtained on the original blocks is an exchange on every pair
of subdivisions, through the same `N` and the same `N'`.  This and `recut_then_exchange` are ONE
proposition proved along the two routes; both take the other-order route `hS` as a premise.  The
commutation content is `exchanged_recut_iff` / `exchange_recut_same_witnesses`. -/
theorem exchange_then_recut (hr₁ : Refines a J₁' J₁) (hr₂ : Refines b J₂' J₂)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (hS : M.SharedFirst o j Y Z N') :
    Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
      X Y N N' Z U :=
  (exchanged_recut_iff hr₁ hr₂).2 (exchanged_iff_routes.2 ⟨h, hS⟩)

/-- **Recut, then exchange.**  The recut history is joined through the same five presents, and the same
route of the other order at the same junction presents exchanges it.  (The same proposition as
`exchange_then_recut`, proved in the other order.) -/
theorem recut_then_exchange (hr₁ : Refines a J₁' J₁) (hr₂ : Refines b J₂' J₂)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (hS : M.SharedFirst o j Y Z N') :
    Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
      X Y N N' Z U :=
  exchanged_iff_routes.2 ⟨(ev2Join_recut hr₁ hr₂).2 h, hS⟩

/-- **Both compositions have the same exchanged witnesses.**  For subdivisions of either block, the
pairs `(N, N')` — supplied order through `N`, exchanged order through `N'`, between the same `X`, `Y`,
`Z`, `U` — are the same for the recut blocks as for the original ones, and are exactly the pairs with
the original history joined through `N` and a shared-first route at `Y`, `Z` through `N'`.  This is an
equality of the sets of witnesses.  It does not identify an intermediate chosen from one existential
statement with one chosen from another. -/
theorem exchange_recut_same_witnesses (hr₁ : Refines a J₁' J₁) (hr₂ : Refines b J₂' J₂) :
    (Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
        X Y N N' Z U ↔
      Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
        X Y N N' Z U) ∧
    (Exchanged M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
        X Y N N' Z U ↔
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U ∧
        M.SharedFirst o j Y Z N') :=
  ⟨exchanged_recut_iff hr₁ hr₂, (exchanged_recut_iff hr₁ hr₂).trans exchanged_iff_routes⟩

/-- **An exchange exists after recutting iff it exists before**, iff Dynamics03's two premises hold at
the actual junction presents. -/
theorem exchanged_recut_exists_iff (hE : M.EditLaw E) (hr₁ : Refines a J₁' J₁)
    (hr₂ : Refines b J₂' J₂)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U) :
    ((∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
          X Y N' Z U) ↔
        ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
          X Y N' Z U) ∧
      ((∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
          X Y N' Z U) ↔
        (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1) ∧
          E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1))) := by
  have e : (∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
        X Y N' Z U) ↔
      ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
        X Y N' Z U :=
    ⟨fun ⟨n, hn⟩ => ⟨n, (ev2Join_recut hr₁ hr₂).1 hn⟩,
      fun ⟨n, hn⟩ => ⟨n, (ev2Join_recut hr₁ hr₂).2 hn⟩⟩
  exact ⟨e, e.trans (exchanged_join_exists_iff hE h)⟩

/-- **The alternate intermediate is the same whichever composition produced it, under determinate
passive formation.**  Two shared-first histories between the same junction presents — for any blocks,
in particular the original and a recut — pass through the same intermediate.  Determinacy is an added
premise: without it two distinct formed completions give two distinct alternate intermediates
(`exchanged_mid_two_completions`).  No non-determinate MODEL is exhibited in this candidate. -/
theorem exchanged_mid_unique (hdet : M.W.F.Det M.W.D₂.Φ) {L₁ L₂ : SegWord (K₁ × K₂)}
    {X' U' N'' : V₁ × V₂}
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N' Z U)
    (h' : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a L₁ b (MOp.shared o) (MOp.pass j) L₂
      X' Y N'' Z U') : N'' = N' :=
  Mixed.SharedFirst.mid_unique hdet h.sharedFirst h'.sharedFirst

/-- **Two distinct completions give two alternate intermediates.**  Two DISTINCT formed passive
presents with the original bearer at the newly supplied reference give two distinct shared-first
histories between the same `X`, `Y`, `Z`, `U`.  Failure of determinacy alone does not supply such a pair
at a given junction; where it exists the alternate intermediate is not unique.  (Adapted from the
separated review, probe P02.) -/
theorem exchanged_mid_two_completions (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    {n₂ n₂' : V₂} (hn : M.W.D₂.Φ n₂) (hn' : M.W.D₂.Φ n₂')
    (hb : M.W.F.bearer n₂ = M.W.F.bearer Y.2) (hb' : M.W.F.bearer n₂' = M.W.F.bearer Y.2)
    (hr : M.W.F.ref n₂ = M.W.sup Z.1) (hr' : M.W.F.ref n₂' = M.W.sup Z.1)
    (hg : E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1)) (hne : n₂ ≠ n₂') :
    ∃ N₁ N₂, N₁ ≠ N₂ ∧
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N₁ Z U ∧
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂ X Y N₂ Z U :=
  ⟨(Z.1, n₂), (Z.1, n₂'), fun e => hne (congrArg Prod.snd e),
    exchange_join_at_sharedFirst hE h hn hb hr hg, exchange_join_at_sharedFirst hE h hn' hb' hr' hg⟩

/-- Likewise the edit-first intermediate is fixed by the junction presents under determinate passive
formation. -/
theorem fixed_mid_unique (hE : M.EditLaw E) (hdet : M.W.F.Det M.W.D₂.Φ) {L₁ L₂ : SegWord (K₁ × K₂)}
    {X' U' N'' : V₁ × V₂}
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (h' : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a L₁ b (MOp.pass j) (MOp.shared o) L₂
      X' Y N'' Z U') : N'' = N :=
  Mixed.IdleFirst.mid_unique hE hdet h.idleFirst h'.idleFirst

/-! ### In terms of the four component presentations -/

section Components

variable {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}

/-- **The pair of orders on the derived blocks, in component terms.**  Both orders are joined, through
`N` and `N'`, exactly when the four original component presentations hold with both connector premises
and a connected start, and the two routes exist between the actual junction presents. -/
theorem exchanged_parts_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    Exchanged M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
        (MOp.shared o) (cPair (common v₁ v₂)) X Y N N' Z U ↔
      Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ M.IdleFirst o j Y Z N ∧ M.SharedFirst o j Y Z N' := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨((idleFirst_join_iff F).1 h₁).1, ((idleFirst_join_iff F).1 h₁).2,
      ((sharedFirst_join_iff F).1 h₂).2⟩
  · rintro ⟨P, hI, hS⟩
    exact ⟨(idleFirst_join_iff F).2 ⟨P, hI⟩, (sharedFirst_join_iff F).2 ⟨P, hS⟩⟩

/-- **Recutting the component presentations commutes with the exchange.**  Subdivide any of the four
component words and derive the common cells again: the pairs `(N, N')` of the two orders between the
same `X`, `Y`, `Z`, `U` are the same on the newly derived cells as on the originally derived ones. -/
theorem exchanged_component_recut_iff {w₁' : SegWord K₁} {w₂' : SegWord K₂} {v₁' : SegWord K₁}
    {v₂' : SegWord K₂} (F : Frame a b w₁ w₂ v₁ v₂) (F' : Frame a b w₁' w₂' v₁' v₂')
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) (s₁ : Refines b v₁' v₁) (s₂ : Refines b v₂' v₂) :
    Exchanged M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁' w₂')) b (MOp.pass j)
        (MOp.shared o) (cPair (common v₁' v₂')) X Y N N' Z U ↔
      Exchanged M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
        (MOp.shared o) (cPair (common v₁ v₂)) X Y N N' Z U :=
  ⟨fun h => ⟨(component_recut2_iff F F' r₁ r₂ s₁ s₂).1 h.1,
      (component_recut2_iff F F' r₁ r₂ s₁ s₂).1 h.2⟩,
    fun h => ⟨(component_recut2_iff F F' r₁ r₂ s₁ s₂).2 h.1,
      (component_recut2_iff F F' r₁ r₂ s₁ s₂).2 h.2⟩⟩

end Components

/-! ## A blocked order -/

/-- **Blocked by formation, for every pair of blocks.**  If the passive law has no completion of the
ORIGINAL bearer at the reference supplied at `Z`, no shared-first joined history passes through the
junction presents `Y`, `Z`, whatever the two blocks, the outer presents and the intermediate. -/
theorem sharedFirst_join_blocked (hE : M.EditLaw E)
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1)) {L₁ L₂ : SegWord (K₁ × K₂)}
    {X' U' : V₁ × V₂} :
    ¬ ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a L₁ b (MOp.shared o) (MOp.pass j) L₂
      X' Y N' Z U' :=
  fun ⟨n, hn⟩ => Mixed.sharedFirst_blocked hE hns ⟨n, hn.sharedFirst⟩

/-- **Blocked by the edit's guard** at the newly supplied reference, for every pair of blocks. -/
theorem sharedFirst_join_blocked_guard (hE : M.EditLaw E)
    (hng : ¬ E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1)) {L₁ L₂ : SegWord (K₁ × K₂)}
    {X' U' : V₁ × V₂} :
    ¬ ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a L₁ b (MOp.shared o) (MOp.pass j) L₂
      X' Y N' Z U' :=
  fun ⟨n, hn⟩ => Mixed.sharedFirst_blocked_guard hE hng ⟨n, hn.sharedFirst⟩

/-- **No shared-first history leaves the junction present at all**, to any post-event present: if the
passive law is unsolvable at the bearer of `Y` for the value supplied after every local step of the
initiating part's operation, the shared operation has no event from `Y`. -/
theorem no_sharedFirst_join_from
    (hno : ∀ y₁, M.W.Op o Y.1 y₁ → ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup y₁))
    {L₁ L₂ : SegWord (K₁ × K₂)} {X' U' : V₁ × V₂} :
    ¬ ∃ N' Z', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a L₁ b (MOp.shared o) (MOp.pass j) L₂
      X' Y N' Z' U' :=
  fun ⟨n, z, hn⟩ => Mixed.no_sharedFirst_of_blocked (j := j) hno ⟨n, z, hn.sharedFirst⟩

/-- **Recutting cannot enable the blocked order.**  The instance of `sharedFirst_join_blocked` for the
subdivisions of two given blocks.  The two `Refines` hypotheses are not used: the obstruction holds for
ALL blocks, so the cut is irrelevant to it.  The name records the question asked, not a dependence on
recutting. -/
theorem recut_cannot_enable (hE : M.EditLaw E)
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1)) :
    ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' J₁ → Refines b J₂' J₂ →
      ¬ ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
        X Y N' Z U :=
  fun _ _ => sharedFirst_join_blocked hE hns

/-- **Order sensitivity of an assembled history.**  A joined history with the edit first whose original
bearer has no completion at the newly supplied reference: it survives every recut through the same five
presents; no recut has a shared-first counterpart through the same junction presents; and the EDITED
bearer is solvable at the new reference — the edit is what enabled the shared operation. -/
theorem order_sensitive_join (hE : M.EditLaw E)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂ X Y N Z U)
    (hns : ¬ M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y.2) (M.W.sup Z.1)) :
    (∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' J₁ → Refines b J₂' J₂ →
        Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
          X Y N Z U) ∧
      (∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' J₁ → Refines b J₂' J₂ →
        ¬ ∃ N', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
          X Y N' Z U) ∧
      M.W.F.Solv M.W.D₂.Φ (E.upd j (M.W.F.bearer Y.2)) (M.W.sup Z.1) :=
  ⟨fun hr₁ hr₂ => (ev2Join_recut hr₁ hr₂).2 h, fun hr₁ hr₂ => recut_cannot_enable hE hns hr₁ hr₂,
    h.idleFirst.enables hE⟩

end

end ASIMath.Dynamics.TwoEvent
