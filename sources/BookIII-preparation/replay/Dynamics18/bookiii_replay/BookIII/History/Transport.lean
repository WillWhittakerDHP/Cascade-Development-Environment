import BookIII.History.Cuts
import BookIII.Furnace.Orders

/-!
# BookIII.History.Transport — restarting a continuation at a present with the same key (sketch S3)

The first draft's `TransportData` is a hypothesis shape: a continuation history can be restarted at any formed
present with the same key, keeping its timed operations and its end key.

* **S3** `transport_data`: under it, a prefix reaching `w'` and a continuation from `w` with `k w = k w'` join
  into a history with the concatenated log and the continuation's end key.  The proof constructs only the
  concatenation: the hypothesis already returns the transported continuation, as data.  The joined history
  keeps the ACTUAL prefix (`h₁.append h₂'`), and its end need not be the original end.
* When the hypothesis holds.  `transportData_of_injOn`: for a key injective on formed presents (nothing to
  transport).  `transportData_of_symmetry`: when presents with equal keys are related by a symmetry of the
  dynamics that fixes the key (`mapAlong`).  `transportData_necessary`: it forces presents with equal keys to
  admit the same logs.
* **The furnace.**  `transportData_fur_iff`: for the declared furnace, the hypothesis holds exactly when the
  key is injective on formed presents — distinct formed presents differ in which single operation is enabled
  (`enabled_injOn_formed`, a kernel check of 4096 pairs).  So for this actual system S3 never applies to a key
  that forgets anything.  `transportData_noBlower`: it does apply, non-trivially, once the two blower
  operations are removed from the typed steps and the key forgets the blower.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v w z

section Transport
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **Data-level right transport at a key** (the first draft's hypothesis shape, verbatim): a continuation
history restarts at any formed present with the same key, with the same timed operations and the same end
key. -/
def TransportData (D : Dyn T V) (Ev : O → V → V → Prop) (k : V → K) : Prop :=
  ∀ (t c : T) (w w' z : V), D.Φ w' → k w = k w' → ∀ h₂ : Hist D Ev t c w z,
    ∃ (z' : V) (h₂' : Hist D Ev t c w' z'), k z' = k z ∧ h₂'.ops = h₂.ops

/-- **S3.**  Under data-level transport, a reached prefix and a continuation from a present with the same key
join into one history: the actual prefix followed by the transported continuation, with the concatenated log
and the continuation's end key.  No premise on the typed steps is needed. -/
theorem transport_data (k : V → K) (hT : TransportData D Ev k) {a t c : T} {x w w' z : V}
    (h₁ : Hist D Ev a t x w') (h₂ : Hist D Ev t c w z) (hk : k w = k w') :
    ∃ (z' : V) (h₂' : Hist D Ev t c w' z'), k z' = k z ∧ (h₁.append h₂').ops = h₁.ops ++ h₂.ops := by
  obtain ⟨z', h₂', hz, hops⟩ := hT t c w w' z (stop_formed h₁) hk h₂
  exact ⟨z', h₂', hz, by rw [append_ops, hops]⟩

/-- The first draft's statement of S3 (`S3_transport_data`), verbatim. -/
theorem S3_transport_data (k : V → K) (hT : TransportData D Ev k)
    (hΦ : ∀ o x z, Ev o x z → D.Φ x ∧ D.Φ z) {a t c : T} {x w w' z : V}
    (h₁ : Hist D Ev a t x w') (h₂ : Hist D Ev t c w z) (hk : k w = k w') :
    ∃ (z' : V) (h : Hist D Ev a c x z'), k z' = k z ∧ h.ops = h₁.ops ++ h₂.ops := by
  obtain ⟨z', h₂', hz, hops⟩ := transport_data k hT h₁ h₂ hk
  exact ⟨z', h₁.append h₂', hz, hops⟩

/-- A key injective on formed presents transports trivially: the continuation is already at the reached
present. -/
theorem transportData_of_injOn (hΦ : ∀ o x z, Ev o x z → D.Φ x) (k : V → K)
    (hinj : ∀ w w', D.Φ w → D.Φ w' → k w = k w' → w = w') : TransportData D Ev k := by
  intro t c w w' z hw' hk h₂
  have e := hinj w w' (Hist.start_formed hΦ h₂) hw' hk
  subst e
  exact ⟨z, h₂, rfl, rfl⟩

/-- **Transport along a symmetry.**  A map of presents that carries admissible segments to admissible segments,
typed steps to typed steps of the same operation and formed presents to formed presents carries a history to a
history with the same span. -/
def mapAlong (f : V → V) (hΦ : ∀ x, D.Φ x → D.Φ (f x))
    (hseg : ∀ (a b : T) (p : T → V), D.L.Adm a b p → D.L.Adm a b (fun t => f (p t)))
    (hev : ∀ (o : O) (x z : V), Ev o x z → Ev o (f x) (f z)) :
    {a c : T} → {x y : V} → Hist D Ev a c x y → Hist D Ev a c (f x) (f y)
  | _, _, _, _, Hist.done a x hx => Hist.done a (f x) (hΦ x hx)
  | _, _, _, _, Hist.seg p hab hp hx rest =>
    Hist.seg (fun t => f (p t)) hab (hseg _ _ _ hp) (congrArg f hx) (mapAlong f hΦ hseg hev rest)
  | _, _, _, _, Hist.evt o hE rest => Hist.evt o (hev _ _ _ hE) (mapAlong f hΦ hseg hev rest)

theorem mapAlong_ops (f : V → V) (hΦ : ∀ x, D.Φ x → D.Φ (f x))
    (hseg : ∀ (a b : T) (p : T → V), D.L.Adm a b p → D.L.Adm a b (fun t => f (p t)))
    (hev : ∀ (o : O) (x z : V), Ev o x z → Ev o (f x) (f z)) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (mapAlong f hΦ hseg hev h).ops = h.ops
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => mapAlong_ops f hΦ hseg hev rest
  | _, _, _, _, Hist.evt _ _ rest => congrArg _ (mapAlong_ops f hΦ hseg hev rest)

/-- **Transport from symmetries.**  If any two formed presents with one key are related by a symmetry of the
dynamics that fixes the key, data-level transport holds at that key. -/
theorem transportData_of_symmetry (hΦ₀ : ∀ o x z, Ev o x z → D.Φ x) (k : V → K)
    (hsym : ∀ w w', D.Φ w → D.Φ w' → k w = k w' → ∃ f : V → V, f w = w' ∧ (∀ x, k (f x) = k x) ∧
      (∀ x, D.Φ x → D.Φ (f x)) ∧ (∀ (a b : T) (p : T → V), D.L.Adm a b p → D.L.Adm a b (fun t => f (p t))) ∧
        ∀ (o : O) (x z : V), Ev o x z → Ev o (f x) (f z)) : TransportData D Ev k := by
  intro t c w w' z hw' hk h₂
  obtain ⟨f, hfw, hfk, hΦ, hseg, hev⟩ := hsym w w' (Hist.start_formed hΦ₀ h₂) hw' hk
  subst hfw
  exact ⟨f z, mapAlong f hΦ hseg hev h₂, hfk z, mapAlong_ops f hΦ hseg hev h₂⟩

/-- **A necessary condition.**  Data-level transport forces formed presents with one key to admit the same
logs over every span. -/
theorem transportData_necessary (k : V → K) (hT : TransportData D Ev k) {t c : T} {w w' z : V} (hw' : D.Φ w')
    (hk : k w = k w') (h₂ : Hist D Ev t c w z) : ∃ (z' : V) (h₂' : Hist D Ev t c w' z'), h₂'.ops = h₂.ops := by
  obtain ⟨z', h₂', -, hops⟩ := hT t c w w' z hw' hk h₂
  exact ⟨z', h₂', hops⟩

end Transport

/-! ## The furnace -/

namespace Furnace

open ASIInterp.Dynamics.Furnace

/-- Seven operations whose guards, between them, read every field of a formed present. -/
def probeOps : List Op := [Op.callOff, Op.blowerOff, Op.attempt, Op.ignite, Op.shutdown, Op.reach, Op.fall]

/-- Which of the probe operations are enabled at a present. -/
def enabled (x : Pres) : List Bool := probeOps.map fun o => decide (Pre o x)

/-- **Distinct formed presents differ in which operations are enabled.**  (Kernel check over the 4096 pairs.) -/
theorem enabled_injOn_formed (w w' : Pres) : Formed w → Formed w' → enabled w = enabled w' → w = w' := by
  obtain ⟨c, k, b, bl, h⟩ := w
  obtain ⟨c', k', b', bl', h'⟩ := w'
  cases c <;> cases k <;> cases b <;> cases bl <;> cases h <;> cases c' <;> cases k' <;> cases b' <;>
    cases bl' <;> cases h' <;> decide

/-- So two distinct formed presents are told apart by one operation enabled at exactly one of them. -/
theorem exists_distinguishing_op {w w' : Pres} (hw : Formed w) (hw' : Formed w') (hne : w ≠ w') :
    ∃ o, (Pre o w ∧ ¬ Pre o w') ∨ (Pre o w' ∧ ¬ Pre o w) := by
  by_contra hno
  refine hne (enabled_injOn_formed w w' hw hw' ?_)
  refine List.map_congr_left fun o _ => ?_
  have : Pre o w ↔ Pre o w' := by
    constructor
    · intro h; by_contra h'; exact hno ⟨o, Or.inl ⟨h, h'⟩⟩
    · intro h; by_contra h'; exact hno ⟨o, Or.inr ⟨h, h'⟩⟩
  exact decide_eq_decide.2 this

/-- A single typed step, as a history of zero span. -/
def oneStep (t : ℝ) {o : Op} {w : Pres} (hw : Formed w) (hp : Pre o w) : Hist fur Ev t t w (post o w) :=
  Hist.evt o ⟨hw, hp, rfl⟩ (Hist.done t (post o w) (post_formed hw hp))

/-- An operation not enabled at `w'` starts no history from `w'` whose log is that one entry. -/
theorem no_hist_of_not_pre {t c : ℝ} {o : Op} {w' z' : Pres} (hp : ¬ Pre o w') (h : Hist fur Ev t c w' z')
    (hops : h.ops = [(t, o)]) : False := by
  have hc := stepChain_ops fur_segmentsConstant h
  rw [hops] at hc
  obtain ⟨_, ⟨-, hp', -⟩, -⟩ := hc
  exact hp hp'

/-- **For the furnace, data-level transport holds exactly for keys injective on formed presents.**  A key
that identifies two distinct formed presents identifies two presents with different enabled operations, and
the one-step continuation of that operation cannot be restarted. -/
theorem transportData_fur_iff {K : Type} (k : Pres → K) :
    TransportData fur Ev k ↔ ∀ w w', Formed w → Formed w' → k w = k w' → w = w' := by
  constructor
  · intro hT w w' hw hw' hk
    by_contra hne
    obtain ⟨o, ⟨hp, hp'⟩ | ⟨hp', hp⟩⟩ := exists_distinguishing_op hw hw' hne
    · obtain ⟨z', h₂', -, hops⟩ := hT 0 0 w w' _ hw' hk (oneStep 0 hw hp)
      exact no_hist_of_not_pre hp' h₂' hops
    · obtain ⟨z', h₂', -, hops⟩ := hT 0 0 w' w _ hw hk.symm (oneStep 0 hw' hp')
      exact no_hist_of_not_pre hp h₂' hops
  · exact transportData_of_injOn (D := fur) (fun o x z h => h.1) k

/-- The burner key (the monitor's channel) is not injective on formed presents, so the furnace has no
data-level transport at it: a continuation recorded from "idle, call on" cannot be restarted at "lockout". -/
theorem not_transportData_burner : ¬ TransportData fur Ev (fun x : Pres => x.burner) := fun hT =>
  absurd ((transportData_fur_iff _).1 hT s0 sL s0_formed sL_formed rfl) (by decide)

/-! ### A non-trivial instance: the furnace without its blower operations -/

/-- The typed steps other than the two blower operations. -/
def EvNoBlower (o : Op) (x y : Pres) : Prop := Ev o x y ∧ o ≠ Op.blowerOn ∧ o ≠ Op.blowerOff

/-- The key that forgets the blower. -/
def noBlowerKey (x : Pres) : Bool × Ctrl × Bool × Bool := (x.call, x.ctrl, x.burner, x.hot)

/-- **Transport holds non-trivially when a coordinate is inert.**  With the blower operations removed, setting
the blower is a symmetry of the furnace fixing the key that forgets it, and every continuation restarts at the
present with the other blower state. -/
theorem transportData_noBlower : TransportData fur EvNoBlower noBlowerKey := by
  refine transportData_of_symmetry (D := fur) (fun o x z h => h.1.1) noBlowerKey fun w w' _ _ hk => ?_
  refine ⟨fun x => { x with blower := w'.blower }, ?_, fun _ => rfl, fun x hx => blower_not_read _ hx, ?_, ?_⟩
  · obtain ⟨c, k, b, bl, h⟩ := w
    obtain ⟨c', k', b', bl', h'⟩ := w'
    simp only [noBlowerKey, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
    rfl
  · intro a b p hp
    exact ⟨fun t h1 h2 => blower_not_read _ (hp.1 t h1 h2),
      fun t h1 h2 => congrArg (fun x : Pres => { x with blower := w'.blower }) (hp.2 t h1 h2)⟩
  · intro o x z hE
    exact ⟨ev_blower_indep _ hE.1 hE.2.1 hE.2.2, hE.2⟩

/-- ... and that key is not injective on formed presents, so this is not the trivial case. -/
theorem noBlowerKey_not_injOn :
    ∃ w w', Formed w ∧ Formed w' ∧ noBlowerKey w = noBlowerKey w' ∧ w ≠ w' :=
  ⟨s0, { s0 with blower := false }, s0_formed, by decide, rfl, by decide⟩

end Furnace

end Cascade.History
