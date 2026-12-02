import ASIDyn.Dynamics13.Math.Inquiry
import ASIDyn.Dynamics07.Math.Record

/-!
# ASIDyn.Dynamics13.Math.History — cases that are actual histories of a `Dyn`

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 construction.  Generic over the time order, the presents, the retained key and the operation type.

## Three kinds of history case, by what they retain

* **Endpoint cases.**  `endpointModel D a c : Model (V × V)`: a case is a pair `(start, stop)` and is admissible when
  `Run D a c start stop`.  `Run` is a proposition, so the case retains the two endpoint presents and the bare
  existence of a run between them.  It retains no intermediate present, no segment profile and no event.  A
  question about the interior or about events cannot be asked of an endpoint case; it has to be asked of a richer
  case and connected to the endpoint case by an explicit map (`HistCase.endpoints`, with `endpoints_adm` and
  `endpoints_covered` for the two directions).
* **Segment cases.**  `SegCase L a b`: one behaviour `path : T → V` admissible for the interval law `L` on `[a, b]`.
  The whole profile is retained.  Only the values on `[a, b]` are constrained; a question should read only those.
* **Labelled history cases.**  `HistCase D Ev a c`: a start, a stop and a `Hist D Ev a c start stop`, which is a
  chain of actual segments `p : T → V` and actual typed steps `Ev o x z`, joined through shared presents.  Every
  junction present, every profile, every operation with its position is retained.  `Hist` lives in `Type`, so this
  is data, unlike `Run` and `OpRealizes`.

## Correspondence with the inherited mathematics

* `Hist.word π` is the retained labelled word (`OpPiece`s at the key `π`); `Hist.realizes` is the inherited
  `OpRealizes` for it and `Hist.chain` its `KChain`; `Hist.run` is the inherited `opRealizes_run`.
* `hist_of_run`: when the labels cover the events, every `Run` has some labelled history.  `hist_of_realizes`: every
  time-chained `OpRealizes` has a labelled history with the same timed operations.
* `Hist.mem_attain`: the retained word and end key of an actual history from `x` belong to Dynamics07's
  `attain … x`.  `histFutures_subset_attain` is the set form (a projection, sound in this direction, at every key).
  At the full key `id` the two sets are equal for every class `W` (`histFutures_eq_attain_id`, through
  `hist_of_realizes_id`: the supplied profile is itself an admissible segment, by `ILaw.ext`).  At a general key
  the inclusion can be strict: a member of `attain` carries supplied profiles that agree with a realized `π ∘ p`
  only on their intervals, and off its interval a supplied profile may take a value that is not a value of the
  key.  So equality at a general key needs the off-interval values of the supplied profiles to lie in the range of
  the key (or words compared only on their intervals); this file does not prove a general-key equality.
  `attain_has_hist` is what holds at every key: a member of `attain` comes from an actual history with the same
  timed operations and end key.
* `segFit_id`, `opFitAt_id`, `classFit_id`, `attain_eq_answer_id`: at the full key `id` the fitting premises of
  Dynamics07's `attain_eq_answer` (`SegFit`, `ClassFit`) hold in every dynamics, because nothing is discarded.
  Event inclusion and a formed start remain hypotheses.  This is the degenerate end of Dynamics07's theorem; an
  application at a key that discards something is in `Interp/Guard.lean`.

## Attainable set against actual history

`attain … x` is a set of futures available from a start.  A question about the actual history on a record fiber is
a different object.  On the family of actual histories from one start every function of the start is constant
(`startFunction_conflates`), and the attainable set is such a function (`attain_constant_on_start`).  So wherever a
question about the actual history is mixed on that family, the pair of witnesses is a `Conflates` pair for the
record "attainable set of the start" (`attain_conflates`).  The statement is conditional on a mixed finding and
uses nothing about attainable sets beyond their being a function of the start.

## Observations on a history

`HistCase.startProbe`, `HistCase.stopProbe` (readings of the two endpoint presents, stamped with their times);
`HistCase.throughout`, `HistCase.sometime`, `HistCase.sample` (conditions on the presents visited in a span or at an
instant; at an event instant several presents are visited and a sample is compatible with any of them);
`HistCase.never` (no operation satisfying a predicate occurred), `HistCase.log` (a complete log of timed operations), `HistCase.logged` (a partial log: the recorded operations
occurred; silence is not evidence), `HistCase.logVia` (a complete log read through a coarser map).
`determinedTrue_of_log`, `determinedFalse_of_log`: a complete log settles every question about occurrence of an
operation.  `occurs_of_logged`: a partial log settles a positive one only.
Two cautions on time.  `HistCase.throughout s t P` reads only presents visited in `[s, t] ∩ [a, c]`: it holds of
every case when `¬ s ≤ t`.  `HistCase.sample τ` holds of no case when `τ` is outside `[a, c]`.  And at an event
instant the start probe reads the first present at the start time, the stop probe the last present at the stop
time, and a sample any present visited there; so a start reading and a sample at the same instant can report
different values (`Interp/Basin.lean`, `two_levels_at_zero`).  `sample`, `throughout`, `log` are bare observations:
they read time in the mathematics and carry no subject label; a `Probe` carries subject and stamp as labels and
its quantity must be a function of the case.
`Hist.visits_inv_or_occurs`, `Hist.maintains` (maintenance along an actual history, the history form of the
inherited `Run.maintains`), `HistCase.occurs_of_visit` (a visited present outside an invariant detects an
operation), `Hist.visits_exists`, `Hist.visits_formed`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge

universe u v w z s x r

/-! ## Endpoint cases -/

section Endpoints
variable {T : Type u} {V : Type v} [LE T]

/-- **The endpoint model**: pairs `(start, stop)` joined by a run over `[a, c]`.  Only the endpoints are retained. -/
def endpointModel (D : Dyn T V) (a c : T) : Model (V × V) := ⟨fun e => Run D a c e.1 e.2⟩

theorem endpointModel_adm {D : Dyn T V} {a c : T} {e : V × V} :
    (endpointModel D a c).Adm e ↔ Run D a c e.1 e.2 := Iff.rfl

end Endpoints

/-! ## Segment cases -/

section Segments
variable {T : Type u} {V : Type v} [LE T]

/-- **A segment case**: one behaviour admissible for `L` on `[a, b]`, with its whole profile. -/
structure SegCase (L : ILaw T V) (a b : T) where
  path : T → V
  adm : L.Adm a b path

/-- The model of all segment cases of `L` on `[a, b]`. -/
def segModel (L : ILaw T V) (a b : T) : Model (SegCase L a b) := ⟨fun _ => True⟩

/-- **A reading at an instant of the span.**  The two proofs keep the stamp inside `[a, b]`. -/
def SegCase.probeAt {L : ILaw T V} {a b : T} {S : Type s} {X : Type x} {R : Type r} (subject : S) (t : T)
    (_ht : a ≤ t) (_ht' : t ≤ b) (ch : V → X) (res : X → R) : Probe (SegCase L a b) S T X R :=
  ⟨subject, Stamp.at t, fun c => ch (c.path t), res⟩

/-- A segment case of a dynamics is a run between its endpoint presents. -/
theorem SegCase.run {D : Dyn T V} {a b : T} (hab : a ≤ b) (c : SegCase D.L a b) :
    Run D a b (c.path a) (c.path b) :=
  Run.seg hab c.adm

/-- The endpoint pair of a segment case. -/
def SegCase.endpoints {L : ILaw T V} {a b : T} (c : SegCase L a b) : V × V := (c.path a, c.path b)

theorem SegCase.endpoints_adm {D : Dyn T V} {a b : T} (hab : a ≤ b) (c : SegCase D.L a b) :
    (endpointModel D a b).Adm c.endpoints :=
  c.run hab

end Segments

/-! ## Labelled histories as data -/

section Histories
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-- **An actual labelled history** of `D` from `x` at time `a` to `y` at time `c`: actual segments and actual
typed steps, consecutive pieces sharing one present.  `done` is the empty history at a formed present. -/
inductive Hist (D : Dyn T V) (Ev : O → V → V → Prop) : T → T → V → V → Type (max u v z)
  | done (a : T) (x : V) (hx : D.Φ x) : Hist D Ev a a x x
  | seg {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
      (rest : Hist D Ev b c (p b) y) : Hist D Ev a c x y
  | evt {a c : T} {x z y : V} (o : O) (h : Ev o x z) (rest : Hist D Ev a c z y) : Hist D Ev a c x y

variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

/-- **The retained labelled word** at the key `π`: segment profiles `π ∘ p`, event stamps, operations, readouts.
A segment contributes `π ∘ p` on all of `T`.  Its values off the segment's interval are those of the chosen `p` and
are not canonical: two histories with the same visited presents can have different words.  The observations and
questions of this file read `Visits`, `ops` and endpoints, none of which depends on those values. -/
def word (π : V → K) : {a c : T} → {x y : V} → Hist D Ev a c x y → List (OpPiece T K O)
  | _, _, _, _, done _ _ _ => []
  | a, _, _, _, seg (b := b) p _ _ _ rest => OpPiece.seg a b (fun t => π (p t)) :: word π rest
  | a, _, x, _, evt (z := z) o _ rest => OpPiece.evt a o (π x) (π z) :: word π rest

/-- **The timed operations**, in order. -/
def ops : {a c : T} → {x y : V} → Hist D Ev a c x y → List (T × O)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => ops rest
  | a, _, _, _, evt o _ rest => (a, o) :: ops rest

/-- **The presents the history visits, with their times**: every instant of every segment, and both presents of
every step.  At an event instant more than one present is visited. -/
def Visits : {a c : T} → {x y : V} → Hist D Ev a c x y → T → V → Prop
  | _, _, _, _, done a x _, t, v => t = a ∧ v = x
  | a, _, _, _, seg (b := b) p _ _ _ rest, t, v => (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ Visits rest t v
  | a, _, x, _, evt _ _ rest, t, v => (t = a ∧ v = x) ∨ Visits rest t v

/-- **The typed steps with their actual junction presents**: at time `t` the operation `o` took `u` to `w`. -/
def Steps : {a c : T} → {x y : V} → Hist D Ev a c x y → T → O → V → V → Prop
  | _, _, _, _, done _ _ _, _, _, _, _ => False
  | _, _, _, _, seg _ _ _ _ rest, t, o, u, w => Steps rest t o u w
  | a, _, x, _, evt (z := z) o' _ rest, t, o, u, w =>
      (t = a ∧ o = o' ∧ u = x ∧ w = z) ∨ Steps rest t o u w

/-- Concatenation through the shared present. -/
def append : {a b c : T} → {x y z : V} → Hist D Ev a b x y → Hist D Ev b c y z → Hist D Ev a c x z
  | _, _, _, _, _, _, done _ _ _, h₂ => h₂
  | _, _, _, _, _, _, seg p hab hp hx rest, h₂ => seg p hab hp hx (append rest h₂)
  | _, _, _, _, _, _, evt o h rest, h₂ => evt o h (append rest h₂)

/-- The start of a history is formed. -/
theorem start_formed (hΦ : ∀ o x y, Ev o x y → D.Φ x) : ∀ {a c : T} {x y : V}, Hist D Ev a c x y → D.Φ x
  | _, _, _, _, done _ _ hx => hx
  | _, _, _, _, seg _ hab hp hx _ => hx ▸ D.formed hp _ (tle_refl _) hab
  | _, _, _, _, evt o h _ => hΦ o _ _ h

/-- A history goes forward in time. -/
theorem le : ∀ {a c : T} {x y : V}, Hist D Ev a c x y → a ≤ c
  | _, _, _, _, done _ _ _ => tle_refl _
  | _, _, _, _, seg _ hab _ _ rest => tle_trans hab (le rest)
  | _, _, _, _, evt _ _ rest => le rest

/-- **The history realizes its retained word** (inherited `OpRealizes`), through its own presents. -/
theorem realizes (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), OpRealizes D Ev π (h.word π) x y
  | _, _, _, _, done _ _ hx => ⟨rfl, hx⟩
  | _, _, _, _, seg p hab hp hx rest => ⟨p, hab, hp, hx, fun _ _ _ => rfl, realizes π rest⟩
  | _, _, _, _, evt _ h rest => ⟨_, h, rfl, rfl, realizes π rest⟩

/-- **The retained word is chained in time** from `a` to `c` (inherited `KChain`). -/
theorem chain (π : V → K) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), KChain a ((h.word π).map OpPiece.forget) c
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => ⟨rfl, chain π rest⟩
  | _, _, _, _, evt _ _ rest => ⟨rfl, chain π rest⟩

/-- The timed operations are those of the retained word (inherited `opsOf`), at every key. -/
theorem opsOf_word (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), opsOf (h.word π) = h.ops
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => opsOf_word π rest
  | _, _, _, _, evt _ _ rest => congrArg _ (opsOf_word π rest)

/-- **An actual history is a run** between its endpoints (inherited `opRealizes_run`), when every typed step is an
event of `D`. -/
theorem run (hEv : ∀ o x y, Ev o x y → D.E x y) {a c : T} {x y : V} (h : Hist D Ev a c x y) : Run D a c x y :=
  opRealizes_run (π := (id : V → V)) hEv (h.word id) a c x y (h.chain id) (h.realizes id)

/-- A recorded step is a step of its operation between its two presents. -/
theorem steps_ev : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {o : O} {u w : V},
    h.Steps t o u w → Ev o u w
  | _, _, _, _, done _ _ _, _, _, _, _, hs => hs.elim
  | _, _, _, _, seg _ _ _ _ rest, _, _, _, _, hs => steps_ev rest hs
  | _, _, _, _, evt _ h rest, _, _, _, _, hs => by
    rcases hs with ⟨-, rfl, rfl, rfl⟩ | hs
    · exact h
    · exact steps_ev rest hs

/-- A step occurs exactly when its timed operation is in the list of operations. -/
theorem mem_ops_iff : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {o : O},
    (t, o) ∈ h.ops ↔ ∃ u w, h.Steps t o u w
  | _, _, _, _, done _ _ _, _, _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, h⟩ => h.elim⟩
  | _, _, _, _, seg _ _ _ _ rest, _, _ => mem_ops_iff rest
  | _, _, _, _, evt _ _ rest, t, o => by
    constructor
    · intro h
      rcases List.mem_cons.1 h with e | h
      · cases e
        exact ⟨_, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · obtain ⟨u, w, hs⟩ := (mem_ops_iff rest).1 h
        exact ⟨u, w, Or.inr hs⟩
    · rintro ⟨u, w, ⟨rfl, rfl, -, -⟩ | hs⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((mem_ops_iff rest).2 ⟨u, w, hs⟩)

/-! Unfolding lemmas for the recursive readings of a history. -/

theorem visits_done_iff {a : T} {x : V} {hx : D.Φ x} {t : T} {v : V} :
    (done (Ev := Ev) a x hx).Visits t v ↔ t = a ∧ v = x := Iff.rfl

theorem visits_seg_iff {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} {t : T} {v : V} :
    (seg p hab hp hx rest).Visits t v ↔ (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v := Iff.rfl

theorem visits_evt_iff {a c : T} {x z y : V} {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} {t : T} {v : V} :
    (evt o hE rest).Visits t v ↔ (t = a ∧ v = x) ∨ rest.Visits t v := Iff.rfl

theorem steps_seg_iff {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} {t : T} {o : O} {u w : V} :
    (seg p hab hp hx rest).Steps t o u w ↔ rest.Steps t o u w := Iff.rfl

theorem steps_evt_iff {a c : T} {x z y : V} {o' : O} {hE : Ev o' x z} {rest : Hist D Ev a c z y} {t : T} {o : O}
    {u w : V} :
    (evt o' hE rest).Steps t o u w ↔ (t = a ∧ o = o' ∧ u = x ∧ w = z) ∨ rest.Steps t o u w := Iff.rfl

theorem ops_seg {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} : (seg p hab hp hx rest).ops = rest.ops := rfl

theorem ops_evt {a c : T} {x z y : V} {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} :
    (evt o hE rest).ops = (a, o) :: rest.ops := rfl

/-- **Every instant of the span is visited.** -/
theorem visits_exists : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}, a ≤ t → t ≤ c →
    ∃ v, h.Visits t v
  | _, _, _, _, done _ x _, _, h1, h2 => ⟨x, tle_antisymm h2 h1, rfl⟩
  | _, _, _, _, seg (b := b) p _ _ _ rest, t, h1, h2 => by
    rcases tle_total t b with htb | hbt
    · exact ⟨p t, Or.inl ⟨h1, htb, rfl⟩⟩
    · obtain ⟨v, hv⟩ := visits_exists rest hbt h2
      exact ⟨v, Or.inr hv⟩
  | _, _, _, _, evt _ _ rest, _, h1, h2 => by
    obtain ⟨v, hv⟩ := visits_exists rest h1 h2
    exact ⟨v, Or.inr hv⟩

/-- **Every visited present is formed**, when typed steps relate formed presents. -/
theorem visits_formed (hΦ : ∀ o x z, Ev o x z → D.Φ x ∧ D.Φ z) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {v : V}, h.Visits t v → D.Φ v
  | _, _, _, _, done _ _ hx, _, _, hv => hv.2 ▸ hx
  | _, _, _, _, seg _ _ hp _ rest, _, _, hv => by
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact D.formed hp _ h1 h2
    · exact visits_formed hΦ rest hv
  | _, _, _, _, evt o hE rest, _, _, hv => by
    rcases hv with ⟨-, rfl⟩ | hv
    · exact (hΦ o _ _ hE).1
    · exact visits_formed hΦ rest hv

/-- The start present is visited at the start time. -/
theorem visits_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.Visits a x
  | _, _, _, _, done _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, seg _ hab _ hx _ => Or.inl ⟨tle_refl _, hab, hx.symm⟩
  | _, _, _, _, evt _ _ _ => Or.inl ⟨rfl, rfl⟩

/-- The stop present is visited at the stop time. -/
theorem visits_stop : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.Visits c y
  | _, _, _, _, done _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, seg _ _ _ _ rest => Or.inr (visits_stop rest)
  | _, _, _, _, evt _ _ rest => Or.inr (visits_stop rest)

/-- Every visit is within the span. -/
theorem visits_time : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {v : V},
    h.Visits t v → a ≤ t ∧ t ≤ c
  | _, _, _, _, done _ _ _, _, _, hv => hv.1 ▸ ⟨tle_refl _, tle_refl _⟩
  | _, _, _, _, seg _ hab _ _ rest, _, _, hv => by
    rcases hv with ⟨h1, h2, -⟩ | hv
    · exact ⟨h1, tle_trans h2 (le rest)⟩
    · exact ⟨tle_trans hab (visits_time rest hv).1, (visits_time rest hv).2⟩
  | _, _, _, _, evt _ _ rest, _, _, hv => by
    rcases hv with ⟨rfl, -⟩ | hv
    · exact ⟨tle_refl _, le rest⟩
    · exact visits_time rest hv

/-- **Maintenance along an actual history, with a named exception.**  A time-indexed condition `Inv` that every
admissible segment carries from its start to each of its instants, and that every step of an operation outside `P`
preserves, holds at every visited present, unless some operation in `P` occurred.  This is the history form of the
inherited `Run.maintains`: it reaches the interior presents, and it names the operations whose preservation premise
is not assumed. -/
theorem visits_inv_or_occurs {Inv : T → V → Prop} {P : O → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → ∀ t, a ≤ t → t ≤ b → Inv t (p t))
    (hev : ∀ {t : T} {o : O} {x z : V}, Ev o x z → ¬ P o → Inv t x → Inv t z) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), Inv a x →
      (∀ t v, h.Visits t v → Inv t v) ∨ ∃ e, e ∈ h.ops ∧ P e.2
  | _, _, _, _, done _ _ _, h0 => Or.inl fun t v hv => by
    obtain ⟨rfl, rfl⟩ := hv
    exact h0
  | _, _, _, _, seg p hab hp hx rest, h0 => by
    have h0' : Inv _ (p _) := hx ▸ h0
    have hall := hseg hab hp h0'
    rcases visits_inv_or_occurs hseg hev rest (hall _ hab (tle_refl _)) with ih | ih
    · refine Or.inl fun t v hv => ?_
      rcases hv with ⟨h1, h2, rfl⟩ | hv
      · exact hall t h1 h2
      · exact ih t v hv
    · exact Or.inr ih
  | _, _, _, _, evt o hE rest, h0 => by
    by_cases hP : P o
    · exact Or.inr ⟨(_, o), List.mem_cons_self, hP⟩
    · rcases visits_inv_or_occurs hseg hev rest (hev hE hP h0) with ih | ih
      · refine Or.inl fun t v hv => ?_
        rcases hv with ⟨rfl, rfl⟩ | hv
        · exact h0
        · exact ih t v hv
      · obtain ⟨e, he, hPe⟩ := ih
        exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hPe⟩

/-- **Maintenance along an actual history**: when every step preserves the condition, it holds at every visited
present.  The premises are in the shape of the inherited `Run.maintains`, with two differences: the segment premise
is stated at every instant of the segment, and the event premise is over the typed steps `Ev o x z`. -/
theorem maintains {Inv : T → V → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → ∀ t, a ≤ t → t ≤ b → Inv t (p t))
    (hev : ∀ {t : T} {o : O} {x z : V}, Ev o x z → Inv t x → Inv t z)
    {a c : T} {x y : V} (h : Hist D Ev a c x y) (h0 : Inv a x) : ∀ t v, h.Visits t v → Inv t v := by
  rcases visits_inv_or_occurs (P := fun _ => False) hseg (fun hE _ hI => hev hE hI) h h0 with ih | ⟨_, _, hF⟩
  · exact ih
  · exact hF.elim

/-- **Both presents of a step are visited at the step's time.** -/
theorem steps_visits : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {o : O} {u w : V},
    h.Steps t o u w → h.Visits t u ∧ h.Visits t w
  | _, _, _, _, done _ _ _, _, _, _, _, hs => hs.elim
  | _, _, _, _, seg _ _ _ _ rest, _, _, _, _, hs =>
    ⟨Or.inr (steps_visits rest hs).1, Or.inr (steps_visits rest hs).2⟩
  | _, _, _, _, evt _ _ rest, _, _, _, _, hs => by
    rcases hs with ⟨rfl, -, rfl, rfl⟩ | hs
    · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (visits_start rest)⟩
    · exact ⟨Or.inr (steps_visits rest hs).1, Or.inr (steps_visits rest hs).2⟩

end Hist

/-- **Every run has a labelled history**, when the labels cover the events of `D`. -/
theorem hist_of_run (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) {a c : T} {x y : V} (r : Run D a c x y) :
    Nonempty (Hist D Ev a c x y) := by
  induction r with
  | @seg a b p hab hp =>
    exact ⟨Hist.seg p hab hp rfl (Hist.done b (p b) (D.formed hp b hab (tle_refl b)))⟩
  | @ev a x y h =>
    obtain ⟨o, ho⟩ := hcov x y h
    exact ⟨Hist.evt o ho (Hist.done a y (D.ev_valid h).2)⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁⟩ := ih₁
    obtain ⟨h₂⟩ := ih₂
    exact ⟨h₁.append h₂⟩

/-- **Every time-chained labelled realization has an actual history with the same timed operations.**  The
supplied segment profiles are kept only up to agreement on their intervals, so the retained word of the history
need not be the supplied word. -/
theorem hist_of_realizes {π : V → K} :
    ∀ (ms : List (OpPiece T K O)) (a c : T) (x y : V), KChain a (ms.map OpPiece.forget) c →
      OpRealizes D Ev π ms x y → ∃ h : Hist D Ev a c x y, h.ops = opsOf ms
  | [], a, c, x, y, hc, hr => by
    obtain ⟨rfl, hx⟩ := hr
    have hc' : a = c := hc
    subst hc'
    exact ⟨Hist.done a x hx, rfl⟩
  | OpPiece.seg a' b q :: ms, a, c, x, y, hc, hr => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨p, hab, hp, hpa, -, hr'⟩ := hr
    obtain ⟨h, e⟩ := hist_of_realizes ms b c (p b) y hc' hr'
    exact ⟨Hist.seg p hab hp hpa h, e⟩
  | OpPiece.evt a' o k l :: ms, a, c, x, y, hc, hr => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨z, hE, -, -, hr'⟩ := hr
    obtain ⟨h, e⟩ := hist_of_realizes ms a c z y hc' hr'
    exact ⟨Hist.evt o hE h, congrArg _ e⟩

/-- **At the full key a time-chained realization of `ms` has an actual history whose retained word is `ms`.**
The supplied profile agrees with the realizing one on the interval, so it is itself an admissible segment
(`ILaw.ext`). -/
theorem hist_of_realizes_id :
    ∀ (ms : List (OpPiece T V O)) (a c : T) (x y : V), KChain a (ms.map OpPiece.forget) c →
      OpRealizes D Ev (id : V → V) ms x y → ∃ h : Hist D Ev a c x y, h.word id = ms
  | [], a, c, x, y, hc, hr => by
    obtain ⟨rfl, hx⟩ := hr
    have hc' : a = c := hc
    subst hc'
    exact ⟨Hist.done a x hx, rfl⟩
  | OpPiece.seg a' b q :: ms, a, c, x, y, hc, hr => by
    obtain ⟨e0, hc'⟩ := hc
    have e0' : a = a' := e0
    subst e0'
    obtain ⟨p, hab, hp, hpa, hq, hr'⟩ := hr
    have hq' : ∀ t, a ≤ t → t ≤ b → p t = q t := hq
    have hqadm : D.L.Adm a b q := D.L.ext hq' hp
    have hqa : q a = x := (hq' a (tle_refl a) hab).symm.trans hpa
    have hqb : p b = q b := hq' b hab (tle_refl b)
    rw [hqb] at hr'
    obtain ⟨h, e⟩ := hist_of_realizes_id ms b c (q b) y hc' hr'
    refine ⟨Hist.seg q hab hqadm hqa h, ?_⟩
    show OpPiece.seg a b (fun t => id (q t)) :: h.word id = OpPiece.seg a b q :: ms
    rw [e]
    rfl
  | OpPiece.evt a' o k l :: ms, a, c, x, y, hc, hr => by
    obtain ⟨e0, hc'⟩ := hc
    have e0' : a = a' := e0
    subst e0'
    obtain ⟨w, hE, hk, hl, hr'⟩ := hr
    have hk' : x = k := hk
    have hl' : w = l := hl
    subst hk' hl'
    obtain ⟨h, e⟩ := hist_of_realizes_id ms a c w y hc' hr'
    refine ⟨Hist.evt o hE h, ?_⟩
    show OpPiece.evt a o (id x) (id w) :: h.word id = OpPiece.evt a o x w :: ms
    rw [e]
    rfl

/-! ## History cases, their model and the endpoint correspondence -/

/-- **A labelled history case**: endpoints and the actual history between them. -/
structure HistCase (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) where
  start : V
  stop : V
  hist : Hist D Ev a c start stop

/-- The model of all actual labelled histories over `[a, c]`.  Lawfulness is built into `Hist`. -/
def histModel (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) : Model (HistCase D Ev a c) := ⟨fun _ => True⟩

/-- The model of actual labelled histories over `[a, c]` whose start satisfies `S`. -/
def histModelFrom (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) (S : V → Prop) :
    Model (HistCase D Ev a c) := ⟨fun h => S h.start⟩

namespace HistCase
variable {a c : T}

/-- **The explicit map to endpoint cases.** -/
def endpoints (h : HistCase D Ev a c) : V × V := (h.start, h.stop)

/-- The timed operations of the case. -/
def ops (h : HistCase D Ev a c) : List (T × O) := h.hist.ops

/-- Direction history → endpoints: the endpoint pair of an actual history is an admissible endpoint case. -/
theorem endpoints_adm (hEv : ∀ o x y, Ev o x y → D.E x y) (h : HistCase D Ev a c) :
    (endpointModel D a c).Adm h.endpoints :=
  h.hist.run hEv

/-- Direction endpoints → history: under label coverage every admissible endpoint case is the endpoint pair of
some actual labelled history.  Which one is not determined by the endpoint case. -/
theorem endpoints_covered (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (e : V × V)
    (he : (endpointModel D a c).Adm e) : ∃ h : HistCase D Ev a c, h.endpoints = e := by
  obtain ⟨h⟩ := hist_of_run (Ev := Ev) hcov he
  exact ⟨⟨e.1, e.2, h⟩, rfl⟩

/-! ### Observations and questions on a history case -/

/-- A reading of the start present, stamped with the start time. -/
def startProbe {S : Type s} {X : Type x} {R : Type r} (subject : S) (ch : V → X) (res : X → R) :
    Probe (HistCase D Ev a c) S T X R :=
  ⟨subject, Stamp.at a, fun h => ch h.start, res⟩

/-- A reading of the stop present, stamped with the stop time. -/
def stopProbe {S : Type s} {X : Type x} {R : Type r} (subject : S) (ch : V → X) (res : X → R) :
    Probe (HistCase D Ev a c) S T X R :=
  ⟨subject, Stamp.at c, fun h => ch h.stop, res⟩

/-- `P` holds at every present visited during `[s, t]`, both sides of every step included. -/
def throughout (s t : T) (P : V → Prop) : Obs (HistCase D Ev a c) :=
  fun h => ∀ τ v, s ≤ τ → τ ≤ t → h.hist.Visits τ v → P v

/-- `P` holds at some present visited during `[s, t]`. -/
def sometime (s t : T) (P : V → Prop) : Obs (HistCase D Ev a c) :=
  fun h => ∃ τ v, s ≤ τ ∧ τ ≤ t ∧ h.hist.Visits τ v ∧ P v

/-- **A sample at the instant `τ`**: some present visited at `τ` reads `r`.  At an event instant the sample is
compatible with the present before the step and with the present after it. -/
def sample {X : Type x} {R : Type r} (τ : T) (ch : V → X) (res : X → R) (val : R) : Obs (HistCase D Ev a c) :=
  fun h => ∃ v, h.hist.Visits τ v ∧ res (ch v) = val

/-- **A complete log**: the timed operations of the history are exactly `l`. -/
def log (l : List (T × O)) : Obs (HistCase D Ev a c) := fun h => h.ops = l

/-- **A partial log**: every recorded timed operation occurred.  Nothing is said about unrecorded ones. -/
def logged (l : List (T × O)) : Obs (HistCase D Ev a c) := fun h => ∀ e, e ∈ l → e ∈ h.ops

/-- **A complete log at a coarser resolution**: the timed operations, each read through `f`, are exactly `l`. -/
def logVia {B : Type r} (f : T × O → B) (l : List B) : Obs (HistCase D Ev a c) := fun h => h.ops.map f = l

/-- **An occurrence question**: some timed operation of the history satisfies `P`. -/
def occurs (P : T → O → Prop) (h : HistCase D Ev a c) : Prop := ∃ e, e ∈ h.ops ∧ P e.1 e.2

/-- **A non-occurrence observation**: no timed operation of the history satisfies `P`.  Unlike a partial log, this
does speak about unrecorded operations: it is the observation a complete monitor of `P` would give. -/
def never (P : T → O → Prop) : Obs (HistCase D Ev a c) := fun h => ¬ h.occurs P

/-- On a case with a complete coarser log, an occurrence question that reads operations only through the same
map is read off the log. -/
theorem occurs_iff_of_logVia {B : Type r} {f : T × O → B} {Q : B → Prop} {l : List B} {h : HistCase D Ev a c}
    (hl : logVia f l h) : (h.occurs fun t o => Q (f (t, o))) ↔ ∃ b, b ∈ l ∧ Q b := by
  have e : h.ops.map f = l := hl
  constructor
  · rintro ⟨x, hx, hQ⟩
    exact ⟨f x, e ▸ List.mem_map_of_mem hx, hQ⟩
  · rintro ⟨b, hb, hQ⟩
    rw [← e] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact ⟨x, hx, hQ⟩

theorem occurs_iff_steps {P : T → O → Prop} {h : HistCase D Ev a c} :
    h.occurs P ↔ ∃ t o u w, h.hist.Steps t o u w ∧ P t o := by
  constructor
  · rintro ⟨⟨t, o⟩, he, hP⟩
    obtain ⟨u, w, hs⟩ := (Hist.mem_ops_iff h.hist).1 he
    exact ⟨t, o, u, w, hs, hP⟩
  · rintro ⟨t, o, u, w, hs, hP⟩
    exact ⟨(t, o), (Hist.mem_ops_iff h.hist).2 ⟨u, w, hs⟩, hP⟩

/-- On a case with the complete log `l`, occurrence is read off the log. -/
theorem occurs_iff_of_log {P : T → O → Prop} {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) :
    h.occurs P ↔ ∃ e, e ∈ l ∧ P e.1 e.2 := by
  unfold occurs
  rw [show h.ops = l from hl]

/-- On a case with the partial log `l`, a recorded occurrence is an occurrence.  No converse. -/
theorem occurs_of_logged {P : T → O → Prop} {l : List (T × O)} {h : HistCase D Ev a c} (hl : logged l h)
    (hP : ∃ e, e ∈ l ∧ P e.1 e.2) : h.occurs P := by
  obtain ⟨e, he, hPe⟩ := hP
  exact ⟨e, hl e he, hPe⟩

/-- A complete log is a partial log. -/
theorem logged_of_log {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) : logged l h :=
  fun _ he => (show h.ops = l from hl) ▸ he

/-- A complete log gives the complete coarser log. -/
theorem logVia_of_log {B : Type r} (f : T × O → B) {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) :
    logVia f (l.map f) h :=
  congrArg (List.map f) hl

end HistCase

section LogRules
variable {a c : T} {M : Model (HistCase D Ev a c)}

/-- **A complete log with a matching entry determines an occurrence question true**, on any model of history
cases, given one admissible case with that log. -/
theorem determinedTrue_of_log {l : List (T × O)} {P : T → O → Prop} (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀)
    (hl : HistCase.log l h₀) (hP : ∃ e, e ∈ l ∧ P e.1 e.2) :
    DeterminedTrue M (HistCase.log l) (HistCase.occurs P) :=
  DeterminedTrue.intro h₀ hadm hl fun _ _ hl' => (HistCase.occurs_iff_of_log hl').2 hP

/-- **A complete log with no matching entry determines an occurrence question false.** -/
theorem determinedFalse_of_log {l : List (T × O)} {P : T → O → Prop} (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀)
    (hl : HistCase.log l h₀) (hP : ¬ ∃ e, e ∈ l ∧ P e.1 e.2) :
    DeterminedFalse M (HistCase.log l) (HistCase.occurs P) :=
  DeterminedFalse.intro h₀ hadm hl fun _ _ hl' hocc => hP ((HistCase.occurs_iff_of_log hl').1 hocc)

/-- **A partial log with a matching entry determines an occurrence question true.** -/
theorem determinedTrue_of_logged {l : List (T × O)} {P : T → O → Prop} (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀)
    (hl : HistCase.logged l h₀) (hP : ∃ e, e ∈ l ∧ P e.1 e.2) :
    DeterminedTrue M (HistCase.logged l) (HistCase.occurs P) :=
  DeterminedTrue.intro h₀ hadm hl fun _ _ hl' => HistCase.occurs_of_logged hl' hP

/-- The complete-log rule with further observations in the record: the case in hand must satisfy them too. -/
theorem determinedTrue_of_and_log {o : Obs (HistCase D Ev a c)} {l : List (T × O)} {P : T → O → Prop}
    (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀) (ho : o h₀) (hl : HistCase.log l h₀)
    (hP : ∃ e, e ∈ l ∧ P e.1 e.2) : DeterminedTrue M (o.and (HistCase.log l)) (HistCase.occurs P) :=
  DeterminedTrue.intro h₀ hadm ⟨ho, hl⟩ fun _ _ hl' => (HistCase.occurs_iff_of_log hl'.2).2 hP

theorem determinedFalse_of_and_log {o : Obs (HistCase D Ev a c)} {l : List (T × O)} {P : T → O → Prop}
    (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀) (ho : o h₀) (hl : HistCase.log l h₀)
    (hP : ¬ ∃ e, e ∈ l ∧ P e.1 e.2) : DeterminedFalse M (o.and (HistCase.log l)) (HistCase.occurs P) :=
  DeterminedFalse.intro h₀ hadm ⟨ho, hl⟩ fun _ _ hl' hocc => hP ((HistCase.occurs_iff_of_log hl'.2).1 hocc)

/-- **A visited present detects an operation.**  Under the premises of `Hist.visits_inv_or_occurs` (the detection
premise: segments carry `Inv`, and every step outside `P` preserves it), a history that starts inside `Inv` and
visits a present outside `Inv` contains an operation in `P`.  The instrument premise, that a reported sample
reflects a visited present, is the resolution map of the sample and is not part of this rule. -/
theorem HistCase.occurs_of_visit {Inv : T → V → Prop} {P : O → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → ∀ t, a ≤ t → t ≤ b → Inv t (p t))
    (hev : ∀ {t : T} {o : O} {x z : V}, Ev o x z → ¬ P o → Inv t x → Inv t z)
    (h : HistCase D Ev a c) (h0 : Inv a h.start) {t : T} {v : V} (hv : h.hist.Visits t v) (hn : ¬ Inv t v) :
    h.occurs fun _ o => P o := by
  rcases Hist.visits_inv_or_occurs (Inv := Inv) (P := P) (fun hab hp hI => hseg hab hp hI)
      (fun hE hP hI => hev hE hP hI) h.hist h0 with hall | ⟨e, he, hP⟩
  · exact absurd (hall t v hv) hn
  · exact ⟨e, he, hP⟩

/-- **Two different complete logs are an impossible record.** -/
theorem impossible_of_two_logs {l l' : List (T × O)} (hne : l ≠ l') :
    Impossible M ((HistCase.log l).and (HistCase.log l')) :=
  Impossible.intro fun _ _ h => hne (h.1.symm.trans h.2)

/-- **Two different complete coarser logs are an impossible record.** -/
theorem impossible_of_two_logVia {B : Type r} (f : T × O → B) {l l' : List B} (hne : l ≠ l') :
    Impossible M ((HistCase.logVia f l).and (HistCase.logVia f l')) :=
  Impossible.intro fun _ _ h => hne (h.1.symm.trans h.2)

end LogRules

/-! ## Segment cases as history cases -/

/-- A segment case of a dynamics as a one-segment labelled history. -/
def SegCase.toHist {a b : T} (hab : a ≤ b) (s : SegCase D.L a b) : HistCase D Ev a b :=
  ⟨s.path a, s.path b,
    Hist.seg s.path hab s.adm rfl (Hist.done b (s.path b) (D.formed s.adm b hab (tle_refl b)))⟩

theorem SegCase.toHist_ops {a b : T} (hab : a ≤ b) (s : SegCase D.L a b) :
    (s.toHist (Ev := Ev) hab).ops = [] := rfl

/-! ## The attainable set of Dynamics07 against the actual history -/

section Attain
variable {π : V → K} {a c : T}

/-- **Projection, sound.**  The retained word and end key of an actual history from `x` are an attainable pair
from `x` (Dynamics07 `mem_attain`), for every class containing the word. -/
theorem Hist.mem_attain (π : V → K) (W : List (OpPiece T K O) → Prop) {x y : V} (h : Hist D Ev a c x y)
    (hW : W (h.word π)) : (h.word π, π y) ∈ attain D Ev π a c W x :=
  RecordBridge.mem_attain.2 ⟨hW, h.chain π, y, h.realizes π, rfl⟩

/-- The retained futures of the actual histories from `x`, within the class `W`. -/
def histFutures (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (a c : T)
    (W : List (OpPiece T K O) → Prop) (x : V) : Set (List (OpPiece T K O) × K) :=
  {m | ∃ (y : V) (h : Hist D Ev a c x y), W (h.word π) ∧ m = (h.word π, π y)}

/-- **Direction proved**: retained futures of actual histories are attainable. -/
theorem histFutures_subset_attain (W : List (OpPiece T K O) → Prop) (x : V) :
    histFutures D Ev π a c W x ⊆ attain D Ev π a c W x := by
  rintro m ⟨y, h, hW, rfl⟩
  exact h.mem_attain π W hW

/-- **Partial converse, at every key**: an attainable pair comes from an actual history with the same timed
operations and the same retained end.  At the full key the word itself is recovered
(`attain_subset_histFutures_id`). -/
theorem attain_has_hist {W : List (OpPiece T K O) → Prop} {x : V} {m : List (OpPiece T K O) × K}
    (hm : m ∈ attain D Ev π a c W x) : ∃ (y : V) (h : Hist D Ev a c x y), π y = m.2 ∧ h.ops = opsOf m.1 := by
  obtain ⟨-, hc, y, hr, hy⟩ := RecordBridge.mem_attain.1 hm
  obtain ⟨h, e⟩ := hist_of_realizes m.1 a c x y hc hr
  exact ⟨y, h, hy, e⟩

/-- **Converse inclusion at the full key**, for every class `W`. -/
theorem attain_subset_histFutures_id (W : List (OpPiece T V O) → Prop) (x : V) :
    attain D Ev (id : V → V) a c W x ⊆ histFutures D Ev (id : V → V) a c W x := by
  rintro ⟨ms, k⟩ hm
  obtain ⟨hW, hc, y, hr, hy⟩ := RecordBridge.mem_attain.1 hm
  obtain ⟨h, e⟩ := hist_of_realizes_id ms a c x y hc hr
  refine ⟨y, h, ?_, ?_⟩
  · rw [e]
    exact hW
  · rw [e]
    have hy' : y = k := hy
    rw [hy']
    rfl

/-- **At the full key the attainable set is exactly the set of retained futures of actual histories.** -/
theorem histFutures_eq_attain_id (W : List (OpPiece T V O) → Prop) (x : V) :
    histFutures D Ev (id : V → V) a c W x = attain D Ev (id : V → V) a c W x :=
  Set.Subset.antisymm (histFutures_subset_attain W x) (attain_subset_histFutures_id W x)

/-- At the full key every dynamics fits segments. -/
theorem segFit_id (D : Dyn T V) : SegFit D (id : V → V) :=
  fun {_ _ p} _ hp _ _ hπ => ⟨p, hp, hπ.symm, fun _ _ _ => rfl⟩

/-- At the full key every operation replays. -/
theorem opFitAt_id (D : Dyn T V) (Ev : O → V → V → Prop) (o : O) : OpFitAt D Ev (id : V → V) o :=
  fun x y x' h _ hπ => ⟨y, (show x' = x from hπ) ▸ h, rfl⟩

theorem classFit_id (D : Dyn T V) (Ev : O → V → V → Prop) (W : List (OpPiece T V O) → Prop) :
    ClassFit D Ev (id : V → V) W :=
  fun ms _ => wordFit_of_opFit (opFitAt_id D Ev) ms

/-- **Dynamics07's exact answer at the full key**, premises discharged: at a formed start the attainable set is
the piecewise-witnessed answer at the start itself. -/
theorem attain_eq_answer_id (hEv : ∀ o x y, Ev o x y → D.E x y) (W : List (OpPiece T V O) → Prop) {x : V}
    (hx : D.Φ x) : attain D Ev (id : V → V) a c W x = answer D Ev (id : V → V) a c W x :=
  attain_eq_answer hEv (segFit_id D) (classFit_id D Ev W) a c hx

/-- On the actual histories from one start the attainable set is one value. -/
theorem attain_constant_on_start (W : List (OpPiece T K O) → Prop) (x₀ : V) (h h' : HistCase D Ev a c)
    (hh : (histModelFrom D Ev a c (fun x => x = x₀)).Adm h)
    (hh' : (histModelFrom D Ev a c (fun x => x = x₀)).Adm h') :
    attain D Ev π a c W h.start = attain D Ev π a c W h'.start := by
  rw [show h.start = x₀ from hh, show h'.start = x₀ from hh']

/-- **A record that is a function of the start conflates whatever is mixed among the histories from that
start.**  On the actual histories from one start every function `g` of the start is constant, so the two witnesses
of a mixed finding (under any record) are a `Cascade.Determination.Conflates` pair for the record `g ∘ start`. -/
theorem startFunction_conflates {B : Type r} (g : V → B) (x₀ : V) {o : Obs (HistCase D Ev a c)}
    {φ : HistCase D Ev a c → Prop} (h : Mixed (histModelFrom D Ev a c (fun x => x = x₀)) o φ) :
    Cascade.Determination.Conflates (histModelFrom D Ev a c (fun x => x = x₀)).family
      (fun h : HistCase D Ev a c => g h.start) φ :=
  h.conflates_of_record _ fun c c' hc _ hc' _ => by
    rw [show c.start = x₀ from hc, show c'.start = x₀ from hc']

/-- The instance for the attainable set of the start.  Conditional on a mixed finding; it uses only that the
attainable set is a function of the start, so it does not depend on the class `W` or the key `π`. -/
theorem attain_conflates (W : List (OpPiece T K O) → Prop) (x₀ : V) {o : Obs (HistCase D Ev a c)}
    {φ : HistCase D Ev a c → Prop} (h : Mixed (histModelFrom D Ev a c (fun x => x = x₀)) o φ) :
    Cascade.Determination.Conflates (histModelFrom D Ev a c (fun x => x = x₀)).family
      (fun h : HistCase D Ev a c => attain D Ev π a c W h.start) φ :=
  startFunction_conflates (fun x => attain D Ev π a c W x) x₀ h

end Attain

end Histories

end ASIMath.Inquiry
