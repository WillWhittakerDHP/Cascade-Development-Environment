import Pinned.BookIIIPreparation.ASIMath.Run

/-!
# BookIII.Source.History — the historical `Hist` of the Dynamics sources, verbatim

Historical source, not new mathematics.  Every declaration below is copied byte for byte from the Dynamics18
tree of the commission package (`history/asi/source/Dynamics18/`): `ASIDyn/Dynamics13/Math/History.lean`,
`ASIDyn/Dynamics14/Math/Sides.lean`, `ASIDyn/Dynamics14/Math/Instants.lean`.  The source modules themselves
import the pre-assembly `Cascade` monolith (through `Dynamics13.Math.Inquiry`), which today's `Cascade.*`
replaces, so they cannot be imported beside the second assembly.  The declarations selected here use none of
it: they depend only on `ASIMath.Interval` and `ASIMath.Run`, which are imported unchanged.

`tools/excerpt.py check` verifies the byte identity of every excerpt; the same declarations are elaborated in
their own environment by the isolated replay project (`replay/Dynamics18`).

Omitted from the source files: everything stated through `OpPiece`, `OpRealizes`, `Model`, `Obs`, `Probe`
(the retained-word and old-inquiry vocabulary).  The old inquiry vocabulary is related to the current answer
field in `BookIII.Records.Statuses`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## From `ASIDyn.Dynamics14.Math.Sides`: one operation occurrence -/

namespace ASIMath.Dynamics

universe u v w z

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: Step  (source lines 55-60)
/-- **One operation occurrence**: its stamp, its operation, the value before and the value after. -/
structure Step (T : Type u) (O : Type z) (V : Type v) : Type (max u v z) where
  time : T
  op : O
  pre : V
  post : V
-- END EXCERPT

namespace Step
variable {T : Type u} {O : Type z} {V : Type v} {K : Type w}

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: map  (source lines 65-66)
/-- The occurrence read through a key. -/
def map (f : V → K) (s : Step T O V) : Step T O K := ⟨s.time, s.op, f s.pre, f s.post⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stamp  (source lines 68-69)
/-- The log entry of the occurrence: stamp and operation, both values dropped. -/
def stamp (s : Step T O V) : T × O := (s.time, s.op)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: map_stamp  (source lines 71-71)
theorem map_stamp (f : V → K) (s : Step T O V) : (s.map f).stamp = s.stamp := rfl
-- END EXCERPT

end Step

end ASIMath.Dynamics

/-! ## From `ASIDyn.Dynamics13.Math.History`: labelled histories as data -/

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics

universe u v w z s x r

section Histories
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: Hist  (source lines 135-141)
/-- **An actual labelled history** of `D` from `x` at time `a` to `y` at time `c`: actual segments and actual
typed steps, consecutive pieces sharing one present.  `done` is the empty history at a formed present. -/
inductive Hist (D : Dyn T V) (Ev : O → V → V → Prop) : T → T → V → V → Type (max u v z)
  | done (a : T) (x : V) (hx : D.Φ x) : Hist D Ev a a x x
  | seg {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
      (rest : Hist D Ev b c (p b) y) : Hist D Ev a c x y
  | evt {a c : T} {x z y : V} (o : O) (h : Ev o x z) (rest : Hist D Ev a c z y) : Hist D Ev a c x y
-- END EXCERPT

variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: ops@0  (source lines 156-160)
/-- **The timed operations**, in order. -/
def ops : {a c : T} → {x y : V} → Hist D Ev a c x y → List (T × O)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => ops rest
  | a, _, _, _, evt o _ rest => (a, o) :: ops rest
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: Visits  (source lines 162-167)
/-- **The presents the history visits, with their times**: every instant of every segment, and both presents of
every step.  At an event instant more than one present is visited. -/
def Visits : {a c : T} → {x y : V} → Hist D Ev a c x y → T → V → Prop
  | _, _, _, _, done a x _, t, v => t = a ∧ v = x
  | a, _, _, _, seg (b := b) p _ _ _ rest, t, v => (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ Visits rest t v
  | a, _, x, _, evt _ _ rest, t, v => (t = a ∧ v = x) ∨ Visits rest t v
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: Steps  (source lines 169-174)
/-- **The typed steps with their actual junction presents**: at time `t` the operation `o` took `u` to `w`. -/
def Steps : {a c : T} → {x y : V} → Hist D Ev a c x y → T → O → V → V → Prop
  | _, _, _, _, done _ _ _, _, _, _, _ => False
  | _, _, _, _, seg _ _ _ _ rest, t, o, u, w => Steps rest t o u w
  | a, _, x, _, evt (z := z) o' _ rest, t, o, u, w =>
      (t = a ∧ o = o' ∧ u = x ∧ w = z) ∨ Steps rest t o u w
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: append  (source lines 176-180)
/-- Concatenation through the shared present. -/
def append : {a b c : T} → {x y z : V} → Hist D Ev a b x y → Hist D Ev b c y z → Hist D Ev a c x z
  | _, _, _, _, _, _, done _ _ _, h₂ => h₂
  | _, _, _, _, _, _, seg p hab hp hx rest, h₂ => seg p hab hp hx (append rest h₂)
  | _, _, _, _, _, _, evt o h rest, h₂ => evt o h (append rest h₂)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: start_formed  (source lines 182-186)
/-- The start of a history is formed. -/
theorem start_formed (hΦ : ∀ o x y, Ev o x y → D.Φ x) : ∀ {a c : T} {x y : V}, Hist D Ev a c x y → D.Φ x
  | _, _, _, _, done _ _ hx => hx
  | _, _, _, _, seg _ hab hp hx _ => hx ▸ D.formed hp _ (tle_refl _) hab
  | _, _, _, _, evt o h _ => hΦ o _ _ h
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: le  (source lines 188-192)
/-- A history goes forward in time. -/
theorem le : ∀ {a c : T} {x y : V}, Hist D Ev a c x y → a ≤ c
  | _, _, _, _, done _ _ _ => tle_refl _
  | _, _, _, _, seg _ hab _ _ rest => tle_trans hab (le rest)
  | _, _, _, _, evt _ _ rest => le rest
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: steps_ev  (source lines 218-226)
/-- A recorded step is a step of its operation between its two presents. -/
theorem steps_ev : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {o : O} {u w : V},
    h.Steps t o u w → Ev o u w
  | _, _, _, _, done _ _ _, _, _, _, _, hs => hs.elim
  | _, _, _, _, seg _ _ _ _ rest, _, _, _, _, hs => steps_ev rest hs
  | _, _, _, _, evt _ h rest, _, _, _, _, hs => by
    rcases hs with ⟨-, rfl, rfl, rfl⟩ | hs
    · exact h
    · exact steps_ev rest hs
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: mem_ops_iff  (source lines 228-243)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_done_iff  (source lines 247-248)
theorem visits_done_iff {a : T} {x : V} {hx : D.Φ x} {t : T} {v : V} :
    (done (Ev := Ev) a x hx).Visits t v ↔ t = a ∧ v = x := Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_seg_iff  (source lines 250-252)
theorem visits_seg_iff {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} {t : T} {v : V} :
    (seg p hab hp hx rest).Visits t v ↔ (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v := Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_evt_iff  (source lines 254-255)
theorem visits_evt_iff {a c : T} {x z y : V} {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} {t : T} {v : V} :
    (evt o hE rest).Visits t v ↔ (t = a ∧ v = x) ∨ rest.Visits t v := Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: steps_seg_iff  (source lines 257-259)
theorem steps_seg_iff {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} {t : T} {o : O} {u w : V} :
    (seg p hab hp hx rest).Steps t o u w ↔ rest.Steps t o u w := Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: steps_evt_iff  (source lines 261-263)
theorem steps_evt_iff {a c : T} {x z y : V} {o' : O} {hE : Ev o' x z} {rest : Hist D Ev a c z y} {t : T} {o : O}
    {u w : V} :
    (evt o' hE rest).Steps t o u w ↔ (t = a ∧ o = o' ∧ u = x ∧ w = z) ∨ rest.Steps t o u w := Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: ops_seg  (source lines 265-266)
theorem ops_seg {a b c : T} {x y : V} {p : T → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} : (seg p hab hp hx rest).ops = rest.ops := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: ops_evt  (source lines 268-269)
theorem ops_evt {a c : T} {x z y : V} {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} :
    (evt o hE rest).ops = (a, o) :: rest.ops := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_exists  (source lines 271-282)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_formed  (source lines 284-295)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_start  (source lines 297-301)
/-- The start present is visited at the start time. -/
theorem visits_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.Visits a x
  | _, _, _, _, done _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, seg _ hab _ hx _ => Or.inl ⟨tle_refl _, hab, hx.symm⟩
  | _, _, _, _, evt _ _ _ => Or.inl ⟨rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_stop  (source lines 303-307)
/-- The stop present is visited at the stop time. -/
theorem visits_stop : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.Visits c y
  | _, _, _, _, done _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, seg _ _ _ _ rest => Or.inr (visits_stop rest)
  | _, _, _, _, evt _ _ rest => Or.inr (visits_stop rest)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_time  (source lines 309-320)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: visits_inv_or_occurs  (source lines 322-353)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: maintains  (source lines 355-364)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: steps_visits  (source lines 366-375)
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
-- END EXCERPT

end Hist

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: hist_of_run  (source lines 379-391)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: HistCase  (source lines 457-461)
/-- **A labelled history case**: endpoints and the actual history between them. -/
structure HistCase (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) where
  start : V
  stop : V
  hist : Hist D Ev a c start stop
-- END EXCERPT

namespace HistCase
variable {a c : T}

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: endpoints  (source lines 473-474)
/-- **The explicit map to endpoint cases.** -/
def endpoints (h : HistCase D Ev a c) : V × V := (h.start, h.stop)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Math/History.lean :: ops@1  (source lines 476-477)
/-- The timed operations of the case. -/
def ops (h : HistCase D Ev a c) : List (T × O) := h.hist.ops
-- END EXCERPT

end HistCase

end Histories

end ASIMath.Inquiry

/-! ## From `ASIDyn.Dynamics14.Math.Sides` and `.Instants`: occurrences, sides, stamps -/

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics

universe u v w z

section Sides
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList  (source lines 140-145)
/-- **The occurrences of an actual history**, in order, each with its stamp, operation and the two actual
junction presents. -/
def stepList : {a c : T} → {x y : V} → Hist D Ev a c x y → List (Step T O V)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => stepList rest
  | a, _, x, _, evt (z := z) o _ rest => ⟨a, o, x, z⟩ :: stepList rest
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_stamp  (source lines 154-158)
/-- Dropping the two presents of every occurrence gives the timed operations of the history. -/
theorem stepList_stamp : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.stepList.map Step.stamp = h.ops
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => stepList_stamp rest
  | _, _, _, _, evt _ _ rest => congrArg (List.cons _) (stepList_stamp rest)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_length  (source lines 160-162)
/-- There are exactly as many occurrences as log entries. -/
theorem stepList_length {a c : T} {x y : V} (h : Hist D Ev a c x y) : h.stepList.length = h.ops.length := by
  rw [← stepList_stamp h, List.length_map]
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: mem_stepList_iff  (source lines 164-182)
/-- Membership in `stepList` is the Dynamics13 relation `Steps`. -/
theorem mem_stepList_iff : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V},
    s ∈ h.stepList ↔ h.Steps s.time s.op s.pre s.post
  | _, _, _, _, done _ _ _, _ => ⟨fun hs => absurd hs List.not_mem_nil, fun hs => hs.elim⟩
  | _, _, _, _, seg _ _ _ _ rest, _ => mem_stepList_iff rest
  | _, _, _, _, evt o hE rest, s => by
    constructor
    · intro hs
      rcases List.mem_cons.1 hs with e | hs'
      · rw [e]
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ((mem_stepList_iff rest).1 hs')
    · intro hs
      rcases hs with ⟨h1, h2, h3, h4⟩ | hs'
      · refine List.mem_cons.2 (Or.inl ?_)
        cases s
        simp only at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      · exact List.mem_cons_of_mem _ ((mem_stepList_iff rest).2 hs')
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_ev  (source lines 184-187)
/-- An occurrence is a typed step between its two presents. -/
theorem stepList_ev {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    Ev s.op s.pre s.post :=
  steps_ev h ((mem_stepList_iff h).1 hs)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_visits  (source lines 189-193)
/-- **Both sides of an occurrence are visited at its stamp.**  So a side-specific reading is one of the any-visit
readings at that stamp. -/
theorem stepList_visits {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    h.Visits s.time s.pre ∧ h.Visits s.time s.post :=
  steps_visits h ((mem_stepList_iff h).1 hs)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_time  (source lines 195-198)
/-- The stamp of an occurrence lies in the span. -/
theorem stepList_time {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    a ≤ s.time ∧ s.time ≤ c :=
  visits_time h (stepList_visits h hs).1
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: stepList_getElem?_stamp  (source lines 200-203)
/-- Position by position, the stamp and operation of an occurrence are the log entry. -/
theorem stepList_getElem?_stamp {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) :
    (h.stepList[n]?).map Step.stamp = h.ops[n]? := by
  rw [← stepList_stamp h, List.getElem?_map]
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: step_of_log  (source lines 210-218)
/-- **How a requested side is known to exist: from the exact typed log.**  On a history whose exact log is `l`,
the `n`-th occurrence exists for every position of the log, and its stamp and operation are the `n`-th entry. -/
theorem step_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {n : Nat}
    (hn : n < l.length) : ∃ s, h.stepList[n]? = some s ∧ s.stamp = l[n] := by
  have hlen : n < h.stepList.length := by rw [stepList_length h, hl]; exact hn
  refine ⟨h.stepList[n], List.getElem?_eq_getElem hlen, ?_⟩
  have e := stepList_getElem?_stamp h n
  rw [List.getElem?_eq_getElem hlen, hl, List.getElem?_eq_getElem hn] at e
  exact Option.some.inj e
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: no_step_of_log  (source lines 220-225)
/-- Beyond the exact log there is no occurrence. -/
theorem no_step_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {n : Nat}
    (hn : l.length ≤ n) : h.stepList[n]? = none := by
  apply List.getElem?_eq_none
  rw [stepList_length h, hl]
  exact hn
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Sides.lean :: mem_of_getElem?  (source lines 227-230)
/-- An occurrence selected by position is an occurrence of the history. -/
theorem mem_of_getElem? {a c : T} {x y : V} (h : Hist D Ev a c x y) {n : Nat} {s : Step T O V}
    (hs : h.stepList[n]? = some s) : s ∈ h.stepList :=
  List.mem_of_getElem? hs
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: StepAt  (source lines 57-58)
/-- **Some operation occurrence is stamped `t`.** -/
def StepAt {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : Prop := ∃ s, s ∈ h.stepList ∧ s.time = t
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: stepAt_iff_ops  (source lines 60-70)
/-- An occurrence is stamped `t` exactly when the typed log has an entry at `t`. -/
theorem stepAt_iff_ops {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : h.StepAt t ↔ ∃ o, (t, o) ∈ h.ops := by
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨s.op, ?_⟩
    rw [← stepList_stamp h]
    exact List.mem_map.2 ⟨s, hs, by show (s.time, s.op) = (t, s.op); rw [ht]⟩
  · rintro ⟨o, ho⟩
    rw [← stepList_stamp h] at ho
    obtain ⟨s, hs, e⟩ := List.mem_map.1 ho
    exact ⟨s, hs, congrArg Prod.fst e⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: no_stepAt_of_complete  (source lines 72-78)
/-- **A complete log with no entry at `t` shows that no occurrence is stamped `t`.**  Completeness (every timed
operation of the history is an entry of `l`) is all that is used.  (Weakened from the exact log after the delta
check of the separated review, probe `Q20`.) -/
theorem no_stepAt_of_complete {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)}
    (hc : ∀ e, e ∈ h.ops → e ∈ l) {t : T} (hno : ∀ e, e ∈ l → e.1 ≠ t) : ¬ h.StepAt t := fun hst => by
  obtain ⟨o, ho⟩ := (stepAt_iff_ops h t).1 hst
  exact hno (t, o) (hc _ ho) rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: no_stepAt_of_log  (source lines 80-83)
/-- The same from the exact log. -/
theorem no_stepAt_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {t : T}
    (hno : ∀ e, e ∈ l → e.1 ≠ t) : ¬ h.StepAt t :=
  no_stepAt_of_complete h (fun _ he => hl ▸ he) hno
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: visits_start_unique  (source lines 85-97)
/-- **With no occurrence stamped at its start time, a history visits only its start present at that time.** -/
theorem visits_start_unique : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), ¬ h.StepAt a →
    ∀ v, h.Visits a v → v = x
  | _, _, _, _, done _ _ _, _, _, hv => hv.2
  | a, _, _, _, seg (b := b) p hab _ hx rest, hn, v, hv => by
    rcases hv with ⟨-, -, e⟩ | hv
    · rw [e]
      exact hx
    · have e : b = a := tle_antisymm (visits_time rest hv).1 hab
      have hn' : ¬ rest.StepAt b := fun ⟨s, hs, ht⟩ => hn ⟨s, hs, ht.trans e⟩
      rw [← e] at hv
      exact (visits_start_unique rest hn' v hv).trans ((congrArg p e).trans hx)
  | _, _, _, _, evt _ _ _, hn, _, _ => absurd ⟨_, List.mem_cons_self, rfl⟩ hn
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: visits_unique_of_no_step  (source lines 99-122)
/-- **Away from operation stamps one present is visited.**  If no occurrence is stamped `t`, any two presents
visited at `t` are equal. -/
theorem visits_unique_of_no_step : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}, ¬ h.StepAt t →
    ∀ {v v' : V}, h.Visits t v → h.Visits t v' → v = v'
  | _, _, _, _, done _ _ _, _, _, _, _, hv, hv' => hv.2.trans hv'.2.symm
  | _, _, _, _, seg (b := b) p _ _ _ rest, t, hn, v, v', hv, hv' => by
    have hn' : ¬ rest.StepAt t := hn
    rcases hv with ⟨-, h2, e⟩ | hv <;> rcases hv' with ⟨-, h2', e'⟩ | hv'
    · rw [e, e']
    · have htb : t = b := tle_antisymm h2 (visits_time rest hv').1
      rw [htb] at hv' hn'
      rw [e, visits_start_unique rest hn' v' hv', htb]
    · have htb : t = b := tle_antisymm h2' (visits_time rest hv).1
      rw [htb] at hv hn'
      rw [e', visits_start_unique rest hn' v hv, htb]
    · exact visits_unique_of_no_step rest hn' hv hv'
  | a, _, _, _, evt _ _ rest, t, hn, _, _, hv, hv' => by
    have hta : t ≠ a := fun e => hn ⟨_, List.mem_cons_self, e.symm⟩
    have hn' : ¬ rest.StepAt t := fun ⟨s, hs, ht⟩ => hn ⟨s, List.mem_cons_of_mem _ hs, ht⟩
    rcases hv with ⟨e, -⟩ | hv
    · exact absurd e hta
    · rcases hv' with ⟨e, -⟩ | hv'
      · exact absurd e hta
      · exact visits_unique_of_no_step rest hn' hv hv'
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: start_is_pre  (source lines 124-136)
/-- **If an occurrence is stamped at the start time, the start present is the present before some occurrence
with that stamp.** -/
theorem start_is_pre : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.StepAt a →
    ∃ s, s ∈ h.stepList ∧ s.time = a ∧ s.pre = x
  | _, _, _, _, done _ _ _, ⟨_, hs, _⟩ => absurd hs List.not_mem_nil
  | a, _, _, _, seg (b := b) p hab _ hx rest, ⟨s, hs, ht⟩ => by
    have hs' : s ∈ rest.stepList := hs
    have hbs : b ≤ s.time := (stepList_time rest hs').1
    rw [ht] at hbs
    have e : b = a := tle_antisymm hbs hab
    obtain ⟨s', hs'', ht', hpre⟩ := start_is_pre rest ⟨s, hs', ht.trans e.symm⟩
    exact ⟨s', hs'', ht'.trans e, hpre.trans ((congrArg p e).trans hx)⟩
  | _, _, _, _, evt _ _ _, _ => ⟨_, List.mem_cons_self, rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: pre_of_first_step_at_start  (source lines 138-151)
/-- **A pairing premise.**  If the FIRST occurrence is stamped at the start time, the present before it is the
start present. -/
theorem pre_of_first_step_at_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {st : Step T O V},
    h.stepList[0]? = some st → st.time = a → st.pre = x
  | _, _, _, _, done _ _ _, _, hst, _ => by cases hst
  | a, _, _, _, seg (b := b) p hab _ hx rest, st, hst, ht => by
    have hst' : rest.stepList[0]? = some st := hst
    have hbs : b ≤ st.time := (stepList_time rest (mem_of_getElem? rest hst')).1
    rw [ht] at hbs
    have e : b = a := tle_antisymm hbs hab
    exact (pre_of_first_step_at_start rest hst' (ht.trans e.symm)).trans ((congrArg p e).trans hx)
  | _, _, _, _, evt _ _ _, st, hst, _ => by
    have e : some _ = some st := hst
    rw [← Option.some.inj e]
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: visits_side_of_step  (source lines 153-180)
/-- **At an operation stamp every visited present is a side.**  If some occurrence is stamped `t`, every present
visited at `t` is the present before, or the present after, an occurrence stamped `t`. -/
theorem visits_side_of_step : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}, h.StepAt t →
    ∀ {v : V}, h.Visits t v → ∃ s, s ∈ h.stepList ∧ s.time = t ∧ (v = s.pre ∨ v = s.post)
  | _, _, _, _, done _ _ _, _, ⟨_, hs, _⟩, _, _ => absurd hs List.not_mem_nil
  | _, _, _, _, seg (b := b) p _ _ _ rest, t, hst, v, hv => by
    have hst' : rest.StepAt t := hst
    rcases hv with ⟨-, h2, e⟩ | hv
    · obtain ⟨s, hs, ht⟩ := hst'
      have hbt : b ≤ s.time := (stepList_time rest hs).1
      rw [ht] at hbt
      have htb : t = b := tle_antisymm h2 hbt
      obtain ⟨s', hs', ht', hpre⟩ := start_is_pre rest ⟨s, hs, ht.trans htb⟩
      refine ⟨s', hs', ht'.trans htb.symm, Or.inl ?_⟩
      rw [e, htb, hpre]
    · exact visits_side_of_step rest hst' hv
  | a, _, _, _, evt _ _ rest, t, hst, v, hv => by
    rcases hv with ⟨e, ev⟩ | hv
    · exact ⟨_, List.mem_cons_self, e.symm, Or.inl ev⟩
    · by_cases hr : rest.StepAt t
      · obtain ⟨s, hs, ht, hside⟩ := visits_side_of_step rest hr hv
        exact ⟨s, List.mem_cons_of_mem _ hs, ht, hside⟩
      · obtain ⟨s, hs, ht⟩ := hst
        rcases List.mem_cons.1 hs with e | hs'
        · have hta : t = a := ht.symm.trans (congrArg Step.time e)
          rw [hta] at hv hr
          exact ⟨_, List.mem_cons_self, hta.symm, Or.inr (visits_start_unique rest hr v hv)⟩
        · exact absurd ⟨s, hs', ht⟩ hr
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: visits_iff_side  (source lines 182-190)
/-- **At an operation stamp the visited presents are exactly the sides of the occurrences with that stamp.**
(Adopted from the delta check of the separated review, probe `Q20`.) -/
theorem visits_iff_side {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (hst : h.StepAt t) (v : V) :
    h.Visits t v ↔ ∃ s, s ∈ h.stepList ∧ s.time = t ∧ (v = s.pre ∨ v = s.post) := by
  constructor
  · exact fun hv => visits_side_of_step h hst hv
  · rintro ⟨s, hs, rfl, (e | e)⟩
    · exact e ▸ (stepList_visits h hs).1
    · exact e ▸ (stepList_visits h hs).2
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Math/Instants.lean :: stop_is_post  (source lines 192-209)
/-- **The mirror at the stop time.**  If an occurrence is stamped at the stop time, the stop present is the present
after some occurrence with that stamp.  (Adopted from the delta check of the separated review, probe `Q20`.) -/
theorem stop_is_post : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.StepAt c →
    ∃ s, s ∈ h.stepList ∧ s.time = c ∧ s.post = y
  | _, _, _, _, done _ _ _, ⟨_, hs, _⟩ => absurd hs List.not_mem_nil
  | _, _, _, _, seg _ _ _ _ rest, hst => stop_is_post rest hst
  | a, c, _, _, evt (z := z) (y := y) _ _ rest, hst => by
    by_cases hr : rest.StepAt c
    · obtain ⟨s, hs, ht, hp⟩ := stop_is_post rest hr
      exact ⟨s, List.mem_cons_of_mem _ hs, ht, hp⟩
    · obtain ⟨s, hs, ht⟩ := hst
      rcases List.mem_cons.1 hs with e | hs'
      · have hca : c = a := ht.symm.trans (congrArg Step.time e)
        have hr' : ¬ rest.StepAt a := hca ▸ hr
        have hv : rest.Visits a y := hca ▸ visits_stop rest
        have hy : y = z := visits_start_unique rest hr' y hv
        exact ⟨_, List.mem_cons_self, hca.symm, hy.symm⟩
      · exact absurd ⟨s, hs', ht⟩ hr
-- END EXCERPT

end Hist

end Sides

end ASIMath.Inquiry
