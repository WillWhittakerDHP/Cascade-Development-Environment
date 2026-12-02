import ASIDyn.Dynamics14.Math.Observe
import ASIDyn.Dynamics14.Math.Instants

/-!
# ASIDyn.Dynamics15.Math.Transport — carrying an actual history along a map of formed presents

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
Generic over the time order, the two carriers and the operation type.  No physics.

## The construction

`HistMap D Ev D' Ev'` is a map `f` of presents with three laws: it sends formed presents to formed presents, every
admissible segment `p` on `[a, b]` to the admissible segment `f ∘ p` on the same interval, and every typed step of
an operation `o` to a typed step of the SAME operation between the images.  `HistMap.hist` rebuilds an actual
Dynamics13 history piece by piece: the same times, the same pieces in the same order, the same operations at the
same positions, every present replaced by its image.  `HistMap.case` does the same for a `HistCase`.

## What is carried, exactly

* `ops_hist`, `stepList_hist`, `pieces_hist`: the timed log and the occurrence list (stamp, operation, both
  junction presents), position by position.  Equal-time operations keep their order and their shared intermediate.
* `visits_hist`, `steps_hist`, `eligible_hist`: the presents visited at a time, the typed steps, and the eligible
  presents of each of the six Dynamics14 windows are the images of the original ones.  No premise on `f` beyond the
  three laws; in particular `f` need not be injective.
* `word_hist`, `retained_hist`: at keys that commute with the map (`π' ∘ f = g ∘ π` at EVERY present) the retained
  word of the image is the original word retained through `g` (Dynamics12 `retain`).  This is an equality of
  profile FUNCTIONS on all of `T`; it uses the commutation off the segment intervals too.  Where the commutation is
  known only at the eligible presents of a window, use `sees_hist_local` (adopted from the separated review, probe
  `P1`); `sees_hist` is its form under commutation everywhere.
* `sees_hist`, `sees_hist_local`: through every window, the image's retained record shows `k'` exactly when the original's shows some
  `k` with `g k = k'` (Dynamics14 `Hist.sees_retained_iff` on both sides).
* `reading_case`, `readsOnly_case`, `occupies_case`: a channel of the target that agrees with a channel of the
  source through an explicit value map `φ` (`C'.read s' (f v) = φ (C.read s v)`) has exactly the transported
  readings, on every window.  Occupancy is carried in both directions, so an all-read finding that is stated with
  its occupancy keeps its content (`readsOnly_occupied_case`).
* `tracks_hist`: Dynamics14 `Tracks` (a supplied word's event pieces, piece count and readings) is carried when the
  supplied word is retained through `g`.
* The empty history: `hist_done`, `sees_hist_done` — the anchors (start stamp and start value) are carried.

## Scope

The map carries one actual witness to one actual witness.  The converse direction — which histories of `D'` come
from histories of `D` — is not a consequence; it is proved where it holds (`Regroup`, `Attach`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings

universe u v v' w w' z s s' x x'

section Transport
variable {T : Type u} {V : Type v} {W : Type v'} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-- **A map of formed presents that carries segments and typed operations.** -/
structure HistMap (D : Dyn T V) (Ev : O → V → V → Prop) (D' : Dyn T W) (Ev' : O → W → W → Prop) where
  f : V → W
  formed : ∀ x, D.Φ x → D'.Φ (f x)
  seg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → D'.L.Adm a b (fun t => f (p t))
  step : ∀ (o : O) (x y : V), Ev o x y → Ev' o (f x) (f y)

variable {D : Dyn T V} {Ev : O → V → V → Prop} {D' : Dyn T W} {Ev' : O → W → W → Prop}

/-- The event pieces of a retained word are the event pieces read through `g`. -/
theorem evts_retain {K₀ : Type w} {K₁ : Type w'} (g : K₀ → K₁) :
    ∀ ms : List (OpPiece T K₀ O), evts (retain g ms) = (evts ms).map (Step.map g)
  | [] => rfl
  | OpPiece.seg _ _ _ :: ms => evts_retain g ms
  | OpPiece.evt _ _ _ _ :: ms => congrArg _ (evts_retain g ms)

namespace HistMap

variable (F : HistMap D Ev D' Ev')

/-- **The image of an actual history**, piece by piece: same times, same operations at the same positions. -/
def hist : {a c : T} → {x y : V} → Hist D Ev a c x y → Hist D' Ev' a c (F.f x) (F.f y)
  | _, _, _, _, Hist.done a x hx => Hist.done a (F.f x) (F.formed x hx)
  | _, _, _, _, Hist.seg p hab hp hx rest =>
      Hist.seg (fun t => F.f (p t)) hab (F.seg hab hp) (congrArg F.f hx) (hist rest)
  | _, _, _, _, Hist.evt o hE rest => Hist.evt o (F.step o _ _ hE) (hist rest)

/-- The image of a history case. -/
def case {a c : T} (h : HistCase D Ev a c) : HistCase D' Ev' a c := ⟨F.f h.start, F.f h.stop, F.hist h.hist⟩

theorem hist_done (a : T) (x : V) (hx : D.Φ x) :
    F.hist (Hist.done (Ev := Ev) a x hx) = Hist.done a (F.f x) (F.formed x hx) := rfl

/-- **The timed log is carried.** -/
theorem ops_hist : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (F.hist h).ops = h.ops
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => ops_hist rest
  | _, _, _, _, Hist.evt _ _ rest => congrArg _ (ops_hist rest)

/-- **The occurrences are carried, position by position**, with both junction presents sent through `f`. -/
theorem stepList_hist : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y),
    (F.hist h).stepList = h.stepList.map (Step.map F.f)
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => stepList_hist rest
  | _, _, _, _, Hist.evt _ _ rest => congrArg _ (stepList_hist rest)

/-- The number of pieces is carried. -/
theorem pieces_hist : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (F.hist h).pieces = h.pieces
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => congrArg Nat.succ (pieces_hist rest)
  | _, _, _, _, Hist.evt _ _ rest => congrArg Nat.succ (pieces_hist rest)

/-- **The visited presents of the image are the images of the visited presents.** -/
theorem visits_hist : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) (w : W),
    (F.hist h).Visits t w ↔ ∃ v, h.Visits t v ∧ F.f v = w
  | _, _, _, _, Hist.done a x _, t, w => by
    show (t = a ∧ w = F.f x) ↔ ∃ v, (t = a ∧ v = x) ∧ F.f v = w
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨x, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  | _, _, _, _, Hist.seg (a := a) (b := b) p _ _ _ rest, t, w => by
    show (a ≤ t ∧ t ≤ b ∧ w = F.f (p t)) ∨ (F.hist rest).Visits t w ↔
      ∃ v, ((a ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v) ∧ F.f v = w
    rw [visits_hist rest t w]
    constructor
    · rintro (⟨h1, h2, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨p t, Or.inl ⟨h1, h2, rfl⟩, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, ⟨h1, h2, rfl⟩ | hv, rfl⟩
      · exact Or.inl ⟨h1, h2, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | _, _, _, _, Hist.evt (a := a) (x := x) _ _ rest, t, w => by
    show (t = a ∧ w = F.f x) ∨ (F.hist rest).Visits t w ↔
      ∃ v, ((t = a ∧ v = x) ∨ rest.Visits t v) ∧ F.f v = w
    rw [visits_hist rest t w]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨x, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, ⟨rfl, rfl⟩ | hv, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩

/-- **The typed steps of the image are the images of the typed steps**, same time, same operation. -/
theorem steps_hist {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) (o : O) (u' w' : W) :
    (F.hist h).Steps t o u' w' ↔ ∃ u w, h.Steps t o u w ∧ F.f u = u' ∧ F.f w = w' := by
  constructor
  · intro hs
    have hm : (⟨t, o, u', w'⟩ : Step T O W) ∈ (F.hist h).stepList := (Hist.mem_stepList_iff _).2 hs
    rw [F.stepList_hist h] at hm
    obtain ⟨s, hs', e⟩ := List.mem_map.1 hm
    have hs'' := (Hist.mem_stepList_iff h).1 hs'
    have e1 : s.time = t := congrArg Step.time e
    have e2 : s.op = o := congrArg Step.op e
    have e3 : F.f s.pre = u' := congrArg Step.pre e
    have e4 : F.f s.post = w' := congrArg Step.post e
    rw [e1, e2] at hs''
    exact ⟨s.pre, s.post, hs'', e3, e4⟩
  · rintro ⟨u, w, hs, rfl, rfl⟩
    have hm : (⟨t, o, u, w⟩ : Step T O V) ∈ h.stepList := (Hist.mem_stepList_iff h).2 hs
    have hm' : (⟨t, o, F.f u, F.f w⟩ : Step T O W) ∈ (F.hist h).stepList := by
      rw [F.stepList_hist h]
      exact List.mem_map.2 ⟨_, hm, rfl⟩
    exact (Hist.mem_stepList_iff _).1 hm'

/-- **Eligible presents of every window are carried.**  `first` and `last` are the images of the endpoints;
`at` and `span` the images of the visits; `before n` and `after n` the images of the two sides of the `n`-th
occurrence, at the same index. -/
theorem eligible_hist {a c : T} {x y : V} (h : Hist D Ev a c x y) (win : Window T) (w : W) :
    (F.hist h).Eligible win w ↔ ∃ v, h.Eligible win v ∧ F.f v = w := by
  cases win with
  | first =>
    show w = F.f x ↔ ∃ v, v = x ∧ F.f v = w
    exact ⟨fun e => ⟨x, rfl, e.symm⟩, fun ⟨v, hv, e⟩ => by rw [← e, hv]⟩
  | last =>
    show w = F.f y ↔ ∃ v, v = y ∧ F.f v = w
    exact ⟨fun e => ⟨y, rfl, e.symm⟩, fun ⟨v, hv, e⟩ => by rw [← e, hv]⟩
  | «at» t => exact F.visits_hist h t w
  | span s e =>
    show (∃ τ, s ≤ τ ∧ τ ≤ e ∧ (F.hist h).Visits τ w) ↔ ∃ v, (∃ τ, s ≤ τ ∧ τ ≤ e ∧ h.Visits τ v) ∧ F.f v = w
    constructor
    · rintro ⟨τ, h1, h2, hv⟩
      obtain ⟨v, hv', ev⟩ := (F.visits_hist h τ w).1 hv
      exact ⟨v, ⟨τ, h1, h2, hv'⟩, ev⟩
    · rintro ⟨v, ⟨τ, h1, h2, hv⟩, ev⟩
      exact ⟨τ, h1, h2, (F.visits_hist h τ w).2 ⟨v, hv, ev⟩⟩
  | before n =>
    show (∃ st, (F.hist h).stepList[n]? = some st ∧ w = st.pre) ↔
      ∃ v, (∃ st, h.stepList[n]? = some st ∧ v = st.pre) ∧ F.f v = w
    rw [F.stepList_hist h, List.getElem?_map]
    constructor
    · rintro ⟨st, hst, rfl⟩
      cases e : h.stepList[n]? with
      | none => rw [e] at hst; cases hst
      | some s =>
        rw [e] at hst
        cases hst
        exact ⟨s.pre, ⟨s, rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨st, hst, rfl⟩, rfl⟩
      exact ⟨st.map F.f, by rw [hst]; rfl, rfl⟩
  | after n =>
    show (∃ st, (F.hist h).stepList[n]? = some st ∧ w = st.post) ↔
      ∃ v, (∃ st, h.stepList[n]? = some st ∧ v = st.post) ∧ F.f v = w
    rw [F.stepList_hist h, List.getElem?_map]
    constructor
    · rintro ⟨st, hst, rfl⟩
      cases e : h.stepList[n]? with
      | none => rw [e] at hst; cases hst
      | some s =>
        rw [e] at hst
        cases hst
        exact ⟨s.post, ⟨s, rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨st, hst, rfl⟩, rfl⟩
      exact ⟨st.map F.f, by rw [hst]; rfl, rfl⟩

/-! ### Keys that commute with the map -/

variable {K : Type w} {K' : Type w'}

/-- **The retained word of the image** at a key that commutes with the map at every present is the original
retained word with every value sent through `g`.  An equality of whole profile functions. -/
theorem word_hist (π : V → K) (π' : W → K') (g : K → K') (hπ : ∀ v, π' (F.f v) = g (π v)) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (F.hist h).word π' = retain g (h.word π)
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg (a := a) (b := b) p _ _ _ rest => by
    show OpPiece.seg a b (fun t => π' (F.f (p t))) :: (F.hist rest).word π' =
      OpPiece.seg a b (fun t => g (π (p t))) :: retain g (rest.word π)
    rw [word_hist π π' g hπ rest]
    simp only [hπ]
  | _, _, _, _, Hist.evt (a := a) (x := x) (z := z) o _ rest => by
    show OpPiece.evt a o (π' (F.f x)) (π' (F.f z)) :: (F.hist rest).word π' =
      OpPiece.evt a o (g (π x)) (g (π z)) :: retain g (rest.word π)
    rw [word_hist π π' g hπ rest, hπ, hπ]

/-- The retained record of the image, at a commuting key. -/
theorem retained_hist (π : V → K) (π' : W → K') (g : K → K') (hπ : ∀ v, π' (F.f v) = g (π v))
    {a c : T} {x y : V} (h : Hist D Ev a c x y) :
    (F.hist h).retained π' = ⟨a, g (π x), retain g (h.word π)⟩ := by
  show (⟨a, π' (F.f x), (F.hist h).word π'⟩ : Retained T K' O) = _
  rw [F.word_hist π π' g hπ h, hπ]

/-- **What the image's retained record shows through a window** is the image under `g` of what the original's
shows.  Uses only the eligible presents: `Hist.sees_retained_iff` on both sides and `eligible_hist`. -/
theorem sees_hist (π : V → K) (π' : W → K') (g : K → K') (hπ : ∀ v, π' (F.f v) = g (π v))
    {a c : T} {x y : V} (h : Hist D Ev a c x y) (win : Window T) (k' : K') :
    ((F.hist h).retained π').Sees win k' ↔ ∃ k, (h.retained π).Sees win k ∧ g k = k' := by
  rw [Hist.sees_retained_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (F.eligible_hist h win w).1 hw
    exact ⟨π v, (Hist.sees_retained_iff π h win (π v)).2 ⟨v, hv, rfl⟩, (hπ v).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (Hist.sees_retained_iff π h win k).1 hk
    exact ⟨F.f v, (F.eligible_hist h win (F.f v)).2 ⟨v, hv, rfl⟩, hπ v⟩

/-- **The local form** (adopted from the separated review, probe `P1`): commutation is needed only at the eligible
presents of the window read. -/
theorem sees_hist_local (π : V → K) (π' : W → K') (g : K → K') {a c : T} {x y : V} (h : Hist D Ev a c x y)
    (win : Window T) (hπ : ∀ v, h.Eligible win v → π' (F.f v) = g (π v)) (k' : K') :
    ((F.hist h).retained π').Sees win k' ↔ ∃ k, (h.retained π).Sees win k ∧ g k = k' := by
  rw [Hist.sees_retained_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (F.eligible_hist h win w).1 hw
    exact ⟨π v, (Hist.sees_retained_iff π h win (π v)).2 ⟨v, hv, rfl⟩, (hπ v hv).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (Hist.sees_retained_iff π h win k).1 hk
    exact ⟨F.f v, (F.eligible_hist h win (F.f v)).2 ⟨v, hv, rfl⟩, hπ v hv⟩

/-- **The empty history**: the image is the empty history at the image present, and its record shows through
`first` the image of the anchor (the anchors, not a word, carry it). -/
theorem sees_hist_done (π : V → K) (π' : W → K') (g : K → K') (hπ : ∀ v, π' (F.f v) = g (π v))
    (a : T) (x : V) (hx : D.Φ x) (k' : K') :
    ((F.hist (Hist.done (Ev := Ev) a x hx)).retained π').Sees Window.first k' ↔ k' = g (π x) := by
  rw [F.sees_hist π π' g hπ]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have e : k = π x := hk
    rw [e]
  · rintro rfl
    exact ⟨π x, rfl, rfl⟩

/-- **Tracking is carried** through a commuting key: a word tracked by `h` at `π`, retained through `g`, is tracked
by the image at `π'`. -/
theorem tracks_hist (π : V → K) (π' : W → K') (g : K → K') (hπ : ∀ v, π' (F.f v) = g (π v))
    {ms : List (OpPiece T K O)} {a c : T} {x y : V} {h : Hist D Ev a c x y} (ht : Tracks π ms h) :
    Tracks π' (retain g ms) (F.hist h) where
  evts := by
    rw [F.word_hist π π' g hπ h, evts_retain, evts_retain, ht.evts]
  length := by
    rw [F.word_hist π π' g hπ h]
    simp only [retain, List.length_map]
    exact ht.length
  reads := fun t k' => by
    rw [F.word_hist π π' g hπ h, reads_retain, reads_retain]
    exact exists_congr fun k => and_congr_left' (ht.reads t k)

/-! ### Channels, readings, occupancy -/

variable {S : Type s} {S' : Type s'}

/-- The image of a case visits, steps and reads as `hist` says; its endpoints are the images. -/
theorem case_hist {a c : T} (h : HistCase D Ev a c) : (F.case h).hist = F.hist h.hist := rfl

/-- **Occupancy is carried, both ways**, for every window. -/
theorem occupies_case {a c : T} (h : HistCase D Ev a c) (win : Window T) :
    HistCase.occupies win (F.case h) ↔ HistCase.occupies win h := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, -⟩ := (F.eligible_hist h.hist win w).1 hw
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨F.f v, (F.eligible_hist h.hist win (F.f v)).2 ⟨v, hv, rfl⟩⟩

/-- **Readings through channel agreement.**  If the target channel `s'` of `C'` reads the image of a present as the
value map `φ` of what the source channel `s` of `C` reads, then on every window the image case reads exactly the
`φ`-images of the original readings. -/
theorem reading_case (C : Channels.{v, s, x} S V) (C' : Channels.{v', s', x'} S' W) (s₀ : S) (s₀' : S')
    (φ : C.Val s₀ → C'.Val s₀') (hch : ∀ v, C'.read s₀' (F.f v) = φ (C.read s₀ v))
    {a c : T} (h : HistCase D Ev a c) (win : Window T) (val' : C'.Val s₀') :
    (F.case h).Reading C' ⟨s₀', win⟩ val' ↔ ∃ val, h.Reading C ⟨s₀, win⟩ val ∧ φ val = val' := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (F.eligible_hist h.hist win w).1 hw
    exact ⟨C.read s₀ v, ⟨v, hv, rfl⟩, (hch v).symm⟩
  · rintro ⟨val, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨F.f v, (F.eligible_hist h.hist win (F.f v)).2 ⟨v, hv, rfl⟩, hch v⟩

/-- **All-read observations through channel agreement.** -/
theorem readsOnly_case (C : Channels.{v, s, x} S V) (C' : Channels.{v', s', x'} S' W) (s₀ : S) (s₀' : S')
    (φ : C.Val s₀ → C'.Val s₀') (hch : ∀ v, C'.read s₀' (F.f v) = φ (C.read s₀ v))
    {a c : T} (h : HistCase D Ev a c) (win : Window T) (P : C'.Val s₀' → Prop) :
    HistCase.readsOnly C' ⟨s₀', win⟩ P (F.case h) ↔ HistCase.readsOnly C ⟨s₀, win⟩ (fun val => P (φ val)) h := by
  constructor
  · intro hall val hr
    exact hall (φ val) ((F.reading_case C C' s₀ s₀' φ hch h win (φ val)).2 ⟨val, hr, rfl⟩)
  · intro hall val' hr
    obtain ⟨val, hr', rfl⟩ := (F.reading_case C C' s₀ s₀' φ hch h win val').1 hr
    exact hall val hr'

/-- **A universal finding with its occupancy is carried**: "the window is occupied and every reading satisfies
`P`" holds of the image iff "the window is occupied and every reading satisfies `P ∘ φ`" holds of the original.
Without the occupancy clause the all-read alone would also hold of a case that reads nothing. -/
theorem readsOnly_occupied_case (C : Channels.{v, s, x} S V) (C' : Channels.{v', s', x'} S' W) (s₀ : S)
    (s₀' : S') (φ : C.Val s₀ → C'.Val s₀') (hch : ∀ v, C'.read s₀' (F.f v) = φ (C.read s₀ v))
    {a c : T} (h : HistCase D Ev a c) (win : Window T) (P : C'.Val s₀' → Prop) :
    (HistCase.occupies win (F.case h) ∧ HistCase.readsOnly C' ⟨s₀', win⟩ P (F.case h)) ↔
      (HistCase.occupies win h ∧ HistCase.readsOnly C ⟨s₀, win⟩ (fun val => P (φ val)) h) :=
  and_congr (F.occupies_case h win) (F.readsOnly_case C C' s₀ s₀' φ hch h win P)

/-- **An existential finding is carried**: some reading satisfies `P` on the image iff some reading satisfies
`P ∘ φ` on the original.  (It implies occupancy on both sides.) -/
theorem someReading_case (C : Channels.{v, s, x} S V) (C' : Channels.{v', s', x'} S' W) (s₀ : S) (s₀' : S')
    (φ : C.Val s₀ → C'.Val s₀') (hch : ∀ v, C'.read s₀' (F.f v) = φ (C.read s₀ v))
    {a c : T} (h : HistCase D Ev a c) (win : Window T) (P : C'.Val s₀' → Prop) :
    (∃ val', (F.case h).Reading C' ⟨s₀', win⟩ val' ∧ P val') ↔ ∃ val, h.Reading C ⟨s₀, win⟩ val ∧ P (φ val) := by
  constructor
  · rintro ⟨val', hr, hP⟩
    obtain ⟨val, hr', rfl⟩ := (F.reading_case C C' s₀ s₀' φ hch h win val').1 hr
    exact ⟨val, hr', hP⟩
  · rintro ⟨val, hr, hP⟩
    exact ⟨φ val, (F.reading_case C C' s₀ s₀' φ hch h win (φ val)).2 ⟨val, hr, rfl⟩, hP⟩

/-! ### Composition -/

/-- Maps compose. -/
def comp {X : Type x} {D'' : Dyn T X} {Ev'' : O → X → X → Prop} (G : HistMap D' Ev' D'' Ev'') :
    HistMap D Ev D'' Ev'' where
  f := fun v => G.f (F.f v)
  formed := fun x hx => G.formed _ (F.formed x hx)
  seg := fun hab hp => G.seg hab (F.seg hab hp)
  step := fun o x y h => G.step o _ _ (F.step o x y h)

/-- The image under a composite is the image of the image. -/
theorem hist_comp {X : Type x} {D'' : Dyn T X} {Ev'' : O → X → X → Prop} (G : HistMap D' Ev' D'' Ev'') :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (F.comp G).hist h = G.hist (F.hist h)
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := hist_comp G rest
    simp only [hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := hist_comp G rest
    simp only [hist] at ih ⊢
    rw [ih]
    rfl

end HistMap

end Transport

end ASIMath.Inquiry
