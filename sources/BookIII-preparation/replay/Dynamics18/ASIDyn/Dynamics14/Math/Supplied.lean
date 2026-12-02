import ASIDyn.Dynamics14.Math.Sides
import ASIDyn.Dynamics12.Math.ActualHistory

/-!
# ASIDyn.Dynamics14.Math.Supplied — from a supplied, realized word back to an actual history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 construction.  Generic.

## The direction

`Bridge` goes from an actual history to its retained word.  Here a word is SUPPLIED: time-chained (inherited
`KChain`) and realized at the key `π` (inherited `OpRealizes`).  Its segment profiles are constrained by the
realization only on their own intervals.

## Results

* `Tracks π ms h`: the history `h` has the event pieces of `ms` with their readouts, as many pieces, and its
  retained word READS exactly what `ms` reads at every time.  Its timed operations follow (`Tracks.ops`).  That is
  all it carries.  It is a relation between a history and ANY word: it does not say the word is time-chained, and it
  does not carry the order of the segment pieces or the first and last value (a retained word with two segment
  pieces exchanged is still tracked by its history: separated review, probe `P06`).  For a REALIZED word those come
  from the realization: `firstVal_of_realizes`, `lastVal_of_realizes`.
* `hist_of_realizes_tracks` (**supplied word to actual, every key**): a time-chained realization has an actual
  history that tracks the word.  The recursion is the one of Dynamics13's `hist_of_realizes`, run again with the
  stronger conclusion; that theorem's statement is the consequence `Tracks.ops` of this one.
  `hist_of_realizes_reads`, `hist_of_realizes_visits` are unpacked forms.
* `Tracks.readsFrom`: with the start stamp and retained start value supplied, the supplied word reads `k` at `t`
  exactly when the tracking history visits at `t` a present with retained value `k`.  `realizes_nil_iff`,
  `tracks_nil`: the EMPTY realization is one formed present at one instant; its history is `done`, it reads nothing
  unanchored, and anchored it reads its one retained value at its one instant.
* **Whole words.**  Equal readings do not make equal words.  `InRange π ms`: every segment profile of `ms` takes
  its values, at every time, in the range of the key.  `Hist.word_inRange`: every retained word of an actual
  history is in range.  `hist_of_realizes_word`: a realized, time-chained word that is in range IS the retained
  word of an actual history (the realizing segment is changed only off its interval, where the law does not read
  it: `ILaw.ext`; the change is chosen classically).  `word_iff_inRange`: so, for a realized time-chained word,
  being a retained word of an actual history is exactly being in range.  `inRange_of_surjective` covers every
  surjective key; `inRange_id` the identity key, where the statement is Dynamics13's `hist_of_realizes_id` (which
  has a direct proof without choice and is the one used below).
* `lawful_iff_hist`, `lawful_reads_iff_visits`: the Dynamics12 `Lawful` words are exactly the identity-key words of
  Dynamics13 histories, and a nonempty lawful word's readings are the visits of the history it presents.  This is
  an equality of the two sets of words, not a bijection of cases: the empty word is the word of every `done`, so
  it does not fix the present (separated review, probe `P06`).
* **The limit.**  `not_word_of_offRange`: a word with one profile value outside the range of the key is the
  retained word of no history.  `offInterval_realizes`: any profile that agrees with the realized one on the
  interval is still realized.  `exists_realized_not_word`: so, from any history that begins with a segment, a value
  outside the range of the key and an instant outside that segment's interval, there is a realized, time-chained,
  tracked word that is the retained word of no history.
* **Attainable sets.**  `attain_has_tracking_hist` (every key): each attainable pair is tracked by an actual
  history from the same start with the same retained end.  The tracking history's own word need not lie in the
  class `W`, so this is not an equality of sets "up to tracking": for the class of one off-range word the
  attainable set has a member and the set of retained futures is empty (separated review, probe `P06`).
  `histFutures_eq_attain_of_inRange`, `histFutures_eq_attain_of_surjective`: on a class of in-range words, in
  particular at a surjective key, the attainable set of Dynamics07 IS the set of retained futures of actual
  histories.  `not_mem_histFutures_of_offRange`: an attainable pair whose word leaves the range is not such a
  future, so at a key that is not surjective the inclusion `histFutures ⊆ attain` can be strict.

Scope.  `InRange` is a condition on the supplied word, not on the dynamics.  Nothing here says a coarser key fits
(`SegFit`, `OpFitAt` are not used).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
open ASIMath.Dynamics.ActualHistory (Lawful)

universe u v w z

section Supplied
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-! ## Tracking -/

/-- **The history tracks the word**: the same event pieces with their readouts, the same number of pieces, and
the same readings at every time.  Nothing is said about the order of segment pieces or about time-chaining. -/
structure Tracks (π : V → K) (ms : List (OpPiece T K O)) {a c : T} {x y : V} (h : Hist D Ev a c x y) : Prop where
  evts : evts (h.word π) = evts ms
  length : (h.word π).length = ms.length
  reads : ∀ t k, Reads (h.word π) t k ↔ Reads ms t k

/-- A history tracks its own retained word. -/
theorem Tracks.self (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) : Tracks π (h.word π) h :=
  ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

/-- **A tracking history has the timed operations of the word.**  (Derived from the event pieces: separated review,
probe `P06`.) -/
theorem Tracks.ops {ms : List (OpPiece T K O)} {a c : T} {x y : V} {h : Hist D Ev a c x y} (ht : Tracks π ms h) :
    h.ops = opsOf ms := by
  rw [← Hist.opsOf_word π h, ← evts_stamp (h.word π), ht.evts, evts_stamp ms]

/-- The empty realization: `done` tracks the empty word. -/
theorem tracks_nil (a : T) (x : V) (hx : D.Φ x) :
    Tracks π ([] : List (OpPiece T K O)) (Hist.done (Ev := Ev) a x hx) :=
  ⟨rfl, rfl, fun _ _ => Iff.rfl⟩

/-- A realizing segment in front of a tracking tail tracks the word with the supplied profile in front: the two
profiles agree on the interval, and a segment piece is read only there. -/
theorem Tracks.seg {a b c : T} {x y : V} {q : T → K} {ms : List (OpPiece T K O)} {p : T → V} (hab : a ≤ b)
    (hp : D.L.Adm a b p) (hx : p a = x) (hag : Agree a b (fun t => π (p t)) q) {rest : Hist D Ev b c (p b) y}
    (ht : Tracks π ms rest) : Tracks π (OpPiece.seg a b q :: ms) (Hist.seg p hab hp hx rest) where
  evts := ht.evts
  length := congrArg Nat.succ ht.length
  reads := fun t k =>
    or_congr
      ⟨fun ⟨h1, h2, e⟩ => ⟨h1, h2, (hag t h1 h2).symm.trans e⟩,
        fun ⟨h1, h2, e⟩ => ⟨h1, h2, (hag t h1 h2).trans e⟩⟩
      (ht.reads t k)

/-- A realizing step in front of a tracking tail tracks the word with its event piece in front. -/
theorem Tracks.evt {a c : T} {x z y : V} {o : O} {ms : List (OpPiece T K O)} (hE : Ev o x z)
    {rest : Hist D Ev a c z y} (ht : Tracks π ms rest) :
    Tracks π (OpPiece.evt a o (π x) (π z) :: ms) (Hist.evt o hE rest) where
  evts := congrArg (List.cons _) ht.evts
  length := congrArg Nat.succ ht.length
  reads := fun t k => or_congr Iff.rfl (ht.reads t k)

/-- Two lists of equal length are empty together. -/
private theorem nil_iff_of_length_eq {α : Type u} {β : Type v} {l : List α} {l' : List β} (h : l.length = l'.length) :
    l = [] ↔ l' = [] := by
  cases l <;> cases l' <;> simp_all

/-- A tracking history has a piece exactly when the word has one. -/
theorem Tracks.nil_iff {ms : List (OpPiece T K O)} {a c : T} {x y : V} {h : Hist D Ev a c x y}
    (ht : Tracks π ms h) : h.word π = [] ↔ ms = [] :=
  nil_iff_of_length_eq ht.length

/-- **Supplied word to actual history, with the anchor**: the supplied word, anchored at the start stamp and the
retained start value, reads `k` at `t` exactly when the tracking history visits at `t` a present with retained
value `k`.  Covers the empty word. -/
theorem Tracks.readsFrom {ms : List (OpPiece T K O)} {a c : T} {x y : V} {h : Hist D Ev a c x y}
    (ht : Tracks π ms h) (t : T) (k : K) : ReadsFrom a (π x) ms t k ↔ ∃ v, h.Visits t v ∧ π v = k := by
  refine Iff.trans ?_ (Hist.readsFrom_word_iff π h t k)
  exact or_congr (ht.reads t k).symm
    ⟨fun hh => ⟨ht.nil_iff.2 hh.1, hh.2⟩, fun hh => ⟨ht.nil_iff.1 hh.1, hh.2⟩⟩

/-- For a nonempty supplied word no anchor is needed. -/
theorem Tracks.reads_iff_visits {ms : List (OpPiece T K O)} {a c : T} {x y : V} {h : Hist D Ev a c x y}
    (ht : Tracks π ms h) (hne : ms ≠ []) (t : T) (k : K) : Reads ms t k ↔ ∃ v, h.Visits t v ∧ π v = k :=
  (readsFrom_of_ne_nil hne).symm.trans (ht.readsFrom t k)

/-! ## Supplied word to actual history -/

/-- **The empty realization, explicitly**: an empty word is time-chained and realized exactly when the two stamps
are one instant, the two presents are one present, and that present is formed. -/
theorem realizes_nil_iff {a c : T} {x y : V} :
    (KChain a (([] : List (OpPiece T K O)).map OpPiece.forget) c ∧ OpRealizes D Ev π [] x y) ↔
      a = c ∧ x = y ∧ D.Φ x :=
  Iff.rfl

/-- **The first value of a realized word is the retained value of its start**, the empty word through the
supplied anchor. -/
theorem firstVal_of_realizes : ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y →
    firstVal (π x) ms = π x
  | [], _, _, _ => rfl
  | OpPiece.seg a b q :: _, x, _, hr => by
    obtain ⟨p, hab, -, hpa, hag, -⟩ := hr
    show q a = π x
    rw [← hpa]
    exact (hag a (tle_refl a) hab).symm
  | OpPiece.evt _ _ k _ :: _, x, _, hr => by
    obtain ⟨_, -, hk, -, -⟩ := hr
    exact (show π x = k from hk).symm

/-- **The last value of a realized word is the retained value of its end.** -/
theorem lastVal_of_realizes : ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y →
    lastVal (π x) ms = π y
  | [], _, _, hr => congrArg π hr.1
  | OpPiece.seg a b q :: ms, _, y, hr => by
    obtain ⟨p, hab, -, -, hag, hr'⟩ := hr
    have hb : π (p b) = q b := hag b hab (tle_refl b)
    show lastVal (q b) ms = π y
    rw [← hb]
    exact lastVal_of_realizes ms (p b) y hr'
  | OpPiece.evt _ _ _ l :: ms, _, y, hr => by
    obtain ⟨z, -, -, hl, hr'⟩ := hr
    show lastVal l ms = π y
    rw [← (show π z = l from hl)]
    exact lastVal_of_realizes ms z y hr'

/-- **Every time-chained labelled realization has an actual history that tracks the supplied word.**  The history
is built from the realizing presents themselves; the supplied profiles are kept on their intervals, which is where
they are read. -/
theorem hist_of_realizes_tracks :
    ∀ (ms : List (OpPiece T K O)) (a c : T) (x y : V), KChain a (ms.map OpPiece.forget) c →
      OpRealizes D Ev π ms x y → ∃ h : Hist D Ev a c x y, Tracks π ms h
  | [], a, c, x, y, hc, hr => by
    obtain ⟨rfl, hx⟩ := hr
    have hc' : a = c := hc
    subst hc'
    exact ⟨Hist.done a x hx, tracks_nil a x hx⟩
  | OpPiece.seg a' b q :: ms, a, c, x, y, hc, hr => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨p, hab, hp, hpa, hag, hr'⟩ := hr
    obtain ⟨h, ht⟩ := hist_of_realizes_tracks ms b c (p b) y hc' hr'
    exact ⟨Hist.seg p hab hp hpa h, Tracks.seg hab hp hpa hag ht⟩
  | OpPiece.evt a' o k l :: ms, a, c, x, y, hc, hr => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨z, hE, hk, hl, hr'⟩ := hr
    obtain ⟨h, ht⟩ := hist_of_realizes_tracks ms a c z y hc' hr'
    subst hk hl
    exact ⟨Hist.evt o hE h, Tracks.evt hE ht⟩

/-- The same, unpacked: same timed operations, same event pieces, same readings at every time. -/
theorem hist_of_realizes_reads (ms : List (OpPiece T K O)) (a c : T) (x y : V)
    (hc : KChain a (ms.map OpPiece.forget) c) (hr : OpRealizes D Ev π ms x y) :
    ∃ h : Hist D Ev a c x y, h.ops = opsOf ms ∧ evts (h.word π) = evts ms ∧
      ∀ t k, Reads (h.word π) t k ↔ Reads ms t k := by
  obtain ⟨h, ht⟩ := hist_of_realizes_tracks ms a c x y hc hr
  exact ⟨h, ht.ops, ht.evts, ht.reads⟩

/-- The supplied word's readings are visits of an actual history with the same timed operations: the anchored
form, for every supplied word, the empty one included. -/
theorem hist_of_realizes_visits (ms : List (OpPiece T K O)) (a c : T) (x y : V)
    (hc : KChain a (ms.map OpPiece.forget) c) (hr : OpRealizes D Ev π ms x y) :
    ∃ h : Hist D Ev a c x y, h.ops = opsOf ms ∧
      ∀ t k, ReadsFrom a (π x) ms t k ↔ ∃ v, h.Visits t v ∧ π v = k := by
  obtain ⟨h, ht⟩ := hist_of_realizes_tracks ms a c x y hc hr
  exact ⟨h, ht.ops, ht.readsFrom⟩

/-! ## Whole words: the range condition -/

/-- **In range**: every segment profile of the word takes, at every time, a value of the key. -/
def InRange (π : V → K) (ms : List (OpPiece T K O)) : Prop :=
  ∀ a b q, OpPiece.seg a b q ∈ ms → ∀ t, ∃ v, π v = q t

theorem InRange.tail {m : OpPiece T K O} {ms : List (OpPiece T K O)} (h : InRange π (m :: ms)) : InRange π ms :=
  fun a b q hm => h a b q (List.mem_cons_of_mem _ hm)

/-- At a surjective key every word is in range. -/
theorem inRange_of_surjective (hπ : ∀ k, ∃ v, π v = k) (ms : List (OpPiece T K O)) : InRange π ms :=
  fun _ _ q _ t => hπ (q t)

/-- At the identity key every word is in range. -/
theorem inRange_id (ms : List (OpPiece T V O)) : InRange (id : V → V) ms :=
  inRange_of_surjective (fun k => ⟨k, rfl⟩) ms

/-- **Every retained word of an actual history is in range.** -/
theorem Hist.word_inRange (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), InRange π (h.word π)
  | _, _, _, _, Hist.done _ _ _ => fun _ _ _ hm => absurd hm List.not_mem_nil
  | _, _, _, _, Hist.seg p _ _ _ rest => fun a' b' q hm t => by
    rcases List.mem_cons.1 hm with e | hm'
    · injection e with _ _ hq
      exact ⟨p t, (congrFun hq t).symm⟩
    · exact Hist.word_inRange π rest a' b' q hm' t
  | _, _, _, _, Hist.evt _ _ rest => fun a' b' q hm t => by
    rcases List.mem_cons.1 hm with e | hm'
    · cases e
    · exact Hist.word_inRange π rest a' b' q hm' t

/-- **Patching a segment off its interval.**  A realizing segment whose retained profile agrees with `q` on the
interval can be replaced by an admissible segment, equal to it on the interval, whose retained profile is `q` at
every time, provided every value of `q` is a value of the key. -/
theorem exists_patched_segment {a b : T} {p : T → V} {q : T → K} (hp : D.L.Adm a b p)
    (hag : Agree a b (fun t => π (p t)) q) (hq : ∀ t, ∃ v, π v = q t) :
    ∃ p' : T → V, D.L.Adm a b p' ∧ (∀ t, a ≤ t → t ≤ b → p' t = p t) ∧ ∀ t, π (p' t) = q t := by
  classical
  refine ⟨fun t => if a ≤ t ∧ t ≤ b then p t else Classical.choose (hq t), ?_, ?_, ?_⟩
  · exact D.L.ext (fun t h1 h2 => (ite_eq_left ⟨h1, h2⟩).symm) hp
  · exact fun t h1 h2 => ite_eq_left ⟨h1, h2⟩
  · intro t
    by_cases ht : a ≤ t ∧ t ≤ b
    · beta_reduce
      rw [ite_eq_left ht]
      exact hag t ht.1 ht.2
    · beta_reduce
      rw [ite_eq_right ht]
      exact Classical.choose_spec (hq t)

/-- **A realized, time-chained word that is in range is the retained word of an actual history.** -/
theorem hist_of_realizes_word :
    ∀ (ms : List (OpPiece T K O)) (a c : T) (x y : V), KChain a (ms.map OpPiece.forget) c →
      OpRealizes D Ev π ms x y → InRange π ms → ∃ h : Hist D Ev a c x y, h.word π = ms
  | [], a, c, x, y, hc, hr, _ => by
    obtain ⟨rfl, hx⟩ := hr
    have hc' : a = c := hc
    subst hc'
    exact ⟨Hist.done a x hx, rfl⟩
  | OpPiece.seg a' b q :: ms, a, c, x, y, hc, hr, hR => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨p, hab, hp, hpa, hag, hr'⟩ := hr
    obtain ⟨p', hp', hpp', hπ⟩ := exists_patched_segment hp hag (hR a b q List.mem_cons_self)
    have hp'a : p' a = x := (hpp' a (tle_refl a) hab).trans hpa
    have hp'b : p b = p' b := (hpp' b hab (tle_refl b)).symm
    rw [hp'b] at hr'
    obtain ⟨h, e⟩ := hist_of_realizes_word ms b c (p' b) y hc' hr' hR.tail
    refine ⟨Hist.seg p' hab hp' hp'a h, ?_⟩
    show OpPiece.seg a b (fun t => π (p' t)) :: h.word π = OpPiece.seg a b q :: ms
    rw [e, funext hπ]
  | OpPiece.evt a' o k l :: ms, a, c, x, y, hc, hr, hR => by
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨z, hE, hk, hl, hr'⟩ := hr
    obtain ⟨h, e⟩ := hist_of_realizes_word ms a c z y hc' hr' hR.tail
    subst hk hl
    refine ⟨Hist.evt o hE h, ?_⟩
    show OpPiece.evt a o (π x) (π z) :: h.word π = OpPiece.evt a o (π x) (π z) :: ms
    rw [e]

/-- **For a realized time-chained word, being the retained word of an actual history is being in range.** -/
theorem word_iff_inRange {ms : List (OpPiece T K O)} {a c : T} {x y : V}
    (hc : KChain a (ms.map OpPiece.forget) c) (hr : OpRealizes D Ev π ms x y) :
    (∃ h : Hist D Ev a c x y, h.word π = ms) ↔ InRange π ms :=
  ⟨fun ⟨h, e⟩ => e ▸ Hist.word_inRange π h, hist_of_realizes_word ms a c x y hc hr⟩

/-- **The Dynamics12 `Lawful` words are exactly the identity-key words of Dynamics13 histories.**  A word is
`Lawful` (time-chained and realized at the identity key) exactly when it is the identity-key word of an actual
history.  An equality of sets of words, not a bijection of cases: the empty word is the word of every `done`.
Uses the inherited `hist_of_realizes_id`. -/
theorem lawful_iff_hist {a c : T} {w : List (OpPiece T V O)} :
    Lawful D Ev a c w ↔ ∃ (x y : V) (h : Hist D Ev a c x y), h.word id = w := by
  constructor
  · rintro ⟨hc, x, y, hr⟩
    obtain ⟨h, e⟩ := hist_of_realizes_id w a c x y hc hr
    exact ⟨x, y, h, e⟩
  · rintro ⟨x, y, h, e⟩
    rw [← e]
    exact ⟨h.chain id, x, y, h.realizes id⟩

/-- **The readings of a nonempty lawful word are the visits of the history it presents.** -/
theorem lawful_reads_iff_visits {a c : T} {w : List (OpPiece T V O)} (hl : Lawful D Ev a c w) (hne : w ≠ []) :
    ∃ (x y : V) (h : Hist D Ev a c x y), h.word id = w ∧ ∀ t v, Reads w t v ↔ h.Visits t v := by
  obtain ⟨x, y, h, e⟩ := lawful_iff_hist.1 hl
  refine ⟨x, y, h, e, fun t v => ?_⟩
  have hne' : h.word id ≠ [] := by rw [e]; exact hne
  rw [← e, Hist.reads_word_iff id h hne' t v]
  exact ⟨fun ⟨u, hu, eu⟩ => (show u = v from eu) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

/-- **The limit on whole words**: a word with a profile value outside the range of the key is the retained word of
no actual history, whatever its start, stop and span. -/
theorem not_word_of_offRange {ms : List (OpPiece T K O)} {a₁ b₁ : T} {q : T → K}
    (hm : OpPiece.seg a₁ b₁ q ∈ ms) {t₀ : T} (hoff : ∀ v, π v ≠ q t₀) {a c : T} {x y : V}
    (h : Hist D Ev a c x y) : h.word π ≠ ms := fun e => by
  have hR : InRange π ms := e ▸ Hist.word_inRange π h
  obtain ⟨v, hv⟩ := hR a₁ b₁ q hm t₀
  exact hoff v hv

/-- **A profile changed off its interval is still realized.**  If `q` agrees with the retained profile of the
first segment of a history on that segment's interval, the word with `q` in front is realized by the same presents
and time-chained, and the history tracks it. -/
theorem offInterval_realizes {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
    (rest : Hist D Ev b c (p b) y) (q : T → K) (hq : Agree a b (fun t => π (p t)) q) :
    OpRealizes D Ev π (OpPiece.seg a b q :: rest.word π) x y ∧
      KChain a ((OpPiece.seg a b q :: rest.word π).map OpPiece.forget) c ∧
      Tracks π (OpPiece.seg a b q :: rest.word π) (Hist.seg p hab hp hx rest) :=
  ⟨⟨p, hab, hp, hx, hq, rest.realizes π⟩, ⟨rfl, rest.chain π⟩, Tracks.seg hab hp hx hq (Tracks.self π rest)⟩

/-- **A realized word that is no retained word exists whenever the key misses a value and time has an instant
off the first segment.**  From a history that begins with a segment on `[a, b]`, a retained value `k₀` that is the
retained value of no present, and an instant `t₀` outside `[a, b]`: there is a word that is realized from the same
start to the same end, time-chained, tracked by the history, and the retained word of no actual history.
(Adopted from the separated review, `REVIEW_DYN14_A`, probe `P06`.) -/
theorem exists_realized_not_word {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
    (rest : Hist D Ev b c (p b) y) {t₀ : T} (ht₀ : ¬ (a ≤ t₀ ∧ t₀ ≤ b)) {k₀ : K} (hk : ∀ v, π v ≠ k₀) :
    ∃ ms : List (OpPiece T K O), OpRealizes D Ev π ms x y ∧ KChain a (ms.map OpPiece.forget) c ∧
      Tracks π ms (Hist.seg p hab hp hx rest) ∧
      ∀ {a' c' : T} {x' y' : V} (h' : Hist D Ev a' c' x' y'), h'.word π ≠ ms := by
  classical
  have hq : Agree a b (fun t => π (p t)) (fun t => if a ≤ t ∧ t ≤ b then π (p t) else k₀) :=
    fun t h1 h2 => (ite_eq_left ⟨h1, h2⟩).symm
  have hoff : (fun t => if a ≤ t ∧ t ≤ b then π (p t) else k₀) t₀ = k₀ := ite_eq_right ht₀
  obtain ⟨hr, hc, htr⟩ := offInterval_realizes p hab hp hx rest _ hq
  refine ⟨_, hr, hc, htr, fun h' => ?_⟩
  exact not_word_of_offRange List.mem_cons_self (t₀ := t₀) (fun v hv => hk v (hv.trans hoff)) h'

/-! ## Attainable sets of Dynamics07 -/

section Attain
variable {a c : T}

/-- **Every key**: an attainable pair is tracked by an actual history from the same start with the same retained
end (same event readouts, hence same timed operations, and same readings).  The history's own word need not lie in
`W`. -/
theorem attain_has_tracking_hist {W : List (OpPiece T K O) → Prop} {x : V} {m : List (OpPiece T K O) × K}
    (hm : m ∈ attain D Ev π a c W x) : ∃ (y : V) (h : Hist D Ev a c x y), π y = m.2 ∧ Tracks π m.1 h := by
  obtain ⟨-, hc, y, hr, hy⟩ := RecordBridge.mem_attain.1 hm
  obtain ⟨h, ht⟩ := hist_of_realizes_tracks m.1 a c x y hc hr
  exact ⟨y, h, hy, ht⟩

/-- On a class of in-range words every attainable pair is a retained future of an actual history. -/
theorem attain_subset_histFutures_of_inRange (W : List (OpPiece T K O) → Prop) (hW : ∀ ms, W ms → InRange π ms)
    (x : V) : attain D Ev π a c W x ⊆ histFutures D Ev π a c W x := by
  rintro ⟨ms, k⟩ hm
  obtain ⟨hWm, hc, y, hr, hy⟩ := RecordBridge.mem_attain.1 hm
  obtain ⟨h, e⟩ := hist_of_realizes_word ms a c x y hc hr (hW ms hWm)
  refine ⟨y, h, ?_, ?_⟩
  · rw [e]
    exact hWm
  · have hy' : π y = k := hy
    rw [e, hy']

/-- **On a class of in-range words the attainable set is the set of retained futures of actual histories.** -/
theorem histFutures_eq_attain_of_inRange (W : List (OpPiece T K O) → Prop) (hW : ∀ ms, W ms → InRange π ms)
    (x : V) : histFutures D Ev π a c W x = attain D Ev π a c W x :=
  Set.Subset.antisymm (histFutures_subset_attain W x) (attain_subset_histFutures_of_inRange W hW x)

/-- **At a surjective key the two sets are equal for every class.**  The identity key is the instance
`histFutures_eq_attain_id` of Dynamics13. -/
theorem histFutures_eq_attain_of_surjective (hπ : ∀ k, ∃ v, π v = k) (W : List (OpPiece T K O) → Prop) (x : V) :
    histFutures D Ev π a c W x = attain D Ev π a c W x :=
  histFutures_eq_attain_of_inRange W (fun ms _ => inRange_of_surjective hπ ms) x

/-- **The limit on attainable sets**: a pair whose word has a profile value outside the range of the key is not a
retained future of an actual history, in any class. -/
theorem not_mem_histFutures_of_offRange {W : List (OpPiece T K O) → Prop} {x : V} {ms : List (OpPiece T K O)}
    {k : K} {a₁ b₁ : T} {q : T → K} (hm : OpPiece.seg a₁ b₁ q ∈ ms) {t₀ : T} (hoff : ∀ v, π v ≠ q t₀) :
    (ms, k) ∉ histFutures D Ev π a c W x := by
  rintro ⟨y, h, -, e⟩
  exact not_word_of_offRange hm hoff h (congrArg Prod.fst e).symm

end Attain

end Supplied

end ASIMath.Inquiry
