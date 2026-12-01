import Cascade.Standin

/-!
# Cascade.Standin.Summary — a question-sufficient summary of an *unknown* interior

The weighted port summary `Combined.summary` needs a **known** finite interior.  For a stand-in whose
interior is unknown (unknown members, edges and topology within the declared universe) the
following object substitutes for the structure under an explicit question contract:

* contract: positive-length route questions between one port `s` and one port `t`, gate-free,
  with bound `ℓ ≤ ℓmax`;
* data: for each port pair, `thrHi` (least bound at which `yes` becomes **possible**) and
  `thrLo` (least bound at which `yes` becomes **certain**), each `none` if not reached by
  `ℓmax`.

`summary_exact` proves that the stand-in's possible answers for every question in the contract
are read off the two thresholds.  A threshold is a walk length, **not** adjacency (a threshold
of 2 says a two-segment passage is possible, not that the ports touch).  Questions outside the
contract (larger bounds, sets of ports with correlations across pairs, gated meanings, member
counts) are not answered by the summary.

**Applicability.**  `summarize` does not check that a port is known to exist; `summary_exact` is
a statement about the edge-only predicate.  The
guarded `summarizeG` gives thresholds only for ports known present (`declined` otherwise),
separates `gated` / `inconsistent` constructions from a valid (possibly empty) summary, and its
reader `readG` is proved to give exactly `ask`'s outcome class (`summarizeG_ask`).
-/

namespace Cascade.Standin.Summary
open Cascade Prep Reduce Combined Cascade.Standin

variable {n : Nat}

theorem ulinkQ_mono_bound {ℓ ℓ' : Nat} (h : ℓ ≤ ℓ') {S T : List (Fin n)} {es : List GEdge} :
    ULinkQ n ℓ S T es → ULinkQ n ℓ' S T es := by
  rintro ⟨a, ha, z, hz, k, h1, h2, w⟩; exact ⟨a, ha, z, hz, k, h1, by omega, w⟩

/-- Least bound `< ℓmax + 1` with a route on `es`. -/
def thr (es : List GEdge) (s t : Fin n) (ℓmax : Nat) : Option Nat :=
  firstIdx (fun ℓ => routeB n es [s] [t] ℓ) (ℓmax + 1)

/-- **Threshold reading** of a bounded route question. -/
theorem thr_spec (es : List GEdge) (s t : Fin n) {ℓ ℓmax : Nat} (hℓ : ℓ ≤ ℓmax) :
    ULinkQ n ℓ [s] [t] es ↔ ∃ d, thr es s t ℓmax = some d ∧ d ≤ ℓ := by
  constructor
  · intro hq
    cases hf : thr es s t ℓmax with
    | some d =>
      refine ⟨d, rfl, ?_⟩
      by_contra hlt
      have := ((firstIdx_spec _ _ d).mp hf).2.2 ℓ (by omega)
      rw [routeB_iff.mpr hq] at this; cases this
    | none =>
      exfalso
      have := (firstIdx_none _ (ℓmax + 1)).mp hf ℓ (by omega)
      rw [routeB_iff.mpr hq] at this; cases this
  · rintro ⟨d, hd, hle⟩
    exact ulinkQ_mono_bound hle (routeB_iff.mp ((firstIdx_spec _ _ d).mp hd).2.1)

/-- The summary entry of one port pair: `(thrLo, thrHi)`. -/
def entry (p : Standin n) (s t : Fin n) (ℓmax : Nat) : Option Nat × Option Nat :=
  (thr p.known s t ℓmax, thr p.hiN s t ℓmax)

/-- The summary over all port pairs.  Only formed for a consistent, gate-free stand-in (an
inconsistent stand-in has no completions, and its thresholds would mean nothing). -/
def summarize (p : Standin n) (ℓmax : Nat) : List ((Fin n × Fin n) × (Option Nat × Option Nat)) :=
  if p.loOK && p.ungated then
    p.ports.flatMap (fun s => p.ports.map (fun t => ((s, t), entry p s t ℓmax)))
  else []

/-- **Exactness of the unknown-interior summary** for its contract: over the completions of a
consistent stand-in, `yes` is possible iff the upper threshold is reached by `ℓ`, and `no` is
possible iff the lower threshold is not. -/
theorem summary_exact (p : Standin n) (hok : p.loOK = true) (s t : Fin n) {ℓ ℓmax : Nat}
    (hℓ : ℓ ≤ ℓmax) :
    ((∃ c ∈ p.Γ, ULinkQ n ℓ [s] [t] c.2) ↔ ∃ d, (entry p s t ℓmax).2 = some d ∧ d ≤ ℓ) ∧
    ((∃ c ∈ p.Γ, ¬ ULinkQ n ℓ [s] [t] c.2) ↔ ¬ ∃ d, (entry p s t ℓmax).1 = some d ∧ d ≤ ℓ) := by
  have hhi : (∃ P, (P, p.hiN) ∈ p.Γ) :=
    (edges_family p _).mpr ⟨hok, known_sub_hiN p hok, fun e he => he⟩
  have hlo : (∃ P, (P, p.known) ∈ p.Γ) :=
    (edges_family p _).mpr ⟨hok, fun e he => he, known_sub_hiN p hok⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hq⟩
    obtain ⟨_, _, hsub⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact (thr_spec p.hiN s t hℓ).mp (ulinkQ_mono hsub hq)
  · intro h
    obtain ⟨P, hP⟩ := hhi
    exact ⟨_, hP, (thr_spec p.hiN s t hℓ).mpr h⟩
  · rintro ⟨c, hc, hq⟩ h
    obtain ⟨_, hkn, _⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact hq (ulinkQ_mono hkn ((thr_spec p.known s t hℓ).mpr h))
  · intro h
    obtain ⟨P, hP⟩ := hlo
    exact ⟨_, hP, fun hq => h ((thr_spec p.known s t hℓ).mp hq)⟩

/-! ## The applicability-aware summary

`summarize` checks consistency and gate-freedom but not that a port is **known to exist**, so it
can emit thresholds for a possibly absent port although `ask` declines that route question
(`summarize_unguarded_example`).  `summary_exact` above is a correct statement about the
edge-only predicate `ULinkQ`; it is not, on its own, parity with the answering procedure.

The guarded form below:

* distinguishes an **invalid or unsupported construction** (`GSummary.gated`: outside the
  gate-free class; `GSummary.inconsistent`: the declarations admit no completion) from a **valid**
  summary `ok es`, which may be empty (`summarizeG_ok_nil_iff`: no ports);
* gives thresholds **only** for pairs of ports known present (`gentry`), and `declined` otherwise:
  nonexistence is never read as a negative route answer;
* has a reader `readG` whose verdict is exactly `ask`'s outcome class for every pair of ports and
  every `ℓ ≤ ℓmax` (`summarizeG_ask`), including `declined ↔ ask declines`.
-/

/-- One guarded entry. -/
inductive GEntry where
  /-- both ports are known present: the two thresholds (`thrLo` on `known`, `thrHi` on `hiN`). -/
  | thresholds (lo hi : Option Nat)
  /-- a port's existence is unsettled: the route question's presupposition is not supplied; no
  threshold is given and the answering procedure declines. -/
  | declined
  deriving Repr, DecidableEq

/-- Result of the guarded construction. -/
inductive GSummary (n : Nat) where
  /-- outside the gate-free class (not a summary). -/
  | gated
  /-- the declared facts admit no completion (not a summary, and not an empty one). -/
  | inconsistent
  /-- a valid summary (possibly empty: no ports). -/
  | ok (entries : List ((Fin n × Fin n) × GEntry))
  deriving Repr, DecidableEq

/-- The guarded entry of one port pair. -/
def gentry (p : Standin n) (s t : Fin n) (ℓmax : Nat) : GEntry :=
  if p.endpointsPresent [s] [t] then .thresholds (entry p s t ℓmax).1 (entry p s t ℓmax).2
  else .declined

/-- **The guarded summary** (checks in `ask`'s order: gate-freedom, then consistency). -/
def summarizeG (p : Standin n) (ℓmax : Nat) : GSummary n :=
  if !p.ungated then .gated
  else if !p.loOK then .inconsistent
  else .ok (p.ports.flatMap (fun s => p.ports.map (fun t => ((s, t), gentry p s t ℓmax))))

/-- What a guarded entry says about the route question at bound `ℓ`. -/
inductive Reading where
  | yes
  | no
  | under
  | declined
  deriving Repr, DecidableEq

/-- `o` is reached by the bound `ℓ`. -/
def reachedB (o : Option Nat) (ℓ : Nat) : Bool :=
  match o with
  | some d => decide (d ≤ ℓ)
  | none => false

theorem reachedB_iff (o : Option Nat) (ℓ : Nat) : reachedB o ℓ = true ↔ ∃ d, o = some d ∧ d ≤ ℓ := by
  cases o <;> simp [reachedB]

/-- **The reader**: `yes` possible iff the upper threshold is reached; `no` possible iff the lower
one is not. -/
def readG (e : GEntry) (ℓ : Nat) : Reading :=
  match e with
  | .declined => .declined
  | .thresholds lo hi =>
    if reachedB hi ℓ then (if reachedB lo ℓ then .yes else .under) else .no

/-- The class of an `ask` outcome (witness lists forgotten). -/
def askReading : Outcome → Option Reading
  | .determined true => some .yes
  | .determined false => some .no
  | .underdetermined _ _ => some .under
  | .unsupported _ => some .declined
  | _ => none

theorem routeB_thr (es : List GEdge) (s t : Fin n) {ℓ ℓmax : Nat} (hℓ : ℓ ≤ ℓmax) :
    routeB n es [s] [t] ℓ = reachedB (thr es s t ℓmax) ℓ := by
  apply Bool.eq_iff_iff.mpr
  rw [routeB_iff, reachedB_iff]
  exact thr_spec es s t hℓ

theorem nameable_ports (p : Standin n) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports) :
    p.nameable [s] [t] = true := by
  simp [Standin.nameable, hs, ht]

/-- **Parity of the guarded summary with the answering procedure.**  For a valid summary, every
pair of ports has an entry, and for every bound `ℓ ≤ ℓmax` the entry's reading is exactly the
class of `ask`'s outcome: determined yes, determined no, underdetermined, or declined (an
endpoint not known present). -/
theorem summarizeG_ask (p : Standin n) {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports)
    {ℓ : Nat} (hℓ : ℓ ≤ ℓmax) :
    ((s, t), gentry p s t ℓmax) ∈ es ∧
      askReading (ask p [s] [t] ℓ) = some (readG (gentry p s t ℓmax) ℓ) := by
  unfold summarizeG at hsum
  by_cases hu : p.ungated = true
  · by_cases hok : p.loOK = true
    · simp only [hu, hok, Bool.not_true, Bool.false_eq_true, ite_false, GSummary.ok.injEq] at hsum
      subst hsum
      refine ⟨List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
      have hkn : routeB n p.known [s] [t] ℓ = true → routeB n p.hiN [s] [t] ℓ = true := fun h =>
        routeB_iff.mpr (ulinkQ_mono (known_sub_hiN p hok) (routeB_iff.mp h))
      unfold gentry ask askUngated
      simp only [nameable_ports p hs ht, List.all_cons, List.all_nil, Bool.and_true, Bool.not_true,
        Bool.false_eq_true, ite_false, hu, List.length_cons, List.length_nil]
      by_cases hp : p.endpointsPresent [s] [t] = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.lt_irrefl,
          firstSome, Standin.yesW, Standin.noW, hok, Bool.true_and, readG, entry]
        rw [← routeB_thr p.hiN s t hℓ, ← routeB_thr p.known s t hℓ]
        cases h1 : routeB n p.hiN [s] [t] ℓ <;> cases h2 : routeB n p.known [s] [t] ℓ
        · rfl
        · exact absurd (hkn h2) (by simp [h1])
        · rfl
        · rfl
      · simp only [Bool.not_eq_true] at hp
        simp [hp, readG, askReading]
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false] at hsum
      simp only [Bool.not_eq_true] at hok
      simp [hok] at hsum
  · simp only [Bool.not_eq_true] at hu
    simp [hu] at hsum

/-- An entry is `declined` exactly when a port is not known present. -/
theorem gentry_declined_iff (p : Standin n) (s t : Fin n) (ℓmax : Nat) :
    gentry p s t ℓmax = .declined ↔ p.endpointsPresent [s] [t] = false := by
  unfold gentry
  cases p.endpointsPresent [s] [t] <;> simp

/-- For present ports the guarded entry carries exactly the thresholds of `entry`
(`summary_exact` applies to them). -/
theorem gentry_present (p : Standin n) (s t : Fin n) (ℓmax : Nat)
    (h : p.endpointsPresent [s] [t] = true) :
    gentry p s t ℓmax = .thresholds (entry p s t ℓmax).1 (entry p s t ℓmax).2 := by
  simp [gentry, h]

/-- A gated construction is refused, and `ask` refuses every port question with present ports. -/
theorem summarizeG_gated (p : Standin n) {ℓmax : Nat} (hsum : summarizeG p ℓmax = .gated)
    {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports) (hp : p.endpointsPresent [s] [t] = true)
    (ℓ : Nat) : ∃ why, ask p [s] [t] ℓ = .unsupported why := by
  unfold summarizeG at hsum
  by_cases hu : p.ungated = true
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false] at hsum
    split at hsum <;> cases hsum
  · simp only [Bool.not_eq_true] at hu
    unfold ask askUngated
    simp [nameable_ports p hs ht, hp, hu]

/-- An inconsistent construction is not an empty summary: `ask` reports `noAdmissible` for every
port question with present ports. -/
theorem summarizeG_inconsistent (p : Standin n) {ℓmax : Nat} (hsum : summarizeG p ℓmax = .inconsistent)
    {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports) (hp : p.endpointsPresent [s] [t] = true)
    (ℓ : Nat) : ask p [s] [t] ℓ = .noAdmissible := by
  unfold summarizeG at hsum
  by_cases hu : p.ungated = true
  · by_cases hok : p.loOK = true
    · simp [hu, hok] at hsum
    · simp only [Bool.not_eq_true] at hok
      unfold ask askUngated
      simp [nameable_ports p hs ht, hp, hu, firstSome, Standin.yesW, Standin.noW, hok]
  · simp only [Bool.not_eq_true] at hu
    simp [hu] at hsum

/-- **A valid empty summary** is exactly the case of no ports (gate-free, consistent). -/
theorem summarizeG_ok_nil_iff (p : Standin n) (ℓmax : Nat) :
    summarizeG p ℓmax = .ok [] ↔ p.ungated = true ∧ p.loOK = true ∧ p.ports = [] := by
  unfold summarizeG
  by_cases hu : p.ungated = true
  · by_cases hok : p.loOK = true
    · simp only [hu, hok, Bool.not_true, Bool.false_eq_true, ite_false, GSummary.ok.injEq,
        List.flatMap_eq_nil_iff, List.map_eq_nil_iff, true_and]
      constructor
      · intro h
        cases hp : p.ports with
        | nil => rfl
        | cons a l => exact absurd (h a (by simp [hp])) (by simp [hp])
      · intro h a ha; rw [h] at ha; cases ha
    · simp only [Bool.not_eq_true] at hok; simp [hu, hok]
  · simp only [Bool.not_eq_true] at hu; simp [hu]

/-! ### Reading within the horizon

A summary is built for bounds `ℓ ≤ ℓmax`; `readG` itself takes any bound.  `summarizeH` stores the
horizon with the summary and `HSummary.read` keeps it: beyond it the summary does not answer
(`outsideHorizon`, `summarizeH_read_outside`), within it the reading is `readG`'s and agrees with
`ask` (`summarizeH_read_ask`).  Reading past the horizon with `readG` can give a wrong reading
(`stale_bound`). -/

/-- A reading of a guarded entry, or the statement that the bound lies beyond the summary's. -/
inductive HReading where
  | reading (r : Reading)
  | outsideHorizon (ℓ ℓmax : Nat)
  deriving Repr, DecidableEq

/-- **Read a guarded entry within the horizon `ℓmax` it was built for.** -/
def readGAt (ℓmax : Nat) (e : GEntry) (ℓ : Nat) : HReading :=
  if ℓ ≤ ℓmax then .reading (readG e ℓ) else .outsideHorizon ℓ ℓmax

theorem readGAt_outside {ℓmax ℓ : Nat} (e : GEntry) (h : ℓmax < ℓ) :
    readGAt ℓmax e ℓ = .outsideHorizon ℓ ℓmax := by
  simp [readGAt, Nat.not_le.mpr h]

/-- **A reading within the horizon is `ask`'s.** -/
theorem readGAt_ask (p : Standin n) {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports)
    {ℓ : Nat} {r : Reading} (h : readGAt ℓmax (gentry p s t ℓmax) ℓ = .reading r) :
    askReading (ask p [s] [t] ℓ) = some r := by
  unfold readGAt at h
  split at h
  · rename_i hℓ
    simp only [HReading.reading.injEq] at h
    subst h
    exact (summarizeG_ask p hsum hs ht hℓ).2
  · cases h

/-- A guarded summary together with the horizon it was built for. -/
structure HSummary (n : Nat) where
  horizon : Nat
  summary : GSummary n

/-- **Summarize, keeping the horizon.** -/
def summarizeH (p : Standin n) (ℓmax : Nat) : HSummary n := ⟨ℓmax, summarizeG p ℓmax⟩

/-- **Read a port pair at a bound**, within the stored horizon: `none` when the summary is not
valid or has no entry for the pair. -/
def HSummary.read (S : HSummary n) (s t : Fin n) (ℓ : Nat) : Option HReading :=
  match S.summary with
  | .ok es => (es.find? (fun e => e.1 == (s, t))).map (fun e => readGAt S.horizon e.2 ℓ)
  | _ => none

theorem summarizeG_mem {p : Standin n} {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {e : (Fin n × Fin n) × GEntry} (he : e ∈ es) :
    e.2 = gentry p e.1.1 e.1.2 ℓmax := by
  unfold summarizeG at hsum
  split at hsum
  · cases hsum
  · split at hsum
    · cases hsum
    · cases hsum
      obtain ⟨s', _, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨t', _, rfl⟩ := List.mem_map.mp he'
      rfl

/-- The stored read of a pair of ports is the horizon-keeping read of its entry. -/
theorem summarizeH_read (p : Standin n) {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports) (ℓ : Nat) :
    (summarizeH p ℓmax).read s t ℓ = some (readGAt ℓmax (gentry p s t ℓmax) ℓ) := by
  have hmem := (summarizeG_ask p hsum hs ht (Nat.le_refl ℓmax)).1
  have hsome : (es.find? (fun e => e.1 == (s, t))).isSome := by
    rw [List.find?_isSome]; exact ⟨_, hmem, by simp⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  have hk : e.1 = (s, t) := by simpa using List.find?_some he
  have hv := summarizeG_mem hsum (List.mem_of_find?_eq_some he)
  simp only [HSummary.read, summarizeH, hsum, he, Option.map_some]
  rw [hv, hk]

/-- **A reading of a stored summary is `ask`'s.** -/
theorem summarizeH_read_ask (p : Standin n) {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports)
    {ℓ : Nat} {r : Reading} (h : (summarizeH p ℓmax).read s t ℓ = some (.reading r)) :
    askReading (ask p [s] [t] ℓ) = some r := by
  rw [summarizeH_read p hsum hs ht] at h
  exact readGAt_ask p hsum hs ht (Option.some.inj h)

/-- **Beyond the stored horizon the summary says so.** -/
theorem summarizeH_read_outside (p : Standin n) {ℓmax : Nat} {es : List ((Fin n × Fin n) × GEntry)}
    (hsum : summarizeG p ℓmax = .ok es) {s t : Fin n} (hs : s ∈ p.ports) (ht : t ∈ p.ports)
    {ℓ : Nat} (h : ℓmax < ℓ) : (summarizeH p ℓmax).read s t ℓ = some (.outsideHorizon ℓ ℓmax) := by
  rw [summarizeH_read p hsum hs ht, readGAt_outside _ h]

/-- Two present ports joined through a present middle slot by known edges. -/
def twoStep : Standin 3 :=
  { ports := [0, 1], named := [], presentLo := [0, 1, 2], maybe := [], known := [⟨0, 2, .always⟩, ⟨2, 1, .always⟩],
    possible := [], excluded := [] }

/-- **A stale bound**: built for `ℓmax = 1`, read at bound `2` without the horizon, the entry says
`no`, while `ask` says `yes`; the stored summary says the bound is outside its horizon. -/
theorem stale_bound :
    readG (gentry twoStep 0 1 1) 2 = .no ∧ askReading (ask twoStep [0] [1] 2) = some .yes ∧
      (summarizeH twoStep 1).read 0 1 2 = some (.outsideHorizon 2 1) := by
  decide

/-! ### An unguarded summary that disagrees with `ask`

Two slots, both ports; slot 0 known present, slot 1 possibly present; no edges; bound 2.  The
unguarded summary gives the pair `(0, 1)` the thresholds `(none, none)` (read as "no"), but `ask`
declines because slot 1's existence is unsettled.  The guarded summary declines too. -/

def absentPort : Standin 2 :=
  { ports := [0, 1], named := [], presentLo := [0], maybe := [1], known := [], possible := [],
    excluded := [] }

theorem summarize_unguarded_example :
    ((0, 1), ((none, none) : Option Nat × Option Nat)) ∈ summarize absentPort 2 ∧
      (∃ why, ask absentPort [0] [1] 2 = .unsupported why) ∧
      summarizeG absentPort 2 = .ok [((0, 0), .thresholds none none), ((0, 1), .declined),
        ((1, 0), .declined), ((1, 1), .declined)] ∧
      readG (gentry absentPort 0 1 2) 2 = .declined := by
  refine ⟨by decide, ⟨_, rfl⟩, by decide, by decide⟩

end Cascade.Standin.Summary
