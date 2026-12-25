import Cascade.Observation
import CascadeMemory.Organization.Occupancy.DatedResolution

/-!
# Logs of role-addressed acts under correction and later replacement

Worlds `W`, times `T`, roles `R`, constituents `K`, occupancy history `h : W → T → R → K`.  A log of
acts is a family `L : ι → R × T` of dated role addresses.
* The *dated log* stores `L` itself; its read-out in world `w` is `target h (L i) w`.
* A *constituent log* stores `ks : ι → K`; `constituentLog h w₀ L` is the log resolved at a
  representative admitted history `w₀`.
* A log is *exact on `A`* when its stored entries equal the actual targets in every `w ∈ A`.
* A correction replaces the admitted set `A` by `A'`; a physical replacement changes the
  history after a time.

Results.
* *Constituent logs.*  On a nonempty admitted set a constituent log is exact iff every logged designation is rigid
  there and the recorded occupants are the designated ones (`constExact_iff_rigid`).  With at least two conditions it
  is exact on any admitted set iff, for every condition history, each entry preserves the as-made content of its
  report (`constExact_iff_preserves`).  For one replacement by a different occupant, a log resolved
  under one date is exact for a set of corrected dates iff no entry is dated between that date and a corrected one,
  the earlier of the two included (`constExact_dates_iff`).
* *The dated log* recovers the targets under every correction (`datedLog_recovers`).  A record recovers them iff it
  separates the addresses that some admitted history tells apart (`recovers_iff`, and `recovers_all_corrections_iff`,
  where the decoder may depend on the correction), and the coarsest such record is `canon` (`canon_recovers`,
  `coarsest`).  It can be strictly coarser than the dated log (`Examples.Witnesses.coarser_than_dated`);
  `sameTarget_repl_eq_iff` says when the two coincide.
* *Sequences of acts, physical replacements and corrections* (`Ev`).  Replacements later than an act
  leave the target of its dated entry as it was (`hist_of_laterThan`, `dated_target_stable`).  When every
  replacement after the act is dated later than it, whether a constituent entry is exact at the end
  depends only on the designation when the act was made and on the final admitted set
  (`constituent_final_iff`, `constituent_final_iff_rigid`, `constituent_survives_physical`).  Corrections,
  and replacements dated no later than the act, can falsify the entry
  (`Examples.Witnesses.physical_vs_correction`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Organization.Occupancy.DatedLogs

open DatedResolution
open Attribution (repl)

section Log

variable {W T R K : Type}

/-- Actual target of the role-addressed act `e = (r, t)` in world `w`: the occupant of `r` at
`t`.  This is also the read-out of the dated-log entry `e`. -/
def target (h : W → T → R → K) (e : R × T) (w : W) : K := h w e.2 e.1

/-- A constituent log `ks` of the acts `L` is exact on `A`: every entry is the actual target in
every admitted history. -/
def ConstExact {ι : Type} (A : Set W) (h : W → T → R → K) (L : ι → R × T) (ks : ι → K) :
    Prop :=
  ∀ w ∈ A, ∀ i, target h (L i) w = ks i

/-- The constituent log of `L` resolved at the representative history `w₀`. -/
def constituentLog {ι : Type} (h : W → T → R → K) (w₀ : W) (L : ι → R × T) : ι → K :=
  fun i => target h (L i) w₀

/-! ## Constituent logs -/

theorem constExact_iff_rigid {ι : Type} (A : Set W) (hA : A.Nonempty) (h : W → T → R → K)
    (L : ι → R × T) (ks : ι → K) :
    ConstExact A h L ks ↔
      ∀ i, RigidOn A h (L i).1 (L i).2 ∧ ∃ w ∈ A, target h (L i) w = ks i := by
  constructor
  · intro H i
    refine ⟨fun w hw w' hw' => (H w hw i).trans (H w' hw' i).symm, ?_⟩
    obtain ⟨w₀, hw₀⟩ := hA
    exact ⟨w₀, hw₀, H w₀ hw₀ i⟩
  · intro H w hw i
    obtain ⟨hR, w₁, hw₁, he⟩ := H i
    exact (hR w hw w₁ hw₁).trans he

theorem constExact_iff_preserves {V : Type} [Nontrivial V] {ι : Type} (A : Set W)
    (h : W → T → R → K) (L : ι → R × T) (ks : ι → K) (v : V) :
    ConstExact A h L ks ↔
      ∀ i, ∀ c : W → T → K → V,
        PreservesOn A (asMade h c (L i).1 (L i).2 v) (constituentContent c (ks i) (L i).2 v) := by
  simp_rw [constituent_preserves_iff]
  exact ⟨fun H i w hw => H w hw i, fun H w hw i => H i w hw⟩

/-! ## The dated log, and the coarsest exact record -/

/-- Two dated addresses are equivalent on `U`: same occupant in every history of `U`. -/
def SameTarget (U : Set W) (h : W → T → R → K) (e e' : R × T) : Prop :=
  ∀ w ∈ U, target h e w = target h e' w

/-- A record `enc : ι → M` of the acts `L` *recovers the targets on `U`*: some decoder returns,
from an act's record alone and a history in `U`, the act's actual target there. -/
def Recovers {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) (enc : ι → M) :
    Prop :=
  ∃ dec : M → W → K, ∀ i, ∀ w ∈ U, dec (enc i) w = target h (L i) w

theorem datedLog_recovers {ι : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) :
    Recovers U h L L :=
  ⟨fun e w => target h e w, fun _ _ _ => rfl⟩

theorem recovers_kernel {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T)
    (enc : ι → M) (H : Recovers U h L enc) :
    ∀ i j, enc i = enc j → SameTarget U h (L i) (L j) := by
  obtain ⟨dec, hd⟩ := H
  intro i j he w hw
  rw [← hd i w hw, ← hd j w hw, he]

theorem recovers_iff [Nonempty K] {ι M : Type} (U : Set W) (h : W → T → R → K)
    (L : ι → R × T) (enc : ι → M) :
    Recovers U h L enc ↔ ∀ i j, enc i = enc j → SameTarget U h (L i) (L j) := by
  refine ⟨recovers_kernel U h L enc, fun H => ?_⟩
  obtain ⟨g, hg⟩ := (Observation.resolves_iff_factor (Γ := {p : ι × W | p.2 ∈ U}) (obs := fun p => (enc p.1, p.2))
    (q := fun p => target h (L p.1) p.2)).1 (by
      rintro ⟨i, w⟩ hw ⟨j, _⟩ - e; obtain ⟨e, rfl⟩ := Prod.mk.inj e; exact H i j e w hw)
  exact ⟨fun m w => g (m, w), fun i w hw => (hg (i, w) hw).symm⟩

theorem recovers_all_corrections_iff [Nonempty K] {ι M : Type} (𝒜 : Set (Set W))
    (h : W → T → R → K) (L : ι → R × T) (enc : ι → M) :
    (∀ A ∈ 𝒜, Recovers A h L enc) ↔
      ∀ i j, enc i = enc j → SameTarget (⋃₀ 𝒜) h (L i) (L j) := by
  simp_rw [recovers_iff]
  constructor
  · intro H i j he w hw
    obtain ⟨A, hA, hwA⟩ := Set.mem_sUnion.mp hw
    exact H A hA i j he w hwA
  · intro H A hA i j he w hw
    exact H i j he w (Set.mem_sUnion.mpr ⟨A, hA, hw⟩)

/-- The canonical record of an address: its target function on `U`.  Equal canonical records
are exactly `U`-equivalent addresses. -/
def canon (U : Set W) (h : W → T → R → K) (e : R × T) : U → K := fun w => target h e w

theorem canon_eq_iff (U : Set W) (h : W → T → R → K) (e e' : R × T) :
    canon U h e = canon U h e' ↔ SameTarget U h e e' := by
  constructor
  · intro H w hw
    exact congrFun H ⟨w, hw⟩
  · intro H
    funext w
    exact H w.1 w.2

theorem canon_recovers [Nonempty K] {ι : Type} (U : Set W) (h : W → T → R → K)
    (L : ι → R × T) : Recovers U h L (fun i => canon U h (L i)) := by
  rw [recovers_iff]
  intro i j he
  exact (canon_eq_iff U h _ _).mp he

theorem coarsest {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) (enc : ι → M)
    (H : Recovers U h L enc) : ∃ g : M → (U → K), ∀ i, g (enc i) = canon U h (L i) := by
  obtain ⟨dec, hd⟩ := H
  exact ⟨fun m w => dec m w, fun i => funext fun w => hd i w.1 w.2⟩

section Replacement

variable [LinearOrder T]

theorem constExact_dates_iff (a b : K) (hab : a ≠ b) (d₀ : T) (D' : Set T) {ι : Type}
    (L : ι → T) :
    ConstExact D' (replHist a b) (fun i => ((), L i))
        (constituentLog (replHist a b) d₀ (fun i => ((), L i))) ↔
      ∀ i, ∀ d' ∈ D', L i ∉ Set.Ico (min d₀ d') (max d₀ d') := by
  refine (⟨fun H i d hd => H d hd i, fun H d hd i => H i d hd⟩ : _ ↔ ∀ i, ∀ d ∈ D', _).trans ?_
  exact forall_congr' fun i => forall₂_congr fun d' _ =>
    (not_iff_comm.1 (Attribution.correction_changes_iff (V := Unit) a b hab d₀ d' ⟨L i, ()⟩)).symm

end Replacement

end Log

/-! ## Mixed sequences of acts, physical replacements and corrections -/

section Mixed

/-- Events: a role-addressed act at `t`; a physical replacement putting `k` in role `r` from
time `s` on (in every world); a correction of the admitted set. -/
inductive Ev (W R K T : Type) where
  | act (r : R) (t : T)
  | swap (r : R) (k : K) (s : T)
  | correct (A : Set W)

variable {W T R K : Type} [LinearOrder T] [DecidableEq R]

/-- Physical replacement: from time `s` on, role `r` holds `k`; earlier times are untouched. -/
def swapHist (h : W → T → R → K) (r : R) (k : K) (s : T) : W → T → R → K :=
  fun w t r' => if r' = r ∧ s ≤ t then k else h w t r'

/-- The occupancy history after a sequence of events (acts and corrections leave it alone). -/
def hist : List (Ev W R K T) → (W → T → R → K) → (W → T → R → K)
  | [], h => h
  | .act _ _ :: evs, h => hist evs h
  | .swap r k s :: evs, h => hist evs (swapHist h r k s)
  | .correct _ :: evs, h => hist evs h

/-- The admitted set after a sequence of events (the last correction wins). -/
def adm : List (Ev W R K T) → Set W → Set W
  | [], A => A
  | .act _ _ :: evs, A => adm evs A
  | .swap _ _ _ :: evs, A => adm evs A
  | .correct A' :: evs, _ => adm evs A'

/-- The dated log: the addresses of the acts, in order. -/
def datedLog : List (Ev W R K T) → List (R × T)
  | [] => []
  | .act r t :: evs => (r, t) :: datedLog evs
  | .swap _ _ _ :: evs => datedLog evs
  | .correct _ :: evs => datedLog evs

/-- The constituent log: each act resolved, when made, to the occupant in the then-current
history at the representative `rep A` of the then-current admitted set `A`. -/
def constLog (rep : Set W → W) :
    List (Ev W R K T) → (W → T → R → K) → Set W → List (R × T × K)
  | [], _, _ => []
  | .act r t :: evs, h, A => (r, t, h (rep A) t r) :: constLog rep evs h A
  | .swap r k s :: evs, h, A => constLog rep evs (swapHist h r k s) A
  | .correct A' :: evs, h, _ => constLog rep evs h A'

/-- Every physical replacement in `evs` is strictly later than `t`. -/
def LaterThan (t : T) (evs : List (Ev W R K T)) : Prop :=
  ∀ r k s, Ev.swap r k s ∈ evs → t < s

/-- No correction occurs in `evs`. -/
def NoCorrection (evs : List (Ev W R K T)) : Prop := ∀ A, Ev.correct A ∉ evs

theorem hist_append (pre post : List (Ev W R K T)) (h : W → T → R → K) :
    hist (pre ++ post) h = hist post (hist pre h) := by
  induction pre generalizing h with
  | nil => rfl
  | cons e pre ih => cases e <;> simp [hist, ih]

theorem adm_append (pre post : List (Ev W R K T)) (A : Set W) :
    adm (pre ++ post) A = adm post (adm pre A) := by
  induction pre generalizing A with
  | nil => rfl
  | cons e pre ih => cases e <;> simp [adm, ih]

theorem datedLog_append (pre post : List (Ev W R K T)) :
    datedLog (pre ++ post) = datedLog pre ++ datedLog post := by
  induction pre with
  | nil => rfl
  | cons e pre ih => cases e <;> simp [datedLog, ih]

theorem constLog_append (rep : Set W → W) (pre post : List (Ev W R K T))
    (h : W → T → R → K) (A : Set W) :
    constLog rep (pre ++ post) h A =
      constLog rep pre h A ++ constLog rep post (hist pre h) (adm pre A) := by
  induction pre generalizing h A with
  | nil => rfl
  | cons e pre ih => cases e <;> simp [constLog, hist, adm, ih]

theorem hist_of_laterThan (t : T) (evs : List (Ev W R K T)) (H : LaterThan t evs)
    (h : W → T → R → K) : ∀ w r, hist evs h w t r = h w t r := by
  induction evs generalizing h with
  | nil => intro w r; rfl
  | cons e evs ih =>
    have H' : LaterThan t evs := fun r k s hm => H r k s (List.mem_cons_of_mem _ hm)
    intro w r
    cases e with
    | act _ _ => exact ih H' h w r
    | correct _ => exact ih H' h w r
    | swap r' k s =>
      have hs : t < s := H r' k s (by simp)
      simp only [hist]
      rw [ih H' _ w r]
      simp [swapHist, not_le.mpr hs]

theorem adm_of_noCorrection (evs : List (Ev W R K T)) (H : NoCorrection evs) (A : Set W) :
    adm evs A = A := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    have H' : NoCorrection evs := fun A' hm => H A' (List.mem_cons_of_mem _ hm)
    cases e with
    | act _ _ => exact ih H'
    | swap _ _ _ => exact ih H'
    | correct A' => exact absurd (by simp) (H A')

theorem datedLog_entry (pre post : List (Ev W R K T)) (r : R) (t : T) :
    (datedLog (pre ++ Ev.act r t :: post))[(datedLog pre).length]? = some (r, t) := by
  simp [datedLog_append, datedLog]

theorem dated_target_stable (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (hpost : LaterThan t post) (w : W) :
    target (hist (pre ++ Ev.act r t :: post) h₀) (r, t) w = target (hist pre h₀) (r, t) w := by
  simp only [target, hist_append, hist]
  exact hist_of_laterThan t post hpost _ w r

theorem constLog_entry (rep : Set W → W) (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) :
    (constLog rep (pre ++ Ev.act r t :: post) h₀ A₀)[(constLog rep pre h₀ A₀).length]? =
      some (r, t, hist pre h₀ (rep (adm pre A₀)) t r) := by
  simp [constLog_append, constLog]

theorem constituent_final_iff (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) (k : K) (hpost : LaterThan t post) :
    (∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist (pre ++ Ev.act r t :: post) h₀ w t r = k) ↔
      ∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist pre h₀ w t r = k := by
  refine forall₂_congr fun w _ => ?_
  have := dated_target_stable pre post r t h₀ hpost w
  simp only [target] at this
  rw [this]

theorem constituent_final_iff_rigid (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) (k : K) (hpost : LaterThan t post)
    (hne : (adm (pre ++ Ev.act r t :: post) A₀).Nonempty) :
    (∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist (pre ++ Ev.act r t :: post) h₀ w t r = k) ↔
      RigidOn (adm (pre ++ Ev.act r t :: post) A₀) (hist pre h₀) r t ∧
        ∃ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist pre h₀ w t r = k := by
  rw [constituent_final_iff pre post r t h₀ A₀ k hpost]
  have := constExact_iff_rigid (adm (pre ++ Ev.act r t :: post) A₀) hne (hist pre h₀)
    (fun _ : Unit => (r, t)) (fun _ => k)
  simp only [ConstExact, target, forall_const] at this
  exact this

theorem constituent_survives_physical (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) (k : K) (hpost : LaterThan t post)
    (hnc : NoCorrection post) (hk : ∀ w ∈ adm pre A₀, hist pre h₀ w t r = k) :
    ∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist (pre ++ Ev.act r t :: post) h₀ w t r = k := by
  rw [constituent_final_iff pre post r t h₀ A₀ k hpost]
  have hA : adm (pre ++ Ev.act r t :: post) A₀ = adm pre A₀ := by
    rw [adm_append]
    simp only [adm]
    exact adm_of_noCorrection post hnc _
  rw [hA]
  exact hk

end Mixed

/-! ## Witnesses -/

namespace Examples.Witnesses

theorem coarser_than_dated :
    Recovers ({5} : Set ℕ) (replHist false true) (fun t : ℕ => ((), t))
        (fun t : ℕ => decide (t < 5)) ∧
      SameTarget ({5} : Set ℕ) (replHist false true) ((), 0) ((), 4) ∧ (0 : ℕ) ≠ 4 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [recovers_iff]
    intro i j he w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    simp only [target, replHist, repl]
    by_cases hi : i < 5 <;> by_cases hj : j < 5 <;> simp_all <;> omega
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    decide

/-- Event type of the witness: worlds and times are dates in `ℕ`, one role, Boolean occupants. -/
abbrev E := Ev ℕ Unit Bool ℕ

/-- Initial histories: `false` replaced by `true` at the world's date. -/
def h₀ : ℕ → ℕ → Unit → Bool := replHist false true

/-- Representative of an admitted set (only used while `{5}` is admitted). -/
def rep : Set ℕ → ℕ := fun _ => 5

theorem physical_vs_correction :
    (constLog rep ([.act () 4] : List E) h₀ ({5} : Set ℕ)) = [((), 4, false)] ∧
    (∀ w ∈ adm ([.act () 4, .swap () true 7] : List E) ({5} : Set ℕ),
        hist ([.act () 4, .swap () true 7] : List E) h₀ w 4 () = false) ∧
    ¬ (∀ w ∈ adm ([.act () 4, .correct {3}] : List E) ({5} : Set ℕ),
        hist ([.act () 4, .correct {3}] : List E) h₀ w 4 () = false) ∧
    ¬ (∀ w ∈ adm ([.act () 4, .swap () true 2] : List E) ({5} : Set ℕ),
        hist ([.act () 4, .swap () true 2] : List E) h₀ w 4 () = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [constLog, h₀, rep, replHist, repl]
  · intro w hw
    simp only [adm, Set.mem_singleton_iff] at hw
    subst hw
    simp [hist, swapHist, h₀, replHist, repl]
  · intro H
    have := H 3 (by simp [adm])
    simp [hist, h₀, replHist, repl] at this
  · intro H
    have := H 5 (by simp [adm])
    simp [hist, swapHist, h₀, replHist, repl] at this

end Examples.Witnesses

end Cascade.Organization.Occupancy.DatedLogs
