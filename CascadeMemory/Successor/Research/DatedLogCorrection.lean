import Research.DatedResolution

/-!
# B029 · Logs of role-addressed acts under correction and later replacement

Nothing here is adopted.  Builds on `Research.DatedResolution` (card aae66m49), imported
unchanged (this workspace is based on exp:6f4dd1beefb1d1f98184cdd203f13a7df5d5023a).

Model.  Worlds `W`, times `T`, roles `R`, constituents `K`, occupancy history
`h : W → T → R → K`.  A log of acts is a family `L : ι → R × T` of dated role addresses.
* The *dated log* stores `L` itself; its read-out in world `w` is `target h (L i) w`.
* A *constituent log* stores `ks : ι → K`; `constituentLog h w₀ L` is the log resolved at a
  representative admitted history `w₀`.
* A log is *exact on `A`* when its stored entries equal the actual targets in every `w ∈ A`.
* A correction replaces the admitted set `A` by `A'`; a physical replacement changes the
  history after a time.

* G1 `constExact_iff_rigid`, `constituentLog_exact_iff_rigid`, `constExact_iff_preserves`;
  single dates `falsified_single`, `constExact_single_iff`; date sets `constExact_dates_iff`.
* G2 `datedLog_recovers`; coarsest: `recovers_kernel`, `recovers_iff`,
  `recovers_all_corrections_iff`, `canon_recovers`, `coarsest`; boundary
  `sameTarget_univ_repl_iff` (dated log literally coarsest) and `Witness.coarser_than_dated`
  (strictly coarser exact record when the admitted set is small).
* G3 event sequences `Ev` (acts, physical swaps, corrections): `hist_of_laterThan`,
  `dated_target_stable`, `datedLog_entry`, `constLog_entry`, `constituent_final_iff`,
  `constituent_survives_physical`, `constituent_final_iff_rigid`; witness
  `Witness.physical_vs_correction`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace B029.DatedLog

open B029.DatedResolution
open B022.OccupancyAttribution (repl)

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

/-! ## G1: constituent logs -/

/-- **G1.** On a nonempty admitted set, a constituent log is exact iff each act's dated
designation is rigid there and the recorded occupant is the one it designates. -/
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

/-- The constituent log resolved at `w₀` is exact on `A'` iff every admitted history agrees with
`w₀` on every logged act. -/
theorem constituentLog_exact_iff {ι : Type} (A' : Set W) (h : W → T → R → K) (w₀ : W)
    (L : ι → R × T) :
    ConstExact A' h L (constituentLog h w₀ L) ↔
      ∀ i, ∀ w ∈ A', target h (L i) w = target h (L i) w₀ :=
  ⟨fun H i w hw => H w hw i, fun H w hw i => H i w hw⟩

/-- **G1, resolution form.** If the representative `w₀` is still admitted after the correction,
the constituent log is exact on `A'` iff every logged designation is rigid on `A'`. -/
theorem constituentLog_exact_iff_rigid {ι : Type} (A' : Set W) (h : W → T → R → K) (w₀ : W)
    (hw₀ : w₀ ∈ A') (L : ι → R × T) :
    ConstExact A' h L (constituentLog h w₀ L) ↔ ∀ i, RigidOn A' h (L i).1 (L i).2 := by
  rw [constExact_iff_rigid A' ⟨w₀, hw₀⟩]
  exact ⟨fun H i => (H i).1, fun H i => ⟨H i, w₀, hw₀, rfl⟩⟩

/-- Under rigidity on the belief set `A`, the constituent log does not depend on which admitted
representative resolves it (so "the occupant believed at `tᵢ`" is well defined). -/
theorem constituentLog_indep {ι : Type} (A : Set W) (h : W → T → R → K) (L : ι → R × T)
    (hR : ∀ i, RigidOn A h (L i).1 (L i).2) (w₀ w₁ : W) (h₀ : w₀ ∈ A) (h₁ : w₁ ∈ A) :
    constituentLog h w₀ L = constituentLog h w₁ L :=
  funext fun i => hR i w₀ h₀ w₁ h₁

/-- **G1 ↔ aae66m49 F1.** Exactness of a constituent log is the same as each entry preserving
the as-made content of its act's report, for every condition history. -/
theorem constExact_iff_preserves {V : Type} [Nontrivial V] {ι : Type} (A : Set W)
    (h : W → T → R → K) (L : ι → R × T) (ks : ι → K) (v : V) :
    ConstExact A h L ks ↔
      ∀ i, ∀ c : W → T → K → V,
        PreservesOn A (asMade h c (L i).1 (L i).2 v) (constituentContent c (ks i) (L i).2 v) := by
  simp_rw [constituent_preserves_iff]
  exact ⟨fun H i w hw => H w hw i, fun H w hw i => H i w hw⟩

/-! ## G2: the dated log, and the coarsest exact record -/

/-- Two dated addresses are equivalent on `U`: same occupant in every history of `U`. -/
def SameTarget (U : Set W) (h : W → T → R → K) (e e' : R × T) : Prop :=
  ∀ w ∈ U, target h e w = target h e' w

/-- A record `enc : ι → M` of the acts `L` *recovers the targets on `U`*: some decoder returns,
from an act's record alone and a history in `U`, the act's actual target there. -/
def Recovers {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) (enc : ι → M) :
    Prop :=
  ∃ dec : M → W → K, ∀ i, ∀ w ∈ U, dec (enc i) w = target h (L i) w

/-- **G2, first half.** The dated log (record each act by its own address) recovers the targets
on every admitted set, hence under every correction; its decoder is `target h`. -/
theorem datedLog_recovers {ι : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) :
    Recovers U h L L :=
  ⟨fun e w => target h e w, fun _ _ _ => rfl⟩

/-- **G2, kernel.** Any record that recovers the targets on `U` separates acts whose addresses
are not `U`-equivalent: equal records force same occupant in every history of `U`. -/
theorem recovers_kernel {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T)
    (enc : ι → M) (H : Recovers U h L enc) :
    ∀ i j, enc i = enc j → SameTarget U h (L i) (L j) := by
  obtain ⟨dec, hd⟩ := H
  intro i j he w hw
  rw [← hd i w hw, ← hd j w hw, he]

/-- **G2, characterisation.** A record recovers the targets on `U` iff its kernel refines
`U`-equivalence of the acts' addresses. -/
theorem recovers_iff [Nonempty K] {ι M : Type} (U : Set W) (h : W → T → R → K)
    (L : ι → R × T) (enc : ι → M) :
    Recovers U h L enc ↔ ∀ i j, enc i = enc j → SameTarget U h (L i) (L j) := by
  classical
  refine ⟨recovers_kernel U h L enc, fun H => ?_⟩
  refine ⟨fun m w => if hm : ∃ i, enc i = m then target h (L hm.choose) w
      else Classical.choice ‹Nonempty K›, fun i w hw => ?_⟩
  have hm : ∃ j, enc j = enc i := ⟨i, rfl⟩
  dsimp only
  rw [dif_pos hm]
  exact H _ _ hm.choose_spec w hw

/-- **G2, every correction.** Let `𝒜` be the admitted sets any correction may produce, and let
the decoder even depend on the correction.  A record recovers the targets under every
correction iff its kernel refines equivalence on `⋃₀ 𝒜`, iff it recovers on `⋃₀ 𝒜`. -/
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

/-- The canonical record (the dated address modulo `U`-equivalence) recovers the targets. -/
theorem canon_recovers [Nonempty K] {ι : Type} (U : Set W) (h : W → T → R → K)
    (L : ι → R × T) : Recovers U h L (fun i => canon U h (L i)) := by
  rw [recovers_iff]
  intro i j he
  exact (canon_eq_iff U h _ _).mp he

/-- **G2, coarsest.** Every record that recovers the targets on `U` determines the canonical
record: the dated address modulo "same occupant in every history of `U`" is a function of it.
Together with `canon_recovers`, the canonical record is the coarsest recovering record. -/
theorem coarsest {ι M : Type} (U : Set W) (h : W → T → R → K) (L : ι → R × T) (enc : ι → M)
    (H : Recovers U h L enc) : ∃ g : M → (U → K), ∀ i, g (enc i) = canon U h (L i) := by
  obtain ⟨dec, hd⟩ := H
  exact ⟨fun m w => dec m w, fun i => funext fun w => hd i w.1 w.2⟩

section Replacement

variable [LinearOrder T]

/-- The single-date flip, as a corollary of aae66m49's `correction_constituent_iff`:
the occupant at `t` under date `d'` is the one under date `d` iff `t ∉ [min d d', max d d')`. -/
theorem repl_eq_iff (a b : K) (hab : a ≠ b) (d d' t : T) :
    repl a b d' t = repl a b d t ↔ t ∉ Set.Ico (min d d') (max d d') := by
  have := (constituent_preserves_iff (V := Bool) ({d'} : Set T) (replHist a b) () t
    (repl a b d t) true).symm.trans (correction_constituent_iff (V := Bool) a b hab d d' t true)
  simpa [replHist] using this

/-- **G1, single dates.** Constituent log of acts at times `L i` resolved under date `d`,
corrected to `d'`: the falsified entries are exactly those with `L i ∈ [min d d', max d d')`. -/
theorem falsified_single (a b : K) (hab : a ≠ b) (d d' : T) {ι : Type} (L : ι → T) :
    {i | ¬ ∀ w ∈ ({d'} : Set T), target (replHist a b) ((), L i) w =
        constituentLog (replHist a b) d (fun i => ((), L i)) i} =
      {i | L i ∈ Set.Ico (min d d') (max d d')} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, target, constituentLog,
    replHist]
  rw [repl_eq_iff a b hab, not_not]

/-- **G1, single dates, whole log.** -/
theorem constExact_single_iff (a b : K) (hab : a ≠ b) (d d' : T) {ι : Type} (L : ι → T) :
    ConstExact ({d'} : Set T) (replHist a b) (fun i => ((), L i))
        (constituentLog (replHist a b) d (fun i => ((), L i))) ↔
      ∀ i, L i ∉ Set.Ico (min d d') (max d d') := by
  rw [constituentLog_exact_iff]
  simp only [Set.mem_singleton_iff, forall_eq, target, replHist]
  exact forall_congr' fun i => repl_eq_iff a b hab d d' (L i)

/-- **G1, date sets.** A constituent log resolved at the admitted date `d₀` (rigid on the belief
set `D`, so the choice of `d₀ ∈ D` is immaterial by `constituentLog_indep`) is exact after the
correction `D → D'` iff no act time lies in `[min d₀ d', max d₀ d')` for an admitted `d'`. -/
theorem constExact_dates_iff (a b : K) (hab : a ≠ b) (d₀ : T) (D' : Set T) {ι : Type}
    (L : ι → T) :
    ConstExact D' (replHist a b) (fun i => ((), L i))
        (constituentLog (replHist a b) d₀ (fun i => ((), L i))) ↔
      ∀ i, ∀ d' ∈ D', L i ∉ Set.Ico (min d₀ d') (max d₀ d') := by
  rw [constituentLog_exact_iff]
  simp only [target, replHist]
  exact forall_congr' fun i => forall₂_congr fun d' _ => repl_eq_iff a b hab d₀ d' (L i)

/-- **G2 boundary: dated log literally coarsest.** When every replacement date is admissible,
`U`-equivalence of act times is equality, so every recovering record determines the times. -/
theorem sameTarget_univ_repl_iff (a b : K) (hab : a ≠ b) (t t' : T) :
    SameTarget Set.univ (replHist a b) ((), t) ((), t') ↔ t = t' := by
  constructor
  · intro H
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := H t' (Set.mem_univ _)
      simp [target, replHist, repl, hlt] at this
      exact hab this
    · have := H t (Set.mem_univ _)
      simp [target, replHist, repl, hlt] at this
      exact hab this.symm
  · rintro rfl
    exact fun _ _ => rfl

end Replacement

end Log

/-! ## G3: mixed sequences of acts, physical replacements and corrections -/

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

/-- **G3 core.** Physical replacements all strictly later than `t` leave every occupancy at `t`
unchanged, in every world. -/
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

/-- The act's entry in the dated log. -/
theorem datedLog_entry (pre post : List (Ev W R K T)) (r : R) (t : T) :
    (datedLog (pre ++ Ev.act r t :: post))[(datedLog pre).length]? = some (r, t) := by
  simp [datedLog_append, datedLog]

/-- **G3, dated log.** If every physical replacement after the act is later than its time, the
dated entry's target in the final history is its target when made, in every world. -/
theorem dated_target_stable (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (hpost : LaterThan t post) (w : W) :
    target (hist (pre ++ Ev.act r t :: post) h₀) (r, t) w = target (hist pre h₀) (r, t) w := by
  simp only [target, hist_append, hist]
  exact hist_of_laterThan t post hpost _ w r

/-- The act's entry in the constituent log: resolved in the history and admitted set current
when the act was made. -/
theorem constLog_entry (rep : Set W → W) (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) :
    (constLog rep (pre ++ Ev.act r t :: post) h₀ A₀)[(constLog rep pre h₀ A₀).length]? =
      some (r, t, hist pre h₀ (rep (adm pre A₀)) t r) := by
  simp [constLog_append, constLog]

/-- **Mixed acts and corrections, in one statement (G1 + G3).** For an act at `t` followed by
any events whose physical replacements are all later than `t`, a recorded occupant `k` is exact
at the end (on the final admitted set, in the final history) iff the act's designation in the
history current when it was made equals `k` throughout the final admitted set.  Physical
replacements drop out; only the corrections, through the final admitted set, matter. -/
theorem constituent_final_iff (pre post : List (Ev W R K T)) (r : R) (t : T)
    (h₀ : W → T → R → K) (A₀ : Set W) (k : K) (hpost : LaterThan t post) :
    (∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist (pre ++ Ev.act r t :: post) h₀ w t r = k) ↔
      ∀ w ∈ adm (pre ++ Ev.act r t :: post) A₀, hist pre h₀ w t r = k := by
  refine forall₂_congr fun w _ => ?_
  have := dated_target_stable pre post r t h₀ hpost w
  simp only [target] at this
  rw [this]

/-- **G1 at the end of a mixed sequence.** With a nonempty final admitted set, the recorded
occupant is exact at the end iff the act's designation (in the history current when made) is
rigid on the final admitted set, with occupant `k`. -/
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

/-- **G3, constituent log.** If the entry was exact when made and nothing after it but acts and
later physical replacements occurs (no correction), it is exact at the end. -/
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

namespace Witness

/-- **G2 boundary.** Admitted dates `{5}`: the record "is the act before 5?" recovers every
act's target, yet merges times 0 and 4; so with a small admitted set the dated log is coarsest
only up to `SameTarget`, not literally. -/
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

/- **G3 versus G1** (`physical_vs_correction`). Occupant `false` replaced by `true`, believed at date 5; an act at time 4
is resolved to `false`.  A later physical replacement (at 7) leaves the entry exact; a
correction of the date to 3 falsifies it; a "replacement" dated 2 (not later than the act)
would also falsify it, so `LaterThan` is needed. -/
/-- Event type of the witness: worlds and times are dates in `ℕ`, one role, Boolean occupants. -/
abbrev E := Ev ℕ Unit Bool ℕ

/-- Initial histories: `false` replaced by `true` at the world's date. -/
def h₀ : ℕ → ℕ → Unit → Bool := replHist false true

/-- Representative of an admitted set (only used while `{5}` is admitted). -/
def rep : Set ℕ → ℕ := fun _ => 5

/-- G3 versus G1: later physical replacement keeps the entry exact; correction 5 → 3 and a
non-later replacement at 2 falsify it. -/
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

end Witness

end B029.DatedLog

#print axioms B029.DatedLog.constExact_iff_rigid
#print axioms B029.DatedLog.constituentLog_exact_iff_rigid
#print axioms B029.DatedLog.constExact_iff_preserves
#print axioms B029.DatedLog.falsified_single
#print axioms B029.DatedLog.constExact_single_iff
#print axioms B029.DatedLog.constExact_dates_iff
#print axioms B029.DatedLog.datedLog_recovers
#print axioms B029.DatedLog.recovers_iff
#print axioms B029.DatedLog.recovers_all_corrections_iff
#print axioms B029.DatedLog.canon_recovers
#print axioms B029.DatedLog.coarsest
#print axioms B029.DatedLog.sameTarget_univ_repl_iff
#print axioms B029.DatedLog.hist_of_laterThan
#print axioms B029.DatedLog.dated_target_stable
#print axioms B029.DatedLog.constLog_entry
#print axioms B029.DatedLog.constituent_final_iff
#print axioms B029.DatedLog.constituent_final_iff_rigid
#print axioms B029.DatedLog.constituent_survives_physical
#print axioms B029.DatedLog.Witness.coarser_than_dated
#print axioms B029.DatedLog.Witness.physical_vs_correction
