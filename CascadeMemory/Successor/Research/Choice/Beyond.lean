import Research.Choice.Transversal

/-!
# Choice.Beyond — exact converses, k-witness form, disturbing joint observations, comparison menus

Research Lean (not adopted), commission B011, participant formalizer-4, against Cascade 1.0.1.
Built on `Research/Choice/Transversal.lean` (namespace `Choice.Transversal`, commit
531c21fcdd8aa8888cc8c03298d3c6e26c5e95a3), reusing `Sufficient`, `Breaks`, `Inseparable`,
`jointCell`, `DownClosed`, `sufficient_iff_hits`, `sufficient_iff_separates_pairs`,
`sufficient_partIssue_iff`.

1. `PairCriterion`; `pairCriterion_sufficient_iff`: with `I` downward closed and `∅ ∈ I`, the pair
   criterion implies sufficiency for every test family iff `I` is pairwise witnessed (B004).
   `∅ ∈ I` is needed (`pairCriterion_needs_empty_mem`).
2. `KWitnessed` (copied verbatim from `B004.Progress` at a97e99e01a9b8ceadc402bf916833cf765d57cfc,
   encard form; that file is not imported because it pulls in B003/B004 files absent here),
   `KCriterion`; `sufficient_iff_kCriterion`, `kCriterion_sufficient_iff`,
   `kCriterion_needs_empty_mem`.
3. Disturbing joint observation `tJ : Set ι → X → P`: `cellD`, `SufficientD`, `MeetAt`, `HitsD`.
   (a) `tEx`: sufficient for `{false}`, not for `{false, true}`;
   (b) `sufficientD_iff_hits` under `MeetAt`;
   (c) `meetAt_iff_forall_iff`: `MeetAt tJ J Γ` holds iff the hitting characterization holds for
   every downward-closed issue (indeed two specific issues suffice).
   The original setting is the instance `ofTests` (`sufficientD_ofTests_iff`, `meetAt_ofTests`).
4. B010 comparison menus: `Agree`, `Settles` copied verbatim from `B010.Comparisons`
   (exp:fc9af9ec144f0a73d5aac1308ccb2f04391c2a52, Research/B010/Comparisons.lean, §1) into
   `Choice.Beyond.B010Copy`; `settles_iff_separates'` (B010's statement verbatim) derived from
   `Choice.Transversal.sufficient_partIssue_iff`.
-/

namespace Choice.Beyond

open Inquiry.Resolution B004.OverlapResolution Choice.Transversal
open A009.Settle (Inseparable)

/-! ## Common lemma: the empty choice -/

section Empty

variable {X ι O : Type}

theorem jointCell_empty (t : ι → X → O) (Γ : Set X) (x : X) : jointCell t ∅ Γ x = Γ := by
  ext y
  simp [jointCell]

/-- The empty choice is sufficient on `Γ` iff `Γ` resolves (given `∅ ∈ I` and downward closure). -/
theorem sufficient_empty_iff {I : Issue X} (t : ι → X → O) {Γ : Set X} (hI : DownClosed I)
    (h0 : (∅ : Set X) ∈ I) : Sufficient I t ∅ Γ ↔ Γ ∈ I := by
  constructor
  · intro h
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h0
    · have := h x hx
      rwa [jointCell_empty] at this
  · intro h x _
    exact hI Γ _ (jointCell_subset x) h

end Empty

/-! ## 1. The pair criterion and its exact converse -/

section Pair

variable {X : Type}

/-- The choice `J` separates every pair of `Γ` that does not resolve `I`. -/
def PairCriterion {ι O : Type} (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set X) ∉ I → ∃ i ∈ J, t i x ≠ t i y

/-- **1.** For a downward-closed issue with `∅ ∈ I`: the pair criterion is a sufficient condition
for sufficiency, for every family of tests and every state, exactly when `I` is pairwise
witnessed.  (`←` is `sufficient_iff_separates_pairs`; `→` uses the empty choice.) -/
theorem pairCriterion_sufficient_iff {I : Issue X} (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I) :
    (∀ (ι O : Type) (t : ι → X → O) (J : Set ι) (Γ : Set X),
        PairCriterion I t J Γ → Sufficient I t J Γ) ↔ PairwiseWitnessed I := by
  constructor
  · intro h Γ hpairs
    have hs := h Empty Unit (fun _ _ => ()) ∅ Γ
      (fun x hx y hy hxy => absurd (hpairs x hx y hy) hxy)
    exact (sufficient_empty_iff _ hI h0).1 hs
  · intro hP ι O t J Γ hc
    exact (sufficient_iff_separates_pairs hI hP).2 hc

/-- **1, fixed types.** The same with tests indexed by `Unit` and valued in `Bool` only. -/
theorem pairCriterion_sufficient_iff_fixed {I : Issue X} (hI : DownClosed I)
    (h0 : (∅ : Set X) ∈ I) :
    (∀ (t : Unit → X → Bool) (J : Set Unit) (Γ : Set X),
        PairCriterion I t J Γ → Sufficient I t J Γ) ↔ PairwiseWitnessed I := by
  constructor
  · intro h Γ hpairs
    have hs := h (fun _ _ => true) ∅ Γ (fun x hx y hy hxy => absurd (hpairs x hx y hy) hxy)
    exact (sufficient_empty_iff _ hI h0).1 hs
  · intro hP t J Γ hc
    exact (sufficient_iff_separates_pairs hI hP).2 hc

/-- **1, boundary.** `∅ ∈ I` is needed: the empty issue is downward closed, the pair criterion
implies sufficiency for it (both force `Γ = ∅`, resp. hold vacuously there), yet it is not
pairwise witnessed. -/
theorem pairCriterion_needs_empty_mem :
    DownClosed (∅ : Issue X) ∧
    (∀ (ι O : Type) (t : ι → X → O) (J : Set ι) (Γ : Set X),
        PairCriterion (∅ : Issue X) t J Γ → Sufficient (∅ : Issue X) t J Γ) ∧
    ¬ PairwiseWitnessed (∅ : Issue X) := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), ?_, fun h =>
    Set.notMem_empty _ (h ∅ fun x hx => absurd hx (Set.notMem_empty _))⟩
  intro ι O t J Γ hc x hx
  obtain ⟨i, -, hne⟩ := hc x hx x hx (Set.notMem_empty _)
  exact absurd rfl hne

end Pair

/-! ## 2. The k-witness form -/

section KWitness

variable {X ι O : Type}

/-- Copied verbatim from `B004.Progress.KWitnessed` (exp:a97e99e01a9b8ceadc402bf916833cf765d57cfc):
`I` is **k-witnessed**: a state resolves as soon as every sub-state with at most `k` elements
resolves (encard bound). -/
def KWitnessed (k : ℕ) (I : Issue X) : Prop :=
  ∀ Γ : Set X, (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

/-- The choice `J` breaks every non-resolving subset of `Γ` with at most `k` elements. -/
def KCriterion (k : ℕ) (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ T ⊆ Γ, T.encard ≤ k → T ∉ I → ∃ i ∈ J, Breaks t i T

/-- **2.** For a downward-closed, k-witnessed issue with `∅ ∈ I`, a choice is sufficient iff it
breaks every non-resolving subset of `Γ` of at most `k` elements.  No finiteness. -/
theorem sufficient_iff_kCriterion {k : ℕ} {I : Issue X} {t : ι → X → O} {J : Set ι}
    {Γ : Set X} (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I) (hk : KWitnessed k I) :
    Sufficient I t J Γ ↔ KCriterion k I t J Γ := by
  rw [sufficient_iff_hits hI]
  constructor
  · intro h T hT _ hTI
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact absurd h0 hTI
    · exact h T hT hne hTI
  · intro h S hS _ hSI
    by_contra hc
    push_neg at hc
    apply hSI
    apply hk S
    intro T hTS hTk
    by_contra hTI
    obtain ⟨i, hi, hb⟩ := h T (hTS.trans hS) hTk hTI
    exact hc i hi (hb.mono hTS)

/-- **2, exact converse.** For downward-closed `I` with `∅ ∈ I`: the k-criterion implies
sufficiency for every family of tests and every state exactly when `I` is k-witnessed. -/
theorem kCriterion_sufficient_iff (k : ℕ) {I : Issue X} (hI : DownClosed I)
    (h0 : (∅ : Set X) ∈ I) :
    (∀ (ι O : Type) (t : ι → X → O) (J : Set ι) (Γ : Set X),
        KCriterion k I t J Γ → Sufficient I t J Γ) ↔ KWitnessed k I := by
  constructor
  · intro h Γ hsmall
    have hs := h Empty Unit (fun _ _ => ()) ∅ Γ
      (fun T hT hTk hTI => absurd (hsmall T hT hTk) hTI)
    exact (sufficient_empty_iff _ hI h0).1 hs
  · intro hk ι O t J Γ hc
    exact (sufficient_iff_kCriterion hI h0 hk).2 hc

/-- **2, boundary.** `∅ ∈ I` is needed in `sufficient_iff_kCriterion`: the empty issue is
k-witnessed for every `k`, every choice is (vacuously) sufficient on `∅`, but the k-criterion fails
there (the subset `∅` does not resolve and nothing breaks it). -/
theorem kCriterion_needs_empty_mem (k : ℕ) (t : ι → X → O) (J : Set ι) :
    DownClosed (∅ : Issue X) ∧ KWitnessed k (∅ : Issue X) ∧
    Sufficient (∅ : Issue X) t J ∅ ∧ ¬ KCriterion k (∅ : Issue X) t J ∅ := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), fun Γ h => ?_,
    fun x hx => absurd hx (Set.notMem_empty _), fun h => ?_⟩
  · exact absurd (h ∅ (Set.empty_subset _) (by simp)) (Set.notMem_empty _)
  · obtain ⟨i, -, x, hx, -⟩ := h ∅ subset_rfl (by simp) (Set.notMem_empty _)
    exact Set.notMem_empty _ hx

end KWitness

/-! ## 3. Disturbing joint observations -/

section Disturbing

variable {X ι P : Type}

/-- The cell of `x` in `Γ` under the joint observation `tJ J` of the choice `J`. -/
def cellD (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) (x : X) : Set X :=
  {y | y ∈ Γ ∧ tJ J y = tJ J x}

/-- Sufficiency for an arbitrary joint observation: every `tJ J`-cell of a point of `Γ` resolves. -/
def SufficientD (I : Issue X) (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, cellD tJ J Γ x ∈ I

/-- The single tests read off a joint observation: test `i` is the joint observation of `{i}`. -/
def single (tJ : Set ι → X → P) : ι → X → P := fun i => tJ {i}

/-- The meet condition at `J` on `Γ`: `tJ J` identifies two points of `Γ` exactly when every
single test `tJ {i}`, `i ∈ J`, does. -/
def MeetAt (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, (tJ J x = tJ J y ↔ ∀ i ∈ J, tJ {i} x = tJ {i} y)

/-- The hitting characterization with single tests `tJ {i}`. -/
def HitsD (I : Issue X) (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ S ⊆ Γ, S.Nonempty → S ∉ I → ∃ i ∈ J, Breaks (single tJ) i S

variable {I : Issue X} {tJ : Set ι → X → P} {J : Set ι} {Γ : Set X}

theorem cellD_eq_jointCell (h : MeetAt tJ J Γ) {x : X} (hx : x ∈ Γ) :
    cellD tJ J Γ x = jointCell (single tJ) J Γ x := by
  ext y
  simp only [cellD, jointCell, single, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hy, he⟩; exact ⟨hy, (h y hy x hx).1 he⟩
  · rintro ⟨hy, he⟩; exact ⟨hy, (h y hy x hx).2 he⟩

/-- Under the meet condition, disturbing sufficiency is ordinary sufficiency of the single tests. -/
theorem sufficientD_iff_sufficient (h : MeetAt tJ J Γ) :
    SufficientD I tJ J Γ ↔ Sufficient I (single tJ) J Γ := by
  constructor
  · intro hs x hx; rw [← cellD_eq_jointCell h hx]; exact hs x hx
  · intro hs x hx; rw [cellD_eq_jointCell h hx]; exact hs x hx

/-- **3(b).** Under the meet condition at `J` on `Γ` (and downward closure), `J` is sufficient for
the joint observation iff every nonempty non-resolving subset of `Γ` is broken by a single test
`tJ {i}`, `i ∈ J`. -/
theorem sufficientD_iff_hits (hI : DownClosed I) (h : MeetAt tJ J Γ) :
    SufficientD I tJ J Γ ↔ HitsD I tJ J Γ := by
  rw [sufficientD_iff_sufficient h]
  exact sufficient_iff_hits hI

/-- **3(c).** Conversely, if the hitting characterization holds at `J` on `Γ` for every downward-closed
issue, then the meet condition holds at `J` on `Γ`.  Two issues suffice: the `Inseparable` sets of
the single tests (for `→`) and the partition issue of `tJ J` (for `←`). -/
theorem meetAt_of_forall_iff
    (h : ∀ I : Issue X, DownClosed I → (SufficientD I tJ J Γ ↔ HitsD I tJ J Γ)) :
    MeetAt tJ J Γ := by
  intro x hx y hy
  constructor
  · intro hxy i hi
    let I2 : Issue X := {S | Inseparable (single tJ) J S}
    have hd : DownClosed I2 := fun s u hus hs i hi a ha b hb => hs i hi a (hus ha) b (hus hb)
    have hhits : HitsD I2 tJ J Γ := fun S _ _ hSI => by
      by_contra hc
      push_neg at hc
      exact hSI (inseparable_iff_not_breaks.2 hc)
    have hsuff := (h I2 hd).2 hhits
    exact hsuff x hx i hi x ⟨hx, rfl⟩ y ⟨hy, hxy.symm⟩
  · intro hall
    by_contra hne
    let I1 : Issue X := {S | ∃ c, ∀ a ∈ S, tJ J a = c}
    have hd : DownClosed I1 := fun s u hus ⟨c, hc⟩ => ⟨c, fun a ha => hc a (hus ha)⟩
    have hsuff : SufficientD I1 tJ J Γ := fun z _ => ⟨tJ J z, fun a ha => ha.2⟩
    have hnot : ({x, y} : Set X) ∉ I1 := by
      rintro ⟨c, hc⟩
      exact hne ((hc x (Or.inl rfl)).trans (hc y (Or.inr rfl)).symm)
    obtain ⟨i, hi, a, ha, b, hb, hab⟩ := (h I1 hd).1 hsuff {x, y}
      (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) ⟨x, Or.inl rfl⟩ hnot
    have key : ∀ z ∈ ({x, y} : Set X), single tJ i z = tJ {i} x := by
      rintro z (rfl | rfl)
      · rfl
      · exact (hall i hi).symm
    exact hab ((key a ha).trans (key b hb).symm)

/-- **3(b)+(c).** The meet condition at `J` on `Γ` is exactly what makes the single-test hitting
characterization valid at `J` on `Γ` for every downward-closed issue. -/
theorem meetAt_iff_forall_iff :
    MeetAt tJ J Γ ↔ ∀ I : Issue X, DownClosed I → (SufficientD I tJ J Γ ↔ HitsD I tJ J Γ) :=
  ⟨fun h _ hI => sufficientD_iff_hits hI h, meetAt_of_forall_iff⟩

end Disturbing

/-! ### The undisturbed case is an instance -/

section OfTests

variable {X ι O : Type}

/-- The joint observation of a fixed test family: record `t i x` for `i ∈ J`, nothing elsewhere. -/
noncomputable def ofTests (t : ι → X → O) : Set ι → X → (ι → Option O) := fun J x i => by
  classical exact if i ∈ J then some (t i x) else none

theorem ofTests_eq_iff (t : ι → X → O) (J : Set ι) (x y : X) :
    ofTests t J x = ofTests t J y ↔ ∀ i ∈ J, t i x = t i y := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [ofTests, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ J
    · simp [ofTests, hi, h i hi]
    · simp [ofTests, hi]

/-- Fixed test families always satisfy the meet condition. -/
theorem meetAt_ofTests (t : ι → X → O) (J : Set ι) (Γ : Set X) : MeetAt (ofTests t) J Γ := by
  intro x _ y _
  simp only [ofTests_eq_iff, Set.mem_singleton_iff, forall_eq]

/-- Disturbing sufficiency of `ofTests t` is `Choice.Transversal.Sufficient` of `t`. -/
theorem sufficientD_ofTests_iff {I : Issue X} (t : ι → X → O) (J : Set ι) (Γ : Set X) :
    SufficientD I (ofTests t) J Γ ↔ Sufficient I t J Γ := by
  have hc : ∀ x, cellD (ofTests t) J Γ x = jointCell t J Γ x := fun x => by
    ext y
    simp only [cellD, jointCell, Set.mem_setOf_eq, ofTests_eq_iff]
  simp only [SufficientD, Sufficient, hc]

end OfTests

/-! ### 3(a). A non-monotone witness -/

section Example

/-- Two tests `false` (`a`) and `true` (`b`) on `X = Bool`: alone, `a` reports `x`; but choosing
`b` (with or without `a`) disturbs the joint observation into a constant. -/
noncomputable def tEx : Set Bool → Bool → Bool := fun J x => by
  classical exact if true ∈ J then false else if false ∈ J then x else false

theorem tEx_false (x : Bool) : tEx {false} x = x := by simp [tEx]

theorem tEx_both (x : Bool) : tEx {false, true} x = false := by simp [tEx]

/-- **3(a).** `{a}` is sufficient for the partition issue of the identity. -/
theorem tEx_sufficient_a : SufficientD (partIssue (id : Bool → Bool)) tEx {false} Set.univ := by
  intro x _
  refine ⟨x, fun w hw => ?_⟩
  have h : tEx {false} w = tEx {false} x := hw.2
  simpa [tEx_false] using h

/-- **3(a).** ... but `{a, b}` is not: sufficiency is not monotone for disturbing joint observations
(contrast `Choice.Transversal.sufficient_mono`). -/
theorem tEx_not_sufficient_ab :
    ¬ SufficientD (partIssue (id : Bool → Bool)) tEx {false, true} Set.univ := by
  intro h
  obtain ⟨a, ha⟩ := h false trivial
  have h1 : id true = a := ha true ⟨trivial, by rw [tEx_both, tEx_both]⟩
  have h2 : id false = a := ha false ⟨trivial, rfl⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- The meet condition fails at `{a, b}`, as 3(b) requires (otherwise monotonicity would hold). -/
theorem tEx_not_meetAt : ¬ MeetAt tEx {false, true} Set.univ := by
  intro h
  have := (h true trivial false trivial).1 (by rw [tEx_both, tEx_both]) false (Or.inl rfl)
  rw [tEx_false, tEx_false] at this
  exact absurd this (by decide)

/-- **3(a), packaged.** -/
theorem disturbing_not_monotone :
    ({false} : Set Bool) ⊆ {false, true} ∧
    SufficientD (partIssue (id : Bool → Bool)) tEx {false} Set.univ ∧
    ¬ SufficientD (partIssue (id : Bool → Bool)) tEx {false, true} Set.univ :=
  ⟨Set.singleton_subset_iff.2 (Or.inl rfl), tEx_sufficient_a, tEx_not_sufficient_ab⟩

end Example

/-! ## 4. Comparison menus (B010) as an instance -/

namespace B010Copy

section T1

variable {X D : Type}

/-- Verbatim from `B010.Comparisons.Agree` (exp:fc9af9ec144f0a73d5aac1308ccb2f04391c2a52):
`U` and `V` give the same report on every comparison of the menu `M`. -/
def Agree (M U V : Set X) : Prop := ∀ K ∈ M, (K ∈ U ↔ K ∈ V)

/-- Verbatim from `B010.Comparisons.Settles`: the menu `M` settles the decision `d` on the rival
class `R`. -/
def Settles (R : Set (Set X)) (M : Set X) (d : Set X → D) : Prop :=
  ∀ U ∈ R, ∀ V ∈ R, Agree M U V → d U = d V

/-- The comparison `K` as a test on rivals: does `U` contain `K`? (Outcome type `Prop`.) -/
def cmp (X : Type) : X → Set X → Prop := fun K U => K ∈ U

/-- Settling is sufficiency: situations = rivals `R`, tests = comparisons, choice = the menu,
issue = the partition issue of the decision. -/
theorem settles_iff_sufficient {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ Sufficient (partIssue d) (cmp X) M R := by
  constructor
  · intro h U hU
    exact ⟨d U, fun V hV => h V hV.1 U hU (fun K hK => Iff.of_eq (hV.2 K hK))⟩
  · intro h U hU V hV hA
    obtain ⟨a, ha⟩ := h U hU
    have hu := ha U (mem_jointCell_self hU)
    have hv := ha V ⟨hV, fun K hK => propext (hA K hK).symm⟩
    exact hu.trans hv.symm

/-- **4.** `B010.Comparisons.settles_iff_separates`, statement verbatim, as a corollary of
`Choice.Transversal.sufficient_partIssue_iff`. -/
theorem settles_iff_separates' {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ ∀ U ∈ R, ∀ V ∈ R, d U ≠ d V → ∃ K ∈ M, ¬ (K ∈ U ↔ K ∈ V) := by
  haveI : Nonempty D := ⟨d ∅⟩
  rw [settles_iff_sufficient, sufficient_partIssue_iff]
  have e : ∀ (K : X) (U V : Set X), cmp X K U ≠ cmp X K V ↔ ¬ (K ∈ U ↔ K ∈ V) :=
    fun K U V => not_congr (iff_iff_eq (a := K ∈ U) (b := K ∈ V)).symm
  simp only [e]

end T1

end B010Copy

end Choice.Beyond
