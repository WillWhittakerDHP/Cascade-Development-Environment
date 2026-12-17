import Research.B048.BlockReturnsDLTS

/-!
# B048 critic · One shared occurrence needs no full-run hypothesis

Nothing here is adopted.  Builds on `Research/B048/BlockReturnsDLTS.lean`
(lab/formal-b048-block-returns @ dad72d95), unchanged.

Card f2r6x642 §5 states the one-occurrence theorem in A010's deterministic terms
under the added hypothesis that each component executes its whole
run, and says (argued) that this hypothesis is needed.  For the per-word bridge `jointReturns_iff`
it is needed (`jointReturns_iff_needs_full_run`).  For the one-occurrence theorem it is not:
`jointReturns_of_one_shared` has no hypothesis `(S.exec S.init u).isSome`,
`(T.exec T.init v).isSome`.  The reason: `present _ _ 0` is always
defined, and a component's return supplies a defined present in every block it touches.
-/

set_option autoImplicit false

namespace Research.B048.BlockReturns.DLTSBridge

open Research.B048.OrderedCuts Research.B048.BlockReturns
open CascadeResearch.Histories (proj)
open Research.A010.Designation (CompReturns DLTS DLTS.exec JointReturns JointWord jointPresent present)

variable {L σ τ : Type}

/-- Two ordered, distinct consistent cuts with equal, defined presents on both sides give a joint
word with an A010 `JointReturns` (no full-run hypothesis). -/
theorem jointReturns_of_cuts (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v)
    {c₁ c₂ : ℕ × ℕ} (h₁ : ConsistentCut (P A) (P B) u v c₁)
    (h₂ : ConsistentCut (P A) (P B) u v c₂) (h12 : c₁ ≤ c₂) (hne : c₁ ≠ c₂)
    (sS : (present S u c₁.1).isSome) (sT : (present T v c₁.2).isSome)
    (eS : present S u c₁.1 = present S u c₂.1) (eT : present T v c₁.2 = present T v c₂.2) :
    ∃ w, JointWord A B u v w ∧ JointReturns A B S T w := by
  obtain ⟨w, hw, ⟨k₁, hk₁, a1, b1⟩, ⟨k₂, hk₂, a2, b2⟩⟩ :=
    realize_two_cuts (P A) (P B) hu hv hj h₁ h₂ h12
  have hw' := (realizes_iff A B u v w).1 hw
  have st : ∀ (k : ℕ) (c : ℕ × ℕ), IsCut u v c →
      CascadeResearch.Histories.proj (P A) (w.take k) = u.take c.1 →
      CascadeResearch.Histories.proj (P B) (w.take k) = v.take c.2 →
      jointPresent A B S T (w.take k) = optPair (present S u c.1, present T v c.2) := by
    intro k c hc ha hb
    rw [jointPresent_eq A B S T hw' k]
    unfold jointState
    rw [ha, hb, List.length_take_of_le hc.1, List.length_take_of_le hc.2]
  have s1 := st k₁ c₁ h₁.1 a1 b1
  have s2 := st k₂ c₂ h₂.1 a2 b2
  have hsome : (jointPresent A B S T (w.take k₁)).isSome := by
    rw [s1]; exact optPair_isSome sS sT
  have heq : jointPresent A B S T (w.take k₁) = jointPresent A B S T (w.take k₂) := by
    rw [s1, s2, eS, eT]
  have hkne : k₁ ≠ k₂ := by
    rintro rfl
    apply hne
    have x1 := congrArg List.length (a1.symm.trans a2)
    have x2 := congrArg List.length (b1.symm.trans b2)
    rw [List.length_take_of_le h₁.1.1, List.length_take_of_le h₂.1.1] at x1
    rw [List.length_take_of_le h₁.1.2, List.length_take_of_le h₂.1.2] at x2
    exact Prod.ext x1 x2
  refine ⟨w, hw', ?_⟩
  rcases lt_or_gt_of_ne hkne with h | h
  · exact ⟨k₁, k₂, h, hk₂, hsome, heq⟩
  · exact ⟨k₂, k₁, h, hk₁, by rw [← heq]; exact hsome, heq.symm⟩

/-- **One shared occurrence, deterministic form (partial runs allowed).**  If `u` (over `A`) and
`v` (over `B`) agree on shared letters, with exactly one shared occurrence, and each component
returns (`CompReturns`), then some joint word has a joint return (`JointReturns`).  No full-run
hypothesis `(S.exec S.init u).isSome`, `(T.exec T.init v).isSome` is needed. -/
theorem jointReturns_of_one_shared (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : Research.A010.Designation.proj B u = Research.A010.Designation.proj A v) (h1 : (Research.A010.Designation.proj B u).length = 1)
    (hS : CompReturns S u) (hT : CompReturns T v) :
    ∃ w, JointWord A B u v w ∧ JointReturns A B S T w := by
  have hj' : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v := by
    rw [shared_eq_projB A B hu, shared_eq_projA A B hv, hj]
  have hu1 : (proj (fun a => P A a ∧ P B a) u).length = 1 := by rw [shared_eq_projB A B hu]; exact h1
  have hv1 : (proj (fun a => P A a ∧ P B a) v).length = 1 := hj' ▸ hu1
  obtain ⟨a₁, a₂, ha, ha₂, sa, ea⟩ := hS
  obtain ⟨b₁, b₂, hb, hb₂, sb, eb⟩ := hT
  have x1 := block_le (P A) (P B) u a₁
  have x2 := block_le (P A) (P B) u a₂
  have y1 := block_le (P A) (P B) v b₁
  have y2 := block_le (P A) (P B) v b₂
  have m1 := block_mono (P A) (P B) u ha.le
  have m2 := block_mono (P A) (P B) v hb.le
  rw [hu1] at x1 x2
  rw [hv1] at y1 y2
  have cc : ∀ a b, a ≤ u.length → b ≤ v.length →
      block (P A) (P B) u a = block (P A) (P B) v b →
      ConsistentCut (P A) (P B) u v (a, b) := fun a b ha hb e =>
    (consistentCut_iff_block (P A) (P B) hj' _).2 ⟨⟨ha, hb⟩, e⟩
  have p0S : (present S u 0).isSome := by simp [present, DLTS.exec]
  have p0T : (present T v 0).isSome := by simp [present, DLTS.exec]
  have sb2 : (present T v b₂).isSome := by rw [← eb]; exact sb
  have sa2 : (present S u a₂).isSome := by rw [← ea]; exact sa
  by_cases hA0 : block (P A) (P B) u a₂ = 0
  · exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (a₁, 0)) (c₂ := (a₂, 0))
      (cc _ _ (by omega) (by simp) (by simp; omega)) (cc _ _ ha₂ (by simp) (by simp; omega))
      (Prod.le_def.2 ⟨ha.le, le_rfl⟩) (by simp; omega) sa p0T ea rfl
  by_cases hB0 : block (P A) (P B) v b₂ = 0
  · exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (0, b₁)) (c₂ := (0, b₂))
      (cc _ _ (by simp) (by omega) (by simp; omega)) (cc _ _ (by simp) hb₂ (by simp; omega))
      (Prod.le_def.2 ⟨le_rfl, hb.le⟩) (by simp; omega) p0S sb rfl eb
  by_cases hA1 : block (P A) (P B) u a₁ = 1
  · exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (a₁, b₂)) (c₂ := (a₂, b₂))
      (cc _ _ (by omega) hb₂ (by omega)) (cc _ _ ha₂ hb₂ (by omega))
      (Prod.le_def.2 ⟨ha.le, le_rfl⟩) (by simp; omega) sa sb2 ea rfl
  by_cases hB1 : block (P A) (P B) v b₁ = 1
  · exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (a₂, b₁)) (c₂ := (a₂, b₂))
      (cc _ _ ha₂ (by omega) (by omega)) (cc _ _ ha₂ hb₂ (by omega))
      (Prod.le_def.2 ⟨le_rfl, hb.le⟩) (by simp; omega) sa2 sb rfl eb
  exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (a₁, b₁)) (c₂ := (a₂, b₂))
    (cc _ _ (by omega) (by omega) (by omega)) (cc _ _ ha₂ hb₂ (by omega))
    (Prod.le_def.2 ⟨ha.le, hb.le⟩) (by simp; omega) sa sb ea eb

/-! ## The per-word bridge does need the full-run hypothesis -/

namespace PartialWitness

/-- A component that can do nothing. -/
def Dead : DLTS Unit Bool where
  init := ()
  δ := fun _ _ => none

/-- `A` takes `true`, `B` takes `false`; nothing shared. -/
def Aa : Bool → Bool := fun b => b
def Bb : Bool → Bool := fun b => !b

/-- With `S` dead on `u = [true, true]` and `v = []`, the joint word `[true, true]` has a
`jointState` return (undefined = undefined at prefixes 1 and 2) but no A010 `JointReturns`:
`jointReturns_iff` fails without `(S.exec S.init u).isSome`. -/
theorem jointReturns_iff_needs_full_run :
    JointWord Aa Bb [true, true] [] [true, true] ∧
    (jointState (P Aa) (P Bb) (present Dead [true, true]) (present Dead ([] : List Bool))
        [true, true] 1 =
      jointState (P Aa) (P Bb) (present Dead [true, true]) (present Dead ([] : List Bool))
        [true, true] 2) ∧
    ¬ JointReturns Aa Bb Dead Dead [true, true] := by
  refine ⟨⟨rfl, rfl, by decide⟩, by decide, ?_⟩
  rintro ⟨i, j, hij, hj, hs, he⟩
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> interval_cases i <;> revert hs he <;> decide

end PartialWitness

end Research.B048.BlockReturns.DLTSBridge
