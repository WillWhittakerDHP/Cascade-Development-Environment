import Research.A005.CountConnect.Instance

/-!
# A005 follow-up: graft-closed = mix-closed; the converse fails inside Cascade

Commission A005, formalizer-1.

(1) `GraftClosed` restates, verbatim in content, `B1B90.Relevance.GraftClosed` of
`exp:c995f8e594f17a6e1adb2eebaec6523fa00cf988`, `Research/B1B90/Relevance.lean` (that file is not
in this workspace's branch, so it is not imported):

    def GraftClosed : Prop := ∀ x ∈ D, ∀ y ∈ D, ∀ i, Function.update x i (y i) ∈ D

specialised here to `β = Bool`.  `graftClosed_iff_mixClosed`: it coincides with `MixClosed`
(no finiteness of the index type needed, since `MixClosed` mixes along finsets).

(2) `Xor.Ixor`: two descriptions with candidates `[some 0, none]` each (as `Icoupled`) and the
constraint "exactly one denotes".  For `inGas` the possible counts are exactly `{1}` (gap-free) and
the realizable satisfaction set is not flip-connected.
-/

namespace A005.CountConnect

variable {α : Type*} [DecidableEq α]

/-- Restatement of `B1B90.Relevance.GraftClosed` at `β = Bool`. -/
def GraftClosed (D : Set (α → Bool)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i, Function.update x i (y i) ∈ D

theorem mix_singleton (v w : α → Bool) (i : α) : mix v w {i} = Function.update v i (w i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [mix]
  · simp [mix, h]

theorem mix_insert (v w : α → Bool) (a : α) (s : Finset α) :
    mix v w (insert a s) = Function.update (mix v w s) a (w a) := by
  funext j
  by_cases h : j = a
  · subst h; simp [mix]
  · simp [mix, h]

/-- **(1) Graft-closed ⟺ mix-closed.** -/
theorem graftClosed_iff_mixClosed (D : Set (α → Bool)) : GraftClosed D ↔ MixClosed D := by
  constructor
  · intro hD v hv w hw s
    induction s using Finset.induction_on with
    | empty =>
      have : mix v w ∅ = v := by funext j; simp [mix]
      rw [this]; exact hv
    | @insert a s _ ih =>
      rw [mix_insert]; exact hD _ ih w hw a
  · intro hD x hx y hy i
    rw [← mix_singleton]; exact hD x hx y hy {i}

variable [Fintype α]

theorem wt_split (v : α → Bool) (i : α) :
    wt v = (if v i = true then 1 else 0) + ∑ j ∈ Finset.univ.erase i, (if v j = true then 1 else 0) := by
  unfold wt
  rw [Finset.card_filter]
  exact (Finset.add_sum_erase _ (fun j => if v j = true then 1 else 0) (Finset.mem_univ i)).symm

/-- Two vectors of equal weight that agree off one coordinate are equal. -/
theorem eq_of_agree_off_of_wt_eq {v w : α → Bool} (i : α) (h : ∀ j, j ≠ i → v j = w j)
    (hw : wt v = wt w) : v = w := by
  have hrest : ∑ j ∈ Finset.univ.erase i, (if v j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if w j = true then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
  rw [wt_split v i, wt_split w i, hrest] at hw
  have hi : (if v i = true then 1 else 0) = (if w i = true then 1 else 0) := by omega
  funext j
  by_cases hj : j = i
  · subst hj
    revert hi; cases v j <;> cases w j <;> simp
  · exact h j hj

/-- **Constant weight blocks flip-connectivity**: a flip-connected set all of whose members have
the same weight has at most one member. -/
theorem subsingleton_of_flipConnected_of_wt_const (S : Set (α → Bool)) (k : ℕ)
    (hk : ∀ v ∈ S, wt v = k) (hS : FlipConnected S) : ∀ v ∈ S, ∀ w ∈ S, v = w := by
  intro v hv w hw
  have h := hS v hv w hw
  clear hw
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, i, hi⟩ := hbc
    exact ih.trans (eq_of_agree_off_of_wt_eq i hi ((hk _ hb).trans (hk _ hc).symm))

end A005.CountConnect

namespace A005.CountConnect.Inst.Xor

open _root_.Cascade _root_.Cascade.Answer _root_.Cascade.DescriptionCount
open _root_.Cascade.DescriptionCount.Examples
open A005.CountConnect A005.CountConnect.Inst

/-- Two descriptions, each the Gas bearer or nothing; exactly one of them denotes. -/
def Ixor : Input :=
  ⟨2, [[some 0, none], [some 0, none]], heaterOrg, [], [],
    [.or (.and (.denotes (.d 0)) (.not (.denotes (.d 1))))
         (.and (.not (.denotes (.d 0))) (.denotes (.d 1)))], []⟩

theorem countOf_xor (W : World) :
    countOf Ixor inGas W =
      (if uev heaterOrg (W.ref 0) inGas then 1 else 0) +
        (if uev heaterOrg (W.ref 1) inGas then 1 else 0) := by
  have hev : ∀ x, @decide (fsem Ixor W Ixor.laws [x] inGas) (Classical.propDecidable _) =
      uev heaterOrg (W.ref x) inGas := by
    intro x
    have e := (fsem_usem Ixor W Ixor.laws x [] inGas uf_inGas).trans
      (uev_iff heaterOrg (by decide) _ inGas uf_inGas).symm
    by_cases hx : fsem Ixor W Ixor.laws [x] inGas
    · rw [@decide_eq_true _ (Classical.propDecidable _) hx]; exact (e.mp hx).symm
    · rw [@decide_eq_false _ (Classical.propDecidable _) hx]
      cases hu : uev heaterOrg (W.ref x) inGas
      · rfl
      · exact absurd (e.mpr hu) hx
  unfold countOf
  rw [cntR_congr (p' := fun x => uev heaterOrg (W.ref x) inGas) _ (fun x _ => hev x)]
  show cntR (fun x => uev heaterOrg (W.ref x) inGas) 2 = _
  rw [cntR_succ, cntR_succ, cntR_zero, Nat.zero_add]

/-- Every admissible world of `Ixor` has exactly one description in Gas. -/
theorem countOf_xor_admissible (W : World) (hW : Admissible Ixor W) : countOf Ixor inGas W = 1 := by
  rw [countOf_xor]
  have h0 := hW.dom 0
  have h1 := hW.dom 1
  have e0 : Ixor.candOf 0 = [some 0, none] := by decide
  have e1 : Ixor.candOf 1 = [some 0, none] := by decide
  rw [e0] at h0; rw [e1] at h1
  have hcons := hW.cons _ (List.mem_singleton_self _)
  simp only [fsem, Tm.eval] at hcons
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hcons ⊢ <;>
    simp_all <;> decide

/-- World with description 0 denoting the Gas bearer, description 1 empty. -/
def W1 : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩
/-- World with description 1 denoting the Gas bearer, description 0 empty. -/
def W2 : World := ⟨fun d => if d = 1 then some 0 else none, fun _ => true, fun _ _ => false⟩

theorem adm_W1 : Admissible Ixor W1 := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Ixor.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Ixor] at hd; omega
      rcases this with rfl | rfl <;> decide
    · have hd0 : d ≠ 0 := by intro h; subst h; exact hd (by decide)
      simp [hd, W1, hd0]
  · intro c hc
    simp only [Ixor, List.mem_singleton] at hc
    subst hc
    simp [fsem, Tm.eval, W1]
  · intro r hr; simp [Ixor] at hr

theorem adm_W2 : Admissible Ixor W2 := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Ixor.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Ixor] at hd; omega
      rcases this with rfl | rfl <;> decide
    · have hd1 : d ≠ 1 := by intro h; subst h; exact hd (by decide)
      simp [hd, W2, hd1]
  · intro c hc
    simp only [Ixor, List.mem_singleton] at hc
    subst hc
    simp [fsem, Tm.eval, W2]
  · intro r hr; simp [Ixor] at hr

/-- **The possible counts of `Ixor`/`inGas` are exactly `{1}`**, an interval. -/
theorem possibleCount_xor (k : ℕ) : PossibleCount Ixor inGas k ↔ k = 1 := by
  constructor
  · rintro ⟨W, hW, rfl⟩; exact countOf_xor_admissible W hW
  · rintro rfl; exact ⟨W1, adm_W1, countOf_xor_admissible W1 adm_W1⟩

theorem possibleCount_xor_ordConnected : {k | PossibleCount Ixor inGas k}.OrdConnected := by
  have : {k | PossibleCount Ixor inGas k} = {1} := by
    ext k; exact possibleCount_xor k
  rw [this]; exact Set.ordConnected_singleton

theorem acyclic_xor : Ixor.org.H.acyclicCheck = true := by decide

/-- The two realized vectors differ (at description 0). -/
theorem satVec_W1_ne_W2 : satVec Ixor inGas W1 ≠ satVec Ixor inGas W2 := by
  intro h
  have := congrFun h ⟨0, by decide⟩
  rw [satVec_eq_uev acyclic_xor uf_inGas, satVec_eq_uev acyclic_xor uf_inGas] at this
  revert this; decide

/-- **(2) The converse of (A) fails inside Cascade**: the realizable satisfaction set of
`Ixor`/`inGas` is not flip-connected, yet its possible counts `{1}` form an interval. -/
theorem xor_converse_fails :
    ¬ FlipConnected (realizable Ixor inGas) ∧ {k | PossibleCount Ixor inGas k}.OrdConnected := by
  refine ⟨fun hS => ?_, possibleCount_xor_ordConnected⟩
  have hk : ∀ v ∈ realizable Ixor inGas, wt v = 1 := by
    rintro _ ⟨W, hW, rfl⟩; rw [← countOf_eq_wt]; exact countOf_xor_admissible W hW
  exact satVec_W1_ne_W2 (subsingleton_of_flipConnected_of_wt_const _ 1 hk hS _
    ⟨W1, adm_W1, rfl⟩ _ ⟨W2, adm_W2, rfl⟩)

/-- The coupled realizable set `{00, 11}` is not graft-closed (the separating family is shared). -/
theorem coupled_not_graftClosed : ¬ GraftClosed (realizable Icoupled inGas) := fun h =>
  Coupled.coupled_not_flipConnected
    (flipConnected_of_mixClosed _ ((graftClosed_iff_mixClosed _).mp h))

/-- Nor is the `Ixor` realizable set `{01, 10}`. -/
theorem xor_not_graftClosed : ¬ GraftClosed (realizable Ixor inGas) := fun h =>
  xor_converse_fails.1 (flipConnected_of_mixClosed _ ((graftClosed_iff_mixClosed _).mp h))

/-- Also: `Ixor` is not a free family (its constraint couples the descriptions). -/
theorem xor_not_free : freeFamily Ixor = false := by decide

end A005.CountConnect.Inst.Xor
