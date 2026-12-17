import Research.A005.SepSupport
import Cascade.Reference.Supplier

/-!
# A005 — gluing versus congruence: two locality statements and the lemma they share

**Common lemma.** An answer *transfer* from `(F, q)` to `(F', q')` sends every situation of `F` to one of
`F'` with the same answer. Transfers both ways give equal answer fields (`image_eq_of_transfers`).

* **Gluing** (the closure's separation step, `A005.SepSupport.Gluable`): the families are a catalogue
  and its inside part. One direction is inclusion. The other needs a *witness from the remainder*,
  which is the global guard. The product form is `product_image` / `product_image_eq_iff`: over
  `D_in × D_out` the field is that of `D_in` **iff** `D_out` is nonempty (when `D_in` is).
* **Congruence** (call-locality, `Cascade.Reference.semanticAnswerA_congr`): the catalogue is fixed and
  the *meaning of the premises* changes (supplier `A` vs `A'`). The transfer is the identity, with no
  witness and no guard (`Transfers.of_congr`). In support language, two premise readings that agree
  on the background give the same families, supports, relevant and essential premises
  (`isSupport_congr`, `relevant_congr`, `essential_congr`).
-/

namespace A005.Transfer
open Cascade Cascade.Support Cascade.Reference

/-! ## 1. Answer transfers -/

section Abstract
variable {M M' A : Type}

/-- Every situation of `F` has a situation of `F'` with the same answer. -/
def Transfers (F : Set M) (q : M → A) (F' : Set M') (q' : M' → A) : Prop :=
  ∀ m ∈ F, ∃ m' ∈ F', q' m' = q m

theorem Transfers.image_subset {F : Set M} {q : M → A} {F' : Set M'} {q' : M' → A}
    (h : Transfers F q F' q') : q '' F ⊆ q' '' F' := by
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨m', hm', he⟩ := h m hm
  exact ⟨m', hm', he⟩

/-- **Common lemma: transfers both ways give equal answer fields.** -/
theorem image_eq_of_transfers {F : Set M} {q : M → A} {F' : Set M'} {q' : M' → A}
    (h : Transfers F q F' q') (h' : Transfers F' q' F q) : q '' F = q' '' F' :=
  Set.Subset.antisymm h.image_subset h'.image_subset

/-- Inclusion is a transfer. -/
theorem Transfers.of_subset {F F' : Set M} {q : M → A} (h : F ⊆ F') : Transfers F q F' q :=
  fun m hm => ⟨m, h hm, rfl⟩

/-- **Congruence is the identity transfer**: no witness is needed. -/
theorem Transfers.of_congr {F F' : Set M} {q q' : M → A} (h : ∀ m ∈ F, m ∈ F' ∧ q' m = q m) :
    Transfers F q F' q' :=
  fun m hm => ⟨m, (h m hm).1, (h m hm).2⟩

/-! ### The product form (the lead's conjecture) -/

variable {X Y : Type}

/-- Over a product, an answer read from the first factor has the first factor's field, provided the
second factor is nonempty. -/
theorem product_image (Din : Set X) (Dout : Set Y) (q : X → A) (h : Dout.Nonempty) :
    (fun p : X × Y => q p.1) '' (Din ×ˢ Dout) = q '' Din := by
  obtain ⟨y0, hy0⟩ := h
  apply image_eq_of_transfers
  · rintro ⟨x, y⟩ ⟨hx, -⟩; exact ⟨x, hx, rfl⟩
  · intro x hx; exact ⟨(x, y0), ⟨hx, hy0⟩, rfl⟩

/-- **The guard is exactly nonemptiness**: for a nonempty first factor, the product has the first
factor's field iff the second factor is nonempty. -/
theorem product_image_eq_iff (Din : Set X) (Dout : Set Y) (q : X → A) (hin : Din.Nonempty) :
    (fun p : X × Y => q p.1) '' (Din ×ˢ Dout) = q '' Din ↔ Dout.Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨x, hx⟩ := hin
    have : q x ∈ (fun p : X × Y => q p.1) '' (Din ×ˢ (∅ : Set Y)) := h ▸ ⟨x, hx, rfl⟩
    simp at this
  · exact product_image Din Dout q

end Abstract

/-! ## 2. Gluing is a two-way transfer with a witness -/

section Gluing
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

/-- The separation step as a transfer: a gluable part has the sub-catalogue's answer field. -/
theorem gluable_image_eq {C I S : Set P} (hg : A005.SepSupport.Gluable base prem q C I)
    (hS : S ⊆ C) : q '' fam base prem S = q '' fam base prem (S ∩ I) :=
  image_eq_of_transfers (Transfers.of_subset (fam_anti Set.inter_subset_left))
    (fun m hm => hg S hS m hm)

end Gluing

/-! ## 3. Congruence of premise readings preserves all of support theory -/

section Congr
variable {M A P : Type} {base : Set M} {prem prem' : P → M → Prop} {q q' : M → A} {C : Set P}
  {X : Set A}

theorem fam_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m)) {S : Set P} (hS : S ⊆ C) :
    fam base prem S = fam base prem' S := by
  ext m; constructor
  · rintro ⟨hb, h⟩; exact ⟨hb, fun p hpS => (hp p (hS hpS) m hb).1 (h p hpS)⟩
  · rintro ⟨hb, h⟩; exact ⟨hb, fun p hpS => (hp p (hS hpS) m hb).2 (h p hpS)⟩

theorem excludes_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m))
    (hq : ∀ m ∈ base, q m = q' m) {S : Set P} (hS : S ⊆ C) :
    Excludes base prem q X S ↔ Excludes base prem' q' X S := by
  unfold Excludes
  rw [fam_congr hp hS]
  constructor
  · intro h m hm; rw [← hq m hm.1]; exact h m hm
  · intro h m hm; rw [hq m hm.1]; exact h m hm

theorem isSupport_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m))
    (hq : ∀ m ∈ base, q m = q' m) {S : Set P} :
    IsSupport base prem q X C S ↔ IsSupport base prem' q' X C S := by
  constructor
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (excludes_congr hp hq hSC).1 hx,
      fun T hT hxT => hmin T hT ((excludes_congr hp hq (hT.subset.trans hSC)).2 hxT)⟩
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (excludes_congr hp hq hSC).2 hx,
      fun T hT hxT => hmin T hT ((excludes_congr hp hq (hT.subset.trans hSC)).1 hxT)⟩

theorem relevant_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m))
    (hq : ∀ m ∈ base, q m = q' m) {p : P} :
    Relevant base prem q X C p ↔ Relevant base prem' q' X C p := by
  constructor
  · rintro ⟨S, hS, hpS⟩; exact ⟨S, (isSupport_congr hp hq).1 hS, hpS⟩
  · rintro ⟨S, hS, hpS⟩; exact ⟨S, (isSupport_congr hp hq).2 hS, hpS⟩

theorem essential_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m))
    (hq : ∀ m ∈ base, q m = q' m) {p : P} :
    Essential base prem q X C p ↔ Essential base prem' q' X C p := by
  unfold Essential
  rw [excludes_congr hp hq subset_rfl, excludes_congr hp hq Set.sdiff_subset]

/-- Congruent readings have the same answer field, by the identity transfer. -/
theorem image_congr (hp : ∀ p ∈ C, ∀ m ∈ base, (prem p m ↔ prem' p m))
    (hq : ∀ m ∈ base, q m = q' m) :
    q '' fam base prem C = q' '' fam base prem' C :=
  image_eq_of_transfers
    (Transfers.of_congr fun m hm => ⟨fam_congr hp subset_rfl ▸ hm, (hq m hm.1).symm⟩)
    (Transfers.of_congr fun m hm => ⟨(fam_congr hp subset_rfl).symm ▸ hm, hq m hm.1⟩)

end Congr

/-! ## 4. The supplier catalogue: call-locality as congruence -/

section Supplier

/-- The supplier-independent background: candidate referents, existence, reports. -/
def baseA (I : InputA) : Set World :=
  {W | (∀ d, W.ref d ∈ I.candOf d) ∧ (∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) ∧
    ∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)}

/-- A constraint read under supplier `A`. -/
def premA (A : Atoms) (I : InputA) (c : Fml) (W : World) : Prop := fsemA A I.nDesc W I.laws [] c

/-- The constraints as a catalogue. -/
def catA (I : InputA) : Set Fml := {c | c ∈ I.constraints}

theorem mem_fam_iff {A : Atoms} {I : InputA} {W : World} :
    W ∈ fam (baseA I) (premA A I) (catA I) ↔ AdmissibleA A I W := by
  constructor
  · rintro ⟨⟨hd, he, hr⟩, hc⟩; exact ⟨hd, he, fun c h => hc c h, hr⟩
  · intro h; exact ⟨⟨h.dom, h.exist, h.rep⟩, fun c hc => h.cons c hc⟩

theorem ref_mem_candBearers' {I : InputA} {W : World} (hd : ∀ d, W.ref d ∈ I.candOf d)
    {d b : Nat} (h : W.ref d = some b) : b ∈ I.candBearers := by
  have hd := hd d
  rw [h] at hd
  simp only [InputA.candBearers, List.mem_flatMap, List.mem_range, List.mem_filterMap, id_eq]
  by_cases hlt : d < I.nDesc
  · exact ⟨d, hlt, some b, hd, rfl⟩
  · simp [InputA.candOf, hlt] at hd

variable {A A' : Atoms} {I : InputA} {q : Question}

theorem agreeAt_of (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b))
    {W : World} (hW : W ∈ baseA I) : AgreeAt A A' W (relevantKeys I q) :=
  fun k hk _ b hb => h k hk b (ref_mem_candBearers' hW.1 hb)

theorem premA_congr (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    ∀ c ∈ catA I, ∀ W ∈ baseA I, (premA A I c W ↔ premA A' I c W) := by
  intro c hc W hW
  refine fsemA_congr I.laws [] c ((agreeAt_of h hW).mono ?_)
  intro k hk
  simp only [relevantKeys, List.mem_append, List.mem_flatMap] at hk ⊢
  rcases hk with hk | hk
  · exact Or.inl (Or.inr ⟨c, hc, hk⟩)
  · exact Or.inr hk

theorem answerOfA_congr
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    ∀ W ∈ baseA I, answerOfA A I q W = answerOfA A' I q W := by
  intro W hW
  have hA := agreeAt_of h hW
  have ep := fsemA_congr (nDesc := I.nDesc) I.laws [] q.presup (hA.mono fun k hk => by
    simp only [relevantKeys, List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact Or.inl (Or.inl (Or.inl hk))
    · exact Or.inr hk)
  have eb := fsemA_congr (nDesc := I.nDesc) I.laws [] q.body (hA.mono fun k hk => by
    simp only [relevantKeys, List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact Or.inl (Or.inl (Or.inr hk))
    · exact Or.inr hk)
  unfold answerOfA
  rw [propext ep, propext eb]

/-- **Supports, relevant and essential constraints are supplier-invariant** under agreement at the
relevant keys on the candidate bearers. -/
theorem isSupport_supplier
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b))
    {X : Set Ans} {S : Set Fml} :
    IsSupport (baseA I) (premA A I) (answerOfA A I q) X (catA I) S ↔
      IsSupport (baseA I) (premA A' I) (answerOfA A' I q) X (catA I) S :=
  isSupport_congr (premA_congr h) (answerOfA_congr h)

theorem relevant_supplier
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b))
    {X : Set Ans} {c : Fml} :
    Relevant (baseA I) (premA A I) (answerOfA A I q) X (catA I) c ↔
      Relevant (baseA I) (premA A' I) (answerOfA A' I q) X (catA I) c :=
  relevant_congr (premA_congr h) (answerOfA_congr h)

/-- The verdict is a function of the possible answers. -/
theorem semanticAnswerA_eq_of_poss {A A' : Atoms} {I I' : InputA} {q q' : Question}
    (hp : ∀ a, PossibleAnsA A I q a ↔ PossibleAnsA A' I' q' a) :
    semanticAnswerA A I q = semanticAnswerA A' I' q' := by
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]

theorem possibleAnsA_iff_mem_image (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsA A I q a ↔ a ∈ answerOfA A I q '' fam (baseA I) (premA A I) (catA I) := by
  constructor
  · rintro ⟨W, hW, he⟩; exact ⟨W, mem_fam_iff.2 hW, he⟩
  · rintro ⟨W, hW, he⟩; exact ⟨W, mem_fam_iff.1 hW, he⟩

/-- **The release's locality of the verdict, rederived from the common lemma** (identity transfer
in a congruent catalogue): same statement as `Cascade.Reference.semanticAnswerA_congr`. -/
theorem semanticAnswerA_congr'
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have himg := image_congr (premA_congr h) (answerOfA_congr h)
  refine semanticAnswerA_eq_of_poss fun a => ?_
  rw [possibleAnsA_iff_mem_image, possibleAnsA_iff_mem_image, himg]

end Supplier

/-! ## 5. The bearer side is not a guard -/

section Bearer

/-- **An empty candidate list makes the verdict supplier-free.** If a declared description has no
candidate, no supplier admits a world, so every two suppliers give the same verdict with no agreement
at all. The bearer-side requirement is therefore not a nonemptiness guard: candidate lists belong to
the supplier-independent background. -/
theorem semanticAnswerA_supplier_free {I : InputA} {d : Nat} (hd : d < I.nDesc)
    (he : I.cands.getD d [] = []) (A A' : Atoms) (q : Question) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have none_adm : ∀ (B : Atoms) (W : World), ¬ AdmissibleA B I W := by
    intro B W hW
    have := hW.dom d
    rw [InputA.candOf, if_pos hd, he] at this
    simp at this
  refine semanticAnswerA_eq_of_poss fun a => ?_
  constructor
  · rintro ⟨W, hW, -⟩; exact absurd hW (none_adm A W)
  · rintro ⟨W, hW, -⟩; exact absurd hW (none_adm A' W)

namespace Witness

/-- Two declared descriptions, with candidates bearer 0 and bearer 1. -/
def I0 : InputA :=
  { nDesc := 2, cands := [[some 0], [some 1]], reports := [], policy := [], constraints := [],
    laws := [] }

/-- "Some description refers to a constituent of whole 0." No description is named by a constant. -/
def q0 : Question := { presup := .tt, body := .someQ .tt (.constituent 0 (.v 0)) }

/-- Bearer 1 is a constituent of whole 0. -/
def A1 : Atoms :=
  { constituent := fun X b => X = 0 ∧ b = 1, member := fun _ _ => False,
    inComponent := fun _ _ _ => False, reaches := fun _ _ _ => False }

/-- Nothing holds. -/
def A2 : Atoms :=
  { constituent := fun _ _ => False, member := fun _ _ => False,
    inComponent := fun _ _ _ => False, reaches := fun _ _ _ => False }

def W0 : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none,
  fun _ => true, fun _ _ => false⟩

theorem adm_W0 (B : Atoms) : AdmissibleA B I0 W0 := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [I0] at hc,
    fun r hr => by simp [I0] at hr⟩
  by_cases h0 : d = 0
  · subst h0; simp [W0, InputA.candOf, I0]
  · by_cases h1 : d = 1
    · subst h1; simp [W0, InputA.candOf, I0]
    · have : ¬ d < 2 := by omega
      simp [W0, InputA.candOf, I0, h0, h1, this]

theorem ref1 {B : Atoms} {W : World} (hW : AdmissibleA B I0 W) : W.ref 1 = some 1 := by
  have := hW.dom 1
  simpa [InputA.candOf, I0] using this

theorem body_A1 {W : World} (hW : AdmissibleA A1 I0 W) : fsemA A1 I0.nDesc W I0.laws [] q0.body := by
  simp only [q0, fsemA]
  exact ⟨1, by decide, trivial, 1, by simpa [Tm.eval] using ref1 hW, rfl, rfl⟩

theorem body_A2 (W : World) : ¬ fsemA A2 I0.nDesc W I0.laws [] q0.body := by
  simp only [q0, fsemA]
  rintro ⟨_, _, _, _, _, h⟩
  exact h

theorem answer_A1 {W : World} (hW : AdmissibleA A1 I0 W) : answerOfA A1 I0 q0 W = .yes := by
  unfold answerOfA
  rw [if_pos (by simp only [q0, fsemA]), if_pos (body_A1 hW)]

theorem answer_A2 (W : World) : answerOfA A2 I0 q0 W = .no := by
  unfold answerOfA
  rw [if_pos (by simp only [q0, fsemA]), if_neg (body_A2 W)]

/-- The two suppliers agree at every relevant key on the candidates of description 0. -/
theorem agree_on_d0 :
    ∀ k ∈ relevantKeys I0 q0, ∀ b ∈ (I0.candOf 0).filterMap id, (A1.holds k b ↔ A2.holds k b) := by
  intro k _ b hb
  simp [I0, InputA.candOf] at hb
  subst hb
  cases k <;> simp [Atoms.holds, A1, A2]

/-- **Bearer agreement cannot be restricted to the descriptions named by constants.** The question
names none, the suppliers agree on description 0's candidates, and yet the verdicts differ: a
quantifier reaches description 1's referent. -/
theorem verdicts_differ :
    semanticAnswerA A1 I0 q0 = .determined .yes ∧ semanticAnswerA A2 I0 q0 = .determined .no := by
  constructor
  · have hy : PossibleAnsA A1 I0 q0 .yes := ⟨W0, adm_W0 A1, answer_A1 (adm_W0 A1)⟩
    have hn : ¬ PossibleAnsA A1 I0 q0 .no := by
      rintro ⟨W, hW, he⟩; rw [answer_A1 hW] at he; cases he
    have hi : ¬ PossibleAnsA A1 I0 q0 .inapplicable := by
      rintro ⟨W, hW, he⟩; rw [answer_A1 hW] at he; cases he
    unfold semanticAnswerA possSemA
    simp [hy, hn, hi, Verdict.ofPoss]
  · have hy : ¬ PossibleAnsA A2 I0 q0 .yes := by
      rintro ⟨W, -, he⟩; rw [answer_A2 W] at he; cases he
    have hn : PossibleAnsA A2 I0 q0 .no := ⟨W0, adm_W0 A2, answer_A2 W0⟩
    have hi : ¬ PossibleAnsA A2 I0 q0 .inapplicable := by
      rintro ⟨W, -, he⟩; rw [answer_A2 W] at he; cases he
    unfold semanticAnswerA possSemA
    simp [hy, hn, hi, Verdict.ofPoss]

end Witness
end Bearer

end A005.Transfer
