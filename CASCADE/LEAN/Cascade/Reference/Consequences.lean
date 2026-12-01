import Cascade.Reference

/-!
# Cascade.Reference.Consequences — what the definitions of reference and admissibility give

Consequences of the declarative definitions of `Cascade.Reference`, for every atom supplier.

* Co-reference in one interpretation is a partial equivalence on descriptions, reflexive exactly on the
  descriptions that denote (`corefA_symm`, `corefA_trans`, `corefA_refl_iff`); the co-reference formula means it
  (`fsemA_coref_iff`).
* Report policies have their stated effect and no more: reports whose sources are only recorded constrain nothing
  (`admissibleA_record_inert`); a strict report implies the conditional reading
  (`reportHolds_strict_imp_ifDenotes`) and not conversely (`reportHolds_ifDenotes_not_strict`); a strict report
  forces denotation (`reportHolds_strict_denotes`, `strictA_forces_denotation`), and two strict reports with
  conflicting values about one attribute forbid their descriptions to co-refer (`reportHolds_strict_conflict`,
  `strictA_conflict_forbids_coref`).
* Co-reference can be certain while the bearer is open (`CorefOpen.coref_certain_bearer_open`).
* Candidate lists are closed: an admissible interpretation gives each description one of its listed candidates
  (`AdmissibleA.dom`), and adding a candidate can only widen the family (`admissibleA_addCandidate`).
* A definitional law changes no family: appending laws leaves admissibility unchanged when the constraints call
  only the laws already present (`admissibleA_appendLaws_iff`), and leaves the answer of a question that calls only
  those laws unchanged in every interpretation (`answerOfA_appendLaws`).
-/

namespace Cascade
namespace Reference

/-! ## Co-reference -/

/-- Descriptions `d` and `e` co-refer in `W`: both denote, and denote the same bearer. -/
def corefA (W : World) (d e : Nat) : Prop := ∃ b, W.ref d = some b ∧ W.ref e = some b

theorem corefA_symm {W : World} {d e : Nat} (h : corefA W d e) : corefA W e d := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, h2, h1⟩

theorem corefA_trans {W : World} {d e f : Nat} (h1 : corefA W d e) (h2 : corefA W e f) :
    corefA W d f := by
  obtain ⟨b, hd, he⟩ := h1; obtain ⟨b', he', hf⟩ := h2
  rw [he] at he'; cases he'; exact ⟨b, hd, hf⟩

theorem corefA_refl_iff (W : World) (d : Nat) : corefA W d d ↔ W.ref d ≠ none := by
  constructor
  · rintro ⟨b, h, -⟩; rw [h]; simp
  · intro h; obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h; exact ⟨b, hb, hb⟩

theorem fsemA_coref_iff (A : Atoms) (nDesc : Nat) (W : World) (L : List Law) (env : List Nat) (t u : Tm) :
    fsemA A nDesc W L env (.coref t u) ↔ corefA W (t.eval env) (u.eval env) := by
  rw [fsemA]; rfl

/-! ## Report policies -/

/-- Reports whose sources are only recorded constrain nothing. -/
theorem admissibleA_record_inert (A : Atoms) (I : InputA)
    (hrec : ∀ r ∈ I.reports, I.policyOf r.source = .record) (W : World) :
    AdmissibleA A I W ↔ AdmissibleA A { I with reports := [] } W := by
  constructor
  · intro h; exact ⟨h.dom, h.exist, h.cons, fun r hr => by simp at hr⟩
  · intro h
    refine ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩
    rw [hrec r hr]; trivial

/-- A strict report implies its conditional reading. -/
theorem reportHolds_strict_imp_ifDenotes (W : World) (r : Report) (h : reportHolds W r .strict) :
    reportHolds W r .ifDenotes := by
  obtain ⟨b, hb, hv⟩ := h
  intro b' hb'
  rw [hb] at hb'; cases hb'; exact hv

/-- The conditional reading does not imply the strict one: a description that denotes nothing
satisfies every conditional report about it. -/
theorem reportHolds_ifDenotes_not_strict :
    ∃ (W : World) (r : Report), reportHolds W r .ifDenotes ∧ ¬ reportHolds W r .strict :=
  ⟨⟨fun _ => none, fun _ => true, fun _ _ => false⟩, ⟨0, 0, 0, true⟩,
   by simp [reportHolds], by simp [reportHolds]⟩

/-- A strict report holds only where its description denotes. -/
theorem reportHolds_strict_denotes {W : World} {r : Report} (h : reportHolds W r .strict) :
    W.ref r.desc ≠ none := by
  obtain ⟨b, hb, -⟩ := h
  rw [hb]; simp

/-- Two strict reports with conflicting values about one attribute hold only where their descriptions
do not co-refer. -/
theorem reportHolds_strict_conflict {W : World} {r s : Report} (h1 : reportHolds W r .strict)
    (h2 : reportHolds W s .strict) (ha : r.attr = s.attr) (hc : r.claim ≠ s.claim) :
    ¬ corefA W r.desc s.desc := by
  rintro ⟨b, e1, e2⟩
  obtain ⟨b1, hb1, v1⟩ := h1; obtain ⟨b2, hb2, v2⟩ := h2
  rw [e1] at hb1; rw [e2] at hb2; cases hb1; cases hb2
  rw [ha] at v1; exact hc (v1.symm.trans v2)

/-- A strict report forces its description to denote. -/
theorem strictA_forces_denotation {A : Atoms} {I : InputA} {W : World} (hW : AdmissibleA A I W)
    {r : Report} (hr : r ∈ I.reports) (hs : I.policyOf r.source = .strict) : W.ref r.desc ≠ none :=
  reportHolds_strict_denotes (hs ▸ hW.rep r hr)

/-- Two strict reports with conflicting values about one attribute forbid their descriptions to co-refer. -/
theorem strictA_conflict_forbids_coref {A : Atoms} {I : InputA} {W : World} (hW : AdmissibleA A I W)
    {r s : Report} (hr : r ∈ I.reports) (hs : s ∈ I.reports)
    (pr : I.policyOf r.source = .strict) (ps : I.policyOf s.source = .strict)
    (ha : r.attr = s.attr) (hc : r.claim ≠ s.claim) : ¬ corefA W r.desc s.desc :=
  reportHolds_strict_conflict (pr ▸ hW.rep r hr) (ps ▸ hW.rep s hs) ha hc

/-! ## Co-reference can be certain while the bearer is open -/

namespace CorefOpen

/-- Two descriptions, each with candidates `0` and `1`, constrained to co-refer. -/
def I : InputA := ⟨2, [[some 0, some 1], [some 0, some 1]], [], [], [.coref (.d 0) (.d 1)], []⟩

/-- Both descriptions denote `b`. -/
def W (b : Nat) : World := ⟨fun d => if d < 2 then some b else none, fun _ => true, fun _ _ => false⟩

theorem adm (A : Atoms) (b : Nat) (hb : b < 2) : AdmissibleA A I (W b) := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => by simp [I] at hr⟩
  · unfold InputA.candOf
    by_cases h : d < 2
    · have hd : d = 0 ∨ d = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases hd with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [I, W]
    · simp [I, W, h]
  · simp only [I, List.mem_singleton] at hc
    subst hc
    rw [fsemA]
    exact ⟨b, by simp [W, Tm.eval], by simp [W, Tm.eval]⟩

/-- **Co-reference certain, bearer open**: in every admissible interpretation the two descriptions
co-refer, yet two admissible interpretations give them different bearers. -/
theorem coref_certain_bearer_open (A : Atoms) :
    (∀ V, AdmissibleA A I V → corefA V 0 1) ∧
      AdmissibleA A I (W 0) ∧ AdmissibleA A I (W 1) ∧ (W 0).ref 0 ≠ (W 1).ref 0 := by
  refine ⟨fun V hV => ?_, adm A 0 (by decide), adm A 1 (by decide), by simp [W]⟩
  have h := hV.cons (.coref (.d 0) (.d 1)) (by simp [I])
  rw [fsemA] at h
  exact h

end CorefOpen

/-! ## Candidate lists are closed -/

/-- Add a candidate referent option for description `d`. -/
def InputA.addCandidate (I : InputA) (d : Nat) (o : Option Nat) : InputA :=
  { I with cands := I.cands.modify d (· ++ [o]) }

theorem InputA.candOf_addCandidate_sup (I : InputA) (d d' : Nat) (o r : Option Nat)
    (h : r ∈ I.candOf d') : r ∈ (I.addCandidate d o).candOf d' := by
  unfold InputA.candOf at h ⊢
  by_cases hd' : d' < I.nDesc
  · have h1 : (if d' < I.nDesc then I.cands.getD d' [] else [none]) = I.cands.getD d' [] :=
      ite_eq_left hd'
    have h2 : (if d' < (I.addCandidate d o).nDesc then (I.addCandidate d o).cands.getD d' []
        else [none]) = (I.addCandidate d o).cands.getD d' [] := ite_eq_left hd'
    rw [h1] at h; rw [h2]
    simp only [InputA.addCandidate, List.getD_eq_getElem?_getD, List.getElem?_modify] at h ⊢
    by_cases e : d = d'
    · subst e; cases hx : I.cands[d]? <;> simp_all
    · simp only [e, ite_false] at ⊢; simpa using h
  · have h1 : (if d' < I.nDesc then I.cands.getD d' [] else [none]) = [none] := ite_eq_right hd'
    have h2 : (if d' < (I.addCandidate d o).nDesc then (I.addCandidate d o).cands.getD d' []
        else [none]) = [none] := ite_eq_right hd'
    rw [h1] at h; rw [h2]; exact h

/-- **Adding a candidate can only widen the family.** -/
theorem admissibleA_addCandidate {A : Atoms} {I : InputA} {W : World} (d : Nat) (o : Option Nat)
    (h : AdmissibleA A I W) : AdmissibleA A (I.addCandidate d o) W :=
  ⟨fun d' => I.candOf_addCandidate_sup d d' o _ (h.dom d'), h.exist, h.cons, h.rep⟩

/-! ## Definitional laws change no family -/

/-- `φ` calls only laws with index below `n`. -/
def callsBelow (n : Nat) : Fml → Bool
  | .not p => callsBelow n p
  | .and p q => callsBelow n p && callsBelow n q
  | .or p q => callsBelow n p && callsBelow n q
  | .allQ p q => callsBelow n p && callsBelow n q
  | .someQ p q => callsBelow n p && callsBelow n q
  | .law i _ => decide (i < n)
  | _ => true

/-- **Appending laws is conservative** for formulas that call only existing laws. -/
theorem fsemA_laws_append (A : Atoms) (nDesc : Nat) (W : World) (L M : List Law) :
    ∀ (env : List Nat) (φ : Fml), callsBelow L.length φ = true →
      (fsemA A nDesc W (L ++ M) env φ ↔ fsemA A nDesc W L env φ)
  | _, .tt, _ => by rw [fsemA, fsemA]
  | _, .ff, _ => by rw [fsemA, fsemA]
  | env, .not p, h => by
    rw [fsemA, fsemA, fsemA_laws_append A nDesc W L M env p h]
  | env, .and p q, h => by
    simp only [callsBelow, Bool.and_eq_true] at h
    rw [fsemA, fsemA, fsemA_laws_append A nDesc W L M env p h.1, fsemA_laws_append A nDesc W L M env q h.2]
  | env, .or p q, h => by
    simp only [callsBelow, Bool.and_eq_true] at h
    rw [fsemA, fsemA, fsemA_laws_append A nDesc W L M env p h.1, fsemA_laws_append A nDesc W L M env q h.2]
  | env, .allQ κ p, h => by
    simp only [callsBelow, Bool.and_eq_true] at h
    rw [fsemA, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsemA_laws_append A nDesc W L M _ κ h.1) (fsemA_laws_append A nDesc W L M _ p h.2)
  | env, .someQ κ p, h => by
    simp only [callsBelow, Bool.and_eq_true] at h
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsemA_laws_append A nDesc W L M _ κ h.1) (fsemA_laws_append A nDesc W L M _ p h.2)
  | env, .law i args, h => by
    simp only [callsBelow, decide_eq_true_eq] at h
    have e1 : (L ++ M)[i]? = L[i]? := List.getElem?_append_left h
    have e2 : (L ++ M).take i = L.take i := List.take_append_of_le_length (by omega)
    rw [fsemA, fsemA]
    split
    · rename_i lw1 h1
      rw [e1] at h1
      split
      · rename_i lw2 h2
        rw [h1] at h2; cases h2; rw [e2]
      · rename_i h2; rw [h1] at h2; cases h2
    · rename_i h1
      rw [e1] at h1
      split
      · rename_i lw2 h2; rw [h1] at h2; cases h2
      · exact Iff.rfl
  | _, .denotes _, _ => by rw [fsemA, fsemA]
  | _, .exists_ _, _ => by rw [fsemA, fsemA]
  | _, .refIs _ _, _ => by rw [fsemA, fsemA]
  | _, .coref _ _, _ => by rw [fsemA, fsemA]
  | _, .attrIs _ _ _, _ => by rw [fsemA, fsemA]
  | _, .constituent _ _, _ => by rw [fsemA, fsemA]
  | _, .member _ _, _ => by rw [fsemA, fsemA]
  | _, .inComponent _ _ _, _ => by rw [fsemA, fsemA]
  | _, .reaches _ _ _, _ => by rw [fsemA, fsemA]

/-- Append definitional laws to an input. -/
def InputA.appendLaws (I : InputA) (M : List Law) : InputA := { I with laws := I.laws ++ M }

/-- **A law supply changes no family**, when the constraints call only the laws already present. -/
theorem admissibleA_appendLaws_iff (A : Atoms) (I : InputA) (M : List Law)
    (hc : ∀ c ∈ I.constraints, callsBelow I.laws.length c = true) (W : World) :
    AdmissibleA A (I.appendLaws M) W ↔ AdmissibleA A I W := by
  have key : ∀ c ∈ I.constraints,
      fsemA A I.nDesc W (I.laws ++ M) [] c ↔ fsemA A I.nDesc W I.laws [] c :=
    fun c h => fsemA_laws_append A I.nDesc W I.laws M [] c (hc c h)
  constructor
  · intro h; exact ⟨h.dom, h.exist, fun c hc' => (key c hc').mp (h.cons c hc'), h.rep⟩
  · intro h; exact ⟨h.dom, h.exist, fun c hc' => (key c hc').mpr (h.cons c hc'), h.rep⟩

/-- A question that calls only the existing laws has the same answer in every interpretation after a law
supply. -/
theorem answerOfA_appendLaws (A : Atoms) (I : InputA) (M : List Law) (q : Question) (W : World)
    (hp : callsBelow I.laws.length q.presup = true) (hb : callsBelow I.laws.length q.body = true) :
    answerOfA A (I.appendLaws M) q W = answerOfA A I q W := by
  unfold answerOfA
  have e1 := fsemA_laws_append A I.nDesc W I.laws M [] q.presup hp
  have e2 := fsemA_laws_append A I.nDesc W I.laws M [] q.body hb
  simp only [InputA.appendLaws]
  by_cases h1 : fsemA A I.nDesc W I.laws [] q.presup <;>
    by_cases h2 : fsemA A I.nDesc W I.laws [] q.body <;> simp [h1, h2, e1, e2]

end Reference
end Cascade
