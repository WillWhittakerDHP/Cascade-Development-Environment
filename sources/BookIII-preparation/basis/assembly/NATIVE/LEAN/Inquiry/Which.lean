import Inquiry.Schema

/-!
# Inquiry.Which — a semantics and a verified procedure for `Query.which`

The core procedure `Cascade.Reference.run` reports every `which κ p` as `unsupported` (`Reference.run_which`): its
supported fragment is polar, and some `which` questions are not partition questions (on the input
`IB`, `Inquiry.which_not_partition`).  This module gives
`which` **one** meaning on the existing syntax and answers it by polar questions to the verified
polar procedure.

**Meaning.**  In interpretation `W`, description `x` is an *answer* of `which κ p` iff
`x < nDesc`, `κ` holds of `x` and `p` holds of `x` (`WhichHolds`).  Qualification `κ` selects
descriptions *within each interpretation*; it never filters interpretations.  The *answer set*
of `W` is `{x | WhichHolds W x}`.  An answer is a **description**, not a bearer: two answers may
co-refer; an answer need not be the "named bearer" of anything.

**Three derived objects**, deliberately not identified:
1. the per-description *status* (certainly / possibly / certainly not an answer) — `whichStatus`;
2. the *definite disjunction*: "some description is an answer" — the polar question with body
   `someQ κ p`, which can be `determined yes` while no single description is certainly an answer;
3. the *joint answer-set family* `{answer set of W | W admissible}` — `whichFamily`, enumerated
   (exponentially, with an explicit cap) over the possible answers.  Statuses + disjunction are a
   lossy projection of the family (`Inquiry.Examples.which_marginals_lose_joint`).

**Mechanism.**  `withWhich I κ p` appends one definitional law `λ x. κ x ∧ p x` (laws never
restrict interpretations; `admissible_withWhich_iff`).  Description `x`'s status is the polar
question "`law ℓ [x]`?".  Law appending is conservative (`fsem_laws_append`).
-/

namespace Inquiry
open Cascade

/-- A formula calls only laws `< n`. -/
def lawsBelow (n : Nat) : Fml → Bool
  | .not p => lawsBelow n p
  | .and p q => lawsBelow n p && lawsBelow n q
  | .or p q => lawsBelow n p && lawsBelow n q
  | .allQ p q => lawsBelow n p && lawsBelow n q
  | .someQ p q => lawsBelow n p && lawsBelow n q
  | .law i _ => decide (i < n)
  | _ => true

theorem lawsBelow_of_fmlOK (I : Input) {nL n : Nat} (h : nL ≤ n) :
    ∀ (dep : Nat) (φ : Fml), I.fmlOK nL dep φ = true → lawsBelow n φ = true
  | _, .tt, _ => rfl
  | _, .ff, _ => rfl
  | dep, .not p, hp => by
    simp only [Input.fmlOK] at hp; simp only [lawsBelow]; exact lawsBelow_of_fmlOK I h dep p hp
  | dep, .and p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp; simp only [lawsBelow, Bool.and_eq_true]
    exact ⟨lawsBelow_of_fmlOK I h dep p hp.1, lawsBelow_of_fmlOK I h dep q hp.2⟩
  | dep, .or p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp; simp only [lawsBelow, Bool.and_eq_true]
    exact ⟨lawsBelow_of_fmlOK I h dep p hp.1, lawsBelow_of_fmlOK I h dep q hp.2⟩
  | dep, .allQ p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp; simp only [lawsBelow, Bool.and_eq_true]
    exact ⟨lawsBelow_of_fmlOK I h _ p hp.1, lawsBelow_of_fmlOK I h _ q hp.2⟩
  | dep, .someQ p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp; simp only [lawsBelow, Bool.and_eq_true]
    exact ⟨lawsBelow_of_fmlOK I h _ p hp.1, lawsBelow_of_fmlOK I h _ q hp.2⟩
  | dep, .law i args, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [lawsBelow, decide_eq_true_eq]; omega
  | _, .denotes _, _ => rfl
  | _, .exists_ _, _ => rfl
  | _, .refIs _ _, _ => rfl
  | _, .coref _ _, _ => rfl
  | _, .attrIs _ _ _, _ => rfl
  | _, .constituent _ _, _ => rfl
  | _, .member _ _, _ => rfl
  | _, .inComponent _ _ _, _ => rfl
  | _, .reaches _ _ _, _ => rfl

/-- **Appending laws is conservative** for formulas that call only existing laws. -/
theorem fsem_laws_append (I : Input) (W : World) (L M : List Law) :
    ∀ (env : List Nat) (φ : Fml), lawsBelow L.length φ = true →
      (fsem I W (L ++ M) env φ ↔ fsem I W L env φ)
  | _, .tt, _ => by rw [fsem, fsem]
  | _, .ff, _ => by rw [fsem, fsem]
  | env, .not p, h => by
    rw [fsem, fsem, fsem_laws_append I W L M env p h]
  | env, .and p q, h => by
    simp only [lawsBelow, Bool.and_eq_true] at h
    rw [fsem, fsem, fsem_laws_append I W L M env p h.1, fsem_laws_append I W L M env q h.2]
  | env, .or p q, h => by
    simp only [lawsBelow, Bool.and_eq_true] at h
    rw [fsem, fsem, fsem_laws_append I W L M env p h.1, fsem_laws_append I W L M env q h.2]
  | env, .allQ κ p, h => by
    simp only [lawsBelow, Bool.and_eq_true] at h
    rw [fsem, fsem]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_laws_append I W L M _ κ h.1) (fsem_laws_append I W L M _ p h.2)
  | env, .someQ κ p, h => by
    simp only [lawsBelow, Bool.and_eq_true] at h
    rw [fsem, fsem]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_laws_append I W L M _ κ h.1) (fsem_laws_append I W L M _ p h.2)
  | env, .law i args, h => by
    simp only [lawsBelow, decide_eq_true_eq] at h
    have e1 : (L ++ M)[i]? = L[i]? := List.getElem?_append_left h
    have e2 : (L ++ M).take i = L.take i := List.take_append_of_le_length (by omega)
    rw [fsem, fsem]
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
  | _, .denotes _, _ => by rw [fsem, fsem]
  | _, .exists_ _, _ => by rw [fsem, fsem]
  | _, .refIs _ _, _ => by rw [fsem, fsem]
  | _, .coref _ _, _ => by rw [fsem, fsem]
  | _, .attrIs _ _ _, _ => by rw [fsem, fsem]
  | _, .constituent _ _, _ => by rw [fsem, fsem]
  | _, .member _ _, _ => by rw [fsem, fsem]
  | _, .inComponent _ _ _, _ => by rw [fsem, fsem]
  | _, .reaches _ _ _, _ => by rw [fsem, fsem]

/-! ## Scope checks under law extension -/

theorem fmlOK_mono (I : Input) {nL nL' : Nat} (h : nL ≤ nL') :
    ∀ (dep : Nat) (φ : Fml), I.fmlOK nL dep φ = true → I.fmlOK nL' dep φ = true
  | _, .tt, hp => hp
  | _, .ff, hp => hp
  | dep, .not p, hp => by simp only [Input.fmlOK] at hp ⊢; exact fmlOK_mono I h dep p hp
  | dep, .and p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp ⊢
    exact ⟨fmlOK_mono I h dep p hp.1, fmlOK_mono I h dep q hp.2⟩
  | dep, .or p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp ⊢
    exact ⟨fmlOK_mono I h dep p hp.1, fmlOK_mono I h dep q hp.2⟩
  | dep, .allQ p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp ⊢
    exact ⟨fmlOK_mono I h _ p hp.1, fmlOK_mono I h _ q hp.2⟩
  | dep, .someQ p q, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true] at hp ⊢
    exact ⟨fmlOK_mono I h _ p hp.1, fmlOK_mono I h _ q hp.2⟩
  | dep, .law i args, hp => by
    simp only [Input.fmlOK, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  | _, .denotes _, hp => hp
  | _, .exists_ _, hp => hp
  | _, .refIs _ _, hp => hp
  | _, .coref _ _, hp => hp
  | _, .attrIs _ _ _, hp => hp
  | _, .constituent _ _, hp => hp
  | _, .member _ _, hp => hp
  | _, .inComponent _ _ _, hp => hp
  | _, .reaches _ _ _, hp => hp

/-- The scope check below `nL` only consults laws below `nL`. -/
theorem fmlOK_laws_ext (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org.n = I.org.n)
    (nL : Nat) (hl : ∀ i < nL, I'.laws[i]? = I.laws[i]?) :
    ∀ (dep : Nat) (φ : Fml), I'.fmlOK nL dep φ = I.fmlOK nL dep φ
  | _, .tt => rfl
  | _, .ff => rfl
  | dep, .not p => by simp only [Input.fmlOK]; exact fmlOK_laws_ext I I' hn ho nL hl dep p
  | dep, .and p q => by
    simp only [Input.fmlOK, fmlOK_laws_ext I I' hn ho nL hl dep p,
      fmlOK_laws_ext I I' hn ho nL hl dep q]
  | dep, .or p q => by
    simp only [Input.fmlOK, fmlOK_laws_ext I I' hn ho nL hl dep p,
      fmlOK_laws_ext I I' hn ho nL hl dep q]
  | dep, .allQ p q => by
    simp only [Input.fmlOK, fmlOK_laws_ext I I' hn ho nL hl _ p,
      fmlOK_laws_ext I I' hn ho nL hl _ q]
  | dep, .someQ p q => by
    simp only [Input.fmlOK, fmlOK_laws_ext I I' hn ho nL hl _ p,
      fmlOK_laws_ext I I' hn ho nL hl _ q]
  | dep, .law i args => by
    have ht : I'.tmOK dep = I.tmOK dep := funext (tmOK_congr I I' hn dep)
    simp only [Input.fmlOK, ht]
    by_cases hi : i < nL
    · rw [hl i hi]
    · simp [hi]
  | dep, .denotes t => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | _, .exists_ _ => rfl
  | dep, .refIs t _ => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .coref t u => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .attrIs _ t _ => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .constituent X t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .member X t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .inComponent X _ t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .reaches t Y _ => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]

/-! ## The `which` extension -/

def whichLaw (κ p : Fml) : Law := ⟨1, .and κ p⟩

def withWhich (I : Input) (κ p : Fml) : Input := { I with laws := I.laws ++ [whichLaw κ p] }

/-- Description `x`'s status question. -/
def whichQ (I : Input) (x : Nat) : Question := ⟨.tt, .law I.laws.length [.d x]⟩

/-- The scope check of a `which` question (variable `v 0` bound once). -/
def whichOK (I : Input) (κ p : Fml) : Bool :=
  I.fmlOK I.laws.length 1 κ && I.fmlOK I.laws.length 1 p

/-- **Meaning of `which`.** -/
def WhichHolds (I : Input) (κ p : Fml) (W : World) (x : Nat) : Prop :=
  x < I.nDesc ∧ fsem I W I.laws [x] κ ∧ fsem I W I.laws [x] p

theorem laws_withWhich_lt (I : Input) (κ p : Fml) {i : Nat} (hi : i < I.laws.length) :
    (withWhich I κ p).laws[i]? = I.laws[i]? :=
  List.getElem?_append_left hi

theorem checkWF_withWhich (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : whichOK I κ p = true) : (withWhich I κ p).checkWF = true := by
  set I' := withWhich I κ p with hI'
  have hlen : I'.laws.length = I.laws.length + 1 := by simp [hI', withWhich]
  have hext : ∀ nL, nL ≤ I.laws.length → ∀ dep φ, I'.fmlOK nL dep φ = I.fmlOK nL dep φ :=
    fun nL hnL => fmlOK_laws_ext I I' rfl rfl nL
      (fun i hi => laws_withWhich_lt I κ p (by omega))
  unfold Input.checkWF at hwf ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hwf
  refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun c hc => ?_⟩, fun i hi => ?_⟩
  · rw [hlen]
    exact fmlOK_mono I' (Nat.le_succ _) 0 c (by rw [hext _ le_rfl]; exact h4 c hc)
  · rw [hlen, List.mem_range] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have := h5 i (List.mem_range.mpr hi)
      rw [laws_withWhich_lt I κ p hi]
      revert this
      cases I.laws[i]? with
      | none => simp
      | some lw => simp only; intro h; rw [hext i (le_of_lt hi)]; exact h
    · have e : I'.laws[I.laws.length]? = some (whichLaw κ p) := by
        simp [hI', withWhich]
      rw [e]
      simp only [whichLaw, Input.fmlOK, Bool.and_eq_true]
      simp only [whichOK, Bool.and_eq_true] at hw
      rw [hext _ le_rfl, hext _ le_rfl]; exact hw

theorem checkQ_whichQ (I : Input) (κ p : Fml) {x : Nat} (hx : x < I.nDesc) :
    (withWhich I κ p).checkQ (whichQ I x) = true := by
  simp [Input.checkQ, whichQ, Input.fmlOK, Input.tmOK, withWhich, whichLaw, hx]

theorem fsem_withWhich (I : Input) (κ p : Fml) (W : World) (L : List Law) (env : List Nat)
    (φ : Fml) : fsem (withWhich I κ p) W L env φ ↔ fsem I W L env φ :=
  fsem_congr I (withWhich I κ p) rfl rfl W L env φ

/-- Laws never restrict interpretations: the admissible family is unchanged. -/
theorem admissible_withWhich_iff (I : Input) (κ p : Fml) (hwf : I.checkWF = true) (W : World) :
    Admissible (withWhich I κ p) W ↔ Admissible I W := by
  have hcons : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true := by
    intro c hc
    unfold Input.checkWF at hwf
    simp only [Bool.and_eq_true, List.all_eq_true] at hwf
    exact lawsBelow_of_fmlOK I le_rfl 0 c (hwf.1.2 c hc)
  have key : ∀ c ∈ I.constraints,
      fsem (withWhich I κ p) W (withWhich I κ p).laws [] c ↔ fsem I W I.laws [] c := by
    intro c hc
    rw [fsem_withWhich]
    exact fsem_laws_append I W I.laws _ [] c (hcons c hc)
  constructor
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mp (h.cons c hc), h.rep⟩
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mpr (h.cons c hc), h.rep⟩

open Classical in
theorem answerOf_whichQ (I : Input) (κ p : Fml) (W : World) {x : Nat} (hx : x < I.nDesc) :
    answerOf (withWhich I κ p) (whichQ I x) W =
      (if WhichHolds I κ p W x then .yes else .no) := by
  have hb : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichQ I x).body ↔
      WhichHolds I κ p W x := by
    show fsem _ W (I.laws ++ [whichLaw κ p]) [] (.law I.laws.length [.d x]) ↔ _
    rw [fsem]
    have e : (I.laws ++ [whichLaw κ p])[I.laws.length]? = some (whichLaw κ p) := by simp
    split
    · rename_i lw hlw
      rw [e] at hlw; cases hlw
      simp only [List.take_left', List.map_cons, List.map_nil, Tm.eval, whichLaw]
      rw [fsem, fsem_withWhich, fsem_withWhich]
      simp [WhichHolds, hx]
    · rename_i hlw; rw [e] at hlw; cases hlw
  unfold answerOf
  have ht : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichQ I x).presup := by
    show fsem _ W _ [] .tt; rw [fsem]; trivial
  rw [if_pos ht]
  by_cases h : WhichHolds I κ p W x
  · rw [if_pos (hb.mpr h), if_pos h]
  · have : ¬ fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichQ I x).body :=
      fun h' => h (hb.mp h')
    rw [if_neg this, if_neg h]

/-- Status of `x`: which of "is an answer" (`yes`) / "is not" (`no`) occur over the family. -/
theorem possible_whichQ_iff (I : Input) (κ p : Fml) (hwf : I.checkWF = true) {x : Nat}
    (hx : x < I.nDesc) (a : Ans) :
    PossibleAns (withWhich I κ p) (whichQ I x) a ↔
      (a = .yes ∧ ∃ W, Admissible I W ∧ WhichHolds I κ p W x) ∨
      (a = .no ∧ ∃ W, Admissible I W ∧ ¬ WhichHolds I κ p W x) := by
  unfold PossibleAns
  simp only [answerOf_whichQ I κ p _ hx, admissible_withWhich_iff I κ p hwf]
  constructor
  · rintro ⟨W, hW, ha⟩
    by_cases h : WhichHolds I κ p W x
    · rw [if_pos h] at ha; exact Or.inl ⟨ha.symm, W, hW, h⟩
    · rw [if_neg h] at ha; exact Or.inr ⟨ha.symm, W, hW, h⟩
  · rintro (⟨rfl, W, hW, h⟩ | ⟨rfl, W, hW, h⟩)
    · exact ⟨W, hW, by rw [if_pos h]⟩
    · exact ⟨W, hW, by rw [if_neg h]⟩

/-- Per-description status, computed by the verified polar procedure. -/
def whichStatus (I : Input) (κ p : Fml) (b : Option Nat) : List (Nat × Outcome) :=
  (List.range I.nDesc).map fun x => (x, (Reference.runPolar (withWhich I κ p) (whichQ I x) b).1)

theorem whichStatus_sound (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : whichOK I κ p = true) {b : Option Nat} {x : Nat} (hx : x < I.nDesc) {v : Verdict}
    (hv : (Reference.runPolar (withWhich I κ p) (whichQ I x) b).1 = .verdict v) :
    (v.poss.has .yes = true ↔ ∃ W, Admissible I W ∧ WhichHolds I κ p W x) ∧
    (v.poss.has .no = true ↔ ∃ W, Admissible I W ∧ ¬ WhichHolds I κ p W x) ∧
    v.poss.has .inapplicable = false := by
  have hrun : Reference.run (withWhich I κ p) (.polar (whichQ I x)) b = .verdict v := by
    rw [run_eq_runPolar _ _ _ (checkWF_withWhich I κ p hwf hw) (checkQ_whichQ I κ p hx)]
    exact hv
  rw [Reference.run_sound _ _ b v hrun]
  refine ⟨?_, ?_, ?_⟩
  · rw [semanticAnswer_poss_has, possible_whichQ_iff I κ p hwf hx]; simp
  · rw [semanticAnswer_poss_has, possible_whichQ_iff I κ p hwf hx]; simp
  · rw [Bool.eq_false_iff]; intro h
    rw [semanticAnswer_poss_has, possible_whichQ_iff I κ p hwf hx] at h
    simp at h

theorem whichStatus_complete (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : whichOK I κ p = true) {x : Nat} (hx : x < I.nDesc) :
    ∃ v, (Reference.runPolar (withWhich I κ p) (whichQ I x) none).1 = .verdict v := by
  obtain ⟨v, hv⟩ := Reference.run_complete _ _ (checkWF_withWhich I κ p hwf hw) (checkQ_whichQ I κ p hx)
  exact ⟨v, by rw [← run_eq_runPolar _ _ _ (checkWF_withWhich I κ p hwf hw)
    (checkQ_whichQ I κ p hx)]; exact hv⟩

/-! ## The joint answer-set family -/

/-- `atom x` for the which-law. -/
def whichAtom (I : Input) (x : Nat) : Fml := .law I.laws.length [.d x]

/-- "The answer set is exactly `S`" (over all declared descriptions). -/
def exactBody (I : Input) (S : List Nat) : Fml :=
  ((List.range I.nDesc).map fun x =>
    if x ∈ S then whichAtom I x else .not (whichAtom I x)).foldr .and .tt

def exactQ (I : Input) (S : List Nat) : Question := ⟨.tt, exactBody I S⟩

theorem fsem_foldr_and (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ (l : List Fml), fsem I W L env (l.foldr .and .tt) ↔ ∀ φ ∈ l, fsem I W L env φ
  | [] => by simp only [List.foldr_nil, List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true];
             rw [fsem]; trivial
  | φ :: l => by
    rw [List.foldr_cons, fsem, fsem_foldr_and I W L env l]; simp

theorem fsem_whichAtom (I : Input) (κ p : Fml) (W : World) {x : Nat} (hx : x < I.nDesc) :
    fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichAtom I x) ↔ WhichHolds I κ p W x := by
  have := answerOf_whichQ I κ p W hx
  unfold answerOf at this
  have ht : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichQ I x).presup := by
    show fsem _ W _ [] .tt; rw [fsem]; trivial
  simp only [ht, if_true] at this
  show fsem _ W _ [] (whichQ I x).body ↔ _
  by_cases h1 : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (whichQ I x).body <;>
    by_cases h2 : WhichHolds I κ p W x <;> simp_all

theorem fsem_exactBody (I : Input) (κ p : Fml) (W : World) (S : List Nat) :
    fsem (withWhich I κ p) W (withWhich I κ p).laws [] (exactBody I S) ↔
      ∀ x < I.nDesc, (x ∈ S ↔ WhichHolds I κ p W x) := by
  rw [exactBody, fsem_foldr_and]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  by_cases hS : x ∈ S
  · simp only [hS, if_true, true_iff]; exact fsem_whichAtom I κ p W hx
  · simp only [hS, if_false, false_iff]; rw [fsem, fsem_whichAtom I κ p W hx]

theorem checkQ_exactQ (I : Input) (κ p : Fml) (S : List Nat) :
    (withWhich I κ p).checkQ (exactQ I S) = true := by
  simp only [Input.checkQ, exactQ, exactBody, Bool.and_eq_true]
  refine ⟨rfl, ?_⟩
  have hgen : ∀ l : List Nat, (∀ x ∈ l, x < I.nDesc) →
      (withWhich I κ p).fmlOK (withWhich I κ p).laws.length 0
        ((l.map fun x => if x ∈ S then whichAtom I x else .not (whichAtom I x)).foldr .and .tt)
        = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons y l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons, Input.fmlOK, Bool.and_eq_true]
      refine ⟨?_, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
      have hy := hl y List.mem_cons_self
      split <;> simp [whichAtom, Input.fmlOK, Input.tmOK, withWhich, whichLaw, hy]
  exact hgen _ fun x hx => List.mem_range.mp hx

/-- Is "answer set = S" possible? -/
theorem possible_exact_iff (I : Input) (κ p : Fml) (hwf : I.checkWF = true) (S : List Nat) :
    (∃ a, a = Ans.yes ∧ PossibleAns (withWhich I κ p) (exactQ I S) a) ↔
      ∃ W, Admissible I W ∧ ∀ x < I.nDesc, (x ∈ S ↔ WhichHolds I κ p W x) := by
  simp only [exists_eq_left, PossibleAns]
  constructor
  · rintro ⟨W, hW, ha⟩
    refine ⟨W, (admissible_withWhich_iff I κ p hwf W).mp hW, ?_⟩
    unfold answerOf at ha
    have ht : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (exactQ I S).presup := by
      show fsem _ W _ [] .tt; rw [fsem]; trivial
    simp only [ht, if_true] at ha
    split at ha
    · rename_i h; exact (fsem_exactBody I κ p W S).mp h
    · cases ha
  · rintro ⟨W, hW, h⟩
    refine ⟨W, (admissible_withWhich_iff I κ p hwf W).mpr hW, ?_⟩
    unfold answerOf
    have ht : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (exactQ I S).presup := by
      show fsem _ W _ [] .tt; rw [fsem]; trivial
    have hb : fsem (withWhich I κ p) W (withWhich I κ p).laws [] (exactQ I S).body :=
      (fsem_exactBody I κ p W S).mpr h
    simp [ht, hb]

/-- Enumerate the joint family over the *possible answers* `C`, if `|C| ≤ cap`.  Each candidate
subset costs one polar run; `none` means the cap was hit (no claim). -/
def whichFamily (I : Input) (κ p : Fml) (C : List Nat) (cap : Nat) (b : Option Nat) :
    Option (List (List Nat × Outcome)) :=
  if C.length ≤ cap then
    some (C.sublists.map fun S => (S, (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1))
  else none

/-- **Family soundness and completeness.**  If `C` contains every possible answer (e.g. it is
the set of descriptions whose status allows `yes`) and every candidate run returned a verdict,
then the subsets reported `yes`-possible are exactly the answer sets of admissible
interpretations (up to membership on declared descriptions). -/
theorem whichFamily_correct (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : whichOK I κ p = true) {C : List Nat} {cap : Nat} {b : Option Nat}
    {fam : List (List Nat × Outcome)} (hf : whichFamily I κ p C cap b = some fam)
    (hall : fam.all (fun e => isVerdict e.2) = true)
    (hC : ∀ W x, Admissible I W → WhichHolds I κ p W x → x ∈ C) :
    (∀ e ∈ fam, (outPoss e.2).has .yes = true →
      ∃ W, Admissible I W ∧ ∀ x < I.nDesc, (x ∈ e.1 ↔ WhichHolds I κ p W x)) ∧
    (∀ W, Admissible I W → ∃ e ∈ fam, (outPoss e.2).has .yes = true ∧
      ∀ x < I.nDesc, (x ∈ e.1 ↔ WhichHolds I κ p W x)) := by
  unfold whichFamily at hf
  split at hf
  · cases hf
    have hverd : ∀ S, isVerdict (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1 = true →
        ((outPoss (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1).has .yes = true ↔
          ∃ W, Admissible I W ∧ ∀ x < I.nDesc, (x ∈ S ↔ WhichHolds I κ p W x)) := by
      intro S hS
      revert hS
      cases e : (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1 with
      | verdict v =>
        intro _
        have hrun : Reference.run (withWhich I κ p) (.polar (exactQ I S)) b = .verdict v := by
          rw [run_eq_runPolar _ _ _ (checkWF_withWhich I κ p hwf hw) (checkQ_exactQ I κ p S)]
          exact e
        simp only [outPoss]
        rw [Reference.run_sound _ _ b v hrun, semanticAnswer_poss_has, ← possible_exact_iff I κ p hwf S]
        simp
      | unsupported r => simp [isVerdict]
      | exhausted k i => simp [isVerdict]
    refine ⟨?_, ?_⟩
    · intro e he hy
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp he
      exact (hverd S (List.all_eq_true.mp hall _ he)).mp hy
    · intro W hW
      classical
      let S := C.filter (fun x => decide (WhichHolds I κ p W x))
      have hS : S ∈ C.sublists := List.mem_sublists.mpr List.filter_sublist
      have hmem : (S, (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1) ∈
          C.sublists.map (fun S => (S, (Reference.runPolar (withWhich I κ p) (exactQ I S) b).1)) :=
        List.mem_map.mpr ⟨S, hS, rfl⟩
      have hex : ∀ x < I.nDesc, (x ∈ S ↔ WhichHolds I κ p W x) := by
        intro x _
        simp only [S, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hC W x hW h, h⟩⟩
      refine ⟨_, hmem, (hverd S (List.all_eq_true.mp hall _ hmem)).mpr ⟨W, hW, hex⟩, hex⟩
  · cases hf

end Inquiry
