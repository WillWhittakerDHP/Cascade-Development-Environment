import Cascade.Language.Basic
import Cascade.Reference

/-!
# Cascade.Language.Reference — the language of reference and attribution as a signature

The formulas of reference and attribution (`Cascade.Fml`) — denotation, existence of candidate
bearers, reference, co-reference, attribute values, four structural relation families, definitional
laws, and quantification over descriptions — are one instance of the general language: a
**reference signature** with two sorts and a fixed family of relation symbols, interpreted by
an interpretation of descriptions (`Cascade.World`) together with a supplier of the four
structural relations (`Cascade.Reference.Atoms`).

* **Sorts.**  `desc` (descriptions) and `bearer` (candidate bearers).  The description domain is
  `0 … nDesc - 1`; quantifiers of the reference language range over it.
* **Relation symbols.**  `ref` (a description refers to a bearer — a partial function in each
  interpretation), `exists_` (a bearer exists), `attr a v` (attribute `a` of a bearer has value `v`),
  and the four structural families `constituent X`, `member X`, `inComponent X c`, `reaches Y ℓ`.
  The structural symbols are vocabulary like any other: what they hold of is supplied by an
  `Atoms` value; nothing in the signature fixes their meaning or relates them to one another.
* **Constants.**  Description `i` is the constant `2 i`, bearer `b` the constant `2 b + 1`.

**The translation** `translate L φ` replaces every atom about "the bearer of `t`" by an explicit
existential over the bearer sort, unfolds definitional laws (laws refer only to earlier laws), and
turns description quantifiers into sorted quantifiers.  It is **exact**: a reference formula holds
under `fsemA` iff its translation holds in the reference interpretation (`fsemA_iff_sat`); so the
answer of a reference question in one interpretation (`answerOfA_eq`) and its semantic verdict
(`semanticAnswerA_eq`) are the general answer and verdict over the family of reference
interpretations of the admissible worlds.  The general language therefore does not depend on four
fixed relations: they are one signature among others, and the reference semantics is a
conservative instance of general inquiry.
-/

namespace Cascade.Language.Referential
open Cascade Cascade.Reference

/-- The sorts of the reference signature. -/
inductive RefSort where
  | desc
  | bearer
  deriving DecidableEq, Repr

/-- The relation symbols of the reference signature. -/
inductive RefRel where
  | ref
  | exists_
  | attr (a : ℕ) (v : Bool)
  | constituent (X : ℕ)
  | member (X : ℕ)
  | inComponent (X c : ℕ)
  | reaches (Y ℓ : ℕ)
  deriving DecidableEq, Repr

/-- Arities: `ref` relates a description and a bearer; every other symbol is unary on bearers. -/
def RefRel.arity : RefRel → List RefSort
  | .ref => [.desc, .bearer]
  | _ => [.bearer]

/-- **The reference signature.** -/
def refSig : Signature := ⟨RefSort, RefRel, RefRel.arity⟩

/-- Elements: descriptions and bearers. -/
inductive RefElem where
  | desc (i : ℕ)
  | bearer (b : ℕ)
  deriving DecidableEq, Repr

/-- Constant names of descriptions and bearers. -/
def descConst (i : ℕ) : ℕ := 2 * i
def bearerConst (b : ℕ) : ℕ := 2 * b + 1

/-- What the reference symbols hold of, in an interpretation of descriptions with a supplier of the
structural relations. -/
def refHolds (A : Atoms) (W : World) : RefRel → List RefElem → Prop
  | .ref, [.desc d, .bearer b] => W.ref d = some b
  | .exists_, [.bearer b] => W.ex b = true
  | .attr a v, [.bearer b] => W.val a b = v
  | .constituent X, [.bearer b] => A.constituent X b
  | .member X, [.bearer b] => A.member X b
  | .inComponent X c, [.bearer b] => A.inComponent X c b
  | .reaches Y ℓ, [.bearer b] => A.reaches b Y ℓ
  | _, _ => False

/-- The domains: descriptions below `nDesc`, every bearer. -/
def refDom (nDesc : ℕ) : RefSort → Set RefElem
  | .desc => {e | ∃ i < nDesc, e = .desc i}
  | .bearer => {e | ∃ b, e = .bearer b}

/-- **The reference interpretation** of a world under a supplier of the structural relations. -/
def refInterp (A : Atoms) (W : World) (nDesc : ℕ) : Interp refSig RefElem where
  dom := refDom nDesc
  const c := some (if c % 2 = 0 then .desc (c / 2) else .bearer (c / 2))
  holds := refHolds A W

/-! ## The translation -/

/-- The default description term (the value of an unbound description variable is `0`). -/
def dflt : Term := .const (descConst 0)

/-- Translation of a description term under a list of terms for its de Bruijn variables. -/
def trTm (s : List Term) : Tm → Term
  | .d i => .const (descConst i)
  | .v k => s.getD k dflt

/-- "The bearer of `t` satisfies `R`", with the bearer bound to variable `n`. -/
def ofBearer (n : ℕ) (t : Term) (R : RefRel) : Formula refSig :=
  .ex n .bearer (.and (.rel .ref [t, .var n]) (.rel R [.var n]))

/-- **The translation** of reference formulas, with fresh variable names from `n` and the terms
`s` for the description variables in scope. -/
def tr : List Law → ℕ → List Term → Fml → Formula refSig
  | _, _, _, .tt => .tt
  | _, _, _, .ff => .ff
  | L, n, s, .not p => .not (tr L n s p)
  | L, n, s, .and p q => .and (tr L n s p) (tr L n s q)
  | L, n, s, .or p q => .or (tr L n s p) (tr L n s q)
  | _, n, s, .denotes t => .ex n .bearer (.rel .ref [trTm s t, .var n])
  | _, _, _, .exists_ b => .rel .exists_ [.const (bearerConst b)]
  | _, _, s, .refIs t b => .rel .ref [trTm s t, .const (bearerConst b)]
  | _, n, s, .coref t u => .ex n .bearer (.and (.rel .ref [trTm s t, .var n]) (.rel .ref [trTm s u, .var n]))
  | _, n, s, .attrIs a t v => ofBearer n (trTm s t) (.attr a v)
  | _, n, s, .constituent X t => ofBearer n (trTm s t) (.constituent X)
  | _, n, s, .member X t => ofBearer n (trTm s t) (.member X)
  | _, n, s, .inComponent X c t => ofBearer n (trTm s t) (.inComponent X c)
  | _, n, s, .reaches t Y ℓ => ofBearer n (trTm s t) (.reaches Y ℓ)
  | L, n, s, .law i args =>
      match hL : L[i]? with
      | some lw => tr (L.take i) n (args.map (trTm s)) lw.body
      | none => .ff
  | L, n, s, .allQ κ p =>
      .all n .desc (.or (.not (tr L (n + 1) (.var n :: s) κ)) (tr L (n + 1) (.var n :: s) p))
  | L, n, s, .someQ κ p =>
      .ex n .desc (.and (tr L (n + 1) (.var n :: s) κ) (tr L (n + 1) (.var n :: s) p))
termination_by L _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The translation of a closed formula. -/
def translate (L : List Law) (φ : Fml) : Formula refSig := tr L 0 [] φ

/-- The translation of a polar question. -/
def translateQ (L : List Law) (q : Cascade.Question) : Language.Question refSig :=
  ⟨translate L q.presup, translate L q.body⟩

/-! ## Exactness -/

section Exact
variable (A : Atoms) (W : World) (nDesc : ℕ)

/-- The terms `s` stand for the description values `env`, under every assignment that agrees with
`ρ` below the fresh name `n`. -/
def Good (n : ℕ) (s : List Term) (env : List ℕ) (ρ : Assign RefElem) : Prop :=
  ∀ ρ' : Assign RefElem, (∀ x < n, ρ' x = ρ x) →
    ∀ k, (s.getD k dflt).eval (refInterp A W nDesc) ρ' = some (.desc (env.getD k 0))

variable {A W nDesc}

theorem eval_descConst (ρ : Assign RefElem) (i : ℕ) :
    (Term.const (descConst i)).eval (refInterp A W nDesc) ρ = some (.desc i) := by
  simp [Term.eval, refInterp, descConst]

theorem eval_bearerConst (ρ : Assign RefElem) (b : ℕ) :
    (Term.const (bearerConst b)).eval (refInterp A W nDesc) ρ = some (.bearer b) := by
  simp only [Term.eval, refInterp, bearerConst, Option.some.injEq]
  have h1 : (2 * b + 1) % 2 = 1 := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  simp [h1, h2]

theorem eval_trTm {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem}
    (hG : Good A W nDesc n s env ρ) {ρ' : Assign RefElem} (h : ∀ x < n, ρ' x = ρ x) (t : Tm) :
    (trTm s t).eval (refInterp A W nDesc) ρ' = some (.desc (t.eval env)) := by
  cases t with
  | d i => exact eval_descConst ρ' i
  | v k => exact hG ρ' h k

theorem eval_var_update (ρ : Assign RefElem) (n : ℕ) (e : RefElem) :
    (Term.var n).eval (refInterp A W nDesc) (Function.update ρ n (some e)) = some e := by
  simp [Term.eval]

theorem good_empty (ρ : Assign RefElem) : Good A W nDesc 0 [] [] ρ := by
  intro ρ' _ k; simp [dflt, eval_descConst]

theorem good_succ {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem}
    (hG : Good A W nDesc n s env ρ) (x : ℕ) :
    Good A W nDesc (n + 1) (.var n :: s) (x :: env) (Function.update ρ n (some (.desc x))) := by
  intro ρ' h k
  cases k with
  | zero => simp [Term.eval, h n (by omega)]
  | succ k =>
    simp only [List.getD_cons_succ]
    apply hG
    intro y hy
    rw [h y (by omega), Function.update_of_ne (by omega)]

theorem good_args {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem}
    (hG : Good A W nDesc n s env ρ) (args : List Tm) :
    Good A W nDesc n (args.map (trTm s)) (args.map (Tm.eval env)) ρ := by
  intro ρ' h k
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hk : args[k]? with
  | none => simp [dflt, eval_descConst]
  | some t => simpa using eval_trTm hG h t

theorem good_agree {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem}
    (hG : Good A W nDesc n s env ρ) (e : RefElem) :
    ∀ ρ' : Assign RefElem, (∀ x < n, ρ' x = Function.update ρ n (some e) x) →
      ∀ x < n, ρ' x = ρ x := by
  intro ρ' h x hx; rw [h x hx, Function.update_of_ne (by omega)]

/-- The pattern "some bearer `y` is referred to by `t` and `R` holds of `y`". -/
theorem sat_ofBearer {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem}
    (hG : Good A W nDesc n s env ρ) (t : Tm) (R : RefRel) :
    sat (refInterp A W nDesc) ρ (ofBearer n (trTm s t) R) ↔
      ∃ b, W.ref (t.eval env) = some b ∧ refHolds A W R [.bearer b] := by
  simp only [ofBearer, sat]
  constructor
  · rintro ⟨e, ⟨b, rfl⟩, ⟨es, hes, hr⟩, ⟨es', hes', hr'⟩⟩
    have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
    simp only [Term.evalList, ht, eval_var_update] at hes hes'; simp at hes hes'
    subst hes hes'
    exact ⟨b, hr, hr'⟩
  · rintro ⟨b, hb, hR⟩
    have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
    exact ⟨.bearer b, ⟨b, rfl⟩, ⟨[.desc (t.eval env), .bearer b], by simp only [Term.evalList, ht, eval_var_update], hb⟩,
      ⟨[.bearer b], by simp only [Term.evalList, eval_var_update], hR⟩⟩

/-- **Exactness of the translation**, for every formula, law list and environment. -/
theorem tr_correct : ∀ (m : ℕ) (L : List Law), L.length = m → ∀ (φ : Fml) (n : ℕ) (s : List Term)
    (env : List ℕ) (ρ : Assign RefElem), Good A W nDesc n s env ρ →
    (sat (refInterp A W nDesc) ρ (tr L n s φ) ↔ fsemA A nDesc W L env φ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro L hLm φ
  induction φ with
  | tt => intro n s env ρ _; simp [tr, fsemA, sat]
  | ff => intro n s env ρ _; simp [tr, fsemA, sat]
  | not p ih => intro n s env ρ hG; rw [tr, fsemA, sat, ih n s env ρ hG]
  | and p q ihp ihq => intro n s env ρ hG; rw [tr, fsemA, sat, ihp n s env ρ hG, ihq n s env ρ hG]
  | or p q ihp ihq => intro n s env ρ hG; rw [tr, fsemA, sat, ihp n s env ρ hG, ihq n s env ρ hG]
  | denotes t =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    constructor
    · rintro ⟨e, ⟨b, rfl⟩, ⟨es, hes, hr⟩⟩
      have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
      simp only [Term.evalList, ht, eval_var_update] at hes; simp at hes
      subst hes
      have : W.ref (t.eval env) = some b := hr
      rw [this]; simp
    · intro h
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
      have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
      exact ⟨.bearer b, ⟨b, rfl⟩, ⟨[.desc (t.eval env), .bearer b], by simp only [Term.evalList, ht, eval_var_update], hb⟩⟩
  | exists_ b =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    constructor
    · rintro ⟨es, hes, hr⟩
      simp [Term.evalList, eval_bearerConst] at hes
      subst hes; exact hr
    · intro h; exact ⟨[.bearer b], by simp [Term.evalList, eval_bearerConst], h⟩
  | refIs t b =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    have ht := eval_trTm hG (fun _ _ => rfl) t
    constructor
    · rintro ⟨es, hes, hr⟩
      simp [Term.evalList, ht, eval_bearerConst] at hes
      subst hes; exact hr
    · intro h; exact ⟨[.desc (t.eval env), .bearer b], by simp [Term.evalList, ht, eval_bearerConst], h⟩
  | coref t u =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    constructor
    · rintro ⟨e, ⟨b, rfl⟩, ⟨es, hes, hr⟩, ⟨es', hes', hr'⟩⟩
      have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
      have hu := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) u
      simp only [Term.evalList, ht, hu, eval_var_update] at hes hes'; simp at hes hes'
      subst hes hes'
      exact ⟨b, hr, hr'⟩
    · rintro ⟨b, hb, hb'⟩
      have ht := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) t
      have hu := eval_trTm hG (good_agree hG (.bearer b) _ (fun _ _ => rfl)) u
      exact ⟨.bearer b, ⟨b, rfl⟩, ⟨[.desc (t.eval env), .bearer b], by simp only [Term.evalList, ht, eval_var_update], hb⟩,
        ⟨[.desc (u.eval env), .bearer b], by simp only [Term.evalList, hu, eval_var_update], hb'⟩⟩
  | attrIs a t v => intro n s env ρ hG; rw [tr, fsemA, sat_ofBearer hG]; rfl
  | constituent X t => intro n s env ρ hG; rw [tr, fsemA, sat_ofBearer hG]; rfl
  | member X t => intro n s env ρ hG; rw [tr, fsemA, sat_ofBearer hG]; rfl
  | inComponent X c t => intro n s env ρ hG; rw [tr, fsemA, sat_ofBearer hG]; rfl
  | reaches t Y ℓ => intro n s env ρ hG; rw [tr, fsemA, sat_ofBearer hG]; rfl
  | law i args =>
    intro n s env ρ hG
    rw [tr, fsemA]
    split
    · rename_i lw hL
      split
      · rename_i lw' hL'
        rw [hL] at hL'; cases hL'
        have hlen : (L.take i).length < m := by
          have := (List.getElem?_eq_some_iff.mp hL).1
          simp only [List.length_take]; omega
        exact IH _ hlen (L.take i) rfl lw.body n _ _ ρ (good_args hG args)
      · rename_i hL'; rw [hL] at hL'; cases hL'
    · rename_i hL
      split
      · rename_i lw' hL'; rw [hL] at hL'; cases hL'
      · simp [sat]
  | allQ κ p ihκ ihp =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    constructor
    · intro h x hx hκ
      have h' := h (.desc x) ⟨x, hx, rfl⟩
      rcases h' with h' | h'
      · exact absurd ((ihκ (n + 1) _ (x :: env) _ (good_succ hG x)).2 hκ) h'
      · exact (ihp (n + 1) _ (x :: env) _ (good_succ hG x)).1 h'
    · rintro h e ⟨x, hx, rfl⟩
      by_cases hκ : fsemA A nDesc W L (x :: env) κ
      · exact Or.inr ((ihp (n + 1) _ (x :: env) _ (good_succ hG x)).2 (h x hx hκ))
      · exact Or.inl (fun h' => hκ ((ihκ (n + 1) _ (x :: env) _ (good_succ hG x)).1 h'))
  | someQ κ p ihκ ihp =>
    intro n s env ρ hG
    rw [tr, fsemA]
    simp only [sat]
    constructor
    · rintro ⟨e, ⟨x, hx, rfl⟩, h1, h2⟩
      exact ⟨x, hx, (ihκ (n + 1) _ (x :: env) _ (good_succ hG x)).1 h1,
        (ihp (n + 1) _ (x :: env) _ (good_succ hG x)).1 h2⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨.desc x, ⟨x, hx, rfl⟩, (ihκ (n + 1) _ (x :: env) _ (good_succ hG x)).2 h1,
        (ihp (n + 1) _ (x :: env) _ (good_succ hG x)).2 h2⟩

/-- **The reference semantics is satisfaction of the translation** (closed formulas). -/
theorem fsemA_iff_sat (L : List Law) (φ : Fml) :
    fsemA A nDesc W L [] φ ↔ sat (refInterp A W nDesc) Assign.empty (translate L φ) :=
  (tr_correct L.length L rfl φ 0 [] [] Assign.empty (good_empty _)).symm

end Exact

/-- The reference interpretations of the admissible worlds of an input. -/
def refFamily (A : Atoms) (I : InputA) : Set (Interp refSig RefElem) :=
  {J | ∃ W, AdmissibleA A I W ∧ J = refInterp A W I.nDesc}

/-- **The answer of a reference question in one world is the general answer of its translation.** -/
theorem answerOfA_eq (A : Atoms) (I : InputA) (q : Cascade.Question) (W : World) :
    answerOfA A I q W = (translateQ I.laws q).answer (refInterp A W I.nDesc) := by
  unfold answerOfA Language.Question.answer translateQ
  have h1 := fsemA_iff_sat (A := A) (W := W) (nDesc := I.nDesc) I.laws q.presup
  have h2 := fsemA_iff_sat (A := A) (W := W) (nDesc := I.nDesc) I.laws q.body
  by_cases a : fsemA A I.nDesc W I.laws [] q.presup
  · by_cases b : fsemA A I.nDesc W I.laws [] q.body
    · rw [if_pos a, if_pos (h1.1 a), if_pos b, if_pos (h2.1 b)]
    · rw [if_pos a, if_pos (h1.1 a), if_neg b, if_neg (fun h => b (h2.2 h))]
  · rw [if_neg a, if_neg (fun h => a (h1.2 h))]

/-- **The semantic verdict of a reference question is the general verdict of its translation over the
reference interpretations of the admissible worlds.** -/
theorem semanticAnswerA_eq (A : Atoms) (I : InputA) (q : Cascade.Question) :
    semanticAnswerA A I q = (translateQ I.laws q).verdict (refFamily A I) := by
  symm
  apply Language.Question.verdict_eq_ofPoss
  intro a
  simp only [Language.Question.field, Cascade.Answer.Field.mem_iff, refFamily]
  have key : (possSemA A I q).has a = true ↔ PossibleAnsA A I q a := by
    cases a <;> simp [possSemA, Cascade.Poss.has]
  rw [key]
  constructor
  · rintro ⟨W, hW, rfl⟩; exact ⟨_, ⟨W, hW, rfl⟩, (answerOfA_eq A I q W).symm⟩
  · rintro ⟨_, ⟨W, hW, rfl⟩, h⟩; exact ⟨W, hW, by rw [answerOfA_eq]; exact h⟩

end Cascade.Language.Referential
