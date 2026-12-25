import Cascade.Exact
import Cascade.Pipeline

/-!
# The ground assignments of a polar question, enumerated

A polar question reads finitely many ground variables, each with a finite domain.  Over an acyclic organization the
finitely many assignments that vanish elsewhere and satisfy the ground constraints decode to an answer-exact list of
worlds (`answerExact_solutions`), and reading their answer codes gives the semantic answer
(`enumerate_eq_semanticAnswer`).  Every input and question have an answer-exact list of at most three worlds
(`exists_answerExact`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Enumeration
open Cascade G

theorem exists_answerExact (I : Input) (q : Question) : ∃ ws, AnswerExact I q ws ∧ ws.length ≤ 3 := by
  classical
  let as := [Ans.yes, .no, .inapplicable].filter fun a => PossibleAns I q a
  have h : ∀ a ∈ as, PossibleAns I q a := fun a ha => by simpa using (List.mem_filter.1 ha).2
  refine ⟨as.attach.map fun a => (h a.1 a.2).choose, ⟨fun W hW => ?_, fun W hW => ?_⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hW
    exact (h a.1 a.2).choose_spec.1
  · have ha : answerOf I q W ∈ as := List.mem_filter.2 ⟨by cases answerOf I q W <;> simp, by simpa using ⟨W, hW, rfl⟩⟩
    exact ⟨_, List.mem_map.2 ⟨⟨_, ha⟩, List.mem_attach _ _, rfl⟩, (h _ ha).choose_spec.2⟩
  · simpa using List.length_filter_le _ [Ans.yes, .no, .inapplicable]

/-- The assignments with values from `dom` on `vs` and `0` elsewhere. -/
def assignments (dom : GV → List ℕ) : List GV → List (GV → ℕ)
  | [] => [fun _ => 0]
  | v :: vs => (dom v).flatMap fun x => (assignments dom vs).map fun w u => if u = v then x else w u

theorem mem_assignments {dom : GV → List ℕ} {vs : List GV} {w : GV → ℕ} :
    w ∈ assignments dom vs ↔ (∀ u ∈ vs, w u ∈ dom u) ∧ ∀ u ∉ vs, w u = 0 := by
  induction vs generalizing w with
  | nil => simp [assignments, funext_iff]
  | cons v vs ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map, ih, List.mem_cons, not_or]
    constructor
    · rintro ⟨x, hx, w, ⟨h1, h0⟩, rfl⟩
      refine ⟨fun u hu => ?_, fun u hu => by simp [hu.1, h0 u hu.2]⟩
      by_cases e : u = v
      · simpa [e] using hx
      · simpa [e] using h1 u (hu.resolve_left e)
    · rintro ⟨h1, h0⟩
      refine ⟨w v, h1 v (.inl rfl), fun u => if u ∈ vs then w u else 0,
        ⟨fun u hu => by simpa [hu] using h1 u (.inr hu), fun u hu => by simp [hu]⟩, funext fun u => ?_⟩
      by_cases e : u = v
      · simp [e]
      · by_cases hu : u ∈ vs <;> simp [e, hu, h0 u]

/-- `Cascade.compile` by structural recursion on the formula, with `r` for the law calls. -/
def compileWith (I : Input) (r : List Law → List ℕ → Fml → G) (L : List Law) : List ℕ → Fml → G
  | _, .tt => .tt
  | _, .ff => .ff
  | env, .not p => mkNot (compileWith I r L env p)
  | env, .and p q => mkAnd (compileWith I r L env p) (compileWith I r L env q)
  | env, .or p q => mkOr (compileWith I r L env p) (compileWith I r L env q)
  | env, .denotes t => mkNot (mkIn (I.refDom (t.eval env)) (.ref (t.eval env)) [0])
  | _, .exists_ b => .bit (.ex b)
  | env, .refIs t b => refTest I (t.eval env) b
  | env, .coref t u => orList (((I.bearers (t.eval env)).filter ((I.bearers (u.eval env)).contains ·)).map
      fun b => mkAnd (refTest I (t.eval env) b) (refTest I (u.eval env) b))
  | env, .attrIs a t v => orList ((I.bearers (t.eval env)).map fun b =>
      mkAnd (refTest I (t.eval env) b) (if v then .bit (.val a b) else mkNot (.bit (.val a b))))
  | env, .constituent X t => match I.org.blob? X with
    | some x => bearerTest I (t.eval env) ((I.org.constSet x).contains ·)
    | none => .ff
  | env, .member X t => match I.org.blob? X with
    | some x => bearerTest I (t.eval env) (I.org.memAtom x ·)
    | none => .ff
  | env, .inComponent X c t => match I.org.blob? X with
    | some x => bearerTest I (t.eval env) (I.org.compMember x c ·)
    | none => .ff
  | env, .reaches t Y ℓ => match I.org.blob? Y with
    | some y => bearerTest I (t.eval env) ((I.org.reachSet y ℓ).contains ·)
    | none => .ff
  | env, .law i args => match L[i]? with
    | some lw => r (L.take i) (args.map (Tm.eval env)) lw.body
    | none => .ff
  | env, .allQ κ p => andList ((List.range I.nDesc).map fun x =>
      mkOr (mkNot (compileWith I r L (x :: env) κ)) (compileWith I r L (x :: env) p))
  | env, .someQ κ p => orList ((List.range I.nDesc).map fun x =>
      mkAnd (compileWith I r L (x :: env) κ) (compileWith I r L (x :: env) p))

/-- `compileWith` iterated `n` times: law calls to depth `n`. -/
def compileTo (I : Input) : ℕ → List Law → List ℕ → Fml → G
  | 0 => fun _ _ _ => .ff
  | n + 1 => compileWith I (compileTo I n)

theorem compileTo_eq (I : Input) {n : ℕ} {L : List Law} (h : L.length < n) (env : List ℕ) (φ : Fml) :
    compileTo I n L env φ = compile I L env φ := by
  induction n generalizing L env φ with
  | zero => simp at h
  | succ n ih =>
    rw [compileTo]
    induction φ generalizing env with
    | law i args =>
      rw [compileWith, compile]
      split <;> rename_i e <;> split <;> rename_i e' <;> simp_all
      have := (List.getElem?_eq_some_iff.1 e').1
      exact ih (by simp only [List.length_take]; omega) _ _
    | constituent | member | inComponent | reaches =>
      rw [compileWith, compile]; cases I.org.blob? _ <;> rfl
    | _ => simp_all [compileWith, compile]

/-- `Cascade.Input.constraintsG` computed with `compileTo`. -/
def ground (I : Input) (q : Question) : List G :=
  let c := compileTo I (I.laws.length + 1) I.laws []
  ansG (c q.presup) (c q.body) :: (I.existList ++ I.constraints.map c ++ I.reports.map I.reportG)

theorem ground_eq (I : Input) (q : Question) : ground I q = I.constraintsG q := by
  have : compileTo I (I.laws.length + 1) I.laws [] = compile I I.laws [] :=
    funext fun φ => compileTo_eq I (Nat.lt_succ_self _) _ φ
  simp only [ground, Input.constraintsG, this]

/-- The assignments to the variables of `q` that satisfy its ground constraints. -/
def solutions (I : Input) (q : Question) : List (GV → ℕ) :=
  let cs := ground I q
  (assignments I.gdom (.ans :: (cs.flatMap G.vars ++ I.refVars)).dedup).filter fun w => cs.all (·.eval w)

theorem mem_solutions {I : Input} {q : Question} {w : GV → ℕ} : w ∈ solutions I q ↔
    ((∀ u ∈ I.allVars q, w u ∈ I.gdom u) ∧ ∀ u ∉ I.allVars q, w u = 0) ∧ ∀ c ∈ I.constraintsG q, c.eval w = true := by
  simp only [solutions, ground_eq, List.mem_filter, mem_assignments, List.mem_dedup, List.all_eq_true]; rfl

/-- The verdict read from the answer codes of the enumerated assignments. -/
def enumerate (I : Input) (q : Question) : Verdict :=
  let codes := (solutions I q).map (· .ans)
  .ofPoss ⟨codes.contains 0, codes.contains 1, codes.contains 2⟩

variable {I : Input} {q : Question}

theorem possibleAns_iff_solutions (hc : I.org.H.acyclicCheck = true) (a : Ans) :
    PossibleAns I q a ↔ ∃ w ∈ solutions I q, w .ans = a.code := by
  rw [← I.ground_iff_semantic q (I.allVars q) (fun _ h => h) hc a]
  constructor
  · rintro ⟨w, hd, hs, ha⟩
    refine ⟨fun u => if u ∈ I.allVars q then w u else 0, mem_solutions.2 ⟨⟨fun u hu => by simpa [hu] using hd u hu,
      fun u hu => by simp [hu]⟩, fun c h => ?_⟩, by simpa [Input.allVars] using ha⟩
    refine (eval_congr c fun u hu => if_pos ?_).trans (hs c h)
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, h, hu⟩))
  · rintro ⟨w, hw, ha⟩
    obtain ⟨⟨hd, -⟩, hs⟩ := mem_solutions.1 hw
    exact ⟨w, hd, hs, ha⟩

theorem enumerate_eq_semanticAnswer (hc : I.org.H.acyclicCheck = true) : enumerate I q = semanticAnswer I q := by
  have key (a : Ans) : ((solutions I q).map (· .ans)).contains a.code = (possSem I q).has a := by
    rw [Bool.eq_iff_iff, possSem_has, possibleAns_iff_solutions hc]; simp
  have h := key .yes; have h' := key .no; have h'' := key .inapplicable
  simp only [Ans.code, Poss.has] at h h' h''
  simp only [enumerate, semanticAnswer, h, h', h'']

theorem decode_solution (hc : I.org.H.acyclicCheck = true) {w : GV → ℕ} (hw : w ∈ solutions I q) :
    Admissible I (decode w) ∧ (answerOf I q (decode w)).code = w .ans := by
  obtain ⟨⟨hd, h0⟩, hs⟩ := mem_solutions.1 hw
  have hD : I.InDom w := fun d => by
    by_cases h : d < I.nDesc
    · exact hd (.ref d) (by simp [Input.allVars, Input.refVars, h])
    · have : GV.ref d ∉ I.allVars q := fun h' => by
        simp only [Input.allVars, Input.refVars, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range, reduceCtorEq, false_or] at h'
        rcases h' with ⟨c, hc, hu⟩ | ⟨d', hd', e⟩
        · simpa [GV.Allowed, h] using I.constraintsG_vars q c hc _ hu
        · exact h (by cases e; exact hd')
      simp [h0 _ this, Input.refDom, Input.candOf, h, codeOpt]
  refine ⟨⟨fun d => ?_, (I.existList_correct hD).1 fun g hg => hs g (I.mem_cG_exist q hg),
    fun c h => (compile_correct I hc hD _ _ c).1 (hs _ (I.mem_cG_cons q h)),
    fun r h => (I.reportG_correct hD r).1 (hs _ (I.mem_cG_rep q h))⟩, ?_⟩
  · obtain ⟨o, ho, he⟩ := List.mem_map.1 (hD d)
    simpa only [decode, ← he, decOpt_codeOpt] using ho
  · have := (ansG_correct w _ _ (hd .ans (by simp [Input.allVars]))).1 (hs _ (I.mem_cG_ans q))
    rw [this, answerOf, ← compile_correct I hc hD _ _ q.presup, ← compile_correct I hc hD _ _ q.body]
    cases (compile I I.laws [] q.presup).eval w <;> cases (compile I I.laws [] q.body).eval w <;> simp

theorem answerExact_solutions (hc : I.org.H.acyclicCheck = true) : AnswerExact I q ((solutions I q).map decode) where
  adm := List.forall_mem_map.2 fun _ h => (decode_solution hc h).1
  cover W hW := by
    obtain ⟨w, hw, ha⟩ := (possibleAns_iff_solutions hc _).1 ⟨W, hW, rfl⟩
    exact ⟨_, List.mem_map_of_mem hw, Ans.code_injective ((decode_solution hc hw).2.trans ha)⟩

end Cascade.Reference.Enumeration
