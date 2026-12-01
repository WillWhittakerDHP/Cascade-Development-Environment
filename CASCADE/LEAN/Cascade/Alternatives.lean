import Cascade.Family
import Cascade.Pipeline

/-!
# Cascade.Alternatives — unknown organization at the level of the general inference core

`Cascade.Input` fixes **one** interpreted Harel organization; its worlds vary only reference,
existence and attributes.  An organizational stand-in therefore cannot be an `Input`.  Here a
stand-in at the general-core level is a base input together with a **listed family of
alternative organizations** (`Os : List Org`).  The alternatives may differ in blob count,
nesting (`sub`), orthogonal components, edges and bearer assignment.  Identity across
alternatives is declared, not inferred: description indices and bearer tokens mean the same
thing in every alternative, and the first `k` blobs are **ports** (boundary blobs with stable
index); every other blob index is an anonymous artifact of one alternative and may not be named
by a question (`runF` returns `unsupported`).

Proved here:

* `fsem_orgIndep`, `semanticAnswer_orgIndep` — **undecomposed bearer**: a question whose
  formulas (and whose input's constraints and laws) never consult the organization has the same
  semantic answer under every organization; `orgFree_family` — such a question is answered by the
  stand-in without shaping it at all.  `OrgFree` is a sufficient syntactic condition, not a
  characterization; and the family varies only the organization (candidate bearers, existence
  options and reports are shared), so a stand-in whose alternatives change which bearers exist
  needs a family of whole inputs (not built here);
* `runF_eq` — **compatible-structure family**: running the verified reference evaluator `Cascade.Reference.run`
  on every alternative and joining the possibility sets computes exactly the family's semantic
  answer `semanticAnswerF` (built on `Reference.run_eq_semanticAnswer`).  Refusals have a fixed precedence
  independent of list order (`combine`); the port guard covers the question, every law body and
  every constraint (`blobsIn`), and every alternative must contain the declared ports;
* `semanticAnswerF_determined_iff` / `_noAdmissible_iff` and `field_bridge` — that answer is the
  generic `Cascade.Answer.Field` of the family of (alternative, admissible world) pairs;
* `toPoss_ofPoss` — the core's verdicts lose no possibility information.

The family is **listed** (finite, explicitly enumerated).  This is the declared scope: it does
not represent an open-world unbounded topology (see `Cascade.Standin` for the compact interval form
of edge/member uncertainty and its exactness theorems).
-/

namespace Cascade.Alternatives
open Cascade

/-! ## Organization-free questions: the undecomposed bearer -/

/-- Formulas that never consult the organization. -/
def OrgFree : Fml → Bool
  | .tt => true
  | .ff => true
  | .not p => OrgFree p
  | .and p q => OrgFree p && OrgFree q
  | .or p q => OrgFree p && OrgFree q
  | .denotes _ => true
  | .exists_ _ => true
  | .refIs _ _ => true
  | .coref _ _ => true
  | .attrIs _ _ _ => true
  | .constituent _ _ => false
  | .member _ _ => false
  | .inComponent _ _ _ => false
  | .reaches _ _ _ => false
  | .law _ _ => true
  | .allQ κ p => OrgFree κ && OrgFree p
  | .someQ κ p => OrgFree κ && OrgFree p

def LawsOrgFree (L : List Law) : Prop := ∀ lw ∈ L, OrgFree lw.body = true

theorem fsem_law_iff (I : Input) (W : World) (L : List Law) (env : List Nat) (i : Nat)
    (args : List Tm) :
    fsem I W L env (.law i args) ↔
      ∃ lw, L[i]? = some lw ∧ fsem I W (L.take i) (args.map (Tm.eval env)) lw.body := by
  rw [fsem]
  split
  · rename_i lw hlw
    exact ⟨fun h => ⟨lw, hlw, h⟩, fun ⟨lw', h1, h2⟩ => by
      rw [hlw] at h1; cases h1; exact h2⟩
  · rename_i hn
    simp only [false_iff, not_exists, not_and]
    intro lw h; rw [hn] at h; cases h

/-- **Organization independence.** -/
theorem fsem_orgIndep (I I' : Input) (hn : I.nDesc = I'.nDesc) (W : World) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), LawsOrgFree L → OrgFree φ = true →
      (fsem I W L env φ ↔ fsem I' W L env φ)
  | _, _, .tt, _, _ => by rw [fsem, fsem]
  | _, _, .ff, _, _ => by rw [fsem, fsem]
  | L, env, .not p, hL, hφ => by
    rw [fsem, fsem]; exact not_congr (fsem_orgIndep I I' hn W L env p hL hφ)
  | L, env, .and p q, hL, hφ => by
    simp only [OrgFree, Bool.and_eq_true] at hφ
    rw [fsem, fsem]
    exact and_congr (fsem_orgIndep I I' hn W L env p hL hφ.1)
      (fsem_orgIndep I I' hn W L env q hL hφ.2)
  | L, env, .or p q, hL, hφ => by
    simp only [OrgFree, Bool.and_eq_true] at hφ
    rw [fsem, fsem]
    exact or_congr (fsem_orgIndep I I' hn W L env p hL hφ.1)
      (fsem_orgIndep I I' hn W L env q hL hφ.2)
  | _, _, .denotes _, _, _ => by rw [fsem, fsem]
  | _, _, .exists_ _, _, _ => by rw [fsem, fsem]
  | _, _, .refIs _ _, _, _ => by rw [fsem, fsem]
  | _, _, .coref _ _, _, _ => by rw [fsem, fsem]
  | _, _, .attrIs _ _ _, _, _ => by rw [fsem, fsem]
  | _, _, .constituent _ _, _, h => by simp [OrgFree] at h
  | _, _, .member _ _, _, h => by simp [OrgFree] at h
  | _, _, .inComponent _ _ _, _, h => by simp [OrgFree] at h
  | _, _, .reaches _ _ _, _, h => by simp [OrgFree] at h
  | L, env, .law i args, hL, _ => by
    rw [fsem_law_iff, fsem_law_iff]
    refine exists_congr fun lw => and_congr_right fun hlw => ?_
    have hmem : lw ∈ L := List.mem_of_getElem? hlw
    have hlt : i < L.length := (List.getElem?_eq_some_iff.mp hlw).1
    exact fsem_orgIndep I I' hn W (L.take i) _ lw.body
      (fun lw' h => hL lw' (List.mem_of_mem_take h)) (hL lw hmem)
  | L, env, .allQ κ p, hL, hφ => by
    simp only [OrgFree, Bool.and_eq_true] at hφ
    rw [fsem, fsem, hn]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_orgIndep I I' hn W L (x :: env) κ hL hφ.1)
      (fsem_orgIndep I I' hn W L (x :: env) p hL hφ.2)
  | L, env, .someQ κ p, hL, hφ => by
    simp only [OrgFree, Bool.and_eq_true] at hφ
    rw [fsem, fsem, hn]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_orgIndep I I' hn W L (x :: env) κ hL hφ.1)
      (fsem_orgIndep I I' hn W L (x :: env) p hL hφ.2)
termination_by L _ φ _ _ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- Replace the organization of an input, keeping everything else. -/
def withOrg (I : Input) (O : Org) : Input := { I with org := O }

/-- The input's own constraints and laws never consult the organization. -/
def InputOrgFree (I : Input) : Prop :=
  LawsOrgFree I.laws ∧ ∀ c ∈ I.constraints, OrgFree c = true

/-- A question that never consults the organization. -/
def QOrgFree (q : Question) : Prop := OrgFree q.presup = true ∧ OrgFree q.body = true

theorem admissible_withOrg (I : Input) (O : Org) (hI : InputOrgFree I) (W : World) :
    Admissible (withOrg I O) W ↔ Admissible I W := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun c hc => (fsem_orgIndep I (withOrg I O) rfl W _ _ c hI.1 (hI.2 c hc)).mpr
      (h3 c hc), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun c hc => (fsem_orgIndep I (withOrg I O) rfl W _ _ c hI.1 (hI.2 c hc)).mp
      (h3 c hc), h4⟩

theorem answerOf_withOrg (I : Input) (O : Org) (hI : InputOrgFree I) (q : Question)
    (hq : QOrgFree q) (W : World) : answerOf (withOrg I O) q W = answerOf I q W := by
  have hp : fsem (withOrg I O) W (withOrg I O).laws [] q.presup ↔ fsem I W I.laws [] q.presup :=
    (fsem_orgIndep I (withOrg I O) rfl W I.laws [] q.presup hI.1 hq.1).symm
  have hb : fsem (withOrg I O) W (withOrg I O).laws [] q.body ↔ fsem I W I.laws [] q.body :=
    (fsem_orgIndep I (withOrg I O) rfl W I.laws [] q.body hI.1 hq.2).symm
  unfold answerOf
  by_cases h1 : fsem I W I.laws [] q.presup
  · rw [if_pos (hp.mpr h1), if_pos h1]
    by_cases h2 : fsem I W I.laws [] q.body
    · rw [if_pos (hb.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (hb.mp h)), if_neg h2]
  · rw [if_neg (fun h => h1 (hp.mp h)), if_neg h1]

/-- **Undecomposed bearer.**  An organization-free question has the same semantic answer under
every organization. -/
theorem semanticAnswer_orgIndep (I : Input) (O : Org) (hI : InputOrgFree I) (q : Question)
    (hq : QOrgFree q) : semanticAnswer (withOrg I O) q = semanticAnswer I q := by
  have hposs : ∀ a, PossibleAns (withOrg I O) q a ↔ PossibleAns I q a := fun a =>
    exists_congr fun W => and_congr (admissible_withOrg I O hI W)
      (by rw [answerOf_withOrg I O hI q hq W])
  have hP : possSem (withOrg I O) q = possSem I q := by
    unfold possSem
    rw [Poss.mk.injEq]
    exact ⟨decide_eq_decide.mpr (hposs .yes), decide_eq_decide.mpr (hposs .no),
      decide_eq_decide.mpr (hposs .inapplicable)⟩
  unfold semanticAnswer
  rw [hP]

/-! ## Listed families of alternative organizations -/

/-- The verdict's possibility set (the core's verdicts are lossless). -/
def toPoss : Verdict → Poss
  | .noAdmissible => ⟨false, false, false⟩
  | .determined .yes => ⟨true, false, false⟩
  | .determined .no => ⟨false, true, false⟩
  | .determined .inapplicable => ⟨false, false, true⟩
  | .underdetermined p => p

theorem toPoss_ofPoss (p : Poss) : toPoss (Verdict.ofPoss p) = p := by
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem has_join (p q : Poss) (a : Ans) : (Poss.join p q).has a = (p.has a || q.has a) := by
  cases a <;> rfl

def possNone : Poss := ⟨false, false, false⟩

/-- Possibility set of the family (semantic). -/
noncomputable def possSemF (I : Input) (q : Question) : List Org → Poss
  | [] => possNone
  | O :: Os => Poss.join (possSem (withOrg I O) q) (possSemF I q Os)

/-- `a` is possible for the stand-in: some alternative organization admits a world giving `a`. -/
def PossibleF (I : Input) (Os : List Org) (q : Question) (a : Ans) : Prop :=
  ∃ O ∈ Os, PossibleAns (withOrg I O) q a

theorem possSemF_has (I : Input) (q : Question) (a : Ans) :
    ∀ Os : List Org, (possSemF I q Os).has a = true ↔ PossibleF I Os q a
  | [] => by cases a <;> simp [possSemF, possNone, Poss.has, PossibleF]
  | O :: Os => by
    rw [possSemF, has_join, Bool.or_eq_true, possSem_has, possSemF_has I q a Os]
    simp only [PossibleF, List.mem_cons, exists_eq_or_imp]

/-- **The stand-in's semantic answer.** -/
noncomputable def semanticAnswerF (I : Input) (Os : List Org) (q : Question) : Verdict :=
  Verdict.ofPoss (possSemF I q Os)

theorem semanticAnswerF_noAdmissible_iff (I : Input) (Os : List Org) (q : Question) :
    semanticAnswerF I Os q = .noAdmissible ↔ ∀ O ∈ Os, ¬ ∃ W, Admissible (withOrg I O) W := by
  rw [semanticAnswerF, Verdict.ofPoss_noAdmissible_iff]
  have h := fun a => possSemF_has I q a Os
  simp only [Poss.has] at h
  constructor
  · rintro ⟨h1, h2, h3⟩ O hO ⟨W, hW⟩
    cases e : answerOf (withOrg I O) q W
    · have := (h .yes).mpr ⟨O, hO, W, hW, e⟩; simp_all
    · have := (h .no).mpr ⟨O, hO, W, hW, e⟩; simp_all
    · have := (h .inapplicable).mpr ⟨O, hO, W, hW, e⟩; simp_all
  · intro hn
    refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_false_iff] <;> intro ht
    · obtain ⟨O, hO, W, hW, _⟩ := (h .yes).mp ht; exact hn O hO ⟨W, hW⟩
    · obtain ⟨O, hO, W, hW, _⟩ := (h .no).mp ht; exact hn O hO ⟨W, hW⟩
    · obtain ⟨O, hO, W, hW, _⟩ := (h .inapplicable).mp ht; exact hn O hO ⟨W, hW⟩

theorem semanticAnswerF_determined_iff (I : Input) (Os : List Org) (q : Question) (a : Ans) :
    semanticAnswerF I Os q = .determined a ↔
      (∃ O ∈ Os, ∃ W, Admissible (withOrg I O) W) ∧
        ∀ O ∈ Os, ∀ W, Admissible (withOrg I O) W → answerOf (withOrg I O) q W = a := by
  rw [semanticAnswerF, Verdict.ofPoss_determined_iff]
  simp only [possSemF_has, PossibleF, PossibleAns]
  constructor
  · intro h
    refine ⟨?_, fun O hO W hW => (h _).mp ⟨O, hO, W, hW, rfl⟩⟩
    obtain ⟨O, hO, W, hW, _⟩ := (h a).mpr rfl
    exact ⟨O, hO, W, hW⟩
  · rintro ⟨⟨O0, hO0, W0, hW0⟩, hall⟩ b
    constructor
    · rintro ⟨O, hO, W, hW, rfl⟩; exact hall O hO W hW
    · rintro rfl; exact ⟨O0, hO0, W0, hW0, hall O0 hO0 W0 hW0⟩

/-- The stand-in's completions at the generic level: an alternative organization (by position)
together with an admissible world. -/
def Γ (I : Input) (Os : List Org) : Set (Org × World) :=
  {m | m.1 ∈ Os ∧ Admissible (withOrg I m.1) m.2}

/-- **Bridge to the generic field.** -/
theorem field_bridge (I : Input) (Os : List Org) (q : Question) (a : Ans) :
    semanticAnswerF I Os q = .determined a ↔
      Cascade.Answer.Field.Determined (Γ I Os) (fun m => answerOf (withOrg I m.1) q m.2) a := by
  rw [semanticAnswerF_determined_iff]
  constructor
  · rintro ⟨⟨O, hO, W, hW⟩, h⟩; exact ⟨⟨(O, W), hO, hW⟩, fun m hm => h m.1 hm.1 m.2 hm.2⟩
  · rintro ⟨⟨m, hm1, hm2⟩, h⟩
    exact ⟨⟨m.1, hm1, m.2, hm2⟩, fun O hO W hW => h (O, W) ⟨hO, hW⟩⟩

/-- **Undecomposed bearer, family form.** An organization-free question is answered by a
nonempty stand-in exactly as by the base input: no shaping is needed. -/
theorem orgFree_family (I : Input) (Os : List Org) (hne : Os ≠ []) (hI : InputOrgFree I)
    (q : Question) (hq : QOrgFree q) : semanticAnswerF I Os q = semanticAnswer I q := by
  unfold semanticAnswerF semanticAnswer
  congr 1
  have key : ∀ a, (possSemF I q Os).has a = (possSem I q).has a := by
    intro a
    apply Bool.eq_iff_iff.mpr
    rw [possSemF_has, possSem_has]
    constructor
    · rintro ⟨O, _, W, hW, he⟩
      exact ⟨W, (admissible_withOrg I O hI W).mp hW, by rw [← answerOf_withOrg I O hI q hq W]; exact he⟩
    · rintro ⟨W, hW, he⟩
      obtain ⟨O, hO⟩ := List.exists_mem_of_ne_nil Os hne
      exact ⟨O, hO, W, (admissible_withOrg I O hI W).mpr hW, by rw [answerOf_withOrg I O hI q hq W]; exact he⟩
  have h1 := key .yes; have h2 := key .no; have h3 := key .inapplicable
  simp only [Poss.has] at h1 h2 h3
  cases hp : possSemF I q Os; cases hs : possSem I q
  simp_all

/-! ## Executable: the verified core run on every alternative -/

/-- Blob indices mentioned by a formula. -/
def blobsOf : Fml → List Nat
  | .not p => blobsOf p
  | .and p q => blobsOf p ++ blobsOf q
  | .or p q => blobsOf p ++ blobsOf q
  | .constituent X _ => [X]
  | .member X _ => [X]
  | .inComponent X _ _ => [X]
  | .reaches _ Y _ => [Y]
  | .allQ κ p => blobsOf κ ++ blobsOf p
  | .someQ κ p => blobsOf κ ++ blobsOf p
  | _ => []

/-- Blob indices mentioned anywhere the question's meaning can reach: its formulas, every law
body and every constraint (a law or constraint naming an anonymous blob would otherwise smuggle
the anonymous label into the answer). -/
def blobsIn (I : Input) (q : Question) : List Nat :=
  blobsOf q.presup ++ blobsOf q.body ++ I.laws.flatMap (fun lw => blobsOf lw.body) ++
    I.constraints.flatMap blobsOf

def isUnsupported : Outcome → Bool
  | .unsupported _ => true
  | _ => false

def isExhausted : Outcome → Bool
  | .exhausted _ _ => true
  | _ => false

/-- Join the alternatives' outcomes with a **fixed precedence** independent of list order: a
refusal (`unsupported`) of any alternative first, then any resource exhaustion, else the join of
the verdicts. -/
def combine (os : List Outcome) : Outcome :=
  match os.find? isUnsupported with
  | some o => o
  | none =>
    match os.find? isExhausted with
    | some o => o
    | none => .verdict (Verdict.ofPoss (os.foldr (fun o acc => match o with
        | .verdict v => Poss.join (toPoss v) acc
        | _ => acc) possNone))

/-- **The stand-in procedure at the general-core level.**  `k` is the declared number of port
blobs (a declaration of the domain author: blobs `0 … k-1` are the same boundary blobs in every
alternative).  The budget applies to each alternative's run; total work is bounded by the sum. -/
def runF (I : Input) (Os : List Org) (k : Nat) (q : Question) (budget : Option Nat) : Outcome :=
  if !(blobsIn I q).all (· < k) then
    .unsupported (.outOfScope "the question, a law or a constraint names a non-port blob: \
      blob indices beyond the declared ports have no identity across alternative organizations")
  else if !Os.all (fun O => decide (k ≤ O.n)) then
    .unsupported (.malformed "a declared port blob is missing from some alternative organization")
  else combine (Os.map (fun O => Reference.run (withOrg I O) (.polar q) budget))

theorem foldr_map_verdict (vs : List Verdict) :
    (vs.map Outcome.verdict).foldr (fun o acc => match o with
        | .verdict v => Poss.join (toPoss v) acc
        | _ => acc) possNone = vs.foldr (fun v acc => Poss.join (toPoss v) acc) possNone := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]

theorem combine_verdicts (vs : List Verdict) :
    combine (vs.map .verdict) =
      .verdict (Verdict.ofPoss (vs.foldr (fun v acc => Poss.join (toPoss v) acc) possNone)) := by
  have h1 : (vs.map Outcome.verdict).find? isUnsupported = none := by
    rw [List.find?_eq_none]; intro o ho; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
    simp [isUnsupported]
  have h2 : (vs.map Outcome.verdict).find? isExhausted = none := by
    rw [List.find?_eq_none]; intro o ho; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
    simp [isExhausted]
  unfold combine
  rw [h1, h2, foldr_map_verdict]

theorem foldr_semantic (I : Input) (q : Question) : ∀ Os : List Org,
    (Os.map (fun O => semanticAnswer (withOrg I O) q)).foldr
      (fun v acc => Poss.join (toPoss v) acc) possNone = possSemF I q Os
  | [] => rfl
  | O :: Os => by
    rw [List.map_cons, List.foldr_cons, foldr_semantic I q Os, possSemF, semanticAnswer,
      toPoss_ofPoss]

/-- **Exactness of the executable stand-in procedure** (unbudgeted, well-formed alternatives,
port-only question, laws and constraints; every alternative contains the declared ports). -/
theorem runF_eq (I : Input) (Os : List Org) (k : Nat) (q : Question)
    (hk : (blobsIn I q).all (· < k) = true) (hn : Os.all (fun O => decide (k ≤ O.n)) = true)
    (h : ∀ O ∈ Os, (withOrg I O).checkWF = true ∧ (withOrg I O).checkQ q = true) :
    runF I Os k q none = .verdict (semanticAnswerF I Os q) := by
  have hrun : Os.map (fun O => Reference.run (withOrg I O) (.polar q) none) =
      (Os.map (fun O => semanticAnswer (withOrg I O) q)).map Outcome.verdict := by
    rw [List.map_map]
    exact List.map_congr_left fun O hO => Reference.run_eq_semanticAnswer _ q (h O hO).1 (h O hO).2
  rw [runF, hk, hn]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hrun, combine_verdicts, foldr_semantic]
  rfl

/-- A joined outcome is a verdict only when every alternative's outcome is a verdict. -/
theorem combine_verdict_all {os : List Outcome} {v : Verdict} (h : combine os = .verdict v) :
    ∀ o ∈ os, ∃ w, o = .verdict w := by
  unfold combine at h
  split at h
  · rename_i o ho
    subst h
    have := List.find?_some ho
    simp [isUnsupported] at this
  · rename_i hu
    split at h
    · rename_i o ho
      subst h
      have := List.find?_some ho
      simp [isExhausted] at this
    · rename_i he
      intro o ho
      have h1 := List.find?_eq_none.mp hu o ho
      have h2 := List.find?_eq_none.mp he o ho
      cases o with
      | verdict w => exact ⟨w, rfl⟩
      | unsupported r => simp [isUnsupported] at h1
      | exhausted k i => simp [isExhausted] at h2

/-- **Soundness under a state budget.**  With any budget, a verdict of the listed-organizations
procedure is the declarative verdict over the alternatives (on well-formed alternatives and a
port-only question); a budget can only turn the answer into `exhausted`. -/
theorem runF_sound (I : Input) (Os : List Org) (k : Nat) (q : Question) (budget : Option Nat)
    (hk : (blobsIn I q).all (· < k) = true) (hn : Os.all (fun O => decide (k ≤ O.n)) = true)
    (h : ∀ O ∈ Os, (withOrg I O).checkWF = true ∧ (withOrg I O).checkQ q = true) {v : Verdict}
    (hv : runF I Os k q budget = .verdict v) : v = semanticAnswerF I Os q := by
  rw [runF, hk, hn] at hv
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hv
  have hall := combine_verdict_all hv
  have hrun : Os.map (fun O => Reference.run (withOrg I O) (.polar q) budget) =
      (Os.map (fun O => semanticAnswer (withOrg I O) q)).map Outcome.verdict := by
    rw [List.map_map]
    apply List.map_congr_left
    intro O hO
    obtain ⟨w, hw⟩ := hall _ (List.mem_map_of_mem hO)
    rw [hw, Reference.run_sound _ q budget w hw]
    rfl
  rw [hrun, combine_verdicts, foldr_semantic] at hv
  exact (Outcome.verdict.inj hv).symm

end Cascade.Alternatives
