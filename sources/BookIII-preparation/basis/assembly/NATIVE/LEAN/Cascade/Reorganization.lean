import Cascade.Invariance
import Cascade.Org
import Mathlib.Tactic.IntervalCases

/-!
# Cascade.Reorganization — bearers, blobs, reorganization and replacement

The reference language keeps three kinds of object apart (`Cascade.Syntax`): a **description** is a token that may
or may not refer; a **candidate bearer** is what a description may refer to and what attributes are
values of; a **blob** is a place in the interpreted organization `Org = (H, μ)`, and `μ` places
bearers at atomic blobs.  This module states what that separation buys when an organization is
reorganized — refined, coarsened or otherwise redrawn — or a bearer is replaced.  Every change
below is a relation between two inputs; how a change happens over time is not the subject of these books.

## What survives any reorganization

Attribute values, existence, reference and co-reference are facts about bearers and descriptions;
the organizational atoms (`constituent`, `member`, `inComponent`, `reaches`) are the only formulas
that read `Org`.  A formula without them (`Fml.orgFree`, its laws included) means the same over
every organization (`fsem_withOrg`), so admissibility and every answer of such an input are the
same whatever organization replaces the old one (`admissible_withOrg`, `semanticAnswer_withOrg`).
This holds for a refinement, for a coarsening and for a replacement alike: it is not a property of
the change but of the facts.

## Correspondence that keeps constituency

`ConstituencyCorrespondence O O' g bs`: blob `X` of `O` corresponds to blob `g X` of `O'`, and
every bearer in `bs` is a constituent of `g X` exactly when it was a constituent of `X`.  New blobs,
new atomic parts, new bearers placed at them, new edges — all allowed.  The relation has no
direction: an intuitive refinement (exposing a furnace's parts, `furnace_constituency`) and a
coarsening that keeps constituency on `bs` both satisfy it.  It is relative to `bs`: a replacement
can keep constituency on the other bearers (`wall_stud_replaced`).  A directional refinement — new
detail added beneath old places, never removed — would need further premises and is not defined
here.  Under it, a formula whose organizational atoms
are `constituent` atoms keeps its meaning once its blobs are renamed by `g` (`fsem_constituency`), for every interpretation whose descriptions refer into `bs`, provided the laws do not read the organization (law bodies are not renamed); an input whose descriptions range over `bs`, with such laws, keeps every answer (`semanticAnswer_constituency`).  Atoms other than `constituent` are outside
this theorem: exposing an orthogonal decomposition keeps constituency and changes the place's
meaning (`memAtom`), which `member` atoms read (`furnace_member_changes`); and replacing the bearer
at a place is a constituency correspondence on no `g` for that bearer (`replace_no_correspondence`).

## Replacement, and which attributions follow which description

A report is attached to a **description**, and constrains whichever bearer that description refers
to in a situation.  A description fixed by its place — "the furnace in the utility room", whose
candidates are fixed by a `constituent` constraint — refers to the old furnace before a replacement
and to the new one after it; its reports follow it to the new bearer
(`location_report_follows_place`).  A description anchored to the old bearer keeps its reports on
the old bearer (`anchored_report_stays`).  Re-anchoring the reports of a place description to a
fresh description of the bearer it referred to keeps exactly the constraints they imposed on that
bearer (`reanchor_report`).  Attribute values themselves are never transported: they belong to
bearers (`fsem_withOrg`).

## Co-reference under evidence

Two descriptions may refer to one bearer or to two; evidence decides.  Conflicting reports through
two descriptions are inconsistent under identity evidence (`coref_merge_conflict`) and consistent
under distinctness evidence (`coref_split_consistent`).

## Book II boundary

What an organization *must* be like — laws relating parts and wholes, multiscale organization,
supplied organizational relations — is not formalized here; nor is a bearer's identity over time.
Two further relations stay separate from `ConstituencyCorrespondence`, with no theorem connecting them here:
exposing parts in an open presentation (`Form.Pres.expose`) and replacing a type hypothesis of a
typed account (`Form.Account.replace`); and a refinement whose new parts are gated (present only
under world conditions) is not treated.  Gated and correlated parts are
`Cascade.Standin.Presence`; exposure of declared parts with unsettled existence, which preserves
answer fields exactly, is `Form.Pres.fieldA_expose_eq` (asserted existence restricts them,
`Form.Pres.fieldA_expose_sub`).
-/

namespace Cascade
open FinHigraph

/-! ## Organization-free formulas -/

/-- The formulas that do not read the organization. -/
def Fml.orgFree : Fml → Bool
  | .constituent _ _ => false
  | .member _ _ => false
  | .inComponent _ _ _ => false
  | .reaches _ _ _ => false
  | .not p => p.orgFree
  | .and p q => p.orgFree && q.orgFree
  | .or p q => p.orgFree && q.orgFree
  | .allQ κ p => κ.orgFree && p.orgFree
  | .someQ κ p => κ.orgFree && p.orgFree
  | _ => true

/-- Every law body is organization-free. -/
def LawsOrgFree (L : List Law) : Prop := ∀ lw ∈ L, lw.body.orgFree = true

theorem lawsOrgFree_take {L : List Law} (h : LawsOrgFree L) (i : Nat) : LawsOrgFree (L.take i) :=
  fun lw hl => h lw (List.mem_of_mem_take hl)

/-- The same input over another organization. -/
def Input.withOrg (I : Input) (O : Org) : Input := { I with org := O }

/-- **Organization-free formulas mean the same over every organization**: over any two inputs with
the same descriptions, whatever their organizations. -/
theorem fsem_orgFree (I I' : Input) (hn : I'.nDesc = I.nDesc) (W : World) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), LawsOrgFree L → φ.orgFree = true →
      (fsem I' W L env φ ↔ fsem I W L env φ)
  | L, env, .tt, _, _ => by rw [fsem, fsem]
  | L, env, .ff, _, _ => by rw [fsem, fsem]
  | L, env, .not p, hL, h => by
    rw [fsem, fsem, fsem_orgFree I I' hn W L env p hL h]
  | L, env, .and p q, hL, h => by
    simp only [Fml.orgFree, Bool.and_eq_true] at h
    rw [fsem, fsem, fsem_orgFree I I' hn W L env p hL h.1, fsem_orgFree I I' hn W L env q hL h.2]
  | L, env, .or p q, hL, h => by
    simp only [Fml.orgFree, Bool.and_eq_true] at h
    rw [fsem, fsem, fsem_orgFree I I' hn W L env p hL h.1, fsem_orgFree I I' hn W L env q hL h.2]
  | L, env, .denotes t, _, _ => by rw [fsem, fsem]
  | L, env, .exists_ b, _, _ => by rw [fsem, fsem]
  | L, env, .refIs t b, _, _ => by rw [fsem, fsem]
  | L, env, .coref t u, _, _ => by rw [fsem, fsem]
  | L, env, .attrIs a t v, _, _ => by rw [fsem, fsem]
  | L, env, .constituent X t, _, h => by simp [Fml.orgFree] at h
  | L, env, .member X t, _, h => by simp [Fml.orgFree] at h
  | L, env, .inComponent X c t, _, h => by simp [Fml.orgFree] at h
  | L, env, .reaches t Y l, _, h => by simp [Fml.orgFree] at h
  | L, env, .law i args, hL, _ => by
    rw [fsem, fsem]
    split
    · rename_i lw hl
      have hmem := List.mem_of_getElem? hl
      have := (List.getElem?_eq_some_iff.mp hl).1
      exact fsem_orgFree I I' hn W (L.take i) _ lw.body (lawsOrgFree_take hL i) (hL lw hmem)
    · exact Iff.rfl
  | L, env, .allQ κ p, hL, h => by
    simp only [Fml.orgFree, Bool.and_eq_true] at h
    rw [fsem, fsem, hn]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_orgFree I I' hn W L _ κ hL h.1) (fsem_orgFree I I' hn W L _ p hL h.2)
  | L, env, .someQ κ p, hL, h => by
    simp only [Fml.orgFree, Bool.and_eq_true] at h
    rw [fsem, fsem, hn]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_orgFree I I' hn W L _ κ hL h.1) (fsem_orgFree I I' hn W L _ p hL h.2)
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem fsem_withOrg (I : Input) (O : Org) (W : World) (L : List Law) (env : List Nat) (φ : Fml)
    (hL : LawsOrgFree L) (h : φ.orgFree = true) : fsem (I.withOrg O) W L env φ ↔ fsem I W L env φ :=
  fsem_orgFree I (I.withOrg O) rfl W L env φ hL h

theorem admissible_withOrg {I : Input} (O : Org) (hc : ∀ c ∈ I.constraints, c.orgFree = true)
    (hL : LawsOrgFree I.laws) (W : World) : Admissible (I.withOrg O) W ↔ Admissible I W :=
  ⟨fun h => ⟨h.dom, h.exist, fun c hm => (fsem_withOrg I O W _ _ c hL (hc c hm)).mp (h.cons c hm), h.rep⟩,
   fun h => ⟨h.dom, h.exist, fun c hm => (fsem_withOrg I O W _ _ c hL (hc c hm)).mpr (h.cons c hm), h.rep⟩⟩

/-- **Organization-free inputs answer the same over every organization**: a refinement, a
coarsening or a replacement of the organization changes no answer of a question that reads no
organization. -/
theorem semanticAnswer_withOrg {I : Input} (O : Org) (hc : ∀ c ∈ I.constraints, c.orgFree = true)
    (hL : LawsOrgFree I.laws) {q : Question} (hq : q.presup.orgFree = true ∧ q.body.orgFree = true) :
    semanticAnswer (I.withOrg O) q = semanticAnswer I q := by
  have hans : ∀ W, answerOf (I.withOrg O) q W = answerOf I q W := by
    intro W
    unfold answerOf
    have e1 : fsem (I.withOrg O) W (I.withOrg O).laws [] q.presup ↔ fsem I W I.laws [] q.presup :=
      fsem_withOrg I O W I.laws [] q.presup hL hq.1
    have e2 : fsem (I.withOrg O) W (I.withOrg O).laws [] q.body ↔ fsem I W I.laws [] q.body :=
      fsem_withOrg I O W I.laws [] q.body hL hq.2
    by_cases h1 : fsem I W I.laws [] q.presup
    · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
      by_cases h2 : fsem I W I.laws [] q.body
      · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2.mp h)), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_right h1]
  have hp : ∀ a, PossibleAns (I.withOrg O) q a ↔ PossibleAns I q a := fun a =>
    ⟨fun ⟨W, hW, he⟩ => ⟨W, (admissible_withOrg O hc hL W).mp hW, (hans W).symm.trans he⟩,
     fun ⟨W, hW, he⟩ => ⟨W, (admissible_withOrg O hc hL W).mpr hW, (hans W).trans he⟩⟩
  unfold semanticAnswer possSem
  congr 1
  simp only [Poss.mk.injEq, decide_eq_decide]
  exact ⟨hp _, hp _, hp _⟩

/-! ## Refinement that keeps constituency -/

/-- The formulas whose organizational atoms are `constituent` atoms. -/
def Fml.constOnly : Fml → Bool
  | .member _ _ => false
  | .inComponent _ _ _ => false
  | .reaches _ _ _ => false
  | .not p => p.constOnly
  | .and p q => p.constOnly && q.constOnly
  | .or p q => p.constOnly && q.constOnly
  | .allQ κ p => κ.constOnly && p.constOnly
  | .someQ κ p => κ.constOnly && p.constOnly
  | _ => true

/-- Rename the blobs of the `constituent` atoms. -/
def Fml.mapConst (g : Nat → Nat) : Fml → Fml
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (p.mapConst g)
  | .and p q => .and (p.mapConst g) (q.mapConst g)
  | .or p q => .or (p.mapConst g) (q.mapConst g)
  | .denotes t => .denotes t
  | .exists_ b => .exists_ b
  | .refIs t b => .refIs t b
  | .coref t u => .coref t u
  | .attrIs a t v => .attrIs a t v
  | .constituent X t => .constituent (g X) t
  | .member X t => .member X t
  | .inComponent X c t => .inComponent X c t
  | .reaches t Y ℓ => .reaches t Y ℓ
  | .law i args => .law i args
  | .allQ κ p => .allQ (κ.mapConst g) (p.mapConst g)
  | .someQ κ p => .someQ (κ.mapConst g) (p.mapConst g)

/-- **`O` and `O'` correspond along `g` for constituency, on the bearers `bs`**: every bearer of
`bs` is a constituent of `g X` in `O'` exactly when it is a constituent of `X` in `O` (an
out-of-range blob has no constituent).  Undirected: it holds for refinements and coarsenings alike. -/
def ConstituencyCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X b, bs b →
    ((∃ h : g X < O'.n, ConstituentOf O'.H O'.μ ⟨g X, h⟩ b) ↔ (∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ b))

/-- **A constituency correspondence keeps the meaning of every formula whose organizational atoms
are constituent atoms**, blobs renamed, in every interpretation whose descriptions refer into
`bs`. -/
theorem fsem_constituency (I I' : Input) (hn : I'.nDesc = I.nDesc) (g : Nat → Nat) (bs : Nat → Prop)
    (hr : ConstituencyCorrespondence I.org I'.org g bs) (W : World) (hW : ∀ d b, W.ref d = some b → bs b) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), LawsOrgFree L → φ.constOnly = true →
      (fsem I' W L env (φ.mapConst g) ↔ fsem I W L env φ)
  | L, env, .tt, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .ff, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .not p, hL, h => by
    rw [Fml.mapConst, fsem, fsem, fsem_constituency I I' hn g bs hr W hW L env p hL h]
  | L, env, .and p q, hL, h => by
    simp only [Fml.constOnly, Bool.and_eq_true] at h
    rw [Fml.mapConst, fsem, fsem, fsem_constituency I I' hn g bs hr W hW L env p hL h.1,
      fsem_constituency I I' hn g bs hr W hW L env q hL h.2]
  | L, env, .or p q, hL, h => by
    simp only [Fml.constOnly, Bool.and_eq_true] at h
    rw [Fml.mapConst, fsem, fsem, fsem_constituency I I' hn g bs hr W hW L env p hL h.1,
      fsem_constituency I I' hn g bs hr W hW L env q hL h.2]
  | L, env, .denotes t, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .exists_ b, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .refIs t b, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .coref t u, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .attrIs a t v, _, _ => by rw [Fml.mapConst, fsem, fsem]
  | L, env, .constituent X t, _, _ => by
    rw [Fml.mapConst, fsem, fsem]
    exact exists_congr fun b => and_congr_right fun hb => hr X b (hW _ b hb)
  | L, env, .member X t, _, h => by simp [Fml.constOnly] at h
  | L, env, .inComponent X c t, _, h => by simp [Fml.constOnly] at h
  | L, env, .reaches t Y l, _, h => by simp [Fml.constOnly] at h
  | L, env, .law i args, hL, _ => by
    rw [Fml.mapConst, fsem, fsem]
    split
    · rename_i lw hl
      have hmem := List.mem_of_getElem? hl
      have := (List.getElem?_eq_some_iff.mp hl).1
      exact fsem_orgFree I I' hn W (L.take i) _ lw.body (lawsOrgFree_take hL i) (hL lw hmem)
    · exact Iff.rfl
  | L, env, .allQ κ p, hL, h => by
    simp only [Fml.constOnly, Bool.and_eq_true] at h
    rw [Fml.mapConst, fsem, fsem, hn]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_constituency I I' hn g bs hr W hW L _ κ hL h.1) (fsem_constituency I I' hn g bs hr W hW L _ p hL h.2)
  | L, env, .someQ κ p, hL, h => by
    simp only [Fml.constOnly, Bool.and_eq_true] at h
    rw [Fml.mapConst, fsem, fsem, hn]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_constituency I I' hn g bs hr W hW L _ κ hL h.1) (fsem_constituency I I' hn g bs hr W hW L _ p hL h.2)
termination_by _ _ φ => sizeOf φ
decreasing_by
  all_goals simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec, Fml.not.sizeOf_spec,
    Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega

/-- The reorganized input: the new organization, the constraints' blobs renamed. -/
def Input.reorganizeBy (I : Input) (O' : Org) (g : Nat → Nat) : Input :=
  { I.withOrg O' with constraints := I.constraints.map (Fml.mapConst g) }

/-- The bearers some description of `I` may refer to. -/
def Input.candidateBearer (I : Input) (b : Nat) : Prop := ∃ d, some b ∈ I.candOf d

theorem admissible_refs {I : Input} {W : World} (hW : Admissible I W) :
    ∀ d b, W.ref d = some b → I.candidateBearer b :=
  fun d _ h => ⟨d, h ▸ hW.dom d⟩

/-- **A constituency correspondence keeps every answer** of an input whose constraints and question
read the organization only through constituency (blobs renamed), with organization-free laws. -/
theorem semanticAnswer_constituency {I : Input} {O' : Org} {g : Nat → Nat}
    (hr : ConstituencyCorrespondence I.org O' g I.candidateBearer) (hc : ∀ c ∈ I.constraints, c.constOnly = true)
    (hL : LawsOrgFree I.laws) {q : Question} (hq : q.presup.constOnly = true ∧ q.body.constOnly = true) :
    semanticAnswer (I.reorganizeBy O' g) ⟨q.presup.mapConst g, q.body.mapConst g⟩ = semanticAnswer I q := by
  let I' := I.reorganizeBy O' g
  have hcand : ∀ d, I'.candOf d = I.candOf d := fun _ => rfl
  have hfs : ∀ W, (∀ d b, W.ref d = some b → I.candidateBearer b) → ∀ φ, φ.constOnly = true →
      (fsem I' W I.laws [] (φ.mapConst g) ↔ fsem I W I.laws [] φ) := fun W hW φ hφ =>
    fsem_constituency I I' rfl g _ hr W hW I.laws [] φ hL hφ
  have hadm : ∀ W, Admissible I' W ↔ Admissible I W := by
    intro W
    constructor
    · intro h
      have hW : ∀ d b, W.ref d = some b → I.candidateBearer b := fun d b e => ⟨d, e ▸ (hcand d ▸ h.dom d)⟩
      refine ⟨h.dom, h.exist, fun c hm => ?_, h.rep⟩
      exact (hfs W hW c (hc c hm)).mp (h.cons _ (List.mem_map_of_mem hm))
    · intro h
      refine ⟨h.dom, h.exist, fun c hm => ?_, h.rep⟩
      obtain ⟨c0, hm0, rfl⟩ := List.mem_map.mp hm
      exact (hfs W (admissible_refs h) c0 (hc c0 hm0)).mpr (h.cons c0 hm0)
  have hans : ∀ W, Admissible I W →
      answerOf I' ⟨q.presup.mapConst g, q.body.mapConst g⟩ W = answerOf I q W := by
    intro W hW
    unfold answerOf
    have e1 : fsem I' W I'.laws [] (q.presup.mapConst g) ↔ fsem I W I.laws [] q.presup :=
      hfs W (admissible_refs hW) q.presup hq.1
    have e2 : fsem I' W I'.laws [] (q.body.mapConst g) ↔ fsem I W I.laws [] q.body :=
      hfs W (admissible_refs hW) q.body hq.2
    simp only
    by_cases h1 : fsem I W I.laws [] q.presup
    · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
      by_cases h2 : fsem I W I.laws [] q.body
      · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2.mp h)), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_right h1]
  have hp : ∀ a, PossibleAns I' ⟨q.presup.mapConst g, q.body.mapConst g⟩ a ↔ PossibleAns I q a := fun a =>
    ⟨fun ⟨W, hW, he⟩ => ⟨W, (hadm W).mp hW, (hans W ((hadm W).mp hW)).symm.trans he⟩,
     fun ⟨W, hW, he⟩ => ⟨W, (hadm W).mpr hW, (hans W hW).trans he⟩⟩
  unfold semanticAnswer possSem
  congr 1
  simp only [Poss.mk.injEq, decide_eq_decide]
  exact ⟨hp _, hp _, hp _⟩

/-! ## Re-anchoring a report -/

/-- **A report re-anchored to a description of the same bearer imposes the same constraint**: in a
situation where `d` and `d'` refer to the same bearer (or both fail to refer), the report about `d`
holds iff the same claim about `d'` holds, under every policy. -/
theorem reanchor_report (W : World) (r : Report) (d' : Nat) (h : W.ref d' = W.ref r.desc) (p : Policy) :
    reportHolds W { r with desc := d' } p ↔ reportHolds W r p := by
  cases p <;> simp [reportHolds, h]

/-! ## Worked: a furnace, refined and replaced

Bearers: `0` the furnace, `1` the blower, `2` the heat exchanger, `3` the controls, `4` a
replacement furnace.  Blobs `0` the utility room and `1` the furnace's place in it. -/

/-- Before: the furnace's place is atomic and holds the furnace. -/
def O1 : Org := ⟨2, FinHigraph.mk' 2 [[1], []] [] [], fun x => if x.val = 1 then [0] else []⟩

/-- Refined: the place gains the blower, heat exchanger and controls as atomic parts, and the
furnace as a unit stays at one atomic part of it (blob `5`). -/
def O2 : Org := ⟨6, FinHigraph.mk' 6 [[1], [2, 3, 4, 5], [], [], [], []] [] [],
  fun x => match x.val with | 2 => [1] | 3 => [2] | 4 => [3] | 5 => [0] | _ => []⟩

/-- Refined with an orthogonal decomposition: heat path {blower, heat exchanger, unit} ∣ controls. -/
def O2π : Org := ⟨6, FinHigraph.mk' 6 [[1], [2, 3, 4, 5], [], [], [], []] [[], [0, 0, 0, 0, 1, 0]] [],
  fun x => match x.val with | 2 => [1] | 3 => [2] | 4 => [3] | 5 => [0] | _ => []⟩

/-- Replaced: the place holds the replacement furnace. -/
def O3 : Org := ⟨2, FinHigraph.mk' 2 [[1], []] [] [], fun x => if x.val = 1 then [4] else []⟩

theorem furnace_checks : O1.wellFormed = true ∧ O2.wellFormed = true ∧ O2π.wellFormed = true ∧
    O3.wellFormed = true := by decide

theorem constituent_iff_constSet (O : Org) (hw : O.wellFormed = true) (X b : Nat) :
    (∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ b) ↔ ∃ h : X < O.n, b ∈ O.constSet ⟨X, h⟩ :=
  exists_congr fun h => (O.mem_constSet (O.acyclic_of_wellFormed hw) ⟨X, h⟩ b).symm

/-- Keep the `n` old blobs; send every other index past the `n'` new blobs. -/
def keepBlobs (n n' : Nat) (X : Nat) : Nat := if X < n then X else X + n'

/-- **Exposing the furnace's parts keeps the furnace a constituent of its place and of the room**:
`O1` and `O2` correspond for constituency on the furnace, the old blobs kept. -/
theorem furnace_constituency : ConstituencyCorrespondence O1 O2 (keepBlobs 2 6) (fun b => b = 0) := by
  intro X b hb
  subst hb
  rw [constituent_iff_constSet O2 furnace_checks.2.1, constituent_iff_constSet O1 furnace_checks.1]
  rcases Nat.lt_or_ge X 2 with hX | hX
  · interval_cases X <;> decide
  · have hg : keepBlobs 2 6 X = X + 6 := by simp [keepBlobs]; omega
    rw [hg]
    exact ⟨fun ⟨h, _⟩ => absurd h (by simp [O2]), fun ⟨h, _⟩ => absurd h (by simp [O1]; omega)⟩

/-- One description, "the furnace", of the old furnace; nothing else. -/
def Ifurnace : Input :=
  { nDesc := 1, cands := [[some 0]], org := O1, reports := [], policy := [], constraints := [], laws := [] }

/-- **Every question about the furnace that reads the organization through constituency keeps its
answer** when the furnace's parts are exposed. -/
theorem furnace_answers_kept (q : Question) (hq : q.presup.constOnly = true ∧ q.body.constOnly = true) :
    semanticAnswer (Ifurnace.reorganizeBy O2 (keepBlobs 2 6))
      ⟨q.presup.mapConst (keepBlobs 2 6), q.body.mapConst (keepBlobs 2 6)⟩ = semanticAnswer Ifurnace q := by
  have hcb : ∀ b, Ifurnace.candidateBearer b → b = 0 := by
    rintro b ⟨d, hd⟩
    by_cases hd0 : d < 1
    · have : d = 0 := by omega
      subst this
      simpa [Input.candOf, Ifurnace] using hd
    · simp [Input.candOf, Ifurnace, hd0] at hd
  exact semanticAnswer_constituency (fun X b hb => furnace_constituency X b (hcb b hb))
    (fun c hc => by simp [Ifurnace] at hc) (fun lw h => by simp [Ifurnace] at h) hq

/-- **The new parts are new constituents**, without making the old bearer anything else: the blower
is a constituent of the furnace's place in `O2`, and was nowhere in `O1`. -/
theorem furnace_new_parts :
    1 ∈ O2.constSet ⟨1, by decide⟩ ∧ 0 ∈ O2.constSet ⟨1, by decide⟩ ∧ 1 ∉ O1.constSet ⟨1, by decide⟩ := by
  decide

/-- **An orthogonal decomposition keeps constituency and changes the meaning**: the furnace is a
constituent of its place in `O1`, `O2` and `O2π`, and an atom of the place's meaning in `O1` and
`O2`, not in `O2π`, where the place means pairs (heat path, controls).  `member` atoms read that
meaning, so they are outside `fsem_constituency`. -/
theorem furnace_member_changes :
    O1.memAtom ⟨1, by decide⟩ 0 = true ∧ O2.memAtom ⟨1, by decide⟩ 0 = true ∧
    O2π.memAtom ⟨1, by decide⟩ 0 = false ∧ 0 ∈ O2π.constSet ⟨1, by decide⟩ := by decide

/-- **Replacement is no constituency correspondence for the old bearer**: the old furnace is no
longer a constituent of its place, along any blob map; the replacement is. -/
theorem replace_no_correspondence : (∀ g, ¬ ConstituencyCorrespondence O1 O3 g (fun b => b = 0)) ∧
    4 ∈ O3.constSet ⟨1, by decide⟩ ∧ 0 ∉ O3.constSet ⟨1, by decide⟩ := by
  refine ⟨fun g h => ?_, by decide, by decide⟩
  have key := h 1 0 rfl
  rw [constituent_iff_constSet O3 furnace_checks.2.2.2, constituent_iff_constSet O1 furnace_checks.1] at key
  obtain ⟨hg, hm⟩ := key.mpr ⟨by decide, by decide⟩
  have hno : ∀ (k : Nat) (hk : k < 2), 0 ∉ O3.constSet ⟨k, hk⟩ := by
    intro k hk; interval_cases k <;> decide +revert
  exact hno _ hg hm

/-- One place description and one anchored description, over the organization `O`: description `0`
is "the furnace in its place" (candidates: either furnace; constraint: a constituent of blob `1`);
description `1` is "the old furnace" (candidate: bearer `0`).  A strict source reports attribute `0`
(leaking) of description `0`, or of description `1`. -/
def Ifur (O : Org) (desc : Nat) : Input where
  nDesc := 2
  cands := [[some 0, some 4], [some 0]]
  org := O
  reports := [⟨0, desc, 0, true⟩]
  policy := [(0, .strict)]
  constraints := [.constituent 1 (.d 0)]
  laws := []

theorem const1 (O : Org) (hw : O.wellFormed = true) (h1 : 1 < O.n) (d : Nat) (W : World)
    (h : Admissible (Ifur O d) W) : ∃ b, W.ref 0 = some b ∧ b ∈ O.constSet ⟨1, h1⟩ := by
  have hc := h.cons _ (List.mem_singleton_self _)
  simp only [Ifur, fsem, Tm.eval] at hc
  obtain ⟨b, hb, _, hcon⟩ := hc
  exact ⟨b, hb, (O.mem_constSet (O.acyclic_of_wellFormed hw) _ b).mpr hcon⟩

/-- **A report about a place follows the place**: before the replacement it forces the old furnace
to leak; after it, the replacement. -/
theorem location_report_follows_place :
    (∀ W, Admissible (Ifur O1 0) W → W.ref 0 = some 0 ∧ W.val 0 0 = true) ∧
    (∀ W, Admissible (Ifur O3 0) W → W.ref 0 = some 4 ∧ W.val 0 4 = true) := by
  have e1 : O1.constSet ⟨1, by decide⟩ = [0] := by decide
  have e3 : O3.constSet ⟨1, by decide⟩ = [4] := by decide
  constructor
  · intro W h
    obtain ⟨b, hb, hm⟩ := const1 O1 furnace_checks.1 (by decide) 0 W h
    rw [e1, List.mem_singleton] at hm
    subst hm
    have hr := h.rep _ (List.mem_singleton_self _)
    simp [Ifur, Input.policyOf, reportHolds, hb] at hr
    exact ⟨hb, hr⟩
  · intro W h
    obtain ⟨b, hb, hm⟩ := const1 O3 furnace_checks.2.2.2 (by decide) 0 W h
    rw [e3, List.mem_singleton] at hm
    subst hm
    have hr := h.rep _ (List.mem_singleton_self _)
    simp [Ifur, Input.policyOf, reportHolds, hb] at hr
    exact ⟨hb, hr⟩

/-- **A report anchored to the old bearer stays with it** after the replacement: it forces the old
furnace to leak, and does not force the replacement to (some admissible situation has it not
leaking). -/
theorem anchored_report_stays :
    (∀ W, Admissible (Ifur O3 1) W → W.val 0 0 = true) ∧
    ∃ W, Admissible (Ifur O3 1) W ∧ W.val 0 4 = false := by
  constructor
  · intro W h
    have hd := h.dom 1
    simp [Input.candOf, Ifur] at hd
    have hr := h.rep _ (List.mem_singleton_self _)
    simp [Ifur, Input.policyOf, reportHolds, hd] at hr
    exact hr
  · refine ⟨⟨fun d => if d = 0 then some 4 else if d = 1 then some 0 else none, fun _ => true,
      fun a b => a = 0 && b = 0⟩, ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => ?_⟩, rfl⟩
    · rcases d with _ | _ | d <;> simp [Input.candOf, Ifur]
    · simp only [Ifur, List.mem_singleton] at hc
      subst hc
      simp only [fsem, Tm.eval]
      exact ⟨4, rfl, by decide, (O3.mem_constSet (O3.acyclic_of_wellFormed furnace_checks.2.2.2) _ 4).mp
        (by decide)⟩
    · simp only [Ifur, List.mem_singleton] at hr
      subst hr
      simp [Ifur, Input.policyOf, reportHolds]

/-! ## Worked: two descriptions, one bearer or two -/

/-- "The furnace" (description `0`) and "the unit with the red tag" (description `1`), each either
bearer `0` or `4`; one source reports the first leaking, another the second not leaking; both
strict.  `ev` is the identity evidence. -/
def Icoref (ev : List Fml) : Input where
  nDesc := 2
  cands := [[some 0, some 4], [some 0, some 4]]
  org := O1
  reports := [⟨0, 0, 0, true⟩, ⟨1, 1, 0, false⟩]
  policy := [(0, .strict), (1, .strict)]
  constraints := ev
  laws := []

/-- **Identity evidence merges the descriptions; then the reports conflict**: no admissible
situation (every question's answer is `noAdmissible`). -/
theorem coref_merge_conflict : ∀ W, ¬ Admissible (Icoref [.coref (.d 0) (.d 1)]) W := by
  intro W h
  have hc := h.cons _ (List.mem_singleton_self _)
  simp only [Icoref, fsem, Tm.eval] at hc
  obtain ⟨b, h0, h1⟩ := hc
  have r0 := h.rep _ (List.mem_cons_self ..)
  have r1 := h.rep _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp [Icoref, Input.policyOf, reportHolds, h0, h1] at r0 r1
  rw [r0] at r1; cases r1

/-- **Distinctness evidence splits them; the reports are consistent**, one bearer leaking and the
other not.  (Without identity evidence either way both readings are admissible.) -/
theorem coref_split_consistent :
    ∃ W, Admissible (Icoref [.not (.coref (.d 0) (.d 1))]) W ∧ W.ref 0 = some 0 ∧ W.ref 1 = some 4 ∧
      W.val 0 0 = true ∧ W.val 0 4 = false := by
  refine ⟨⟨fun d => if d = 0 then some 0 else if d = 1 then some 4 else none, fun _ => true,
    fun a b => a = 0 && b = 0⟩, ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => ?_⟩,
    rfl, rfl, rfl, rfl⟩
  · rcases d with _ | _ | d <;> simp [Input.candOf, Icoref]
  · simp only [Icoref, List.mem_singleton] at hc
    subst hc
    simp [fsem, Tm.eval]
  · simp only [Icoref, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Input.policyOf, Icoref, reportHolds]

/-! ## Worked: a wall assembly, and a replaced stud

Bearers: `0` the wall, `1` the sheathing, `2` the stud in bay 3, `3` the drywall, `5` a sistered
replacement stud.  Blob `0` the wall assembly; atomic parts `1` sheathing, `2` framing of bay 3,
`3` drywall, `4` the wall as a unit. -/

def Wall (stud : Nat) : Org := ⟨5, FinHigraph.mk' 5 [[1, 2, 3, 4], [], [], [], []] [] [],
  fun x => match x.val with | 1 => [1] | 2 => [stud] | 3 => [3] | 4 => [0] | _ => []⟩

/-- **Replacing the stud keeps the wall, the sheathing and the drywall where they were** — a
constituency correspondence on those bearers, so `semanticAnswer_constituency` applies to inputs whose
candidates are among them — while the old stud leaves the framing of bay 3 and the new one enters
it. -/
theorem wall_stud_replaced :
    ConstituencyCorrespondence (Wall 2) (Wall 5) id (fun b => b = 0 ∨ b = 1 ∨ b = 3) ∧
    2 ∉ (Wall 5).constSet ⟨2, by decide⟩ ∧ 5 ∈ (Wall 5).constSet ⟨2, by decide⟩ := by
  have hw : (Wall 2).wellFormed = true ∧ (Wall 5).wellFormed = true := by decide
  refine ⟨fun X b hb => ?_, by decide, by decide⟩
  rw [constituent_iff_constSet _ hw.2, constituent_iff_constSet _ hw.1]
  rcases Nat.lt_or_ge X 5 with hX | hX
  · rcases hb with rfl | rfl | rfl <;> interval_cases X <;> decide
  · exact ⟨fun ⟨h, _⟩ => absurd h (by simp [Wall]; omega), fun ⟨h, _⟩ => absurd h (by simp [Wall]; omega)⟩

end Cascade
