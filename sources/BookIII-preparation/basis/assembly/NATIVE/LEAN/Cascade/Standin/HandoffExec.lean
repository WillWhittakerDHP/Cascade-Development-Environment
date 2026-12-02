import Cascade.Standin.Handoff
import Cascade.Standin.Summary
import Combined.Public

/-!
# Cascade.Standin.HandoffExec — an executable stand-in → admitted public procedure → answer path

`Cascade.Standin.Handoff` proves that the possible answers of the request-level link relation over a
stand-in's completion family reduce to two fixed supplies (upper `hiN`, lower `known`), but the
public procedures' admission refuses those supplies when the organization lacks their edges
(`edgeNotInOrg`) or the list is empty (`vacuousLink`).  This module supplies an executable
relationship between the two for the supported class.

## What the public procedure consumes, and why that is not an enlargement of a physical
organization

For a completion `(P, es)` of a stand-in `p : Standin n` the adapter builds
`complInput n es s t`: the declared slot universe as **atomic** blobs (slot `x` holds bearer `x`),
two descriptions naming the endpoint slots' bearers, and as organization edges **exactly** `es`
(`complOrg_hasEdge`).  This is the **hypothetical organization of that completion**: it exists only
conditionally on the completion, and it is not an edit of any physical organization.  The
adapter uses only two completions, both members of the family (`top_mem`: `(upSlots, hiN) ∈ Γ`,
`bottom_mem`: `(upSlots, known) ∈ Γ`).  Slots absent in a completion remain blobs of the
hypothetical organization but carry none of its edges, so no walk of positive length touches them.

* **Conditional** (per completion): on `complInput n es s t` the request-level semantics is
  exactly the stand-in's edge-only route question on `es` (`linkSem_compl`, `rSem_compl`).
* **Admitted**: such an input with a nonempty in-range gate-free edge list and `ℓ ≥ 1` is admitted
  by the preparation `Prep.prepare` (`compl_admitted`), hence by the public route (same decision,
  `prepare_eq_admT`).  An empty list or `ℓ = 0` is **not** submitted: for that completion the route
  question is a semantic *no* (no edge can be walked), decided without the public procedure
  (`sideAsk` and `routeB_vacuous`), never reported as a defective supply.
* **Possible in the family**: `yes` is possible iff it holds in the top completion, `no` is possible
  iff it fails in the bottom completion (`Cascade.Standin.possYes_iff`/`possNo_iff`).

`handoffAsk` combines the two public answers; `handoffAsk_exact` proves that every answer it
returns is exactly the class of `Cascade.Standin.ask`'s outcome (determined yes / determined no /
underdetermined), and its refusals (unsupported / noAdmissible) coincide with `ask`'s
(`handoffAsk_unsupported`, `handoffAsk_noAdmissible`).  A public call that does not answer
(resource or class refusal) is reported as `refused`, never as a verdict.

Scope: gate-free stand-ins, one source and one target port, both known present (the class of
`ask`).  Gated stand-ins: the semantic reduction `Cascade.Standin.Handoff.standin_linkSem_possYes` and `Cascade.Standin.Handoff.standin_linkSem_possNo`
holds, but this module does not build the gated fixed inputs (the gate descriptions belong to the
user's input), so no gated capability is claimed here.
-/

namespace Cascade.Standin.HandoffExec
open Cascade Prep Reduce Ops Combined Combined.Public Cascade.Standin Cascade.Standin.Summary Cascade.FinHigraph

set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- Organization edges from an edge list (pairs whose ends are in range). -/
def orgEdges (n : Nat) (es : List GEdge) : List (Fin n × Fin n) :=
  es.filterMap (fun e => match toFin? n e.src, toFin? n e.dst with
    | some a, some b => some (a, b)
    | _, _ => none)

/-- **The hypothetical organization of one completion.** -/
def complOrg (n : Nat) (es : List GEdge) : Org :=
  ⟨n, ⟨fun _ => [], fun _ _ => 0, orgEdges n es⟩, fun x => [x.val]⟩

/-- The fixed input of one completion, for the route question from `s` to `t`. -/
def complInput (n : Nat) (es : List GEdge) (s t : Fin n) : Input where
  nDesc := 2
  cands := [[some s.val], [some t.val]]
  org := complOrg n es
  reports := []
  policy := []
  constraints := []
  laws := []

/-- The completion's edges as the one supplied link (atomic descent). -/
def linkCat (es : List GEdge) (ℓ : Nat) : Catalogue := [(0, .link es ℓ .atomic)]

/-- "Is the bearer of description 0 linked to the bearer of description 1?" -/
def linkReq : Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩

/-- Every edge has both ends in the slot universe. -/
def InRange (n : Nat) (es : List GEdge) : Prop := ∀ e ∈ es, e.src < n ∧ e.dst < n

/-! ## The hypothetical organization has exactly the completion's edges -/

theorem complOrg_hasEdge {es : List GEdge} (hr : InRange n es) (a b : Nat) :
    Org.hasEdge (complOrg n es) a b = true ↔ ∃ e ∈ es, e.src = a ∧ e.dst = b := by
  simp only [Org.hasEdge, complOrg, orgEdges, List.any_eq_true, List.mem_filterMap,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨e, he, hxy⟩, h1, h2⟩
    refine ⟨e, he, ?_, ?_⟩
    · split at hxy
      · rename_i a' b' ha hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hxy
        rw [toFin?_eq_some.mp ha, hxy.1]; exact h1
      · cases hxy
    · split at hxy
      · rename_i a' b' ha hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hxy
        rw [toFin?_eq_some.mp hb, hxy.2]; exact h2
      · cases hxy
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hr e he
    refine ⟨(⟨e.src, h1⟩, ⟨e.dst, h2⟩), ⟨e, he, ?_⟩, rfl, rfl⟩
    rw [(toFin?_eq_some (m := (⟨e.src, h1⟩ : Fin n))).mpr rfl,
      (toFin?_eq_some (m := (⟨e.dst, h2⟩ : Fin n))).mpr rfl]

/-! ## Semantics on the hypothetical organization -/

theorem constituent_compl {es : List GEdge} (a : Fin n) (b : Nat) :
    ConstituentOf (complOrg n es).H (complOrg n es).μ a b ↔ b = a.val := by
  constructor
  · rintro ⟨a', hstar, _, hb⟩
    have : a' = a := by
      cases hstar.cases_head with
      | inl h => exact h.symm
      | inr h =>
        obtain ⟨c, hc, _⟩ := h
        exact absurd hc List.not_mem_nil
    subst this
    simpa [complOrg] using hb
  · rintro rfl
    exact ⟨a, Relation.ReflTransGen.refl, rfl, by simp [complOrg]⟩

theorem edgesOf_compl {es : List GEdge} (hr : InRange n es) :
    Descent.edgesOf (complOrg n es) .atomic es = es := by
  unfold Descent.edgesOf
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨h1, h2⟩ := hr e he
  have e1 : toFin? (complOrg n es).n e.src = some ⟨e.src, h1⟩ := toFin?_eq_some.mpr rfl
  have e2 : toFin? (complOrg n es).n e.dst = some ⟨e.dst, h2⟩ := toFin?_eq_some.mpr rfl
  simp only [Descent.edgeOK, e1, e2]
  rfl

theorem gwalk_iff_uwalk {W : World} {es : List GEdge} (hu : Ungated es) {k : Nat} {a z : Fin n} :
    GWalk W n es k a z ↔ UWalk n es k a z :=
  ⟨gwalk_toU, uwalk_gwalk hu⟩

/-- **On the hypothetical organization the request-level link relation is the stand-in's
edge-only route question.** -/
theorem linkSem_compl {es : List GEdge} (hr : InRange n es) (hu : Ungated es) {s t : Fin n}
    {W : World} (h0 : W.ref 0 = some s.val) (h1 : W.ref 1 = some t.val) (ℓ : Nat) :
    LinkSem es ℓ .atomic (complInput n es s t) W 0 1 ↔ ULinkQ n ℓ [s] [t] es := by
  show (∃ b c, W.ref 0 = some b ∧ W.ref 1 = some c ∧
    ∃ a z : Fin n, Descent.Allows (complOrg n es) .atomic a ∧ Descent.Allows (complOrg n es) .atomic z ∧
      ConstituentOf (complOrg n es).H (complOrg n es).μ a b ∧
      ConstituentOf (complOrg n es).H (complOrg n es).μ z c ∧
      ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ GWalk W n (Descent.edgesOf (complOrg n es) .atomic es) k a z) ↔ _
  rw [edgesOf_compl hr]
  constructor
  · rintro ⟨b, c, hb, hc, a, z, _, _, ha, hz, k, hk1, hk2, w⟩
    rw [h0] at hb; rw [h1] at hc
    simp only [Option.some.injEq] at hb hc
    subst hb hc
    have ea : a = s := Fin.ext ((constituent_compl a s.val).mp ha).symm
    have ez : z = t := Fin.ext ((constituent_compl z t.val).mp hz).symm
    subst ea ez
    exact ⟨a, by simp, z, by simp, k, hk1, hk2, (gwalk_iff_uwalk hu).mp w⟩
  · rintro ⟨a, ha, z, hz, k, hk1, hk2, w⟩
    simp only [List.mem_singleton] at ha hz
    subst ha hz
    refine ⟨a.val, z.val, h0, h1, a, z, rfl, rfl, (constituent_compl a a.val).mpr rfl,
      (constituent_compl z z.val).mpr rfl, k, hk1, hk2, (gwalk_iff_uwalk hu).mpr w⟩

theorem admissible_refs {es : List GEdge} {s t : Fin n} {W : World}
    (hW : Admissible (complInput n es s t) W) : W.ref 0 = some s.val ∧ W.ref 1 = some t.val := by
  have d0 := hW.dom 0
  have d1 := hW.dom 1
  simp [Input.candOf, complInput] at d0 d1
  exact ⟨d0, d1⟩

/-- The canonical admissible world of the fixed input. -/
def w0 (s t : Fin n) : World :=
  ⟨fun d => if d = 0 then some s.val else if d = 1 then some t.val else none, fun _ => true, fun _ _ => false⟩

theorem admissible_w0 (es : List GEdge) (s t : Fin n) : Admissible (complInput n es s t) (w0 s t) := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [complInput] at hc,
    fun r hr => by simp [complInput] at hr⟩
  simp only [w0, Input.candOf, complInput]
  rcases d with _ | _ | d
  · simp
  · simp
  · simp

/-- **The fixed input's semantic answer** under every slot interpretation extending its
catalogue: determined yes iff the route exists on `es`, determined no otherwise. -/
theorem rSem_compl {es : List GEdge} (hr : InRange n es) (hu : Ungated es) (s t : Fin n) (ℓ : Nat)
    (σ : SlotInterp) (hσ : ExtendsAt σ (linkCat es ℓ) (complInput n es s t)) :
    rSemanticAnswer σ (complInput n es s t) linkReq =
      .determined (if routeB n es [s] [t] ℓ then .yes else .no) := by
  have hsem : ∀ W, Admissible (complInput n es s t) W →
      rAnswerOf σ (complInput n es s t) linkReq W = if routeB n es [s] [t] ℓ then .yes else .no := by
    intro W hW
    obtain ⟨h0, h1⟩ := admissible_refs hW
    have hl : σ 0 (complInput n es s t) W [0, 1] ↔ LinkSem es ℓ .atomic (complInput n es s t) W 0 1 :=
      hσ 0 (.link es ℓ .atomic) rfl W [0, 1]
    rw [linkSem_compl hr hu h0 h1] at hl
    unfold rAnswerOf
    simp only [linkReq, rsem, fsem, if_true, List.map, Tm.eval]
    cases hb : routeB n es [s] [t] ℓ
    · have : ¬ ULinkQ n ℓ [s] [t] es := routeB_false_iff.mp hb
      simp [hl, this]
    · have : ULinkQ n ℓ [s] [t] es := routeB_iff.mp hb
      simp [hl, this]
  have hex := admissible_w0 es s t
  unfold rSemanticAnswer RPossible
  apply (Verdict.ofPoss_determined_iff _ _).mpr
  intro b
  cases b <;> cases hb : routeB n es [s] [t] ℓ <;>
    simp only [Poss.has, decide_eq_true_eq, reduceCtorEq, iff_false, iff_true, not_exists, not_and,
      ite_true, ite_false, Bool.false_eq_true] <;>
    first
    | (intro W hW; rw [hsem W hW, hb]; simp)
    | exact ⟨w0 s t, hex, by rw [hsem _ hex, hb]; rfl⟩

/-! ## Admission of the fixed input -/

theorem wellFormed_compl (es : List GEdge) : (complOrg n es).wellFormed = true := by
  have ha : (complOrg n es).H.acyclicCheck = true := by
    unfold FinHigraph.acyclicCheck
    exact decide_eq_true (fun x y hy => nomatch hy)
  have hd : (complOrg n es).H.disjointSource = true := by
    unfold FinHigraph.disjointSource
    exact decide_eq_true (fun x y hy => nomatch hy)
  unfold Org.wellFormed
  rw [ha, hd, Bool.true_and, Bool.true_and, List.all_eq_true]
  intro x _
  rw [List.all_eq_true]
  intro y _
  by_cases h : x = y
  · subst h; simp
  · have hne : x.val ≠ y.val := fun e => h (Fin.ext e)
    simp [complOrg, h, hne]

theorem checkWF_compl (es : List GEdge) (s t : Fin n) : (complInput n es s t).checkWF = true := by
  have h := wellFormed_compl (n := n) es
  simp only [Input.checkWF, complInput] at h ⊢
  simp [h]

/-- **Admission (characterised for the supported inputs)**: a nonempty, in-range, gate-free edge
list with bound `ℓ ≥ 1` on its own hypothetical organization is prepared by `Prep.prepare`
(so `publicT` never reports `blocked` for it, `publicT_blocked_iff`). -/
theorem compl_admitted {es : List GEdge} (hr : InRange n es) (hu : Ungated es) (hne : es ≠ [])
    {ℓ : Nat} (hℓ : 1 ≤ ℓ) (s t : Fin n) :
    prepare (linkCat es ℓ) (complInput n es s t) linkReq =
      .ready (elabQ (linkCat es ℓ) (complInput n es s t) linkReq) := by
  have hn : allNeeds (linkCat es ℓ) (complInput n es s t) linkReq = [] := by
    simp only [allNeeds, linkReq, rNeeds, argNeeds, slotNeed, lookup, linkCat, List.find?,
      beq_self_eq_true, Option.map_some, List.length_cons, List.length_nil, Supply.arity,
      if_true, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
      List.append_eq_nil_iff, Inquiry.needsT, complInput]
    refine ⟨?_, by simp⟩
    simp only [Supply.problems, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hr e he
      have hge : Org.hasEdge (complOrg n es) e.src e.dst = true := (complOrg_hasEdge hr _ _).mpr ⟨e, he, rfl, rfl⟩
      have hok : Descent.edgeOK (complOrg n es) .atomic e = true := by
        have := edgesOf_compl hr (es := es)
        unfold Descent.edgesOf at this
        exact (List.filter_eq_self.mp this) e he
      have hg : e.gate.descs = [] := by rw [hu e he]; rfl
      simp [hge, hok, hg]
    · have h1 : ¬ ℓ = 0 := by omega
      have h2 : (Descent.edgesOf (complOrg n es) .atomic es).isEmpty = false := by
        rw [edgesOf_compl hr]; cases es with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      simp [h1, h2]
  have hwf := checkWF_compl es s t
  have hsh : ∃ sh, shapeOf (linkCat es ℓ) linkReq = some sh := ⟨_, rfl⟩
  obtain ⟨sh, hs⟩ := hsh
  have hq := checkQ_shape (I := complInput n es s t) hs hn
  unfold prepare
  simp [hwf, hn, hq]

/-! ## The two completions the adapter uses are members of the family -/

theorem top_mem (p : Standin n) (hok : p.loOK = true) : (p.upSlots, p.hiN) ∈ p.Γ := by
  obtain ⟨P, hP⟩ := (edges_family p p.hiN).mpr ⟨hok, known_sub_hiN p hok, fun e he => he⟩
  -- `edges_family` witnesses the slot list `upSlots`
  have := (edges_family p p.hiN).mpr ⟨hok, known_sub_hiN p hok, fun e he => he⟩
  refine ⟨fun u hu => List.mem_append_left _ hu, fun u hu => hu, known_sub_hiN p hok, ?_, ?_, ?_⟩
  · intro e he
    simp only [Standin.hiN, List.mem_filter, List.mem_append] at he; exact he.1
  · intro e he
    simp only [Standin.hiN, List.mem_filter] at he; exact ((edgeOK_iff p e).mp he.2).2
  · intro e he
    simp only [Standin.hiN, List.mem_filter] at he; exact ((edgeOK_iff p e).mp he.2).1

theorem bottom_mem (p : Standin n) (hok : p.loOK = true) : (p.upSlots, p.known) ∈ p.Γ := by
  refine ⟨fun u hu => List.mem_append_left _ hu, fun u hu => hu, fun e he => he,
    fun e he => Or.inl he, ?_, ?_⟩
  · intro e he; exact ((edgeOK_iff p e).mp (List.all_eq_true.mp hok e he)).2
  · intro e he; exact ((edgeOK_iff p e).mp (List.all_eq_true.mp hok e he)).1

theorem hiN_inRange (p : Standin n) : InRange n p.hiN := by
  intro e he
  simp only [Standin.hiN, List.mem_filter] at he
  obtain ⟨h1, _⟩ := (edgeOK_iff p e).mp he.2
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ := h1
  exact ⟨hu ▸ u.isLt, hv ▸ v.isLt⟩

theorem known_inRange (p : Standin n) (hok : p.loOK = true) : InRange n p.known :=
  fun e he => hiN_inRange p e (known_sub_hiN p hok e he)

theorem known_ungated (p : Standin n) (h : p.ungated = true) : Ungated p.known := by
  intro e he
  simpa using List.all_eq_true.mp h e (List.mem_append_left _ he)

/-! ## The adapter -/

/-- Possible-yes on one fixed completion: semantically `false` for an empty list or `ℓ = 0`
(nothing to walk), otherwise through the admitted public procedure. -/
def sideAsk (n : Nat) (es : List GEdge) (s t : Fin n) (ℓ B : Nat) : Except PubOut Bool :=
  if es.isEmpty || ℓ == 0 then .ok false
  else match (publicT (linkCat es ℓ) (complInput n es s t) linkReq B).val with
    | .answered (.determined .yes) _ _ => .ok true
    | .answered (.determined .no) _ _ => .ok false
    | o => .error o

theorem routeB_vacuous {es : List GEdge} {s t : Fin n} {ℓ : Nat} (h : (es.isEmpty || ℓ == 0) = true) :
    routeB n es [s] [t] ℓ = false := by
  rw [routeB_false_iff]
  rintro ⟨a, _, z, _, k, hk1, hk2, w⟩
  simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  rcases h with rfl | rfl
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases w with
    | cons e he _ _ _ => cases he
  · omega

/-- **What one side computes**: whenever it returns a Boolean, that Boolean is the route test on
the completion's edges. -/
theorem sideAsk_spec {es : List GEdge} (hr : InRange n es) (hu : Ungated es) {s t : Fin n} {ℓ B : Nat}
    {b : Bool} (h : sideAsk n es s t ℓ B = .ok b) : b = routeB n es [s] [t] ℓ := by
  unfold sideAsk at h
  split at h
  · rename_i hv
    simp only [Except.ok.injEq] at h
    rw [← h, routeB_vacuous hv]
  · obtain ⟨σ, hσ⟩ := exists_extends (linkCat es ℓ)
    have key : ∀ v pl C, (publicT (linkCat es ℓ) (complInput n es s t) linkReq B).val = .answered v pl C →
        v = .determined (if routeB n es [s] [t] ℓ then .yes else .no) := by
      intro v pl C hv
      rw [(publicT_answered hv).1 σ (hσ.at _)]
      exact rSem_compl hr hu s t ℓ σ (hσ.at _)
    split at h
    · rename_i pl C hv
      simp only [Except.ok.injEq] at h
      have := key _ _ _ hv
      cases hb : routeB n es [s] [t] ℓ <;> simp_all
    · rename_i pl C hv
      simp only [Except.ok.injEq] at h
      have := key _ _ _ hv
      cases hb : routeB n es [s] [t] ℓ <;> simp_all
    · cases h

/-- Outcomes of the handoff. -/
inductive HOut where
  /-- outside the supported class (the same guards, in the same order, as `ask`). -/
  | unsupported (why : String)
  /-- the declared facts admit no completion. -/
  | noAdmissible
  /-- the stand-in's answer class: determined yes, determined no, or underdetermined. -/
  | answered (r : Reading)
  /-- a public call on a fixed completion did not answer (resource or class refusal); not a
  verdict. -/
  | refused (side : String) (o : PubOut)
  deriving Repr

/-- **The executable handoff**: guards as `ask`; then the top completion through the admitted
public procedure (possible yes), and, if yes is possible, the bottom completion (possible no). -/
def handoffAsk (p : Standin n) (s t : Fin n) (ℓ B : Nat) : HOut :=
  if !p.nameable [s] [t] then
    .unsupported "question names an anonymous hidden slot (no identity across completions)"
  else if !p.endpointsPresent [s] [t] then
    .unsupported "an endpoint's existence is unsettled: the route question's presupposition is not supplied"
  else if !p.ungated then
    .unsupported "gated stand-in edges: outside the executable handoff (semantic reduction only)"
  else if !p.loOK then .noAdmissible
  else
    match sideAsk n p.hiN s t ℓ B with
    | .error o => .refused "top (upper completion hiN)" o
    | .ok false => .answered .no
    | .ok true =>
      match sideAsk n p.known s t ℓ B with
      | .error o => .refused "bottom (lower completion known)" o
      | .ok true => .answered .yes
      | .ok false => .answered .under

/-- **Exactness of the executed handoff**: every answer is exactly the class of `ask`'s outcome
on the stand-in. -/
theorem handoffAsk_exact (p : Standin n) {s t : Fin n} {ℓ B : Nat} {rd : Reading}
    (h : handoffAsk p s t ℓ B = .answered rd) : askReading (ask p [s] [t] ℓ) = some rd := by
  unfold handoffAsk at h
  by_cases h1 : p.nameable [s] [t] = true
  · by_cases h2 : p.endpointsPresent [s] [t] = true
    · by_cases h3 : p.ungated = true
      · by_cases h4 : p.loOK = true
        · simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ite_false] at h
          have hkn : routeB n p.known [s] [t] ℓ = true → routeB n p.hiN [s] [t] ℓ = true := fun hk =>
            routeB_iff.mpr (ulinkQ_mono (known_sub_hiN p h4) (routeB_iff.mp hk))
          unfold ask askUngated
          simp only [List.all_cons, List.all_nil, Bool.and_true, h1, h2, h3, Bool.not_true,
            Bool.false_eq_true, ite_false, List.length_cons, List.length_nil, Nat.lt_irrefl,
            firstSome, Standin.yesW, Standin.noW, h4, Bool.true_and]
          split at h
          · cases h
          · rename_i hs
            have e1 := sideAsk_spec (hiN_inRange p) (ungated_hiN p h3) hs
            simp only [HOut.answered.injEq] at h
            subst h
            rw [← e1]
            have : routeB n p.known [s] [t] ℓ = false := by
              cases hk : routeB n p.known [s] [t] ℓ
              · rfl
              · have := hkn hk; rw [← e1] at this; cases this
            simp [this, askReading]
          · rename_i hs
            have e1 := sideAsk_spec (hiN_inRange p) (ungated_hiN p h3) hs
            split at h
            · cases h
            · rename_i hs'
              have e2 := sideAsk_spec (known_inRange p h4) (known_ungated p h3) hs'
              simp only [HOut.answered.injEq] at h
              subst h
              rw [← e1, ← e2]
              simp [askReading]
            · rename_i hs'
              have e2 := sideAsk_spec (known_inRange p h4) (known_ungated p h3) hs'
              simp only [HOut.answered.injEq] at h
              subst h
              rw [← e1, ← e2]
              simp [askReading]
        · simp only [Bool.not_eq_true] at h4
          simp [h1, h2, h3, h4] at h
      · simp only [Bool.not_eq_true] at h3
        simp [h1, h2, h3] at h
    · simp only [Bool.not_eq_true] at h2
      simp [h1, h2] at h
  · simp only [Bool.not_eq_true] at h1
    simp [h1] at h

/-- The handoff declines exactly when `ask` declines. -/
theorem handoffAsk_unsupported (p : Standin n) (s t : Fin n) (ℓ B : Nat) :
    (∃ why, handoffAsk p s t ℓ B = .unsupported why) ↔ ∃ why, ask p [s] [t] ℓ = .unsupported why := by
  unfold handoffAsk ask askUngated
  by_cases h1 : p.nameable [s] [t] = true
  · by_cases h2 : p.endpointsPresent [s] [t] = true
    · by_cases h3 : p.ungated = true
      · simp only [List.all_cons, List.all_nil, Bool.and_true, h1, h2, h3, Bool.not_true,
          Bool.false_eq_true, ite_false, List.length_cons, List.length_nil, Nat.lt_irrefl]
        constructor
        · rintro ⟨why, h⟩
          split at h
          · cases h
          · split at h
            · cases h
            · cases h
            · split at h <;> cases h
        · rintro ⟨why, h⟩
          split at h <;> cases h
      · simp only [Bool.not_eq_true] at h3
        simp [h1, h2, h3]
    · simp only [Bool.not_eq_true] at h2
      simp [h1, h2]
  · simp only [Bool.not_eq_true] at h1
    simp [h1]

/-- An inconsistent stand-in hands nothing to the public procedure: `noAdmissible`, as `ask`. -/
theorem handoffAsk_noAdmissible (p : Standin n) {s t : Fin n} {ℓ B : Nat}
    (h : handoffAsk p s t ℓ B = .noAdmissible) : ask p [s] [t] ℓ = .noAdmissible ∧ p.Γ = ∅ := by
  unfold handoffAsk at h
  by_cases h1 : p.nameable [s] [t] = true
  · by_cases h2 : p.endpointsPresent [s] [t] = true
    · by_cases h3 : p.ungated = true
      · by_cases h4 : p.loOK = true
        · simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ite_false] at h
          split at h
          · cases h
          · cases h
          · split at h <;> cases h
        · simp only [Bool.not_eq_true] at h4
          refine ⟨?_, (family_empty_iff p).mpr h4⟩
          unfold ask askUngated
          simp [h1, h2, h3, firstSome, Standin.yesW, Standin.noW, h4]
      · simp only [Bool.not_eq_true] at h3
        simp [h1, h2, h3] at h
    · simp only [Bool.not_eq_true] at h2
      simp [h1, h2] at h
  · simp only [Bool.not_eq_true] at h1
    simp [h1] at h

end Cascade.Standin.HandoffExec
