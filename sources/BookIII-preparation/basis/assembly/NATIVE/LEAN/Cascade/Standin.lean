import Cascade.Family
import Combined.Semantics
import Ops.Catalogue

/-!
# Cascade.Standin — stand-ins with unknown members and unknown connections, for bounded routes

A **route stand-in** `p : Standin n` describes a candidate whose internal organization is not
known.  `n` is a *declared ambient slot universe* (a scope restriction, stated as such):

* `ports` — boundary slots whose identity is stable across completions (questions may name them);
* `named` — hidden slots individuated by evidence (also nameable);
* every other slot is **anonymous**: its label is a representational artifact with no identity
  across completions, so questions may not mention it (`ask` returns `unsupported`);
* `presentLo` — slots known to exist; `maybe` — slots whose **existence** is unknown; all other
  slots are absent.  An absent slot does not appear in any completion (it is not an atomic blob);
* `known` / `possible` / `excluded` — supplied edges known present, of unknown presence, known
  absent.  Unknown **edge number** and **endpoints** are represented by the `possible` list.

A **completion** `(P, es)` chooses the present slots and the present edges, every edge lying on
present slots.  `Γ p` is the family of completions.  The question is the bounded route
question (positive length `1 … ℓ`, `Ops.LinkQ`, or its gate-free form `ULinkQ`).

Proved here:

* `edges_family` — the edge projection of `Γ p` is exactly the interval `[known, hiN p]` when the
  declared facts are consistent, and empty otherwise (empty ⇒ `noAdmissible`, never vacuous yes);
* `interval_possYes` / `interval_possNo` — **with gates and worlds**: over an edge interval the
  possible answers of the gated route question are those of the fixed-graph semantics
  on the top and the bottom graph (structure and world independent);
* `routeB_iff` — the executable route test via the combined cone `tcone` decides `ULinkQ`;
* `possYes_iff` / `possNo_iff` — the two-search characterization of one stand-in;
* `askUngated_*` — the stand-in procedure is sound for its supported class (determined answers hold in
  every completion; `underdetermined` carries two **realized** completions; `noAdmissible` implies an
  empty family) and never returns `inconclusive`; completeness of the classification follows from
  `possYes_iff`/`possNo_iff`, since `askUngated` consults exactly each alternative's top and bottom;
* `askUngated_*` — finite **unions** of stand-ins (correlated alternatives) are answered exactly;
  `askHull_*` — the interval hull of a union is sound but may be `inconclusive`
  (`Cascade.Examples.Standin.hull_inconclusive_example`);
* `irrelevant_supplyAbsent_field`, `decisive_*`, `relevant_nil_determined` — question-directed
  refinement for **one** stand-in (not for unions: see `Cascade.Examples.Standin`): unknown edges outside
  `tcone (hiN p)` can never change the answer; once no relevant unknown edge remains the answer
  is determined (exact per-direction usefulness criteria are in `Cascade.Standin.Refine`);
* `witness_small` — **unknown edge number**: a possible `yes` is always realized by a completion
  with at most `ℓ` unknown edges (a member-count cap needs a different threshold — see the
  theorem's doc);
* `glue_interval` — composing edge intervals is again an interval, hence again exact.

**What one stand-in represents** (scope): each potential edge is independently present or absent
among the declared potential edges; unknown member *existence* is represented, and it can change an
answer: establishing that a hidden member is absent removes its possible connections and can turn
underdetermined into determined no (`Cascade.Examples.Standin.Presence.presence_changes_answer`); the presence-forgetting
view suffices only for edge questions of an already given family
(`Cascade.Standin.Abstraction.presence_view_sufficient`).  "At least one of these edges", cardinality
limits, exclusive endpoint alternatives and co-reference between hidden members are not
expressible in one stand-in and need a union of stand-ins (`askUngated`) or a
listed family (`Cascade.Alternatives`).  Distinct slots are distinct possible members by construction.
-/

namespace Cascade.Standin
open Cascade Prep Reduce Combined Ops

/-! ## The gate-free route question and its executable decision -/

/-- Positive-length bounded route between `S` and `T` ignoring gates. -/
def ULinkQ (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) : Prop :=
  ∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ UWalk n es k a z

theorem ulinkQ_mono {n ℓ : Nat} {S T : List (Fin n)} {es es' : List GEdge}
    (h : ∀ e ∈ es, e ∈ es') : ULinkQ n ℓ S T es → ULinkQ n ℓ S T es' := by
  rintro ⟨a, ha, z, hz, k, h1, h2, w⟩; exact ⟨a, ha, z, hz, k, h1, h2, UWalk.mono h w⟩

theorem ulinkQ_congr {n ℓ : Nat} {S T : List (Fin n)} {es es' : List GEdge}
    (h : ∀ e, e ∈ es ↔ e ∈ es') : ULinkQ n ℓ S T es ↔ ULinkQ n ℓ S T es' :=
  ⟨ulinkQ_mono fun e he => (h e).1 he, ulinkQ_mono fun e he => (h e).2 he⟩

/-- **Executable route test** through the combined cone. -/
def routeB (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) : Bool :=
  !(tcone n es S T ℓ).isEmpty

theorem routeB_iff {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} :
    routeB n es S T ℓ = true ↔ ULinkQ n ℓ S T es := by
  unfold routeB
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨hes, hsup⟩ := mem_tcone.mp he
    obtain ⟨s, hs, z, hz, _, _, _, _, i, j, h1, h2, _, _, w⟩ :=
      (supported_iff_occurs es S T ℓ hes).mp hsup
    exact ⟨s, hs, z, hz, i + 1 + j, h1, h2, w⟩
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases w with
    | cons e he hs hd rest =>
      refine ⟨e, mem_tcone.mpr ⟨he, ?_⟩⟩
      rename_i m
      exact ⟨a, m, hs, hd, 0, k', by omega, ⟨a, ha, UWalk.nil a⟩, ⟨z, hz, rest⟩⟩

theorem routeB_false_iff {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat} :
    routeB n es S T ℓ = false ↔ ¬ ULinkQ n ℓ S T es := by
  rw [← routeB_iff]; simp

/-- Gate-free edge lists: on these the conservative walk is the gated walk in every world. -/
def Ungated (es : List GEdge) : Prop := ∀ e ∈ es, e.gate = .always

theorem uwalk_gwalk {W : World} {n : Nat} {es : List GEdge} (hu : Ungated es) :
    ∀ {k : Nat} {a z : Fin n}, UWalk n es k a z → GWalk W n es k a z := by
  intro k a z w
  induction w with
  | nil a => exact GWalk.nil a
  | cons e he hs hd _ ih =>
    exact GWalk.cons e he hs hd (by rw [hu e he]; simp [Gate.Holds]) ih

theorem ulinkQ_iff_linkQ {W : World} {n ℓ : Nat} {S T : List (Fin n)} {es : List GEdge}
    (hu : Ungated es) : ULinkQ n ℓ S T es ↔ LinkQ W n ℓ S T es := by
  constructor
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩; exact ⟨a, ha, z, hz, k, h1, h2, uwalk_gwalk hu w⟩
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩; exact ⟨a, ha, z, hz, k, h1, h2, gwalk_toU w⟩

/-! ## Edge intervals, with gates and admissible worlds -/

/-- The completions between a lower and an upper edge list (membership inclusion). -/
def IFam (lo hi : List GEdge) : Set (List GEdge) :=
  {es | (∀ e ∈ lo, e ∈ es) ∧ ∀ e ∈ es, e ∈ hi}

theorem linkQ_mono {W : World} {n ℓ : Nat} {S T : List (Fin n)} {es es' : List GEdge}
    (h : ∀ e ∈ es, e ∈ es') : LinkQ W n ℓ S T es → LinkQ W n ℓ S T es' := by
  rintro ⟨a, ha, z, hz, k, h1, h2, w⟩; exact ⟨a, ha, z, hz, k, h1, h2, gwalk_mono h w⟩

/-- **Interval reduction, gated (possible yes).** With structural and world uncertainty
independent, `yes` is possible over the interval iff it is possible on the top graph under the
fixed-graph gated semantics. -/
theorem interval_possYes (Adm : World → Prop) {n ℓ : Nat} {S T : List (Fin n)}
    {lo hi : List GEdge} (hlh : ∀ e ∈ lo, e ∈ hi) :
    (∃ es ∈ IFam lo hi, ∃ W, Adm W ∧ LinkQ W n ℓ S T es) ↔ ∃ W, Adm W ∧ LinkQ W n ℓ S T hi := by
  constructor
  · rintro ⟨es, ⟨_, hes⟩, W, hW, hq⟩; exact ⟨W, hW, linkQ_mono hes hq⟩
  · rintro ⟨W, hW, hq⟩; exact ⟨hi, ⟨hlh, fun e he => he⟩, W, hW, hq⟩

/-- **Interval reduction, gated (possible no)**: decided on the bottom graph. -/
theorem interval_possNo (Adm : World → Prop) {n ℓ : Nat} {S T : List (Fin n)}
    {lo hi : List GEdge} (hlh : ∀ e ∈ lo, e ∈ hi) :
    (∃ es ∈ IFam lo hi, ∃ W, Adm W ∧ ¬ LinkQ W n ℓ S T es) ↔
      ∃ W, Adm W ∧ ¬ LinkQ W n ℓ S T lo := by
  constructor
  · rintro ⟨es, ⟨hles, _⟩, W, hW, hq⟩; exact ⟨W, hW, fun h => hq (linkQ_mono hles h)⟩
  · rintro ⟨W, hW, hq⟩; exact ⟨lo, ⟨fun e he => he, hlh⟩, W, hW, hq⟩

/-! ## Route stand-ins -/

/-- A route stand-in over the declared slot universe `Fin n`. -/
structure _root_.Cascade.Standin (n : Nat) where
  ports : List (Fin n)
  named : List (Fin n)
  presentLo : List (Fin n)
  maybe : List (Fin n)
  known : List GEdge
  possible : List GEdge
  excluded : List GEdge
  deriving Repr

variable {n : Nat}

/-- `e` lies on slots of `P`. -/
def onSlots (P : List (Fin n)) (e : GEdge) : Bool :=
  P.any (fun u => u.val == e.src) && P.any (fun v => v.val == e.dst)

theorem onSlots_mono {P Q : List (Fin n)} (h : ∀ u ∈ P, u ∈ Q) {e : GEdge}
    (he : onSlots P e = true) : onSlots Q e = true := by
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at he ⊢
  obtain ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩ := he
  exact ⟨⟨u, h u hu, h1⟩, ⟨v, h v hv, h2⟩⟩

/-- Slots that may be present. -/
def upSlots (p : Standin n) : List (Fin n) := p.presentLo ++ p.maybe

/-- An edge may occur in some completion's upper bound. -/
def edgeOK (p : Standin n) (e : GEdge) : Bool :=
  onSlots p.upSlots e && !(p.excluded.contains e)

/-- The declared facts are jointly consistent (known edges on possible slots, not excluded). -/
def loOK (p : Standin n) : Bool := p.known.all p.edgeOK

/-- The normalised upper edge list. -/
def hiN (p : Standin n) : List GEdge := (p.known ++ p.possible).filter p.edgeOK

/-- **The completion family.** -/
def Γ (p : Standin n) : Set (List (Fin n) × List GEdge) :=
  {c | (∀ u ∈ p.presentLo, u ∈ c.1) ∧ (∀ u ∈ c.1, u ∈ p.upSlots) ∧
       (∀ e ∈ p.known, e ∈ c.2) ∧ (∀ e ∈ c.2, e ∈ p.known ∨ e ∈ p.possible) ∧
       (∀ e ∈ c.2, e ∉ p.excluded) ∧ (∀ e ∈ c.2, onSlots c.1 e = true)}

theorem edgeOK_iff (p : Standin n) (e : GEdge) :
    p.edgeOK e = true ↔ onSlots p.upSlots e = true ∧ e ∉ p.excluded := by
  simp [Standin.edgeOK]

/-- **Edge projection of the family**: exactly the interval `[known, hiN]` when consistent. -/
theorem edges_family (p : Standin n) (es : List GEdge) :
    (∃ P, (P, es) ∈ p.Γ) ↔ p.loOK = true ∧ es ∈ IFam p.known p.hiN := by
  constructor
  · rintro ⟨P, hlo, hup, hkn, hpos, hex, hon⟩
    have hok : ∀ e ∈ es, p.edgeOK e = true := fun e he =>
      (edgeOK_iff p e).mpr ⟨onSlots_mono hup (hon e he), hex e he⟩
    refine ⟨List.all_eq_true.mpr fun e he => hok e (hkn e he), hkn, fun e he => ?_⟩
    simp only [Standin.hiN, List.mem_filter, List.mem_append]
    exact ⟨hpos e he, hok e he⟩
  · rintro ⟨hok, hkn, hhi⟩
    refine ⟨p.upSlots, fun u hu => List.mem_append_left _ hu, fun u hu => hu, hkn, ?_, ?_, ?_⟩
    · intro e he
      have := hhi e he
      simp only [Standin.hiN, List.mem_filter, List.mem_append] at this
      exact this.1
    · intro e he
      have := hhi e he
      simp only [Standin.hiN, List.mem_filter] at this
      exact ((edgeOK_iff p e).mp this.2).2
    · intro e he
      have := hhi e he
      simp only [Standin.hiN, List.mem_filter] at this
      exact ((edgeOK_iff p e).mp this.2).1

theorem known_sub_hiN (p : Standin n) (h : p.loOK = true) : ∀ e ∈ p.known, e ∈ p.hiN := by
  intro e he
  simp only [Standin.hiN, List.mem_filter, List.mem_append]
  exact ⟨Or.inl he, List.all_eq_true.mp h e he⟩

theorem family_empty_iff (p : Standin n) : p.Γ = ∅ ↔ p.loOK = false := by
  constructor
  · intro h
    by_contra hc
    have hok : p.loOK = true := by simpa using hc
    obtain ⟨P, hP⟩ := (edges_family p p.known).mpr
      ⟨hok, fun e he => he, known_sub_hiN p hok⟩
    rw [h] at hP; exact hP
  · intro h
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    have := ((edges_family p c.2).mp ⟨c.1, hc⟩).1
    rw [h] at this; cases this

/-! ## Outcomes kept distinct -/

/-- Outcomes of the stand-in procedures.  `unsupported` (missing interpretation or a question
outside the class), `noAdmissible` (the declared facts are jointly impossible), `refused`
(resource), `underdetermined` (exact, with realized witnesses), `inconclusive` (only from an
abstraction), `determined`. -/
inductive Outcome where
  | unsupported (why : String)
  | noAdmissible
  | refused (budget : Nat)
  | underdetermined (yes no : List GEdge)
  | inconclusive
  | determined (b : Bool)
  deriving Repr, DecidableEq

/-- The question names only identifiable slots (ports or named hidden slots). -/
def nameable (p : Standin n) (S T : List (Fin n)) : Bool :=
  (S ++ T).all (fun x => decide (x ∈ p.ports) || decide (x ∈ p.named))

/-- The question's endpoints are known to exist.  Otherwise the route question's presupposition
(its endpoints exist) is itself unsettled: "no route" and "no such endpoint" must not be
conflated, so `ask` declines (the general core answers such presupposition
questions with `inapplicable`; see `Cascade.Alternatives`). -/
def endpointsPresent (p : Standin n) (S T : List (Fin n)) : Bool :=
  (S ++ T).all (fun x => decide (x ∈ p.presentLo))

/-- All supplied edges are gate-free (the class of the executable stand-in procedure). -/
def ungated (p : Standin n) : Bool :=
  (p.known ++ p.possible).all (fun e => decide (e.gate = .always))

theorem ungated_hiN (p : Standin n) (h : p.ungated = true) : Ungated p.hiN := by
  intro e he
  simp only [Standin.hiN, List.mem_filter] at he
  simpa using List.all_eq_true.mp h e he.1

/-- A realized yes-witness, if any. -/
def yesW (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : Option (List GEdge) :=
  if p.loOK && routeB n p.hiN S T ℓ then some p.hiN else none

/-- A realized no-witness, if any. -/
def noW (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : Option (List GEdge) :=
  if p.loOK && !routeB n p.known S T ℓ then some p.known else none

theorem yesW_some {p : Standin n} {S T : List (Fin n)} {ℓ : Nat} {y : List GEdge}
    (h : p.yesW S T ℓ = some y) : (∃ P, (P, y) ∈ p.Γ) ∧ ULinkQ n ℓ S T y := by
  unfold Standin.yesW at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true] at hc
    exact ⟨(edges_family p _).mpr ⟨hc.1, known_sub_hiN p hc.1, fun e he => he⟩,
      routeB_iff.mp hc.2⟩
  · cases h

theorem yesW_none {p : Standin n} {S T : List (Fin n)} {ℓ : Nat}
    (h : p.yesW S T ℓ = none) : ∀ c ∈ p.Γ, ¬ ULinkQ n ℓ S T c.2 := by
  intro c hc hq
  obtain ⟨hok, _, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  unfold Standin.yesW at h
  rw [hok, Bool.true_and, routeB_iff.mpr (ulinkQ_mono hhi hq)] at h
  cases h

theorem noW_some {p : Standin n} {S T : List (Fin n)} {ℓ : Nat} {z : List GEdge}
    (h : p.noW S T ℓ = some z) : (∃ P, (P, z) ∈ p.Γ) ∧ ¬ ULinkQ n ℓ S T z := by
  unfold Standin.noW at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨(edges_family p _).mpr ⟨hc.1, fun e he => he, known_sub_hiN p hc.1⟩,
      routeB_false_iff.mp hc.2⟩
  · cases h

theorem noW_none {p : Standin n} {S T : List (Fin n)} {ℓ : Nat}
    (h : p.noW S T ℓ = none) : ∀ c ∈ p.Γ, ULinkQ n ℓ S T c.2 := by
  intro c hc
  obtain ⟨hok, hkn, _⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  by_contra hq
  have : routeB n p.known S T ℓ = false := routeB_false_iff.mpr fun h => hq (ulinkQ_mono hkn h)
  unfold Standin.noW at h
  rw [hok, this] at h
  cases h

/-- **Two-search characterization of one stand-in (possible yes).** -/
theorem possYes_iff (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ c ∈ p.Γ, ULinkQ n ℓ S T c.2) ↔ p.loOK = true ∧ ULinkQ n ℓ S T p.hiN := by
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨hok, _, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, ulinkQ_mono hhi hq⟩
  · rintro ⟨hok, hq⟩
    obtain ⟨P, hP⟩ := (edges_family p p.hiN).mpr ⟨hok, known_sub_hiN p hok, fun e he => he⟩
    exact ⟨_, hP, hq⟩

/-- **Two-search characterization of one stand-in (possible no).** -/
theorem possNo_iff (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ c ∈ p.Γ, ¬ ULinkQ n ℓ S T c.2) ↔ p.loOK = true ∧ ¬ ULinkQ n ℓ S T p.known := by
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨hok, hkn, _⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, fun h => hq (ulinkQ_mono hkn h)⟩
  · rintro ⟨hok, hq⟩
    obtain ⟨P, hP⟩ := (edges_family p p.known).mpr ⟨hok, fun e he => he, known_sub_hiN p hok⟩
    exact ⟨_, hP, hq⟩

/-! ## Exact answers for finite unions of stand-ins (correlated alternatives) -/

/-- First available witness. -/
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | x :: xs => match f x with
    | some b => some b
    | none => firstSome f xs

theorem firstSome_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {b : β}, firstSome f l = some b → ∃ x ∈ l, f x = some b
  | [], _, h => by cases h
  | x :: xs, b, h => by
    simp only [firstSome] at h
    split at h
    · rename_i b' hb'; simp only [Option.some.injEq] at h; subst h; exact ⟨x, by simp, hb'⟩
    · obtain ⟨y, hy, hfy⟩ := firstSome_some h; exact ⟨y, by simp [hy], hfy⟩

theorem firstSome_none {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, firstSome f l = none → ∀ x ∈ l, f x = none
  | [], _, x, hx => by cases hx
  | x :: xs, h, y, hy => by
    simp only [firstSome] at h
    split at h
    · cases h
    · rename_i hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact firstSome_none h y hy

/-- The family of a union. -/
def ΓU (ps : List (Standin n)) : Set (List (Fin n) × List GEdge) := {c | ∃ p ∈ ps, c ∈ p.Γ}

/-- **Exact answers for a finite union** of stand-ins, with a declared budget on the number of
alternatives (resource refusal is a separate outcome). -/
def askUngated (ps : List (Standin n)) (budget : Nat) (S T : List (Fin n)) (ℓ : Nat) : Outcome :=
  if !ps.all (fun p => p.nameable S T) then
    .unsupported "question names an anonymous hidden slot (no identity across completions)"
  else if !ps.all (fun p => p.endpointsPresent S T) then
    .unsupported "an endpoint's existence is unsettled: the route question's presupposition is \
      not supplied (ask existence first, or use the general core)"
  else if !ps.all (fun p => p.ungated) then
    .unsupported "gated stand-in edges: use the gated interval reduction with the fixed-graph \
      gated pipeline (interval_possYes / interval_possNo)"
  else if budget < ps.length then .refused budget
  else
    match firstSome (fun p => p.yesW S T ℓ) ps, firstSome (fun p => p.noW S T ℓ) ps with
    | none, none => .noAdmissible
    | some _, none => .determined true
    | none, some _ => .determined false
    | some y, some z => .underdetermined y z

/-- The single stand-in procedure (budget 1). -/
def ask (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : Outcome := askUngated [p] 1 S T ℓ

theorem askUngated_cases (ps : List (Standin n)) (budget : Nat) (S T : List (Fin n)) (ℓ : Nat) :
    askUngated ps budget S T ℓ ≠ .inconclusive := by
  unfold askUngated
  split; · simp
  split; · simp
  split; · simp
  split; · simp
  split <;> simp

theorem askUngated_determined {ps : List (Standin n)} {budget : Nat} {S T : List (Fin n)} {ℓ : Nat}
    {b : Bool} (h : askUngated ps budget S T ℓ = .determined b) :
    (ΓU ps).Nonempty ∧ ∀ c ∈ ΓU ps, (ULinkQ n ℓ S T c.2 ↔ b = true) := by
  unfold askUngated at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i y hy hz
    simp only [Outcome.determined.injEq] at h; subst h
    obtain ⟨p, hp, hpy⟩ := firstSome_some hy
    obtain ⟨⟨P, hP⟩, _⟩ := yesW_some hpy
    refine ⟨⟨_, p, hp, hP⟩, ?_⟩
    rintro c ⟨p', hp', hc⟩
    simp only [iff_true]
    exact noW_none (firstSome_none hz p' hp') c hc
  · rename_i z hy hz
    simp only [Outcome.determined.injEq] at h; subst h
    obtain ⟨p, hp, hpz⟩ := firstSome_some hz
    obtain ⟨⟨P, hP⟩, _⟩ := noW_some hpz
    refine ⟨⟨_, p, hp, hP⟩, ?_⟩
    rintro c ⟨p', hp', hc⟩
    simp only [Bool.false_eq_true, iff_false]
    exact yesW_none (firstSome_none hy p' hp') c hc
  · cases h

theorem askUngated_under {ps : List (Standin n)} {budget : Nat} {S T : List (Fin n)} {ℓ : Nat}
    {y z : List GEdge} (h : askUngated ps budget S T ℓ = .underdetermined y z) :
    (∃ P, (P, y) ∈ ΓU ps) ∧ ULinkQ n ℓ S T y ∧ (∃ P, (P, z) ∈ ΓU ps) ∧ ¬ ULinkQ n ℓ S T z := by
  unfold askUngated at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i y' z' hy hz
    simp only [Outcome.underdetermined.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨p, hp, hpy⟩ := firstSome_some hy
    obtain ⟨p', hp', hpz⟩ := firstSome_some hz
    obtain ⟨⟨P, hP⟩, hqy⟩ := yesW_some hpy
    obtain ⟨⟨P', hP'⟩, hqz⟩ := noW_some hpz
    exact ⟨⟨P, p, hp, hP⟩, hqy, ⟨P', p', hp', hP'⟩, hqz⟩

theorem askUngated_noAdmissible {ps : List (Standin n)} {budget : Nat} {S T : List (Fin n)}
    {ℓ : Nat} (h : askUngated ps budget S T ℓ = .noAdmissible) : ΓU ps = ∅ := by
  unfold askUngated at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hy hz
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, hp, hc⟩
    exact (yesW_none (firstSome_none hy p hp) c hc) (noW_none (firstSome_none hz p hp) c hc)
  all_goals cases h

/-- The semantic field of the route question over the union, at the generic level. -/
theorem askUngated_field_determined {ps : List (Standin n)} {budget : Nat} {S T : List (Fin n)}
    {ℓ : Nat} {b : Bool} (h : askUngated ps budget S T ℓ = .determined b) :
    Cascade.Answer.Field.Determined (ΓU ps) (fun c => ULinkQ n ℓ S T c.2) (b = true) := by
  obtain ⟨hne, hall⟩ := askUngated_determined h
  exact ⟨hne, fun c hc => propext (hall c hc)⟩

theorem askUngated_field_under {ps : List (Standin n)} {budget : Nat} {S T : List (Fin n)}
    {ℓ : Nat} {y z : List GEdge} (h : askUngated ps budget S T ℓ = .underdetermined y z) :
    Cascade.Answer.Field.Underdetermined (ΓU ps) (fun c => ULinkQ n ℓ S T c.2) := by
  obtain ⟨⟨P, hP⟩, hy, ⟨P', hP'⟩, hz⟩ := askUngated_under h
  refine ⟨_, hP, _, hP', fun e => ?_⟩
  simp only at e
  exact hz (e ▸ hy)

/-! ## The interval hull of a union: sound, possibly inconclusive -/

/-- Guaranteed edges of the hull: known in every consistent alternative. -/
def hullLo (ps : List (Standin n)) : List GEdge :=
  ((ps.filter (·.loOK)).flatMap (·.known)).filter
    (fun e => (ps.filter (·.loOK)).all (fun p => p.known.contains e))

/-- Possible edges of the hull. -/
def hullHi (ps : List (Standin n)) : List GEdge := (ps.filter (·.loOK)).flatMap (·.hiN)

/-- Ask the hull (an abstraction): only sound determined answers, otherwise `inconclusive`. -/
def askHull (ps : List (Standin n)) (S T : List (Fin n)) (ℓ : Nat) : Outcome :=
  if !ps.all (fun p => p.nameable S T && p.endpointsPresent S T && p.ungated) then
    .unsupported "question outside the route class (anonymous or possibly absent endpoint, or \
      gated edges)"
  else if (ps.filter (·.loOK)).isEmpty then .noAdmissible
  else if !routeB n (hullHi ps) S T ℓ then .determined false
  else if routeB n (hullLo ps) S T ℓ then .determined true
  else .inconclusive

theorem askHull_sound {ps : List (Standin n)} {S T : List (Fin n)} {ℓ : Nat} {b : Bool}
    (h : askHull ps S T ℓ = .determined b) : ∀ c ∈ ΓU ps, (ULinkQ n ℓ S T c.2 ↔ b = true) := by
  rintro c ⟨p, hp, hc⟩
  obtain ⟨hok, hkn, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  have hpf : p ∈ ps.filter (·.loOK) := List.mem_filter.mpr ⟨hp, hok⟩
  unfold askHull at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i _ _ hn
    simp only [Outcome.determined.injEq] at h; subst h
    simp only [Bool.false_eq_true, iff_false]
    intro hq
    have : routeB n (hullHi ps) S T ℓ = true := routeB_iff.mpr <| ulinkQ_mono
      (fun e he => List.mem_flatMap.mpr ⟨p, hpf, hhi e he⟩) hq
    simp [this] at hn
  split at h
  · rename_i _ _ _ hy
    simp only [Outcome.determined.injEq] at h; subst h
    simp only [iff_true]
    refine ulinkQ_mono (fun e he => ?_) (routeB_iff.mp hy)
    simp only [hullLo, List.mem_filter, List.all_eq_true, List.contains_iff_mem] at he
    exact hkn e (by simpa using he.2 p ⟨hp, hok⟩)
  · cases h

/-! ## Question-directed refinement -/

/-- **Relevant unknown edges**: unknown edges lying on some bounded source–target walk of the
upper graph (the combined cone of `hiN`). -/
def relevant (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : List GEdge :=
  (tcone n p.hiN S T ℓ).filter (fun e => !p.known.contains e)

/-- Every bounded walk of a completion avoids each unknown edge outside the cone of `hiN`. -/
theorem irrelevant_avoid {p : Standin n} {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (he : e ∉ tcone n p.hiN S T ℓ) {es : List GEdge} (hhi : ∀ f ∈ es, f ∈ p.hiN) :
    ULinkQ n ℓ S T es ↔ ULinkQ n ℓ S T (es.filter (· ≠ e)) := by
  constructor
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩
    have wt := uwalk_retain (S := S) (T := T) (ℓ := ℓ) w 0 0 ⟨a, ha, UWalk.nil a⟩
      ⟨z, hz, UWalk.nil z⟩ (by omega)
    refine ⟨a, ha, z, hz, k, h1, h2, UWalk.mono (fun f hf => ?_) wt⟩
    have hfes : f ∈ es := tcone_sub S T ℓ es f hf
    have hfhi : f ∈ tcone n p.hiN S T ℓ := tcone_mono S T ℓ hhi f hf
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hfes, fun hfe => he (hfe ▸ hfhi)⟩
  · exact ulinkQ_mono fun f hf => (List.mem_filter.mp hf).1

/-- Supply: an unknown edge is present. -/
def supplyPresent (p : Standin n) (e : GEdge) : Standin n :=
  { p with known := e :: p.known }

/-- Supply: an edge is absent. -/
def supplyAbsent (p : Standin n) (e : GEdge) : Standin n :=
  { p with excluded := e :: p.excluded }

/-- Absent-supply is evidence acceptance: it restricts the family. -/
theorem supplyAbsent_family (p : Standin n) (e : GEdge) :
    (p.supplyAbsent e).Γ = Cascade.Family.restrict p.Γ (fun c => e ∉ c.2) := by
  ext c
  simp only [Standin.Γ, Standin.supplyAbsent, Cascade.Family.restrict, Set.mem_ofPred_eq,
    List.mem_cons, not_or, Standin.upSlots]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, fun f hf => (h5 f hf).2, h6⟩, fun he => (h5 e he).1 rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hne⟩
    exact ⟨h1, h2, h3, h4, fun f hf => ⟨fun hfe => hne (hfe ▸ hf), h5 f hf⟩, h6⟩

/-- Present-supply of a known or possible edge is evidence acceptance. -/
theorem supplyPresent_family (p : Standin n) {e : GEdge} (he : e ∈ p.known ∨ e ∈ p.possible) :
    (p.supplyPresent e).Γ = Cascade.Family.restrict p.Γ (fun c => e ∈ c.2) := by
  ext c
  simp only [Standin.Γ, Standin.supplyPresent, Cascade.Family.restrict, Set.mem_ofPred_eq,
    List.mem_cons, Standin.upSlots]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, h2, fun f hf => h3 f (Or.inr hf), fun f hf => ?_, h5, h6⟩, h3 e (Or.inl rfl)⟩
    rcases h4 f hf with (rfl | h) | h
    · exact he
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hin⟩
    refine ⟨h1, h2, fun f hf => ?_, fun f hf => ?_, h5, h6⟩
    · rcases hf with rfl | hf
      · exact hin
      · exact h3 f hf
    · rcases h4 f hf with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- **Irrelevant supplies are useless**: excluding an unknown edge outside the cone of `hiN`
leaves the answer field of the route question unchanged. -/
theorem irrelevant_supplyAbsent_field (p : Standin n) {S T : List (Fin n)} {ℓ : Nat}
    {e : GEdge} (he : e ∉ tcone n p.hiN S T ℓ) (hk : e ∉ p.known) :
    Cascade.Answer.Field (p.supplyAbsent e).Γ (fun c => ULinkQ n ℓ S T c.2) =
      Cascade.Answer.Field p.Γ (fun c => ULinkQ n ℓ S T c.2) := by
  rw [supplyAbsent_family]
  apply Set.Subset.antisymm (Cascade.Family.restrict_field_sub _ _ _)
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨_, _, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨(c.1, c.2.filter (· ≠ e)), ⟨⟨h1, h2, fun f hf => ?_, fun f hf => h4 f
    (List.mem_filter.mp hf).1, fun f hf => h5 f (List.mem_filter.mp hf).1,
    fun f hf => h6 f (List.mem_filter.mp hf).1⟩, ?_⟩, ?_⟩
  · refine List.mem_filter.mpr ⟨h3 f hf, ?_⟩
    simp only [decide_eq_true_eq]
    rintro rfl
    exact hk hf
  · simp
  · exact propext (irrelevant_avoid he hhi).symm

/-- **Decisive supplies.** If the known edges plus `e` already contain a route, supplying `e`
present gives `yes` in every completion.  (Vacuous if the supplied stand-in is inconsistent;
its nonemptiness is `(p.supplyPresent e).loOK`.  The exact per-direction criterion, with the
converse, is `Cascade.Standin.Refine.present_supply_settles_iff`.) -/
theorem decisive_present (p : Standin n) {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (h : routeB n (e :: p.known) S T ℓ = true) :
    ∀ c ∈ (p.supplyPresent e).Γ, ULinkQ n ℓ S T c.2 := by
  rintro c ⟨_, _, h3, _⟩
  exact ulinkQ_mono h3 (routeB_iff.mp h)

/-- If removing `e` from the upper graph destroys every route, supplying `e` absent gives `no`
in every completion (vacuous if the supplied stand-in is inconsistent; converse in
`Cascade.Standin.Refine.absent_supply_settles_iff`). -/
theorem decisive_absent (p : Standin n) {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (h : routeB n (p.hiN.filter (· ≠ e)) S T ℓ = false) :
    ∀ c ∈ (p.supplyAbsent e).Γ, ¬ ULinkQ n ℓ S T c.2 := by
  intro c hc hq
  rw [supplyAbsent_family] at hc
  obtain ⟨hc, hne⟩ := hc
  obtain ⟨_, _, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
  refine (routeB_false_iff.mp h) (ulinkQ_mono (fun f hf => ?_) hq)
  refine List.mem_filter.mpr ⟨hhi f hf, ?_⟩
  simp only [decide_eq_true_eq]
  rintro rfl; exact hne hf

/-- **Termination of refinement**: once no relevant unknown edge remains, the upper and lower
graphs agree on the question, so the answer is determined (or the family is empty). -/
theorem relevant_nil_determined (p : Standin n) {S T : List (Fin n)} {ℓ : Nat}
    (h : p.relevant S T ℓ = []) :
    routeB n p.hiN S T ℓ = routeB n p.known S T ℓ ∨ p.loOK = false := by
  by_cases hok : p.loOK = true
  · left
    have hcone : ∀ f ∈ tcone n p.hiN S T ℓ, f ∈ p.known := by
      intro f hf
      by_contra hk
      have : f ∈ p.relevant S T ℓ := by
        simp [Standin.relevant, hf, hk]
      rw [h] at this; cases this
    cases hhi : routeB n p.hiN S T ℓ with
    | false =>
      symm; rw [routeB_false_iff]
      exact fun hq => (routeB_false_iff.mp hhi) (ulinkQ_mono (known_sub_hiN p hok) hq)
    | true =>
      symm; rw [routeB_iff]
      obtain ⟨a, ha, z, hz, k, h1, h2, w⟩ := routeB_iff.mp hhi
      exact ⟨a, ha, z, hz, k, h1, h2, UWalk.mono hcone
        (uwalk_retain w 0 0 ⟨a, ha, UWalk.nil a⟩ ⟨z, hz, UWalk.nil z⟩ (by omega))⟩
  · right; simpa using hok

/-! ## Unknown edge number and member number: small witnesses -/

/-- A walk uses at most its length many edges: the walk's own edge list carries it. -/
theorem uwalk_edges {es : List GEdge} :
    ∀ {k : Nat} {a z : Fin n}, UWalk n es k a z →
      ∃ ws : List GEdge, ws.length = k ∧ (∀ e ∈ ws, e ∈ es) ∧ UWalk n ws k a z := by
  intro k a z w
  induction w with
  | nil a => exact ⟨[], rfl, by simp, UWalk.nil a⟩
  | cons e he hs hd _ ih =>
    obtain ⟨ws, hl, hsub, w'⟩ := ih
    refine ⟨e :: ws, by simp [hl], ?_, UWalk.cons e (by simp) hs hd
      (UWalk.mono (fun f hf => by simp [hf]) w')⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact hsub f hf

/-- **Small witness (unknown edge number).** If `yes` is possible for a stand-in, it is
realized by the completion `known ++ ws` with at most `ℓ` further edges (touching at most `ℓ`
destination slots).  Consequently a declared cap on the number of *present unknown edges* that is
at least `ℓ` cannot change the possible answers of a bounded route question (`possible no` is
always realized by `known` itself, with no unknown edge).  For a cap on the number of *members*
the threshold also depends on the hidden members that are already known or forced present; no
member-cap threshold is formalized here. -/
theorem witness_small (p : Standin n) {S T : List (Fin n)} {ℓ : Nat} (hok : p.loOK = true)
    (h : ULinkQ n ℓ S T p.hiN) :
    ∃ ws : List GEdge, ws.length ≤ ℓ ∧ (∀ e ∈ ws, e ∈ p.hiN) ∧
      (∃ P, (P, p.known ++ ws) ∈ p.Γ) ∧ ULinkQ n ℓ S T (p.known ++ ws) ∧
      (ws.map (·.dst)).length ≤ ℓ := by
  obtain ⟨a, ha, z, hz, k, h1, h2, w⟩ := h
  obtain ⟨ws, hl, hsub, w'⟩ := uwalk_edges w
  refine ⟨ws, by omega, hsub, (edges_family p _).mpr ⟨hok, fun e he => by simp [he], ?_⟩,
    ⟨a, ha, z, hz, k, h1, h2, UWalk.mono (fun e he => by simp [he]) w'⟩, by simp; omega⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact known_sub_hiN p hok e he
  · exact hsub e he

/-! ## Composition of independent stand-ins -/

/-- **Gluing edge intervals** (e.g. two concealed assemblies sharing a port): the union of an
interval-1 completion and an interval-2 completion ranges exactly over the interval of the
unions, so the composite edge family is again decided exactly by two searches.  This is a
statement about edge intervals: for stand-ins, each side's exclusions must already be reflected
in its `hiN`, and the two sides must not carry correlations between them (a cross-side
constraint makes the composite a union, not an interval). -/
theorem glue_interval (lo₁ hi₁ lo₂ hi₂ : List GEdge) (h₁ : ∀ e ∈ lo₁, e ∈ hi₁)
    (h₂ : ∀ e ∈ lo₂, e ∈ hi₂) (es : List GEdge) :
    es ∈ IFam (lo₁ ++ lo₂) (hi₁ ++ hi₂) ↔
      ∃ es₁ ∈ IFam lo₁ hi₁, ∃ es₂ ∈ IFam lo₂ hi₂, ∀ e, e ∈ es ↔ e ∈ es₁ ∨ e ∈ es₂ := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨lo₁ ++ es.filter (fun e => hi₁.contains e), ⟨fun e he => by simp [he], ?_⟩,
      lo₂ ++ es.filter (fun e => !hi₁.contains e), ⟨fun e he => by simp [he], ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h₁ e he
      · simpa using (List.mem_filter.mp he).2
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h₂ e he
      · have ⟨hes, hn⟩ := List.mem_filter.mp he
        rcases List.mem_append.mp (hhi e hes) with h | h
        · simp [h] at hn
        · exact h
    · intro e
      constructor
      · intro he
        by_cases hc : hi₁.contains e = true
        · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨he, hc⟩))
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨he, by simpa using hc⟩))
      · rintro (h | h) <;> rcases List.mem_append.mp h with h | h
        · exact hlo e (List.mem_append_left _ h)
        · exact (List.mem_filter.mp h).1
        · exact hlo e (List.mem_append_right _ h)
        · exact (List.mem_filter.mp h).1
  · rintro ⟨es₁, ⟨hl₁, hh₁⟩, es₂, ⟨hl₂, hh₂⟩, hiff⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact (hiff e).2 (Or.inl (hl₁ e he))
      · exact (hiff e).2 (Or.inr (hl₂ e he))
    · rcases (hiff e).1 he with h | h
      · exact List.mem_append_left _ (hh₁ e h)
      · exact List.mem_append_right _ (hh₂ e h)

end Cascade.Standin
