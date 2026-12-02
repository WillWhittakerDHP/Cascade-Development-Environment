import Cascade.Reference
import Cascade.Reference.Locality
import Cascade.Reference.Supplier
import Cascade.Support
import Cascade.Supply
import Cascade.Assembly

/-!
# What must an attribution preserve? (B3-A02, Phase A, downstream of locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**The construction.**  N-r2's reference `World.ref` does two jobs at once.  It says *which
candidate* a description (or the claim carried on it) concerns, and, because admissibility
requires that denotation implies existence, it says that this candidate *exists*.  The
attribution account below separates the two:

* `Case.desig d` — the candidate that slot `d` designates, whether or not it exists;
* `Case.ex k`    — Boolean existence of candidate `k` (unchanged from N-r2);
* `Case.spec k`  — what an intended source (a plan) calls for, read as a separate coordinate;
* N-r2's reference is recovered as designation of an existing candidate (`nativeRef`).

**What is proved.**

1. *Recovery.*  Every N-r2 world admitted by an input is the image of a case, and every native
   possible answer is recovered (`toWorld_ofWorld`, `native_possible_iff`).
2. *Native blindness.*  Cases that differ only in which *absent* candidate a slot designates,
   or in whether a slot designates an absent candidate or nothing, have the same N-r2 world;
   every native formula, report, admissibility condition and answer agrees on them
   (`absent_designation_invisible`).  On an admitted input the designation question
   distinguishes them (`designation_separates`).
3. *The naming trap.*  A description listed without `none` forces its referent to exist; an
   absence constraint on it empties the family (`naming_trap`).
4. *Policy polarity (per-candidate-description rival).*  Encoding existence claims as native
   reports of an auxiliary attribute on a description of each candidate makes a presence claim
   need `strict` and an absence claim need `ifDenotes`; no single source policy gives both
   their accepted effect (`no_single_policy`).  Splitting the source and translating its
   policy restores them (`split_source_faithful`).  This limit belongs to that encoding, not
   to N-r2: the critic's anchor encoding (`CriticProbe.one_policy_both_polarities`) carries
   both polarities under one policy.
5. *Four-way correspondence.*  Read every existence claim against one coordinate, the field of
   the existence question is the set of Boolean values consistent with what was told
   (`flat_field`): Belnap's *told both* is the empty family and *told neither* is the open
   field.  Separating roles, a plan's presence claim and an observer's absence claim give a
   determined discrepancy (`role_separated_discrepancy`).
6. *Withdrawal.*  Two inquiries with the same admitted family withdraw differently
   (`withdraw_discriminates`); no function on admitted families, and none on content-identified
   catalogues, computes source withdrawal (`no_withdraw_on_admitted`,
   `no_withdraw_on_contents`); the source-support summary does (`withdraw_via_support`).
7. *Reference correction.*  Moving an absence claim from one candidate to another reopens the
   first and determines the second (`reference_correction`).  In the native encoding the
   subject of the claim sits both in a candidate list and in a coupling constraint; changing
   only the list leaves a stale constraint that still decides the old candidate
   (`stale_coupling`).  The anchor encoding performs the same correction by one constraint
   edit (`CriticProbe.correction_native`).
8. *Absent bearers.*  On an admitted world an absent bearer carries nothing but its absence:
   its attributes and its organization are invisible to every formula
   (`absent_attribute_invisible`, `absent_organization_invisible`).  Claims about an absent
   candidate must be stored elsewhere: the critic's anchor encoding (`CriticProbe.lean`) stores
   them as attribute flags of an existing anchor bearer.
9. *Simultaneous state.*  Two inquiries form the same joint state family; withdrawing the same
   source leaves one a product and the other a joint (non-rectangular) constraint
   (`withdraw_changes_rectangularity`).
-/

namespace CascadeResearch.Attribution

open Cascade Cascade.Reference Cascade.Answer

/-! ## 1. Designation, existence and native reference -/

/-- A case of the attribution account.  `desig` need not land in existing candidates. -/
structure Case where
  desig : Nat → Option Nat
  ex : Nat → Bool
  spec : Nat → Bool
  val : Nat → Nat → Bool

/-- Native reference: designation of an *existing* candidate. -/
def nativeRef (c : Case) (d : Nat) : Option Nat :=
  match c.desig d with
  | some k => if c.ex k = true then some k else none
  | none => none

/-- The N-r2 world a case presents. -/
def toWorld (c : Case) : World := ⟨nativeRef c, c.ex, c.val⟩

theorem toWorld_denotes_exists (c : Case) (d b : Nat) (h : (toWorld c).ref d = some b) :
    c.ex b = true := by
  simp only [toWorld, nativeRef] at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A case reading an N-r2 world's references as designations. -/
def ofWorld (W : World) : Case := ⟨W.ref, W.ex, fun _ => false, W.val⟩

/-- **Recovery.**  Every admitted N-r2 world is the native world of a case. -/
theorem toWorld_ofWorld {A : Atoms} {I : InputA} {W : World} (h : AdmissibleA A I W) :
    toWorld (ofWorld W) = W := by
  have href : ∀ d, nativeRef (ofWorld W) d = W.ref d := by
    intro d
    simp only [nativeRef, ofWorld]
    cases hd : W.ref d with
    | none => rfl
    | some b =>
      by_cases hn : d < I.nDesc
      · simp [h.exist d b hn hd]
      · have := h.dom d
        simp [InputA.candOf, hn, hd] at this
  have hf : nativeRef (ofWorld W) = W.ref := funext href
  unfold toWorld
  rw [hf]
  cases W; rfl

/-- Native possible answers are exactly the answers of admitted cases' worlds. -/
theorem native_possible_iff (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsA A I q a ↔ ∃ c, AdmissibleA A I (toWorld c) ∧ answerOfA A I q (toWorld c) = a := by
  constructor
  · rintro ⟨W, hW, ha⟩
    exact ⟨ofWorld W, by rw [toWorld_ofWorld hW]; exact hW, by rw [toWorld_ofWorld hW]; exact ha⟩
  · rintro ⟨c, hc, ha⟩
    exact ⟨_, hc, ha⟩

/-- Change what slot `d` designates. -/
def redesignate (c : Case) (d : Nat) (o : Option Nat) : Case :=
  { c with desig := fun d' => if d' = d then o else c.desig d' }

/-- **Native blindness.**  Re-designating a slot among absent candidates, or between an absent
candidate and nothing, leaves the native world unchanged; hence every native formula, report,
admissibility condition and answer. -/
theorem absent_designation_invisible (c : Case) (d : Nat) (o : Option Nat)
    (hold : ∀ k, c.desig d = some k → c.ex k = false)
    (hnew : ∀ k, o = some k → c.ex k = false) :
    toWorld (redesignate c d o) = toWorld c := by
  have : nativeRef (redesignate c d o) = nativeRef c := by
    funext d'
    by_cases h : d' = d
    · subst h
      simp only [nativeRef, redesignate, ite_true]
      cases ho : o with
      | none =>
        cases hc : c.desig d' with
        | none => rfl
        | some k => simp [hold k hc]
      | some k =>
        cases hc : c.desig d' with
        | none => simp [hnew k ho]
        | some k' => simp [hnew k ho, hold k' hc]
    · show (match (if d' = d then o else c.desig d') with
          | some k => if c.ex k = true then some k else none
          | none => none) = nativeRef c d'
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]; rfl
  unfold toWorld
  rw [this]; rfl

/-! ### An admitted input on which designation matters

A site observer reports that there is no valve at site S.  Two planned items, candidates 1 and
2, were each to be installed there; the inquiry has not settled which one the report concerns.
Slot 0 carries the report.  Neither candidate's existence is assumed. -/

/-- Designation candidates of the report slot. -/
def siteCands : List (Option Nat) := [some 1, some 2]

/-- The report: the designated candidate does not exist. -/
def siteAbsent (c : Case) : Prop := ∃ k, c.desig 0 = some k ∧ c.ex k = false

def siteFamily : Set Case := {c | c.desig 0 ∈ siteCands ∧ siteAbsent c}

def bothAbsent (k : Nat) : Case := ⟨fun d => if d = 0 then some k else none, fun _ => false,
  fun _ => true, fun _ _ => false⟩

/-- The question "does the report concern candidate 1?" is open on two admitted cases whose
native worlds coincide. -/
theorem designation_separates :
    bothAbsent 1 ∈ siteFamily ∧ bothAbsent 2 ∈ siteFamily ∧
    toWorld (bothAbsent 1) = toWorld (bothAbsent 2) ∧
    (bothAbsent 1).desig 0 = some 1 ∧ (bothAbsent 2).desig 0 ≠ some 1 := by
  refine ⟨⟨by simp [bothAbsent, siteCands], 1, by simp [bothAbsent]⟩,
    ⟨by simp [bothAbsent, siteCands], 2, by simp [bothAbsent]⟩, ?_, by simp [bothAbsent],
    by simp [bothAbsent]⟩
  have := absent_designation_invisible (bothAbsent 2) 0 (some 1)
    (fun k hk => by simp [bothAbsent]) (fun k _ => by simp [bothAbsent])
  rw [← this]
  congr 1
  simp only [redesignate, bothAbsent, Case.mk.injEq, and_true]
  funext d'
  by_cases h : d' = 0 <;> simp [h]

/-- In the same cases, "is the designated item absent?" and "does the slot designate
anything?" separate as well: designating an absent candidate and designating nothing have one
native world. -/
theorem absence_vs_nondesignation :
    toWorld (redesignate (bothAbsent 1) 0 none) = toWorld (bothAbsent 1) ∧
    siteAbsent (bothAbsent 1) ∧ ¬ siteAbsent (redesignate (bothAbsent 1) 0 none) := by
  refine ⟨absent_designation_invisible _ 0 none (fun k _ => by simp [bothAbsent])
    (fun k h => by cases h), ⟨1, by simp [bothAbsent]⟩, ?_⟩
  rintro ⟨k, hk, -⟩
  simp [redesignate] at hk

/-! ## 2. The naming trap in N-r2 -/

/-- A description listed without `none`, whose only candidate is bearer 1, with the absence of
bearer 1 imposed as a constraint. -/
def trapInput : InputA := ⟨1, [[some 1]], [], [], [.not (.exists_ 1)], []⟩

/-- **Naming acquires existence.**  No interpretation is admissible. -/
theorem naming_trap (A : Atoms) (W : World) : ¬ AdmissibleA A trapInput W := by
  intro h
  have hd : W.ref 0 = some 1 := by
    have := h.dom 0
    simpa [trapInput, InputA.candOf] using this
  have hex := h.exist 0 1 (by decide) hd
  have hc := h.cons (.not (.exists_ 1)) (by simp [trapInput])
  simp [fsemA, hex] at hc

/-- With `none` listed, the same constraint is admissible and forces non-denotation: the absence
claim has become a claim that the description fails. -/
def trapInput' : InputA := ⟨1, [[some 1, none]], [], [], [.not (.exists_ 1)], []⟩

theorem absence_becomes_nondenotation (A : Atoms) (W : World) (h : AdmissibleA A trapInput' W) :
    W.ref 0 = none := by
  have hdom : W.ref 0 = some 1 ∨ W.ref 0 = none := by
    have := h.dom 0
    simpa [trapInput', InputA.candOf] using this
  rcases hdom with hd | hd
  · have hex := h.exist 0 1 (by decide) hd
    have hc := h.cons (.not (.exists_ 1)) (by simp [trapInput'])
    simp [fsemA, hex] at hc
  · exact hd

/-! ## 3. Policy polarity: existence through an auxiliary attribute

A native rival for a *sourced* existence claim uses N-r2's reports.  This section attaches each
claim to a description of its candidate; `CriticProbe.lean` gives a stronger rival that attaches
claims to an existing anchor bearer instead.  Give each
candidate `k ∈ {1, 2}` its own description `k - 1` with candidates `[some k, none]`, an
auxiliary attribute `pres = 7`, and two coupling constraints per description:

* `denotes d → attrIs pres d true` — what the description denotes is present;
* `exists_ k → denotes d`          — if the candidate exists, its description denotes it.

A presence claim is the report `pres = true`; an absence claim is `pres = false`. -/

def pres : Nat := 7

def couple (d k : Nat) : List Fml :=
  [.or (.not (.denotes (.d d))) (.attrIs pres (.d d) true),
   .or (.not (.exists_ k)) (.denotes (.d d))]

/-- The coupled input with reports `rs` and policies `ps`. -/
def coupled (rs : List Report) (ps : List (Nat × Policy)) : InputA :=
  ⟨2, [[some 1, none], [some 2, none]], rs, ps, couple 0 1 ++ couple 1 2, []⟩

/-- What the coupling enforces on description `d` and candidate `k`. -/
structure Coupled (W : World) (d k : Nat) : Prop where
  dom : W.ref d = some k ∨ W.ref d = none
  ex : ∀ b, W.ref d = some b → W.ex b = true
  pres : ∀ b, W.ref d = some b → W.val pres b = true
  den : W.ex k = true → W.ref d ≠ none

theorem coupled_of_admissible {A : Atoms} {rs ps} {W : World} (h : AdmissibleA A (coupled rs ps) W) :
    Coupled W 0 1 ∧ Coupled W 1 2 := by
  have c := h.cons
  have d0 := h.dom 0
  have d1 := h.dom 1
  simp [coupled, InputA.candOf] at d0 d1
  refine ⟨⟨d0, fun b hb => h.exist 0 b (by simp [coupled]) hb, ?_, ?_⟩,
    ⟨d1, fun b hb => h.exist 1 b (by simp [coupled]) hb, ?_, ?_⟩⟩
  · intro b hb
    have := c (.or (.not (.denotes (.d 0))) (.attrIs pres (.d 0) true)) (by simp [coupled, couple])
    simp only [fsemA, Tm.eval, hb] at this
    rcases this with h1 | ⟨b', hb', hv⟩
    · exact absurd (by simp) h1
    · cases hb'; exact hv
  · intro he
    have := c (.or (.not (.exists_ 1)) (.denotes (.d 0))) (by simp [coupled, couple])
    simp only [fsemA, Tm.eval, he] at this
    simpa using this
  · intro b hb
    have := c (.or (.not (.denotes (.d 1))) (.attrIs pres (.d 1) true)) (by simp [coupled, couple])
    simp only [fsemA, Tm.eval, hb] at this
    rcases this with h1 | ⟨b', hb', hv⟩
    · exact absurd (by simp) h1
    · cases hb'; exact hv
  · intro he
    have := c (.or (.not (.exists_ 2)) (.denotes (.d 1))) (by simp [coupled, couple])
    simp only [fsemA, Tm.eval, he] at this
    simpa using this

def presReport (s d : Nat) : Report := ⟨s, d, pres, true⟩
def absReport (s d : Nat) : Report := ⟨s, d, pres, false⟩

/-- A presence claim has its intended effect under `strict`, and none under `ifDenotes`. -/
theorem presence_polarity {W : World} {d k s : Nat} (hc : Coupled W d k) :
    (reportHolds W (presReport s d) .strict ↔ W.ex k = true) ∧
    reportHolds W (presReport s d) .ifDenotes ∧ reportHolds W (presReport s d) .record := by
  refine ⟨⟨?_, ?_⟩, ?_, trivial⟩
  · rintro ⟨b, hb, -⟩
    simp only [presReport] at hb
    rcases hc.dom with h | h <;> rw [h] at hb <;> cases hb
    exact hc.ex k h
  · intro he
    have hne := hc.den he
    rcases hc.dom with h | h
    · exact ⟨k, h, hc.pres k h⟩
    · exact absurd h hne
  · intro b hb
    exact hc.pres b hb

/-- An absence claim has its intended effect under `ifDenotes`, and empties under `strict`. -/
theorem absence_polarity {W : World} {d k s : Nat} (hc : Coupled W d k) :
    (reportHolds W (absReport s d) .ifDenotes ↔ W.ex k = false) ∧
    ¬ reportHolds W (absReport s d) .strict ∧ reportHolds W (absReport s d) .record := by
  refine ⟨⟨?_, ?_⟩, ?_, trivial⟩
  · intro h
    cases he : W.ex k
    · rfl
    · have hne := hc.den he
      rcases hc.dom with hd | hd
      · have := h k hd
        simp [absReport, hc.pres k hd] at this
      · exact absurd hd hne
  · intro he b hb
    simp only [absReport] at hb ⊢
    rcases hc.dom with hd | hd <;> rw [hd] at hb <;> cases hb
    have := hc.ex k hd
    simp [he] at this
  · rintro ⟨b, hb, hv⟩
    have := hc.pres b hb
    simp [absReport, this] at hv

/-- **No single policy.**  An inventory source reporting candidate 1 present and candidate 2
absent: under no source policy do both reports have their accepted effect on every coupled
world. -/
theorem no_single_policy (s : Nat) (p : Policy) :
    ∃ W : World, Coupled W 0 1 ∧ Coupled W 1 2 ∧
      ¬ ((reportHolds W (presReport s 0) p ↔ W.ex 1 = true) ∧
         (reportHolds W (absReport s 1) p ↔ W.ex 2 = false)) := by
  let W : World := ⟨fun _ => none, fun _ => false, fun _ _ => true⟩
  have c0 : Coupled W 0 1 := ⟨Or.inr rfl, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun h => by cases h)⟩
  have c1 : Coupled W 1 2 := ⟨Or.inr rfl, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun h => by cases h)⟩
  refine ⟨W, c0, c1, ?_⟩
  rintro ⟨h1, h2⟩
  cases p with
  | record => exact absurd (h1.1 trivial) (by simp [W])
  | ifDenotes => exact absurd (h1.1 (presence_polarity (s := s) c0).2.1) (by simp [W])
  | strict => exact (absence_polarity (s := s) c1).2.1 (h2.2 rfl)

/-- The attribution account's acceptance policy for existence claims. -/
inductive Accept where
  | record
  | accept
  deriving DecidableEq

/-- Translation of an existence claim's acceptance into a native policy: presence needs
`strict`, absence `ifDenotes`. -/
def τ : Accept → Bool → Policy
  | .record, _ => .record
  | .accept, true => .strict
  | .accept, false => .ifDenotes

/-- The intended effect of an existence claim of value `v` about `k` under acceptance `a`. -/
def intendedEffect (W : World) (k : Nat) (v : Bool) : Accept → Prop
  | .record => True
  | .accept => W.ex k = v

/-- **Splitting the source restores the claims.**  Under the translation `τ`, each half of a
split source has its intended effect on every coupled world, for both acceptances. -/
theorem split_source_faithful {W : World} {d k s : Nat} (hc : Coupled W d k) (a : Accept) (v : Bool) :
    reportHolds W ⟨s, d, pres, v⟩ (τ a v) ↔ intendedEffect W k v a := by
  cases a <;> cases v
  · exact Iff.rfl
  · exact Iff.rfl
  · simpa [τ, intendedEffect, absReport] using (absence_polarity (s := s) hc).1
  · simpa [τ, intendedEffect, presReport] using (presence_polarity (s := s) hc).1


/-! ## 4. Existence attributions with roles: the four-way correspondence -/

/-- Whether a claim reports what was intended (a plan, a requirement) or what was observed. -/
inductive Role where
  | intended
  | observed
  deriving DecidableEq

/-- A source-attributed existence claim on a slot.  `value = false` is an absence claim. -/
structure ExClaim where
  src : Nat
  slot : Nat
  role : Role
  value : Bool
  deriving DecidableEq

/-- The coordinate a claim of a role is read against. -/
def Case.coord (c : Case) : Role → Nat → Bool
  | .observed => c.ex
  | .intended => c.spec

/-- **Role-separated reading.**  The claim concerns the designated candidate, existing or not. -/
def ExClaim.holds (c : Case) (x : ExClaim) : Prop :=
  ∃ k, c.desig x.slot = some k ∧ c.coord x.role k = x.value

/-- **Role-forgetting reading.**  Every existence claim is read against existence. -/
def ExClaim.holdsFlat (c : Case) (x : ExClaim) : Prop :=
  ∃ k, c.desig x.slot = some k ∧ c.ex k = x.value

/-- The family a list of accepted claims admits over a base. -/
def famC (base : Set Case) (hold : Case → ExClaim → Prop) (xs : List ExClaim) : Set Case :=
  {c | c ∈ base ∧ ∀ x ∈ xs, hold c x}

/-- Every slot designates candidate `k`. -/
def fixedDesig (k : Nat) : Set Case := {c | ∀ d, c.desig d = some k}

def uniform (k : Nat) (e s : Bool) : Case := ⟨fun _ => some k, fun _ => e, fun _ => s, fun _ _ => false⟩

/-- **The field of the existence question under the role-forgetting reading** is the set of
Boolean values consistent with every claim. -/
theorem flat_field (k : Nat) (xs : List ExClaim) :
    Field (famC (fixedDesig k) ExClaim.holdsFlat xs) (fun c => c.ex k) =
      {v | ∀ x ∈ xs, x.value = v} := by
  ext v
  constructor
  · rintro ⟨c, ⟨hb, hx⟩, rfl⟩ x hmem
    obtain ⟨k', hk', hv⟩ := hx x hmem
    rw [hb x.slot] at hk'
    cases hk'
    exact hv.symm
  · intro hv
    refine ⟨uniform k v v, ⟨fun _ => rfl, fun x hx => ⟨k, rfl, (hv x hx).symm⟩⟩, rfl⟩

/-- Belnap's four statuses of what was told correspond to the four possible fields, with
*told both* the empty family and *told neither* the open field. -/
theorem belnap_correspondence (k : Nat) (xs : List ExClaim) :
    let F := Field (famC (fixedDesig k) ExClaim.holdsFlat xs) (fun c => c.ex k)
    ((∃ x ∈ xs, x.value = true) → (∃ x ∈ xs, x.value = false) → F = ∅) ∧
    ((∀ x ∈ xs, x.value = true) → (∃ x ∈ xs, x.value = true) → F = {true}) ∧
    ((∀ x ∈ xs, x.value = false) → (∃ x ∈ xs, x.value = false) → F = {false}) ∧
    (xs = [] → F = Set.univ) := by
  intro F
  have hF : F = {v | ∀ x ∈ xs, x.value = v} := flat_field k xs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, ht⟩ ⟨y, hy, hf⟩
    rw [hF]; ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; have := h x hx; have := h y hy; simp_all
  · rintro hall ⟨x, hx, ht⟩
    rw [hF]; ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h x hx, ht]
    · rintro rfl y hy; exact hall y hy
  · rintro hall ⟨x, hx, ht⟩
    rw [hF]; ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h x hx, ht]
    · rintro rfl y hy; exact hall y hy
  · rintro rfl; rw [hF]; ext v; simp

/-- **The role-separated field.**  If the intended claims are jointly satisfiable, the field of
actual existence is the set of values consistent with the observed claims alone. -/
theorem separated_field (k : Nat) (xs : List ExClaim)
    (hcons : ∃ s, ∀ x ∈ xs, x.role = .intended → x.value = s) :
    Field (famC (fixedDesig k) ExClaim.holds xs) (fun c => c.ex k) =
      {v | ∀ x ∈ xs, x.role = .observed → x.value = v} := by
  obtain ⟨s, hs⟩ := hcons
  ext v
  constructor
  · rintro ⟨c, ⟨hb, hx⟩, rfl⟩ x hmem hr
    obtain ⟨k', hk', hv⟩ := hx x hmem
    rw [hb x.slot] at hk'
    cases hk'
    simp [Case.coord, hr] at hv
    exact hv.symm
  · intro hv
    refine ⟨uniform k v s, ⟨fun _ => rfl, fun x hx => ⟨k, rfl, ?_⟩⟩, rfl⟩
    cases hr : x.role
    · simp [Case.coord, uniform, hs x hx hr]
    · simp [Case.coord, uniform, hv x hx hr]

def planned (s : Nat) : ExClaim := ⟨s, 0, .intended, true⟩
def obsAbsent (s : Nat) : ExClaim := ⟨s, 0, .observed, false⟩

/-- **A coherent discrepancy.**  A plan calls for candidate 1 and an observer reports it absent.
Read against one coordinate the family is empty.  Separated by role, actual existence is
determined *no*, what was called for is determined *yes*, and conformance is determined *no*. -/
theorem role_separated_discrepancy :
    famC (fixedDesig 1) ExClaim.holdsFlat [planned 0, obsAbsent 1] = ∅ ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1]) (fun c => c.ex 1) = {false} ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1]) (fun c => c.spec 1) = {true} ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1])
      (fun c => c.spec 1 == c.ex 1) = {false} := by
  have mem : ∀ c ∈ famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1],
      c.ex 1 = false ∧ c.spec 1 = true := by
    rintro c ⟨hb, hx⟩
    obtain ⟨k, hk, hv⟩ := hx (planned 0) (by simp)
    obtain ⟨k', hk', hv'⟩ := hx (obsAbsent 1) (by simp)
    rw [hb] at hk hk'; cases hk; cases hk'
    exact ⟨by simpa [Case.coord, obsAbsent] using hv', by simpa [Case.coord, planned] using hv⟩
  have wit : uniform 1 false true ∈ famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1] :=
    ⟨fun _ => rfl, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨1, rfl, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hb, hx⟩
    obtain ⟨k, hk, hv⟩ := hx (planned 0) (by simp)
    obtain ⟨k', hk', hv'⟩ := hx (obsAbsent 1) (by simp)
    rw [hb] at hk hk'; cases hk; cases hk'
    simp [planned, obsAbsent] at hv hv'
    rw [hv] at hv'; cases hv'
  all_goals
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩; have := mem c hc; simp [this.1, this.2]
    · rintro rfl; exact ⟨_, wit, rfl⟩

/-! ## 5. Withdrawal: what a summary must retain -/

/-- Withdraw every claim of source `s`. -/
def withdraw (s : Nat) (xs : List ExClaim) : List ExClaim := xs.filter (fun x => x.src != s)

def onlyA : List ExClaim := [obsAbsent 0]
def bothAB : List ExClaim := [obsAbsent 0, obsAbsent 1]

theorem famC_onlyA_eq_bothAB :
    famC (fixedDesig 1) ExClaim.holds onlyA = famC (fixedDesig 1) ExClaim.holds bothAB := by
  ext c
  simp only [famC, onlyA, bothAB, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hb, h⟩; exact ⟨hb, h, by simpa [ExClaim.holds, obsAbsent] using h⟩
  · rintro ⟨hb, h, -⟩; exact ⟨hb, h⟩

/-- **The proposed discriminator.**  Source A alone, and sources A and B independently, admit the
same cases.  Withdrawing A reopens the first and leaves the second determined. -/
theorem withdraw_discriminates :
    famC (fixedDesig 1) ExClaim.holds onlyA = famC (fixedDesig 1) ExClaim.holds bothAB ∧
    Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 onlyA)) (fun c => c.ex 1) = Set.univ ∧
    Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 bothAB)) (fun c => c.ex 1) = {false} := by
  refine ⟨famC_onlyA_eq_bothAB, ?_, ?_⟩
  · rw [separated_field 1 _ ⟨true, by decide⟩]
    ext v; simp [withdraw, onlyA, obsAbsent]
  · rw [separated_field 1 _ ⟨true, by decide⟩]
    ext v; simp [withdraw, bothAB, obsAbsent, eq_comm]

theorem withdraw_results_differ :
    famC (fixedDesig 1) ExClaim.holds (withdraw 0 onlyA) ≠
      famC (fixedDesig 1) ExClaim.holds (withdraw 0 bothAB) := by
  intro h
  have h2 := withdraw_discriminates.2
  rw [h, h2.2] at h2
  have : true ∈ ({false} : Set Bool) := h2.1 ▸ Set.mem_univ true
  simp at this

/-- **No function on admitted families computes source withdrawal.** -/
theorem no_withdraw_on_admitted :
    ¬ ∃ F : Set Case → Set Case, ∀ xs, F (famC (fixedDesig 1) ExClaim.holds xs) =
        famC (fixedDesig 1) ExClaim.holds (withdraw 0 xs) := by
  rintro ⟨F, hF⟩
  apply withdraw_results_differ
  rw [← hF, ← hF, famC_onlyA_eq_bothAB]

/-- Claims identified by content: the set of predicates they impose. -/
def contents (xs : List ExClaim) : Set (Case → Prop) := {p | ∃ x ∈ xs, p = fun c => x.holds c}

/-- **No function on content-identified catalogues computes source withdrawal**: A's and B's
claims have one content. -/
theorem no_withdraw_on_contents :
    ¬ ∃ F : Set (Case → Prop) → Set Case, ∀ xs, F (contents xs) =
        famC (fixedDesig 1) ExClaim.holds (withdraw 0 xs) := by
  rintro ⟨F, hF⟩
  apply withdraw_results_differ
  have : contents onlyA = contents bothAB := by
    ext p
    simp only [contents, onlyA, bothAB, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · rw [h]; rfl
  rw [← hF, ← hF, this]

/-- The **source-support summary**: for each content, the sources asserting it. -/
def support (xs : List ExClaim) (p : Case → Prop) : Set Nat :=
  {s | ∃ x ∈ xs, x.src = s ∧ p = fun c => x.holds c}

/-- **Withdrawal descends to the support summary.** -/
theorem withdraw_via_support (base : Set Case) (s : Nat) (xs : List ExClaim) :
    famC base ExClaim.holds (withdraw s xs) =
      {c | c ∈ base ∧ ∀ p : Case → Prop, (∃ s' ∈ support xs p, s' ≠ s) → p c} := by
  ext c
  simp only [famC, withdraw, Set.mem_ofPred_eq, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    rintro p ⟨s', ⟨x, hx, rfl, rfl⟩, hne⟩
    exact h x ⟨hx, by simpa using hne⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun x ⟨hx, hs⟩ => ?_⟩
    exact h (fun c => x.holds c) ⟨x.src, ⟨x, hx, rfl, rfl⟩, by simpa using hs⟩

/-! ## 6. Correction of reference -/

/-- The family when the claim slot may designate any of `dc`. -/
def famD (dc : List (Option Nat)) (xs : List ExClaim) : Set Case :=
  {c | c.desig 0 ∈ dc ∧ ∀ x ∈ xs, x.holds c}

def pt (k : Nat) (e1 e2 : Bool) : Case :=
  ⟨fun _ => some k, fun b => if b = 1 then e1 else if b = 2 then e2 else false,
   fun _ => true, fun _ _ => false⟩

/-- **Correcting reference moves the claim.**  An absence claim first attributed to candidate 1
determines that 1 is absent and leaves 2 open.  Corrected to candidate 2, with the evidence
and the physical situation unchanged, it reopens 1 and determines that 2 is absent. -/
theorem reference_correction :
    Field (famD [some 1] [obsAbsent 0]) (fun c => c.ex 1) = {false} ∧
    Field (famD [some 1] [obsAbsent 0]) (fun c => c.ex 2) = Set.univ ∧
    Field (famD [some 2] [obsAbsent 0]) (fun c => c.ex 1) = Set.univ ∧
    Field (famD [some 2] [obsAbsent 0]) (fun c => c.ex 2) = {false} := by
  have absent : ∀ k c, c ∈ famD [some k] [obsAbsent 0] → c.ex k = false := by
    rintro k c ⟨hd, hx⟩
    obtain ⟨k', hk', hv⟩ := hx (obsAbsent 0) (by simp)
    change c.desig 0 = some k' at hk'
    simp only [List.mem_singleton] at hd
    rw [hd] at hk'; cases hk'
    simpa [Case.coord, obsAbsent] using hv
  have inF : ∀ k e1 e2, (pt k e1 e2).ex k = false → pt k e1 e2 ∈ famD [some k] [obsAbsent 0] :=
    fun k e1 e2 h => ⟨by simp [pt], by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨k, rfl, by simpa [Case.coord, obsAbsent] using h⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact absent 1 c hc
    · rintro rfl; exact ⟨_, inF 1 false false rfl, rfl⟩
  · ext v; simp only [Set.mem_univ, iff_true]
    exact ⟨_, inF 1 false v rfl, by simp [pt]⟩
  · ext v; simp only [Set.mem_univ, iff_true]
    exact ⟨_, inF 2 v false (by simp [pt]), by simp [pt]⟩
  · ext v; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact absent 2 c hc
    · rintro rfl; exact ⟨_, inF 2 false false (by simp [pt]), by simp [pt]⟩

/-- In the native encoding, correcting only the candidate list of the report's description
leaves the coupling constraint naming the old candidate. -/
def staleInput : InputA := ⟨1, [[some 2, none]], [absReport 0 0], [(0, .ifDenotes)], couple 0 1, []⟩

/-- **A stale coupling.**  After the list-only correction every admitted world still makes the
old candidate absent, while the new candidate's existence is left open. -/
theorem stale_coupling (A : Atoms) :
    (∀ W, AdmissibleA A staleInput W → W.ex 1 = false) ∧
    (∃ W, AdmissibleA A staleInput W ∧ W.ex 2 = true) := by
  refine ⟨fun W h => ?_, ?_⟩
  · cases he : W.ex 1
    · rfl
    · exfalso
      have c2 := h.cons (.or (.not (.exists_ 1)) (.denotes (.d 0))) (by simp [staleInput, couple])
      simp only [fsemA, Tm.eval, he] at c2
      have hd : W.ref 0 = some 2 := by
        have := h.dom 0
        simp only [staleInput, InputA.candOf] at this
        simp at this
        rcases this with h' | h'
        · exact h'
        · exact absurd h' (by simpa using c2)
      have c1 := h.cons (.or (.not (.denotes (.d 0))) (.attrIs pres (.d 0) true))
        (by simp [staleInput, couple])
      simp only [fsemA, Tm.eval, hd] at c1
      have hp : W.val pres 2 = true := by
        rcases c1 with c1 | ⟨b, hb, hv⟩
        · exact absurd (by simp) c1
        · cases hb; exact hv
      have hr := h.rep (absReport 0 0) (by simp [staleInput])
      simp only [staleInput, InputA.policyOf, List.find?, absReport] at hr
      have := hr 2 hd
      simp [hp] at this
  · refine ⟨⟨fun _ => none, fun b => b == 2, fun _ _ => true⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro d
      by_cases hd : d < 1 <;> simp [staleInput, InputA.candOf, hd]
    · intro d b _ h; cases h
    · intro c hc
      simp only [staleInput, couple, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [fsemA]
    · intro r hr
      simp only [staleInput, List.mem_singleton] at hr
      subst hr
      simp [staleInput, InputA.policyOf, absReport, reportHolds]

/-! ## 7. Organization: the discriminator generalizes -/

/-- **Intended organization of an absent candidate is invisible to N-r2.**  On an admitted
world, two suppliers that differ only at a non-existent bearer give every formula the same
truth value. -/
theorem absent_organization_invisible {A A' : Atoms} {I : InputA} {W : World}
    (h : AdmissibleA A I W) (b : Nat) (hb : W.ex b = false)
    (hagree : ∀ key b', b' ≠ b → (A.holds key b' ↔ A'.holds key b'))
    (L : List Law) (env : List Nat) (φ : Fml) :
    fsemA A I.nDesc W L env φ ↔ fsemA A' I.nDesc W L env φ := by
  apply fsemA_congr
  intro key _ d b' hd
  apply hagree
  rintro rfl
  by_cases hn : d < I.nDesc
  · have := h.exist d b' hn hd
    rw [hb] at this; cases this
  · have := h.dom d
    simp [InputA.candOf, hn, hd] at this

/-- On an admitted world, no description refers to a non-existent bearer. -/
theorem absent_unreferred {A : Atoms} {I : InputA} {W : World} (h : AdmissibleA A I W)
    (b : Nat) (hb : W.ex b = false) : ∀ d, W.ref d ≠ some b := by
  intro d hd
  by_cases hn : d < I.nDesc
  · have := h.exist d b hn hd
    rw [hb] at this; cases this
  · have := h.dom d
    simp [InputA.candOf, hn, hd] at this

/-- **An absent bearer carries nothing but its absence.**  On an admitted world, changing any
attribute of a non-existent bearer preserves admissibility and every answer (N-r2's
`unreferred_invisibleA`); `absent_organization_invisible` gives the same for the supplier.
Whatever an N-r2 inquiry says about an absent candidate beyond `¬ exists_ b` must therefore be
stored on other bearers or in the constraints. -/
theorem absent_attribute_invisible {A : Atoms} {I : InputA} {W : World} (h : AdmissibleA A I W)
    (q : Question) (a b : Nat) (v : Bool) (hb : W.ex b = false) :
    (AdmissibleA A I (setAttr W a b v) ↔ AdmissibleA A I W) ∧
      answerOfA A I q (setAttr W a b v) = answerOfA A I q W :=
  unreferred_invisibleA A I q W a b v (absent_unreferred h b hb)

/-- An attribution-account organization claim: the designated candidate was intended to reach
whole `Y` within `ℓ` (`intended`) or does reach it (`observed`, presupposing existence). -/
structure OrgCase where
  base : Case
  intended : Atoms
  actual : Atoms

/-- The intended reach of the designated candidate, whether or not it exists. -/
def intendedReach (c : OrgCase) (d Y ℓ : Nat) : Prop :=
  ∃ k, c.base.desig d = some k ∧ c.intended.reaches k Y ℓ

/-- The actual reach presupposes existence.  `none`: the slot designates nothing;
`some none`: it designates an absent candidate, so the question is *inapplicable*. -/
def actualReach (c : OrgCase) (d Y ℓ : Nat) : Option (Option Prop) :=
  match c.base.desig d with
  | some k => some (if c.base.ex k = true then some (c.actual.reaches k Y ℓ) else none)
  | none => none

def noAtoms : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
def reachAll : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩

/-- The planned valve was to reach the header; it is absent.  The intended organization is
determined while the actual-organization question is inapplicable.  Two org-cases differing in
the intended supplier at the absent candidate share their native world and actual supplier. -/
theorem planned_organization :
    let c₁ : OrgCase := ⟨bothAbsent 1, reachAll, noAtoms⟩
    let c₂ : OrgCase := ⟨bothAbsent 1, noAtoms, noAtoms⟩
    intendedReach c₁ 0 5 1 ∧ ¬ intendedReach c₂ 0 5 1 ∧
    actualReach c₁ 0 5 1 = some none ∧ toWorld c₁.base = toWorld c₂.base ∧ c₁.actual = c₂.actual := by
  refine ⟨⟨1, by simp [bothAbsent], trivial⟩, ?_, by simp [actualReach, bothAbsent], rfl, rfl⟩
  rintro ⟨k, -, hk⟩
  exact hk

/-! ## 8. Simultaneous state: withdrawal and joint constraint -/

open Cascade.Assembly in
/-- Sourced constraints on two binary channels. -/
def stateFam (xs : List (Nat × (Bool × Bool → Prop))) : Set (Bool × Bool) :=
  {p | ∀ e ∈ xs, e.2 p}

def countOne (p : Bool × Bool) : Prop := p.1.toNat + p.2.toNat = 1
def ch1On (p : Bool × Bool) : Prop := p.1 = true
def ch2Off (p : Bool × Bool) : Prop := p.2 = false

/-- Inquiry X: source 0 observes that exactly one channel is active, source 1 that channel 1 is
on.  Inquiry Y: source 0 observes channel 2 off, source 1 channel 1 on. -/
def inqX : List (Nat × (Bool × Bool → Prop)) := [(0, countOne), (1, ch1On)]
def inqY : List (Nat × (Bool × Bool → Prop)) := [(0, ch2Off), (1, ch1On)]

def withdrawS (s : Nat) (xs : List (Nat × (Bool × Bool → Prop))) := xs.filter (fun e => e.1 != s)

open Cascade.Assembly in
/-- **The same present configuration, different organization of its constraint.**  Both
inquiries admit only (on, off).  Withdrawing source 1 leaves X with a joint, non-rectangular
constraint on the whole and Y with a product of local constraints. -/
theorem withdraw_changes_rectangularity :
    stateFam inqX = stateFam inqY ∧
    ¬ Rect (stateFam (withdrawS 1 inqX)) ∧ Rect (stateFam (withdrawS 1 inqY)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    cases a <;> cases b <;> simp [stateFam, inqX, inqY, countOne, ch1On, ch2Off]
  · intro h
    have := h (true, false) (by simp [stateFam, withdrawS, inqX, countOne])
      (false, true) (by simp [stateFam, withdrawS, inqX, countOne])
    simp [stateFam, withdrawS, inqX, countOne] at this
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp'
    have hw : withdrawS 1 inqY = [(0, ch2Off)] := rfl
    simp only [stateFam, hw, List.mem_singleton, forall_eq] at hp hp' ⊢
    exact hp'

end CascadeResearch.Attribution
