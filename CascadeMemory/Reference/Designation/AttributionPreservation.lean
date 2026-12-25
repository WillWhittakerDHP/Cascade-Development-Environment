import Cascade.Reference
import Cascade.Reference.Locality
import Cascade.Support
import Cascade.Supply
import Cascade.Assembly
import CascadeMemory.Reference.Identity.BearerAccounts
import CascadeMemory.Reference.Placement.EffectivePlacement

/-!
# Attributions to candidates that need not exist

The native reference `World.ref` says which candidate a description concerns, and on admitted interpretations also
that this candidate exists.  A `Case` separates the two: `desig d` is the candidate that slot `d` designates, existing
or not, `ex k` says whether candidate `k` exists, and `spec k` what a plan calls for.  Native reference is designation
of an existing candidate (`nativeRef`).

* Every admitted world is the world of a case, and the native possible answers are those of the cases
  (`toWorld_ofWorld`, `native_possible_iff`).
* Cases that differ only in which absent candidate a slot designates, or in whether it designates an absent candidate
  or nothing, have the same native world (`absent_designation_invisible`), while designation distinguishes them
  (`designation_separates`, `absence_vs_nondesignation`).
* A description listed without `none` whose only candidate is constrained to be absent admits no world
  (`naming_trap`); with `none` listed it denotes nothing (`absence_becomes_nondenotation`).
* With existence reported as an auxiliary attribute on a description of each candidate, presence has its intended
  effect under `strict` and absence under `ifDenotes` (`presence_polarity`, `absence_polarity`), and no one policy
  serves both (`no_single_policy`).  Policies chosen by the value claimed do (`split_source_faithful`).  With the
  flags of one anchor bearer one policy does (`AnchorBearer.one_policy_both_polarities`).
* Let every slot designate one candidate.  If every existence claim is read against existence, the field of the
  existence question is the set of Boolean values consistent with all claims (`flat_field`); Belnap's four statuses of
  what was told are the four possible fields (`belnap_correspondence`).  If intended claims are read against `spec`
  and are jointly satisfiable, the field is the set of values consistent with the observed claims (`separated_field`),
  so a plan and an observation can disagree consistently (`role_separated_discrepancy`).
* One claim of absence can be accepted from source `0` alone or from source `1` alone: one supporting source each, the
  same contents claimed and the same cases admitted.  Withdrawing source `0` reopens the first and leaves the second
  (`equal_counts_withdraw_differently`).  So withdrawal is no function of the admitted family
  (`no_withdraw_on_admitted`) or of the contents claimed (`no_withdraw_on_contents`); it is a function of the sources
  supporting each content (`withdraw_via_support`).
* Moving an absence claim from candidate 1 to candidate 2 reopens the first and determines the second
  (`reference_correction`).  Changing only the candidate list in the native encoding leaves a coupling constraint that
  still makes candidate 1 absent (`stale_coupling`).
* On an admitted world the organization and the attributes of an absent bearer affect no formula and no answer
  (`absent_organization_invisible`, `absent_attribute_invisible`).
* Two inquiries with one state family can become, on withdrawal of one source, a rectangular and a non-rectangular
  family (`withdraw_changes_rectangularity`).
-/

namespace Cascade.Reference.Designation

open Cascade Cascade.Reference Cascade.Answer

/-! ## 1. Designation, existence and native reference -/

/-- `desig d` is the candidate that slot `d` designates, existing or not, `ex k` says whether candidate `k` exists,
`spec k` whether a plan calls for it, and `val a k` is its attribute `a`. -/
structure Case where
  desig : Nat → Option Nat
  ex : Nat → Bool
  spec : Nat → Bool
  val : Nat → Nat → Bool

/-- Native reference: designation of an *existing* candidate.  For one designation over any type of candidates it is
`Cascade.Reference.Kinds.Existence.innerRef`. -/
def nativeRef (c : Case) (d : Nat) : Option Nat := (c.desig d).filter c.ex

/-- The native world a case presents. -/
def toWorld (c : Case) : World := ⟨nativeRef c, c.ex, c.val⟩

theorem toWorld_denotes_exists (c : Case) (d b : Nat) (h : (toWorld c).ref d = some b) :
    c.ex b = «true» := by
  exact (Option.filter_eq_some_iff.1 h).2

/-- The case that reads a native world's references as designations. -/
def ofWorld (W : World) : Case := ⟨W.ref, W.ex, fun _ => false, W.val⟩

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

theorem absent_designation_invisible (c : Case) (d : Nat) (o : Option Nat)
    (hold : ∀ k, c.desig d = some k → c.ex k = false)
    (hnew : ∀ k, o = some k → c.ex k = false) :
    toWorld (redesignate c d o) = toWorld c := by
  have : nativeRef (redesignate c d o) = nativeRef c := by
    funext d'
    by_cases h : d' = d
    · subst h
      have hn : ∀ x : Option Nat, (∀ k, x = some k → c.ex k = false) → x.filter c.ex = none := fun x hx => by
        cases x <;> simp_all [Option.filter]
      simp only [nativeRef, redesignate, ite_true]
      rw [hn _ hold, hn _ hnew]
    · simp [nativeRef, redesignate, h]
  unfold toWorld
  rw [this]; rfl

/-!
### An input on which designation matters

Slot 0 carries a report that its candidate does not exist.  The slot may designate candidate 1 or 2, and neither is
assumed to exist.
-/

/-- Designation candidates of the report slot. -/
def siteCands : List (Option Nat) := [some 1, some 2]

/-- The report: the designated candidate does not exist. -/
def siteAbsent (c : Case) : Prop := ∃ k, c.desig 0 = some k ∧ c.ex k = false

def siteFamily : Set Case := {c | c.desig 0 ∈ siteCands ∧ siteAbsent c}

def bothAbsent (k : Nat) : Case := ⟨fun d => if d = 0 then some k else none, fun _ => false,
  fun _ => true, fun _ _ => false⟩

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

theorem absence_vs_nondesignation :
    toWorld (redesignate (bothAbsent 1) 0 none) = toWorld (bothAbsent 1) ∧
    siteAbsent (bothAbsent 1) ∧ ¬ siteAbsent (redesignate (bothAbsent 1) 0 none) := by
  refine ⟨absent_designation_invisible _ 0 none (fun k _ => by simp [bothAbsent])
    (fun k h => by cases h), ⟨1, by simp [bothAbsent]⟩, ?_⟩
  rintro ⟨k, hk, -⟩
  simp [redesignate] at hk

/-! ## 2. The naming trap -/

/-- A description listed without `none`, whose only candidate is bearer 1, with the absence of
bearer 1 imposed as a constraint. -/
def trapInput : InputA := ⟨1, [[some 1]], [], [], [.not (.exists_ 1)], []⟩

theorem naming_trap (A : Atoms) (W : World) : ¬ AdmissibleA A trapInput W := by
  intro h
  have hd : W.ref 0 = some 1 := by
    have := h.dom 0
    simpa [trapInput, InputA.candOf] using this
  have hex := h.exist 0 1 (by decide) hd
  have hc := h.cons (.not (.exists_ 1)) (by simp [trapInput])
  simp [fsemA, hex] at hc

/-- `trapInput` with `none` listed. -/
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

/-!
## 3. Existence through an auxiliary attribute

Each candidate `k ∈ {1, 2}` has its own description `k - 1` with candidates `[some k, none]`, an auxiliary attribute
`pres`, and two coupling constraints:

* `denotes d → attrIs pres d true`: what the description denotes is present;
* `exists_ k → denotes d`: if the candidate exists, its description denotes it.

A presence claim is the report `pres = true`; an absence claim is `pres = false`.
-/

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

/-- Whether an existence claim is accepted or only recorded. -/
inductive Accept where
  | record
  | accept
  deriving DecidableEq

/-- The native policy for an existence claim: presence accepted is `strict`, absence accepted is `ifDenotes`. -/
def τ : Accept → Bool → Policy
  | .record, _ => .record
  | .accept, true => .strict
  | .accept, false => .ifDenotes

/-- The intended effect of an existence claim of value `v` about `k` under acceptance `a`. -/
def intendedEffect (W : World) (k : Nat) (v : Bool) : Accept → Prop
  | .record => True
  | .accept => W.ex k = v

theorem split_source_faithful {W : World} {d k s : Nat} (hc : Coupled W d k) (a : Accept) (v : Bool) :
    reportHolds W ⟨s, d, pres, v⟩ (τ a v) ↔ intendedEffect W k v a := by
  cases a <;> cases v
  · exact Iff.rfl
  · exact Iff.rfl
  · simpa [τ, intendedEffect, absReport] using (absence_polarity (s := s) hc).1
  · simpa [τ, intendedEffect, presReport] using (presence_polarity (s := s) hc).1


/-! ## 4. Existence attributions with roles -/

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

/-- The claim read against the coordinate of its role.  It concerns the designated candidate, existing or not. -/
def ExClaim.holds (c : Case) (x : ExClaim) : Prop :=
  ∃ k, c.desig x.slot = some k ∧ c.coord x.role k = x.value

/-- The claim read against existence, whatever its role. -/
def ExClaim.holdsFlat (c : Case) (x : ExClaim) : Prop :=
  ∃ k, c.desig x.slot = some k ∧ c.ex k = x.value

/-- The family a list of accepted claims admits over a base. -/
def famC (base : Set Case) (hold : Case → ExClaim → Prop) (xs : List ExClaim) : Set Case :=
  {c | c ∈ base ∧ ∀ x ∈ xs, hold c x}

/-- Every slot designates candidate `k`. -/
def fixedDesig (k : Nat) : Set Case := {c | ∀ d, c.desig d = some k}

def uniform (k : Nat) (e s : Bool) : Case := ⟨fun _ => some k, fun _ => e, fun _ => s, fun _ _ => false⟩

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

theorem role_separated_discrepancy :
    famC (fixedDesig 1) ExClaim.holdsFlat [planned 0, obsAbsent 1] = ∅ ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1]) (fun c => c.ex 1) = {false} ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1]) (fun c => c.spec 1) = {true} ∧
    Field (famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1])
      (fun c => c.spec 1 == c.ex 1) = {false} := by
  have mem : ∀ c ∈ famC (fixedDesig 1) ExClaim.holds [planned 0, obsAbsent 1],
      c.ex 1 = false ∧ c.spec 1 = «true» := by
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

/-! ## 5. Withdrawal -/

/-- Withdraw every claim of source `s`. -/
def withdraw (s : Nat) (xs : List ExClaim) : List ExClaim := xs.filter (fun x => x.src != s)

/-- Claims identified by content: the set of predicates they impose. -/
def contents (xs : List ExClaim) : Set (Case → Prop) := {p | ∃ x ∈ xs, p = fun c => x.holds c}

theorem equal_counts_withdraw_differently :
    ([obsAbsent 0].map ExClaim.src).dedup.length = 1 ∧ ([obsAbsent 1].map ExClaim.src).dedup.length = 1 ∧
      contents [obsAbsent 0] = contents [obsAbsent 1] ∧
      famC (fixedDesig 1) ExClaim.holds [obsAbsent 0] = famC (fixedDesig 1) ExClaim.holds [obsAbsent 1] ∧
      Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 [obsAbsent 0])) (fun c => c.ex 1) = Set.univ ∧
      Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 [obsAbsent 1])) (fun c => c.ex 1) = {false} := by
  refine ⟨rfl, rfl, by simp [contents, obsAbsent, ExClaim.holds, Case.coord],
    by simp [famC, obsAbsent, ExClaim.holds, Case.coord], ?_, ?_⟩ <;>
    rw [separated_field 1 _ ⟨true, by decide⟩] <;> ext v <;> simp [withdraw, obsAbsent, eq_comm]

theorem no_withdraw_on_admitted :
    ¬ ∃ F : Set Case → Set Case, ∀ xs, F (famC (fixedDesig 1) ExClaim.holds xs) =
        famC (fixedDesig 1) ExClaim.holds (withdraw 0 xs) := by
  rintro ⟨F, hF⟩
  obtain ⟨-, -, -, h, h1, h2⟩ := equal_counts_withdraw_differently
  rw [← hF, h, hF, h2] at h1
  simpa using h1.ge (Set.mem_univ true)

theorem no_withdraw_on_contents :
    ¬ ∃ F : Set (Case → Prop) → Set Case, ∀ xs, F (contents xs) =
        famC (fixedDesig 1) ExClaim.holds (withdraw 0 xs) := by
  rintro ⟨F, hF⟩
  obtain ⟨-, -, h, -, h1, h2⟩ := equal_counts_withdraw_differently
  rw [← hF, h, hF, h2] at h1
  simpa using h1.ge (Set.mem_univ true)

/-- For each content, the sources asserting it. -/
def support (xs : List ExClaim) (p : Case → Prop) : Set Nat :=
  {s | ∃ x ∈ xs, x.src = s ∧ p = fun c => x.holds c}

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

theorem reference_correction :
    Field (famD [some 1] [obsAbsent 0]) (fun c => c.ex 1) = {false} ∧
    Field (famD [some 1] [obsAbsent 0]) (fun c => c.ex 2) = Set.univ ∧
    Field (famD [some 2] [obsAbsent 0]) (fun c => c.ex 1) = Set.univ ∧
    Field (famD [some 2] [obsAbsent 0]) (fun c => c.ex 2) = {false} := by
  have absent : ∀ k c, c ∈ famD [some k] [obsAbsent 0] → c.ex k = «false» := by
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

/-- The report's description lists candidate 2, while the coupling constraints name candidate 1. -/
def staleInput : InputA := ⟨1, [[some 2, none]], [absReport 0 0], [(0, .ifDenotes)], couple 0 1, []⟩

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
      have hp : W.val pres 2 = «true» := by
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

/-! ## 7. The organization of an absent candidate -/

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

theorem absent_attribute_invisible {A : Atoms} {I : InputA} {W : World} (h : AdmissibleA A I W)
    (q : Question) (a b : Nat) (v : Bool) (hb : W.ex b = false) :
    (AdmissibleA A I (setAttr W a b v) ↔ AdmissibleA A I W) ∧
      answerOfA A I q (setAttr W a b v) = answerOfA A I q W :=
  unreferred_invisibleA A I q W a b v fun d hd => by
    simp [Placement.EffectivePlacement.ref_ex h.dom h.exist hd] at hb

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

end Cascade.Reference.Designation
