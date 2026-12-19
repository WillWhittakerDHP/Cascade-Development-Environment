import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Attribution
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card

/-!
# Book I · Presentations of information, revision, and finite support (1March06, Inquiry A)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. Imports `Records`
and `Attribution`; neither is modified.

## Question

Book I r6 knows how a qualification narrows a family at fixed meaning (`Records.qualify`). What
does it mean for one *presentation* of information to refine another, which operations on a
presentation are refinements, which reopen possibilities, and when is an answer settled in the
limit of accumulating records already settled at a finite stage?

## Account

* **Presentation versus meaning.** A presentation is a beginning family together with a *set of
  record tokens* (`Pres`). Its meaning is given separately by an interpretation
  `interp : R → Qualification σ` (each token's warranted qualification). The semantic family is
  `Pres.sem interp P`. The information order `P ≼ Q` is defined on presentations alone: same
  beginning family, `P.recs ⊆ Q.recs`. It is *not* defined by semantic inclusion.
* **Order versus semantics.** `≼` implies semantic refinement (`sem_le_of_le`), the converse fails:
  two presentations can carry the same meaning with incomparable record sets
  (`equivalent_not_comparable`). So the order does not already assume the intended semantic
  refinement; semantic equivalence (`SemEquiv`) is a separate relation.
* **Combination and consistency.** Two refinements always have a syntactic join (`Pres.join`), whose
  meaning is the intersection (`sem_join`). Whether that join is *consistent* (inhabited) is a
  separate check (`Consistent`): two individually consistent refinements can be jointly inconsistent
  (`incompatible_refinements`). Settled answers of either refinement survive a consistent join
  (`entailed_survives_consistent_join`).
* **Four operations, four survival rules.**
  1. *Adding a record at fixed meaning* (`addRec`) is restriction; entailed and excluded verdicts
     survive whenever the result is inhabited (`add_preserves_entailed`).
  2. *Withdrawing a record* (`withdraw`) is reopening, generally not refinement: a settled answer can
     become mixed (`withdraw_reopens`). It survives when the withdrawn token is semantically
     redundant (`withdraw_redundant_preserves`).
  3. *Correcting an interpretation* (`reinterpret`) changes meaning at fixed presentation; it is
     neither a restriction nor a reopening in general (`reinterpret_nonmonotone`). An answer
     survives when the corrected family is inhabited and contained in the old family
     (`reinterpret_preserves_of_le`).
  4. *Expanding a candidate register* changes the account type and needs a correspondence; it is
     treated in `Register` (Inquiry C). Here: a change of account type along an embedding `ι` keeps
     an answer under a closed-world premise that every new compatible account is an old one
     (sufficient, not necessary: `expansion_preserves_of_closed`), and can fail without it
     (`expansion_reopens`). An answer can also survive when the premise fails, if every new compatible
     account outside the image answers the transported query as the old family does; that
     query-relative condition is not stated as a theorem here.
* **Joint control.** A record can change the joint candidate pairs and settle sameness of bearer
  while both marginal candidate sets stay the same: r6 `Attribution.restrict_full_to_diagonal`,
  restated here as an addition of one token (`joint_control_by_record`).
* **Finite support.** A decreasing chain of families `F n` has limit `chainLimit F` (accounts in
  every stage). The adverse control `adverse_limit`: every finite stage keeps a yes-account and a
  no-account, every no-account is eventually removed, and only the limit entails yes. Two
  sufficient conditions are proved for an entailed limit answer to be entailed at a finite stage:
  a *finite rival set* (the no-accounts of the first stage form a finite set,
  `finite_stage_of_finite_rivals`), and its special case a *finite account space*
  (`finite_stage_of_finite`). The theorem uses exactly the finite rival set. A chain that
  *stabilizes* (a descending-chain condition met by this chain) is a separate sufficient condition
  (`finite_stage_of_stabilizes`); it is not a special case of the finite-rival condition, since a
  chain can stabilize while its first stage has infinitely many rivals. (Correction after review
  finding R-F7a.)
* **Scott comparison (stated, not imported).** Order: presentations under record inclusion (an
  information system's consistent sets, ordered by inclusion), equivalently families under reverse
  inclusion. Directed family: an increasing chain of record sets. Observable: "φ is entailed".
  Preservation property: Scott-openness, i.e. if the observable holds at the directed supremum it
  holds at some member. `adverse_limit` shows that entailment is *not* Scott-open in general;
  `finite_stage_of_finite_rivals` shows it is Scott-open relative to a query whose rival set is
  finite (a compact witness for the answer). Scott's information systems obtain compactness by
  making every entailment finitary; the property used here is the query-relative analogue.

No axiom, `sorry` or placeholder is used.
-/

universe u v w

namespace CascadeGen9.BookI.Revision

open Cascade.QuestionStatus CascadeGen9.BookI.Records

variable {σ : Type u} {R : Type v}

/-! ## §1 Presentations, meaning and the information order -/

/-- A presentation: a beginning family (fixed meaning and register) and a set of record tokens. -/
structure Pres (R : Type v) (σ : Type u) where
  base : σ → Prop
  recs : Set R

/-- The semantic family of a presentation under an interpretation of its tokens. -/
def Pres.sem (interp : R → Qualification σ) (P : Pres R σ) : σ → Prop :=
  fun s => P.base s ∧ ∀ r ∈ P.recs, interp r s

/-- The information order on presentations: same beginning family, more record tokens. -/
def PLe (P Q : Pres R σ) : Prop := P.base = Q.base ∧ P.recs ⊆ Q.recs

/-- Semantic equivalence: same meaning. -/
def SemEquiv (interp : R → Qualification σ) (P Q : Pres R σ) : Prop :=
  P.sem interp = Q.sem interp

theorem PLe.refl (P : Pres R σ) : PLe P P := ⟨rfl, subset_rfl⟩

theorem PLe.trans {P Q T : Pres R σ} (h₁ : PLe P Q) (h₂ : PLe Q T) : PLe P T :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- **The order implies semantic refinement.** -/
theorem sem_le_of_le (interp : R → Qualification σ) {P Q : Pres R σ} (h : PLe P Q) :
    Q.sem interp ≤ P.sem interp := by
  intro s ⟨hb, hr⟩
  exact ⟨h.1 ▸ hb, fun r hr' => hr r (h.2 hr')⟩

/-- **The converse fails: equivalent presentations need not be comparable.** Two tokens with the
same interpretation, held separately, give the same meaning with incomparable record sets. -/
theorem equivalent_not_comparable :
    let interp : Bool → Qualification Bool := fun _ s => s = true
    let P : Pres Bool Bool := ⟨fun _ => True, {false}⟩
    let Q : Pres Bool Bool := ⟨fun _ => True, {true}⟩
    SemEquiv interp P Q ∧ ¬ PLe P Q ∧ ¬ PLe Q P := by
  intro interp P Q
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · funext s; simp [Pres.sem, P, Q, interp]
  · have := h.2 (show false ∈ P.recs from rfl); simp [Q] at this
  · have := h.2 (show true ∈ Q.recs from rfl); simp [P] at this

/-! ## §2 Combination and consistency -/

/-- The syntactic join of two presentations on the same beginning family. -/
def Pres.join (P Q : Pres R σ) : Pres R σ := ⟨P.base, P.recs ∪ Q.recs⟩

/-- A presentation is consistent when its meaning is inhabited. -/
def Consistent (interp : R → Qualification σ) (P : Pres R σ) : Prop := ∃ s, P.sem interp s

theorem sem_join (interp : R → Qualification σ) {P Q : Pres R σ} (hb : P.base = Q.base) :
    (P.join Q).sem interp = fun s => P.sem interp s ∧ Q.sem interp s := by
  funext s
  apply propext
  simp only [Pres.sem, Pres.join, Set.mem_union]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, fun r hr => h r (Or.inl hr)⟩, ⟨hb ▸ h0, fun r hr => h r (Or.inr hr)⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨-, h2⟩⟩
    exact ⟨h0, fun r hr => hr.elim (h1 r) (h2 r)⟩

theorem le_join_left (P Q : Pres R σ) : PLe P (P.join Q) := ⟨rfl, Set.subset_union_left⟩

theorem le_join_right {P Q : Pres R σ} (hb : P.base = Q.base) : PLe Q (P.join Q) :=
  ⟨hb.symm, Set.subset_union_right⟩

/-- **Incompatible refinements.** Each refinement is consistent; their join is not. -/
theorem incompatible_refinements :
    let interp : Bool → Qualification Bool := fun r s => s = r
    let P : Pres Bool Bool := ⟨fun _ => True, ∅⟩
    let Q₁ : Pres Bool Bool := ⟨fun _ => True, {true}⟩
    let Q₂ : Pres Bool Bool := ⟨fun _ => True, {false}⟩
    PLe P Q₁ ∧ PLe P Q₂ ∧ Consistent interp Q₁ ∧ Consistent interp Q₂ ∧
      ¬ Consistent interp (Q₁.join Q₂) := by
  intro interp P Q₁ Q₂
  refine ⟨⟨rfl, Set.empty_subset _⟩, ⟨rfl, Set.empty_subset _⟩, ⟨true, trivial, ?_⟩,
    ⟨false, trivial, ?_⟩, ?_⟩
  · intro r hr; simp only [Q₁, Set.mem_singleton_iff] at hr; subst hr; rfl
  · intro r hr; simp only [Q₂, Set.mem_singleton_iff] at hr; subst hr; rfl
  · rintro ⟨s, -, h⟩
    have h1 := h true (Or.inl rfl)
    have h2 := h false (Or.inr rfl)
    simp only [interp] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)

/-- **Settled answers survive a consistent join.** -/
theorem entailed_survives_consistent_join (interp : R → Qualification σ) {P Q : Pres R σ}
    {φ : σ → Prop} (hb : P.base = Q.base) (hP : Entailed (P.sem interp) φ)
    (hc : Consistent interp (P.join Q)) : Entailed ((P.join Q).sem interp) φ :=
  ⟨hc, fun s hs => hP.2 s (sem_le_of_le interp (le_join_left P Q) s hs)⟩

/-- **A consistent combination can settle what neither refinement settles.** -/
theorem consistent_join_settles :
    let interp : Bool → Qualification (Bool × Bool) := fun r s => if r then s.1 = true else s.2 = true
    let Q₁ : Pres Bool (Bool × Bool) := ⟨fun _ => True, {true}⟩
    let Q₂ : Pres Bool (Bool × Bool) := ⟨fun _ => True, {false}⟩
    let φ : Bool × Bool → Prop := fun s => s.1 = true ∧ s.2 = true
    MixedAnswers (Q₁.sem interp) φ ∧ MixedAnswers (Q₂.sem interp) φ ∧
      Entailed ((Q₁.join Q₂).sem interp) φ := by
  intro interp Q₁ Q₂ φ
  have k1 : ∀ s, Q₁.sem interp s ↔ s.1 = true := fun s => by
    simp [Pres.sem, Q₁, interp]
  have k2 : ∀ s, Q₂.sem interp s ↔ s.2 = true := fun s => by
    simp [Pres.sem, Q₂, interp]
  have kj : ∀ s, (Q₁.join Q₂).sem interp s ↔ s.1 = true ∧ s.2 = true := fun s => by
    rw [congrFun (sem_join interp (P := Q₁) (Q := Q₂) rfl) s]; exact and_congr (k1 s) (k2 s)
  refine ⟨⟨⟨(true, true), (k1 _).2 rfl, rfl, rfl⟩, ⟨(true, false), (k1 _).2 rfl, by simp [φ]⟩⟩,
    ⟨⟨(true, true), (k2 _).2 rfl, rfl, rfl⟩, ⟨(false, true), (k2 _).2 rfl, by simp [φ]⟩⟩,
    ⟨⟨(true, true), (kj _).2 ⟨rfl, rfl⟩⟩, fun s hs => (kj s).1 hs⟩⟩

/-! ## §3 Four operations and their survival rules -/

/-- Adding a record token. -/
def addRec (P : Pres R σ) (r : R) : Pres R σ := ⟨P.base, insert r P.recs⟩

/-- Withdrawing a record token. -/
def withdraw (P : Pres R σ) (r : R) : Pres R σ := ⟨P.base, P.recs \ {r}⟩

theorem le_addRec (P : Pres R σ) (r : R) : PLe P (addRec P r) := ⟨rfl, Set.subset_insert _ _⟩

theorem withdraw_le (P : Pres R σ) (r : R) : PLe (withdraw P r) P := ⟨rfl, Set.sdiff_subset⟩

/-- **(1) Adding a record is restriction:** entailed answers survive when the result is inhabited. -/
theorem add_preserves_entailed (interp : R → Qualification σ) {P : Pres R σ} {r : R}
    {φ : σ → Prop} (h : Entailed (P.sem interp) φ) (hc : Consistent interp (addRec P r)) :
    Entailed ((addRec P r).sem interp) φ :=
  ⟨hc, fun s hs => h.2 s (sem_le_of_le interp (le_addRec P r) s hs)⟩

theorem add_preserves_excluded (interp : R → Qualification σ) {P : Pres R σ} {r : R}
    {φ : σ → Prop} (h : Excluded (P.sem interp) φ) (hc : Consistent interp (addRec P r)) :
    Excluded ((addRec P r).sem interp) φ :=
  ⟨hc, fun s hs => h.2 s (sem_le_of_le interp (le_addRec P r) s hs)⟩

/-- **(2) Withdrawing a record reopens.** A token's removal turns an entailed answer into mixed
answers. -/
theorem withdraw_reopens :
    let interp : Unit → Qualification Bool := fun _ s => s = true
    let P : Pres Unit Bool := ⟨fun _ => True, {()}⟩
    Entailed (P.sem interp) (fun s => s = true) ∧
      MixedAnswers ((withdraw P ()).sem interp) (fun s => s = true) := by
  intro interp P
  refine ⟨⟨⟨true, trivial, fun _ _ => rfl⟩, fun s hs => hs.2 () rfl⟩,
    ⟨true, ⟨trivial, ?_⟩, rfl⟩, ⟨false, ⟨trivial, ?_⟩, by simp⟩⟩
  · intro r hr; simp [withdraw, P] at hr
  · intro r hr; simp [withdraw, P] at hr

/-- **(2′) Withdrawal of a redundant token preserves every answer.** -/
theorem withdraw_redundant_preserves (interp : R → Qualification σ) {P : Pres R σ} {r : R}
    (hred : ∀ s, (withdraw P r).sem interp s → interp r s) :
    (withdraw P r).sem interp = P.sem interp := by
  funext s
  apply propext
  constructor
  · intro hs
    refine ⟨hs.1, fun r' hr' => ?_⟩
    by_cases he : r' = r
    · subst he; exact hred s hs
    · exact hs.2 r' ⟨hr', he⟩
  · exact fun hs => sem_le_of_le interp (withdraw_le P r) s hs

/-- **(3) Correcting an interpretation is non-monotone.** At a fixed presentation, a corrected
reading can both add and remove accounts. -/
theorem reinterpret_nonmonotone :
    let P : Pres Unit (Fin 3) := ⟨fun _ => True, {()}⟩
    let old : Unit → Qualification (Fin 3) := fun _ s => s ≠ 2
    let new : Unit → Qualification (Fin 3) := fun _ s => s ≠ 0
    ¬ (P.sem new ≤ P.sem old) ∧ ¬ (P.sem old ≤ P.sem new) := by
  intro P old new
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 2 ⟨trivial, fun _ _ => by decide⟩).2 () rfl; exact this rfl
  · have := (h 0 ⟨trivial, fun _ _ => by decide⟩).2 () rfl; exact this rfl

/-- A correction of the interpretation can turn an entailed answer into an excluded one: settled
answers are not preserved by reinterpretation in general. (Only this entailed-to-excluded change is
proved here.) -/
theorem reinterpret_changes_settled :
    let P : Pres Unit (Fin 3) := ⟨fun _ => True, {()}⟩
    let old : Unit → Qualification (Fin 3) := fun _ s => s = 0
    let new : Unit → Qualification (Fin 3) := fun _ s => s = 2
    Entailed (P.sem old) (fun s => s = 0) ∧ Excluded (P.sem new) (fun s => s = 0) := by
  intro P old new
  exact ⟨⟨⟨0, trivial, fun _ _ => rfl⟩, fun s hs => hs.2 () rfl⟩,
    ⟨⟨2, trivial, fun _ _ => rfl⟩, fun s hs h => by have := hs.2 () rfl; rw [h] at this; exact absurd this (by decide)⟩⟩

/-- **(3′) A correction preserves a settled answer when its family is inhabited and inside the old
family.** -/
theorem reinterpret_preserves_of_le {P : Pres R σ} {old new : R → Qualification σ} {φ : σ → Prop}
    (hle : P.sem new ≤ P.sem old) (hc : Consistent new P) (h : Entailed (P.sem old) φ) :
    Entailed (P.sem new) φ :=
  ⟨hc, fun s hs => h.2 s (hle s hs)⟩

/-! ### (4) Change of account type along an embedding -/

/-- **Expansion reopens without a closed-world premise.** The old accounts embed as `some`, the new
type adds an account `none`. The transported query is entailed on the old family and mixed on the
expanded family. -/
theorem expansion_reopens :
    let F : Unit → Prop := fun _ => True
    let F' : Option Unit → Prop := fun _ => True
    let φ' : Option Unit → Prop := fun x => x.isSome
    Entailed F (fun u => φ' (some u)) ∧ MixedAnswers F' φ' := by
  intro F F' φ'
  exact ⟨⟨⟨(), trivial⟩, fun _ _ => rfl⟩, ⟨some (), trivial, rfl⟩, ⟨none, trivial, by simp [φ']⟩⟩

/-- **Expansion preserves an answer under a closed-world premise:** every compatible new account is
the image of a compatible old account. -/
theorem expansion_preserves_of_closed {σ' : Type w} (ι : σ → σ') {F : σ → Prop} {F' : σ' → Prop}
    {φ' : σ' → Prop} (hclosed : ∀ t, F' t → ∃ s, F s ∧ ι s = t) (hne : ∃ t, F' t)
    (h : Entailed F (fun s => φ' (ι s))) : Entailed F' φ' := by
  refine ⟨hne, fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hclosed t ht
  exact h.2 s hs

/-! ## §4 Joint control: a record settles sameness, marginals unchanged -/

open CascadeGen9.BookI.Attribution in
/-- **A record changes the joint candidate pairs and settles sameness of bearer while both marginal
candidate sets stay the same.** The presentation holds the beginning family `Full` and gains one
token whose interpretation is "the two occurrences have the same bearer". This is r6
`restrict_full_to_diagonal`, re-read as the addition of a record token. -/
theorem joint_control_by_record :
    let interp : Unit → Qualification (Possibility S0) := fun _ ω => SameBearer false true ω
    let P : Pres Unit (Possibility S0) := ⟨Full, ∅⟩
    let P' := addRec P ()
    (∀ o, Cands (P.sem interp) o = Cands (P'.sem interp) o) ∧
      JointCands (P.sem interp) false true ≠ JointCands (P'.sem interp) false true ∧
      MixedAnswers (P.sem interp) (SameBearer false true) ∧
      Entailed (P'.sem interp) (SameBearer false true) := by
  intro interp P P'
  have hP : P.sem interp = Full := by
    funext ω; apply propext; simp [Pres.sem, P]
  have hP' : P'.sem interp = Records.qualify Full (SameBearer false true) := by
    funext ω; apply propext
    simp [Pres.sem, P', addRec, P, interp, Records.qualify]
  have hq := restrict_full_to_diagonal
  have hd := diagonal_crossed_full
  rw [hP, hP', hq.1]
  refine ⟨fun o => ?_, fun h => ?_, hd.2.2.2.2.2, hd.2.2.2.1⟩
  · cases o
    · rw [hd.2.2.1.1, hd.1.1]
    · rw [hd.2.2.1.2, hd.1.2]
  · have hm : ((AB.ca : S0.Cand), (AB.cb : S0.Cand)) ∈ JointCands Full false true :=
      ⟨_, Or.inr (Or.inl rfl), rfl, rfl⟩
    rw [h] at hm
    obtain ⟨ω, hω, h1, h2⟩ := hm
    rcases hω with rfl | rfl <;> simp [pair, pos] at h1 h2

/-! ## §5 Finite support -/

/-- A decreasing chain of families. -/
def Decreasing (F : ℕ → σ → Prop) : Prop := ∀ n, F (n + 1) ≤ F n

/-- The limit of a chain: the accounts present at every stage. -/
def chainLimit (F : ℕ → σ → Prop) : σ → Prop := fun s => ∀ n, F n s

theorem Decreasing.antitone {F : ℕ → σ → Prop} (h : Decreasing F) {m n : ℕ} (hmn : m ≤ n) :
    F n ≤ F m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (h _).trans ih

/-- The adverse chain: account `none` is the yes-account; account `some k` is a no-account removed
at stage `k + 1`. -/
def adverseChain : ℕ → Option ℕ → Prop
  | n, none => True
  | n, some k => n ≤ k

/-- **Adverse limit.** Every finite stage keeps the yes-account and some no-account (mixed
answers); every no-account is eventually removed; the limit entails yes. -/
theorem adverse_limit :
    Decreasing adverseChain ∧
      (∀ n, MixedAnswers (adverseChain n) (fun s => s = none)) ∧
      (∀ k, ∃ n, ¬ adverseChain n (some k)) ∧
      Entailed (chainLimit adverseChain) (fun s => s = none) := by
  refine ⟨?_, fun n => ⟨⟨none, trivial, rfl⟩, ⟨some n, le_rfl, by simp⟩⟩,
    fun k => ⟨k + 1, by simp [adverseChain]⟩, ⟨⟨none, fun _ => trivial⟩, ?_⟩⟩
  · intro n s hs
    cases s with
    | none => trivial
    | some k => exact Nat.le_of_succ_le hs
  · intro s hs
    cases s with
    | none => rfl
    | some k => exact absurd (hs (k + 1)) (by simp [adverseChain])

/-- **No finite stage settles the adverse query.** -/
theorem adverse_no_finite_stage : ∀ n, ¬ Entailed (adverseChain n) (fun s => s = none) := by
  intro n h
  exact absurd (h.2 (some n) le_rfl) (by simp)

/-- **Finite support from a finite rival set.** On a decreasing chain whose limit entails `φ`, if
the no-accounts of the first stage form a finite set, some finite stage already entails `φ`. -/
theorem finite_stage_of_finite_rivals {F : ℕ → σ → Prop} {φ : σ → Prop} (hdec : Decreasing F)
    (hfin : {s | F 0 s ∧ ¬ φ s}.Finite) (hlim : Entailed (chainLimit F) φ) :
    ∃ n, Entailed (F n) φ := by
  -- each rival is eliminated at some stage
  have hel : ∀ s ∈ {s | F 0 s ∧ ¬ φ s}, ∃ n, ¬ F n s := by
    intro s ⟨_, hn⟩
    by_contra hall
    push Not at hall
    exact hn (hlim.2 s hall)
  choose! N hN using hel
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ {s | F 0 s ∧ ¬ φ s}, N s ≤ M :=
    ⟨hfin.toFinset.sup N, fun s hs => Finset.le_sup (f := N) (hfin.mem_toFinset.2 hs)⟩
  refine ⟨M, ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := hlim.1
    exact ⟨s, hs M⟩
  · by_contra hn
    have h0 : F 0 s := hdec.antitone (Nat.zero_le M) s hs
    exact hN s ⟨h0, hn⟩ (hdec.antitone (hM s ⟨h0, hn⟩) s hs)

/-- **A stabilizing chain gives finite support.** -/
theorem finite_stage_of_stabilizes {F : ℕ → σ → Prop} {φ : σ → Prop} (hdec : Decreasing F)
    {N : ℕ} (hstab : ∀ n, N ≤ n → F n = F N) (hlim : Entailed (chainLimit F) φ) :
    Entailed (F N) φ := by
  have hL : chainLimit F = F N := by
    funext s; apply propext; constructor
    · intro h; exact h N
    · intro h n
      rcases le_total n N with hn | hn
      · exact hdec.antitone hn s h
      · rw [hstab n hn]; exact h
  rw [← hL]; exact hlim

/-- **Finite account space gives finite support.** -/
theorem finite_stage_of_finite [Finite σ] {F : ℕ → σ → Prop} {φ : σ → Prop}
    (hdec : Decreasing F) (hlim : Entailed (chainLimit F) φ) : ∃ n, Entailed (F n) φ :=
  finite_stage_of_finite_rivals hdec (Set.toFinite _) hlim

/-- The adverse chain violates the finite-rival condition: its first stage has infinitely many
no-accounts. -/
theorem adverse_rivals_infinite : ¬ {s | adverseChain 0 s ∧ ¬ s = none}.Finite := by
  intro hfin
  have : Set.range (some : ℕ → Option ℕ) ⊆ {s | adverseChain 0 s ∧ ¬ s = none} := by
    rintro _ ⟨k, rfl⟩; exact ⟨Nat.zero_le k, by simp⟩
  exact Set.infinite_range_of_injective (Option.some_injective ℕ) (hfin.subset this)

/-- **Presentation chains.** An increasing chain of record sets on a fixed beginning family gives a
decreasing chain of families; the limit family is the meaning of the union presentation. -/
theorem sem_iUnion (interp : R → Qualification σ) (base : σ → Prop) (rs : ℕ → Set R) :
    (⟨base, ⋃ n, rs n⟩ : Pres R σ).sem interp = fun s => ∀ n, (⟨base, rs n⟩ : Pres R σ).sem interp s := by
  funext s
  apply propext
  simp only [Pres.sem, Set.mem_iUnion]
  constructor
  · rintro ⟨hb, h⟩ n; exact ⟨hb, fun r hr => h r ⟨n, hr⟩⟩
  · intro h
    exact ⟨(h 0).1, fun r ⟨n, hr⟩ => (h n).2 r hr⟩

/-- **Scott-openness relative to a finite rival set**, stated for presentations: if the union of an
increasing chain of record sets entails `φ`, and the first stage's rivals are finite, some finite
stage of the chain entails `φ`. -/
theorem scott_open_of_finite_rivals (interp : R → Qualification σ) (base : σ → Prop)
    (rs : ℕ → Set R) (hmono : Monotone rs) {φ : σ → Prop}
    (hfin : {s | (⟨base, rs 0⟩ : Pres R σ).sem interp s ∧ ¬ φ s}.Finite)
    (hlim : Entailed ((⟨base, ⋃ n, rs n⟩ : Pres R σ).sem interp) φ) :
    ∃ n, Entailed ((⟨base, rs n⟩ : Pres R σ).sem interp) φ := by
  rw [sem_iUnion] at hlim
  refine finite_stage_of_finite_rivals (F := fun n => (⟨base, rs n⟩ : Pres R σ).sem interp)
    (fun n => sem_le_of_le interp ⟨rfl, hmono (Nat.le_succ n)⟩) hfin hlim

end CascadeGen9.BookI.Revision
