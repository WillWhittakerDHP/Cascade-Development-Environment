import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Revision
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Evidence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Register
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Coarse
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Joins

/-!
# Book I · A populated family of higraph accounts (1March06, integration)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. A mathematical
control, not a physical case: names are neutral. Case applications map record content to these
fields only where the evidence warrants it (see the 1March06 account).

## The population

* **Atoms (fine bearers, world-relative).** `e1 e2 e3 e4`.
* **Register.** `n1 n2 n3` list `e1 e2 e3`; `e4` is a possible bearer outside the register.
* **Blobs (wholes) and membership.** `A = {e1, e2}` (a subassembly), `B = {e3}`,
  `W = {e1, e2, e3}` (contains `A` and `B`), and `Z = {e2, e3}`, which *overlaps* `A` and `B`
  without nesting. Nothing is a tree or a partition: `Z` is why a single-valued map cannot carry
  "within" claims. The subassembly map `toSub` (`e1, e2 ↦ A`, `e3 ↦ B`, `e4 ↦ X`) *is* a function
  because the subassemblies `A`, `B` and the outside `X` partition the atoms at that grain; that
  is the stated reason for using a function there.
* **Accounts `k1 … k8`.** Each fixes, *together*: the bearer of occurrence `o` (`false`) and of
  occurrence `o'` (`true`), as listed, unlisted (`e4`) or absent (`none`); and a set of directed
  edges among atoms. See `bear` and `edge`; the table is in the 1March06 account.
* **World bearers are exhaustive for this control.** The world-bearer type `Atom` (including the
  unlisted `e4`) is stipulated to contain every possible bearer at this grain, and the beginning
  family `P0` is every account `k1 … k8`. Attribution in the chain is world-relative (over `Atom`),
  not register-relative; the register `n1 n2 n3` is used only in `unlisted_until_growth`.
  (Stated after review finding R-F3a.)
* **Records (tokens) and their interpretations** (`interp`), each a stipulated control: `r1`
  "occurrence `o` has a bearer"; `r2` "there is no connection `e4 → e3`"; `r3` "`e3` is not the
  bearer of `o`" (an inspection of `e3`); `r4` "the two occurrences have the same bearer"; `r5`
  "the bearer of `o` has a direct edge into `e3`". No record states the coarse query.

## The chain (`chain`)

records `r1`, `r2`, `r3` → presentation `P2` → compatible accounts `{k1, k2, k3, k7}` → the coarse
attribution "the bearer of `o` is in subassembly `A`" follows **by elimination** (with coverage,
alternatives `{e1, e2}` and fiber exposed), while the constituent stays open → consumed, through
the r6 scoped transfer theorem, by the scoped law premise `LawA` stated on the **wider** family
`P1`, giving "subassembly `A` feeds `B`" in every account of `P2`. The law alone does not give that
conclusion on `P1` (`law_alone_insufficient`); the law says more than the conclusion because its
scope includes account `k8`, removed by the unrelated record `r2` (`k8_in_law_scope`); the law is a
premise slot whose truth on this control is a checked property of the stipulated edge table
(`lawA_on_control`), not a Book I theorem. (Repairs of review findings B1 and R3-1: the first
version's `r3` stated the query; widening the family alone did not make the law exceed the
conclusion, the account `k8` does.)

**Joint-witness check.** The next tempting inference, "the bearer of `o` itself reaches `e3`", is
*not* valid on `P2`: account `k7` has bearer `e1` and only the edge `e2 → e3`, an apparent join at
`A` (`chain_stops_at_join`). The repair premise is a record supplying a bearer-specific edge
(`r5`), after which the fine route is entailed (`chain_repaired`).

Other inquiries exercised on the same population: revision (`withdraw_r3_reopens`,
`reinterpret_r3_changes`), joint control (`sameness_by_r4`), admissible evidence on the sameness
query (`probe_options`, `probe_obstruction`), register (`unlisted_until_growth`), overlap
(`overlap_Z`), summaries and joins (`marginals_spurious`, `reach_population`).

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Population

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.Attribution
open CascadeGen9.BookI.Revision CascadeGen9.BookI.Coarse

/-! ## §1 Data -/

inductive Atom | e1 | e2 | e3 | e4
  deriving DecidableEq, Repr

inductive Blob | A | B | W | Z
  deriving DecidableEq, Repr

/-- Membership of atoms in blobs (fixed across accounts). -/
def mem : Blob → Atom → Bool
  | .A, .e1 | .A, .e2 => true
  | .B, .e3 => true
  | .W, .e1 | .W, .e2 | .W, .e3 => true
  | .Z, .e2 | .Z, .e3 => true
  | _, _ => false

inductive Acct | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8
  deriving DecidableEq, Repr

/-- Bearers of the two occurrences (`false` = `o`, `true` = `o'`) in each account. -/
def bear : Acct → Bool → Option Atom
  | .k1, _ => some .e1
  | .k2, _ => some .e2
  | .k3, false => some .e1
  | .k3, true => some .e2
  | .k4, _ => some .e4
  | .k5, false => none
  | .k5, true => some .e3
  | .k6, _ => some .e3
  | .k7, _ => some .e1
  | .k8, _ => some .e1

/-- Directed edges in each account. -/
def edge : Acct → Atom → Atom → Bool
  | .k1, .e1, .e3 => true
  | .k2, .e2, .e3 => true
  | .k3, .e1, .e3 | .k3, .e2, .e3 => true
  | .k4, .e4, .e3 => true
  | .k7, .e2, .e3 => true
  | .k8, .e1, .e3 | .k8, .e4, .e3 => true
  | _, _, _ => false

/-- Subassembly grain: `A`, `B`, or outside `X` (a partition of the atoms at this grain). -/
inductive Sub | A | B | X
  deriving DecidableEq, Repr

def toSub : Atom → Sub
  | .e1 | .e2 => .A
  | .e3 => .B
  | .e4 => .X

theorem toSub_agrees_A : ∀ a, (toSub a = .A ↔ mem .A a = true) := by intro a; cases a <;> decide
theorem toSub_agrees_B : ∀ a, (toSub a = .B ↔ mem .B a = true) := by intro a; cases a <;> decide

/-! ## §2 Records and presentations -/

inductive Tok | r1 | r2 | r3 | r4 | r5
  deriving DecidableEq

def inBlob (b : Blob) : Option Atom → Bool
  | some a => mem b a
  | none => false

def interp : Tok → Records.Qualification Acct
  | .r1, s => (bear s false).isSome
  | .r2, s => edge s .e4 .e3 = false
  | .r3, s => bear s false ≠ some .e3
  | .r4, s => bear s false = bear s true
  | .r5, s => (match bear s false with
      | some a => edge s a .e3
      | none => false) = true

instance (t : Tok) (s : Acct) : Decidable (interp t s) := by
  cases t <;> unfold interp <;> infer_instance

def P0 : Pres Tok Acct := ⟨fun _ => True, ∅⟩
def P1 : Pres Tok Acct := addRec P0 .r1
def P1' : Pres Tok Acct := addRec P1 .r2
def P2 : Pres Tok Acct := addRec P1' .r3

/-- The semantic family of a finite presentation as a decidable predicate. -/
theorem sem_P2 (s : Acct) : P2.sem interp s ↔ s = .k1 ∨ s = .k2 ∨ s = .k3 ∨ s = .k7 := by
  simp only [Pres.sem, P2, P1', P1, P0, addRec, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  cases s <;> decide

theorem sem_P1' (s : Acct) : P1'.sem interp s ↔ s ≠ .k4 ∧ s ≠ .k5 ∧ s ≠ .k8 := by
  simp only [Pres.sem, P1', P1, P0, addRec, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  cases s <;> decide

theorem sem_P1 (s : Acct) : P1.sem interp s ↔ s ≠ .k5 := by
  simp only [Pres.sem, P1, P0, addRec, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
    forall_eq, true_and]
  cases s <;> decide

/-! ## §3 The attribution setting read from the accounts -/

/-- The fine attribution setting: candidates are atoms; a world supports `c` for `o` when the
account's bearer of `o` is `c`. -/
abbrev HS : AttributionSetting where
  Occ := Bool
  Content := Bool
  content := id
  Cand := Atom
  Eligible := fun _ _ => True
  World := Acct
  Supports := fun w o c => bear w o = some c

/-- The possibility of an account. -/
def poss (s : Acct) : Possibility HS :=
  ⟨s, bear s, fun _ _ _ => trivial, fun _ _ h => h⟩

/-- A family of accounts as a family of possibilities. -/
def fam (F : Acct → Prop) : Family HS := fun ω => ∃ s, F s ∧ poss s = ω

theorem poss_inj : Function.Injective poss := by
  intro s t h; exact congrArg Possibility.world h

theorem fam_cands {F : Acct → Prop} {o : Bool} {c : Atom} :
    c ∈ Cands (fam F) o ↔ ∃ s, F s ∧ bear s o = some c := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩; exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩; exact ⟨_, ⟨s, hs, rfl⟩, h⟩

theorem fam_covered {F : Acct → Prop} {o : Bool} :
    Covered (fam F) o ↔ ∀ s, F s → (bear s o).isSome := by
  constructor
  · intro h s hs; exact h _ ⟨s, hs, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩; exact h s hs

theorem fam_entailed {F : Acct → Prop} {φ : Possibility HS → Prop} :
    Entailed (fam F) φ ↔ (∃ s, F s) ∧ ∀ s, F s → φ (poss s) := by
  constructor
  · rintro ⟨⟨_, s, hs, rfl⟩, h⟩; exact ⟨⟨s, hs⟩, fun t ht => h _ ⟨t, ht, rfl⟩⟩
  · rintro ⟨⟨s, hs⟩, h⟩; exact ⟨⟨_, s, hs, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩

/-! ## §4 The chain -/

def atoms : List Atom := [.e1, .e2, .e3, .e4]

/-- Coarse-grain readout: subassembly `k` feeds subassembly `B` in the account (some member of `k`
has an edge into some member of `B`). This is a *projected* relation. -/
def Feeds (w : Acct) (k : Sub) : Bool :=
  atoms.any fun m => atoms.any fun n => toSub m == k && toSub n == .B && edge w m n

/-- The coarse-grain law in its consuming form (the r6 `TransferTo` reading): the subassembly
read by `Q` feeds `B`. -/
def LawF : Bool → Bool → Prop := fun _ x => x = true

/-- **The scoped law, as a premise slot.** In every account of a family, any occurrence whose bearer
lies in subassembly `A` comes with `A` feeding `B`. Book I does not warrant this premise. On this
control it is a property of the stipulated edge table, *checked on the wider family `P1`*
(`lawA_on_control`); in a case its warrant would come from a later book. (Repair after review
findings B1 and R3-1: the law is a hypothesis of `chain`; its scope includes `k8`, which the
conclusion does not mention, so the law is not equivalent to the conclusion.) -/
def LawA (F : Acct → Prop) : Prop :=
  ∀ s, F s → ∀ o c, bear s o = some c → toSub c = .A → Feeds s .A = true

/-- The control's edge table satisfies the scoped law on `P1` (stipulated control, checked). -/
theorem lawA_on_control : LawA (P1.sem interp) := by
  intro s hs o c hc hA
  rw [sem_P1] at hs
  cases s <;> cases o <;> simp [bear] at hc <;> subst hc <;> first | rfl | exact absurd hA (by decide)

/-- **The law says more than the conclusion.** Account `k8` (bearer `e1` in `A`, with edges
`e1 → e3` and `e4 → e3`) is compatible with `P1`, is removed by the unrelated record `r2`, and lies
in the law's scope; the chain's conclusion is about `P2` only. (Repair of re-review finding R3-1:
without such an account the law on `P1` was equivalent to the conclusion.) -/
theorem k8_in_law_scope :
    P1.sem interp .k8 ∧ ¬ P2.sem interp .k8 ∧ toSub Atom.e1 = .A ∧ bear .k8 false = some .e1 ∧
      Feeds .k8 .A = true := by
  refine ⟨(sem_P1 _).2 (by decide), fun h => ?_, rfl, rfl, by decide⟩
  rw [sem_P2] at h; rcases h with h | h | h | h <;> cases h

/-- **The law alone does not give the conclusion.** On `P1` the law holds, and "the subassembly of
the bearer of `o` feeds `B`" is still mixed (account `k6`: bearer `e3` in `B`). The attribution
does inferential work. -/
theorem law_alone_insufficient :
    LawA (P1.sem interp) ∧
      MixedAnswers (P1.sem interp) (fun s => ∃ c, bear s false = some c ∧ Feeds s (toSub c) = true) := by
  refine ⟨lawA_on_control, ⟨.k1, (sem_P1 _).2 (by decide), .e1, rfl, rfl⟩,
    ⟨.k6, (sem_P1 _).2 (by decide), ?_⟩⟩
  rintro ⟨c, hc, hf⟩
  simp only [bear, Option.some.injEq] at hc; subst hc
  exact absurd hf (by decide)

/-- **The complete chain.** Records `r1` (o has a bearer), `r2` (no connection `e4 → e3`) and
`r3` (`e3` is not the bearer of `o`) narrow the compatible accounts; none of them states the
query. The coarse attribution "the bearer of `o` is in `A`" follows by elimination on the beginning
family, with coverage, alternatives and fiber exposed; the constituent stays open; and, given the
scoped law premise warranted on the wider family `P1`, the r6 scoped transfer theorem consumes the
coarse attribution as the premise of the next inference. -/
theorem chain (hlaw : LawA (P1.sem interp)) :
    -- records change the compatible accounts; no record is the query
    (∀ s, P2.sem interp s ↔ s = .k1 ∨ s = .k2 ∨ s = .k3 ∨ s = .k7) ∧
    -- before the records, the subassembly of the bearer is open
    MixedAnswers (fam (P0.sem interp)) (fun ω => (ω.subject false).map toSub = some .A) ∧
    -- after: coarse attribution to `A`, with coverage and alternatives exposed
    AttributedOn (pushF toSub (fam (P2.sem interp))) false .A ∧
    Covered (fam (P2.sem interp)) false ∧ Cands (fam (P2.sem interp)) false = {.e1, .e2} ∧
    -- the constituent is open
    (∀ c, ¬ AttributedOn (fam (P2.sem interp)) false c) ∧
    -- the coarse premise is consumed by the next inference (r6 scoped transfer)
    Entailed (pushF toSub (fam (P2.sem interp)))
      (TransferTo (S := coarsen HS toSub) (fun w k => Feeds w k) LawF false .A) := by
  have hF : ∀ s, P2.sem interp s ↔ s = .k1 ∨ s = .k2 ∨ s = .k3 ∨ s = .k7 := sem_P2
  have hP21 : ∀ s, P2.sem interp s → P1.sem interp s := fun s hs =>
    sem_le_of_le interp ((le_addRec P1 .r2).trans (le_addRec P1' .r3)) s hs
  have hcov : Covered (fam (P2.sem interp)) false := by
    rw [fam_covered]; intro s hs; rw [hF] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rfl
  have hcands : Cands (fam (P2.sem interp)) false = {.e1, .e2} := by
    ext c; rw [fam_cands]
    simp only [hF, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, h⟩
      rcases hs with rfl | rfl | rfl | rfl <;> simp [bear] at h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨.k1, Or.inl rfl, rfl⟩
      · exact ⟨.k2, Or.inr (Or.inl rfl), rfl⟩
  have hne : ∃ ω, fam (P2.sem interp) ω := ⟨_, .k1, (hF _).2 (Or.inl rfl), rfl⟩
  have hattr : AttributedOn (pushF toSub (fam (P2.sem interp))) false .A := by
    rw [coarse_attributedOn_iff]
    refine ⟨hne, hcov, ?_⟩
    rw [hcands]; rintro c (rfl | rfl) <;> rfl
  refine ⟨hF, ?_, hattr, hcov, hcands, ?_, ?_⟩
  · refine ⟨⟨poss .k1, ⟨.k1, by simp [Pres.sem, P0], rfl⟩, rfl⟩,
      ⟨poss .k6, ⟨.k6, by simp [Pres.sem, P0], rfl⟩,
        show ¬ Option.map toSub (some Atom.e3) = some Sub.A by decide⟩⟩
  · intro c h
    have h1 := h.2 _ ⟨.k1, (hF _).2 (Or.inl rfl), rfl⟩
    have h2 := h.2 _ ⟨.k2, (hF _).2 (Or.inr (Or.inl rfl)), rfl⟩
    simp only [poss, bear] at h1 h2
    rw [← h1] at h2; exact absurd h2 (by decide)
  · refine transfer_of_attributedOn_scoped (Dom := fun k => k = Sub.A) hattr rfl ?_
    rintro _ ⟨ω, ⟨s, hs, rfl⟩, rfl⟩ o k hk hdom
    subst hdom
    simp only [Possibility.push, poss] at hk
    obtain ⟨c, hc, hcA⟩ := Option.map_eq_some_iff.1 hk
    exact hlaw s (hP21 s hs) o c hc hcA

/-- The fine query that a careless bridge would draw from "`A` feeds `B`": the bearer of `o`
itself reaches `e3` in the account. -/
def BearerReaches (s : Acct) : Prop :=
  ∃ a, bear s false = some a ∧ OneStep.Route (fun x y => edge s x y = true) a .e3

theorem k7_no_route : ¬ OneStep.Route (fun x y => edge .k7 x y = true) .e1 .e3 := by
  have key : ∀ y, Relation.TransGen (fun x y => edge .k7 x y = true) .e1 y → False := by
    intro y h
    induction h with
    | single h => cases ‹Atom› <;> simp [edge] at h
    | tail _ _ ih => exact ih
  exact key _

/-- **The chain stops at an apparent join.** "`A` feeds `B`" is entailed on `P2`, but "the bearer
of `o` reaches `e3`" is mixed: in `k7` the bearer `e1` has no edge, and the only edge leaves the
other member `e2`. The bridge from the coarse premise to a fine route loses the joint witness. -/
theorem chain_stops_at_join :
    Entailed (P2.sem interp) (fun s => Feeds s .A = true) ∧
      MixedAnswers (P2.sem interp) BearerReaches := by
  refine ⟨⟨⟨.k1, (sem_P2 _).2 (Or.inl rfl)⟩, fun s hs => ?_⟩,
    ⟨.k1, (sem_P2 _).2 (Or.inl rfl), .e1, rfl, .single rfl⟩,
    ⟨.k7, (sem_P2 _).2 (Or.inr (Or.inr (Or.inr rfl))), ?_⟩⟩
  · rw [sem_P2] at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨a, ha, hr⟩
    simp only [bear, Option.some.injEq] at ha; subst ha
    exact k7_no_route hr

/-- **The repair premise.** Adding `r5` (a bearer-specific edge into `B`) removes `k7`; the fine
route is then entailed. -/
theorem chain_repaired :
    (∀ s, (addRec P2 .r5).sem interp s ↔ s = .k1 ∨ s = .k2 ∨ s = .k3) ∧
      Entailed ((addRec P2 .r5).sem interp) BearerReaches := by
  have hF : ∀ s, (addRec P2 .r5).sem interp s ↔ s = .k1 ∨ s = .k2 ∨ s = .k3 := by
    intro s
    simp only [Pres.sem, addRec, P2, P1', P1, P0, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
      forall_eq_or_imp, forall_eq, true_and]
    cases s <;> decide
  refine ⟨hF, ⟨.k1, (hF _).2 (Or.inl rfl)⟩, fun s hs => ?_⟩
  rw [hF] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨.e1, rfl, .single rfl⟩
  · exact ⟨.e2, rfl, .single rfl⟩
  · exact ⟨.e1, rfl, .single rfl⟩

/-! ## §5 Inquiry A on the population: revision -/

/-- **Withdrawing `r3` reopens**: the presentation returns to `P1'`, readmitting account `k6`
(bearer `e3` in `B`), and the coarse query "the bearer of `o` is in `A`" becomes mixed again. -/
theorem withdraw_r3_reopens :
    (withdraw P2 .r3).sem interp = P1'.sem interp ∧
      MixedAnswers (P1'.sem interp) (fun s => inBlob .A (bear s false) = true) := by
  have hW : withdraw P2 .r3 = P1' := by
    simp only [withdraw, P2, P1', P1, P0, addRec]
    congr 1; ext r; cases r <;> simp
  refine ⟨by rw [hW], ⟨.k1, (sem_P1' _).2 (by decide), rfl⟩, ⟨.k6, (sem_P1' _).2 (by decide), by decide⟩⟩

/-- **Correcting the interpretation of `r3`.** Read first as "`e3` is not the bearer of `o`", the
inspection is re-read as having been at `e1` ("`e1` is not the bearer"). At the same presentation
the corrected family admits `k6` and removes `k1`, `k3`, `k7`: neither a restriction nor a
reopening of the first reading. -/
theorem reinterpret_r3_changes :
    let interp' : Tok → Records.Qualification Acct := fun t s =>
      if t = .r3 then bear s false ≠ some .e1 else interp t s
    P2.sem interp' .k6 ∧ ¬ P2.sem interp .k6 ∧ P2.sem interp .k1 ∧ ¬ P2.sem interp' .k1 := by
  intro interp'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Pres.sem, P2, P1', P1, P0, addRec, interp', interp, bear, edge]

/-- **Joint control on the population.** On `{k1, k2, k3}`, the record `r4` (same bearer) leaves
both marginal candidate sets `{e1, e2}` and settles sameness; the joint pair `(e1, e2)` is
removed. -/
theorem sameness_by_r4 :
    let F : Acct → Prop := fun s => s = .k1 ∨ s = .k2 ∨ s = .k3
    let G : Acct → Prop := fun s => F s ∧ interp .r4 s
    (∀ o, Cands (fam F) o = Cands (fam G) o) ∧
      MixedAnswers (fam F) (SameBearer false true) ∧ Entailed (fam G) (SameBearer false true) ∧
      ((.e1, .e2) : Atom × Atom) ∈ JointCands (fam F) false true ∧
      ((.e1, .e2) : Atom × Atom) ∉ JointCands (fam G) false true := by
  intro F G
  have hG : ∀ s, G s ↔ s = .k1 ∨ s = .k2 := by
    intro s; simp only [G, F, interp]; cases s <;> decide
  refine ⟨fun o => ?_, ⟨⟨_, ⟨.k1, Or.inl rfl, rfl⟩, .e1, rfl, rfl⟩,
      ⟨_, ⟨.k3, Or.inr (Or.inr rfl), rfl⟩, ?_⟩⟩, ?_, ⟨_, ⟨.k3, Or.inr (Or.inr rfl), rfl⟩, rfl, rfl⟩, ?_⟩
  · ext c; rw [fam_cands, fam_cands]
    constructor
    · rintro ⟨s, hs, h⟩
      rcases hs with rfl | rfl | rfl
      · exact ⟨.k1, (hG _).2 (Or.inl rfl), h⟩
      · exact ⟨.k2, (hG _).2 (Or.inr rfl), h⟩
      · cases o
        · exact ⟨.k1, (hG _).2 (Or.inl rfl), h⟩
        · exact ⟨.k2, (hG _).2 (Or.inr rfl), h⟩
    · rintro ⟨s, hs, h⟩
      rcases (hG s).1 hs with rfl | rfl
      · exact ⟨.k1, Or.inl rfl, h⟩
      · exact ⟨.k2, Or.inr (Or.inl rfl), h⟩
  · rintro ⟨b, h1, h2⟩; simp only [poss, bear] at h1 h2; rw [← h1] at h2; exact absurd h2 (by decide)
  · rw [fam_entailed]
    refine ⟨⟨.k1, (hG _).2 (Or.inl rfl)⟩, fun s hs => ?_⟩
    rcases (hG s).1 hs with rfl | rfl
    · exact ⟨.e1, rfl, rfl⟩
    · exact ⟨.e2, rfl, rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, h1, h2⟩
    rcases (hG s).1 hs with rfl | rfl <;> simp [poss, bear] at h1 h2

/-! ## §6 Inquiry B on the population: admissible probes -/

/-- The admissible class, declared before any query: for each occurrence and atom, a probe that
reads whether that atom is wet from that occurrence (the atom bears it). Revision after review
finding R-F1b: the query below is *sameness of bearer*, which no single probe states. -/
def probe (i : Bool × Atom) (s : Acct) : Bool := decide (bear s i.1 = some i.2)

/-- The family used for the evidence tests: `{k1, k2, k3}`. -/
def F3 : Acct → Prop := fun s => s = .k1 ∨ s = .k2 ∨ s = .k3

/-- Sameness of bearer of `o` and `o'`. -/
def SameQ : Acct → Prop := fun s => bear s false = bear s true

theorem sub_pair {K : Finset (Bool × Atom)} {x y : Bool × Atom} (hK : K ⊂ {x, y}) :
    K ⊆ {x} ∨ K ⊆ {y} := by
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · exact absurd (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) hK.2
    · left; intro z hz
      rcases Finset.mem_insert.1 (hK.1 hz) with rfl | h
      · exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton] at h; subst h; exact absurd hz hy
  · right; intro z hz
    rcases Finset.mem_insert.1 (hK.1 hz) with rfl | h
    · exact absurd hz hx
    · exact h

/-- A yes/no pair that a probe option fails to separate blocks it. -/
theorem blocked {J : Finset (Bool × Atom)} {s t : Acct} (hs : F3 s) (ht : F3 t) (hφ : SameQ s)
    (hψ : ¬ SameQ t) (h : ∀ i ∈ J, probe i s = probe i t) : ¬ Evidence.Settles F3 probe SameQ J :=
  fun hS => by
    obtain ⟨i, hi, hne⟩ := Evidence.settles_iff_separates.1 hS s t hs ht hφ hψ
    exact hne (h i hi)

/-- **Two incomparable minimal options; no single probe settles.** On `{k1, k2, k3}`, probing `e1`
for both occurrences settles sameness, and so does probing `e2` for both; no single probe does. -/
theorem probe_options :
    Evidence.MinimalSettles F3 probe SameQ {(false, .e1), (true, .e1)} ∧
      Evidence.MinimalSettles F3 probe SameQ {(false, .e2), (true, .e2)} ∧
      ¬ ({(false, .e1), (true, .e1)} : Finset (Bool × Atom)) ⊆ {(false, .e2), (true, .e2)} ∧
      ¬ ({(false, .e2), (true, .e2)} : Finset (Bool × Atom)) ⊆ {(false, .e1), (true, .e1)} := by
  have y1 : F3 .k1 := Or.inl rfl
  have y2 : F3 .k2 := Or.inr (Or.inl rfl)
  have n3 : F3 .k3 := Or.inr (Or.inr rfl)
  have s1 : SameQ .k1 := rfl
  have s2 : SameQ .k2 := rfl
  have s3 : ¬ SameQ .k3 := by simp [SameQ, bear]
  have single : ∀ i : Bool × Atom, i ∈ ({(false, .e1), (true, .e1), (false, .e2), (true, .e2)} : Finset _) →
      ¬ Evidence.Settles F3 probe SameQ {i} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact blocked y1 n3 s1 s3 (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; decide)
    · exact blocked y2 n3 s2 s3 (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; decide)
    · exact blocked y1 n3 s1 s3 (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; decide)
    · exact blocked y2 n3 s2 s3 (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; decide)
  have settle : ∀ m : Atom, (m = .e1 ∨ m = .e2) →
      Evidence.Settles F3 probe SameQ {(false, m), (true, m)} := by
    intro m hm
    rw [Evidence.settles_iff_separates]
    intro s t hs ht hφ hψ
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp only [SameQ, bear] at hφ hψ <;> (try exact absurd trivial hψ) <;>
      (try exact absurd hφ (by decide)) <;>
      first
        | exact ⟨(true, .e1), by decide, by decide⟩
        | exact ⟨(false, .e1), by decide, by decide⟩
        | exact ⟨(true, .e2), by decide, by decide⟩
        | exact ⟨(false, .e2), by decide, by decide⟩
  have minimal : ∀ m : Atom, (m = .e1 ∨ m = .e2) →
      Evidence.MinimalSettles F3 probe SameQ {(false, m), (true, m)} := by
    intro m hm
    refine ⟨settle m hm, fun K hK hS => ?_⟩
    rcases sub_pair hK with h | h
    · exact single (false, m) (by rcases hm with rfl | rfl <;> simp) (Evidence.settles_mono h hS)
    · exact single (true, m) (by rcases hm with rfl | rfl <;> simp) (Evidence.settles_mono h hS)
  exact ⟨minimal .e1 (Or.inl rfl), minimal .e2 (Or.inr rfl), by decide, by decide⟩

/-- **Obstruction when only `e3` may be probed.** `k1` (yes) and `k3` (no) agree on every `e3`
probe, so no performable option settles sameness. -/
theorem probe_obstruction :
    ∀ J, ¬ Evidence.PerformableSettles (fun i : Bool × Atom => i.2 = .e3) F3 probe SameQ J := by
  intro J ⟨hP, hS⟩
  refine blocked (Or.inl rfl) (Or.inr (Or.inr rfl)) rfl (by simp [SameQ, bear]) (fun i hi => ?_) hS
  obtain ⟨o, a⟩ := i
  have := hP _ hi; simp only at this; subst this
  cases o <;> decide

/-! ## §7 Inquiry C on the population: register -/

inductive Name | n1 | n2 | n3
  deriving DecidableEq

def regN : Name → Atom
  | .n1 => .e1
  | .n2 => .e2
  | .n3 => .e3

theorem regN_inj : Function.Injective regN := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem e4_unlisted : Atom.e4 ∉ Set.range regN := by
  rintro ⟨n, h⟩; cases n <;> exact absurd h (by decide)

/-- **Unlisted until the register grows.** On `P1` (after `r1`) the bearer `e4` of account `k4`
is unlisted; the listed attribution to `n1` is mixed; growth to a register naming `e4`, with the
identity correspondence on the old names, keeps every listed answer and lists `e4`. -/
theorem unlisted_until_growth :
    Register.Unlisted regN bear .k4 false ∧
      MixedAnswers (P1.sem interp) (fun s => Register.ListedAs regN bear s false .n1) ∧
      Register.Corresponds regN (fun o : Option Name => o.elim .e4 regN) some ∧
      Register.ListedAs (fun o : Option Name => o.elim .e4 regN) bear .k4 false none := by
  refine ⟨⟨.e4, rfl, e4_unlisted⟩, ⟨⟨.k1, (sem_P1 _).2 (by decide), rfl⟩,
    ⟨.k2, (sem_P1 _).2 (by decide), by simp [Register.ListedAs, bear, regN]⟩⟩, fun _ => rfl, rfl⟩

/-! ## §8 Inquiry D on the population: overlap -/

def ovZ : Atom → Blob → Prop := fun a b => mem b a = true

/-- **Overlap.** On `P2` the bearer of `o` lies within `A` and within `W`, and "within `Z`" is
mixed (`e2 ∈ Z`, `e1 ∉ Z`). -/
theorem overlap_Z :
    WithinOn ovZ (fam (P2.sem interp)) false .A ∧ WithinOn ovZ (fam (P2.sem interp)) false .W ∧
      MixedAnswers (fam (P2.sem interp)) (fun ω => ∃ c, ω.subject false = some c ∧ ovZ c .Z) := by
  have hc := (chain lawA_on_control).2.2.2.2.1
  have hcov := (chain lawA_on_control).2.2.2.1
  have hne : ∃ ω, fam (P2.sem interp) ω := ⟨_, .k1, (sem_P2 _).2 (Or.inl rfl), rfl⟩
  refine ⟨withinOn_iff.2 ⟨hne, hcov, ?_⟩, withinOn_iff.2 ⟨hne, hcov, ?_⟩, ?_, ?_⟩
  · rw [hc]; rintro c (rfl | rfl) <;> rfl
  · rw [hc]; rintro c (rfl | rfl) <;> rfl
  · exact ⟨_, ⟨.k2, (sem_P2 _).2 (Or.inr (Or.inl rfl)), rfl⟩, .e2, rfl, rfl⟩
  · refine ⟨_, ⟨.k1, (sem_P2 _).2 (Or.inl rfl), rfl⟩, ?_⟩
    rintro ⟨c, h1, h2⟩; simp only [poss, bear, Option.some.injEq] at h1; subst h1
    exact absurd h2 (by simp [ovZ, mem])

/-! ## §9 Inquiry E on the population: summaries and joins -/

/-- **Separately stored marginals invent a combination.** On `{k1, k2}` (after `r4`) the product of
the stored bearer sets of `o` and `o'` contains `(e1, e2)`, which no account realizes; the family is
not rectangular. -/
theorem marginals_spurious :
    let F : Acct → Prop := fun s => s = .k1 ∨ s = .k2
    (some Atom.e1, some Atom.e2) ∈ ((fun s => bear s false) '' {s | F s}) ×ˢ ((fun s => bear s true) '' {s | F s}) ∧
      (some Atom.e1, some Atom.e2) ∉ Joins.JointImage F (fun s => bear s false) (fun s => bear s true) ∧
      ¬ Joins.Rectangular F (fun s => bear s false) (fun s => bear s true) := by
  intro F
  refine ⟨⟨⟨.k1, Or.inl rfl, rfl⟩, ⟨.k2, Or.inr rfl, rfl⟩⟩, ?_, fun hR => ?_⟩
  · rintro ⟨s, hs, h1, h2⟩
    rcases hs with rfl | rfl <;> simp [bear] at h1 h2
  · obtain ⟨w, hw, h1, h2⟩ := hR .k1 .k2 (Or.inl rfl) (Or.inr rfl)
    rcases hw with rfl | rfl <;> simp [bear] at h1 h2

/-- **Reachability summary on the population.** On `P2`, "some account has a route `e1 ⇝ e3`" is
read from the reachability summary (`Joins.possibleRoute_iff_reach`), and "every account has a
route `e1 ⇝ e3`" fails (`Joins.everyRoute_iff_reach`), because `k7`'s reachability relation lacks it.
(Revision after review finding R-F6b: the first version did not use the summary.) -/
theorem reach_population :
    (∃ r ∈ Joins.ReachSummary (fun s x y => edge s x y = true) (P2.sem interp), r .e1 .e3) ∧
      ¬ ((Joins.ReachSummary (fun s x y => edge s x y = true) (P2.sem interp)).Nonempty ∧
        ∀ r ∈ Joins.ReachSummary (fun s x y => edge s x y = true) (P2.sem interp), r .e1 .e3) := by
  refine ⟨(Joins.possibleRoute_iff_reach _ _ _ _).1 ⟨.k1, (sem_P2 _).2 (Or.inl rfl), .single rfl⟩,
    fun h => ?_⟩
  have := ((Joins.everyRoute_iff_reach _ _ _ _).2 h).2 .k7 ((sem_P2 _).2 (Or.inr (Or.inr (Or.inr rfl))))
  exact k7_no_route this

end CascadeGen9.BookI.Population
