import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Readings
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Layers

/-!
# Book I — Distinctions: form, introduction, answers, interaction and witnesses (1March10)

1March10 proposed additive chapter (proposed, not seated). No existing declaration is changed.

## Question

What structure lets several distinctions act on, or disclose, one jointly admissible account family
without silently changing unrelated qualifications, and what kind of witness supports that claim?

## What Book I already supplied (cited, not re-proved)

* `Records.Qualification σ := σ → Prop`, `Records.qualify`, `Records.fiber`: one answer of a readout
  restricts a family. `Records.qualify_preserves_entailed` / `_excluded`: settled verdicts survive a
  restriction with an inhabited result.
* `Readings.Interp σ ρ := ρ → Qualification σ`: a reading of a record value, with joint versus
  marginal readings and rectangularity (1March09).
* `Correspondence.status_of_related` and the inherited `Cascade.Grain.status_of_represented`: all four
  statuses transfer across a covered functional or relational correspondence with agreement.
* `Revision.expansion_reopens`, `Revision.reinterpret_changes_settled`: changing the account type along
  an embedding, or changing an interpretation, can reopen or flip a settled verdict.
* `Correspondence.Examples.same_name_not_same_subject`: a shared name does not give a shared subject.

## The first missing inference

The interface could *transport* statuses when a correspondence and its coverage were supplied, and
`Correspondence` already gave one-way entailment and possibility transfer, but it had no way to
separate the step every cross-distinction inference makes first: **introducing a distinction is a
change of the account type along a projection, distinct from answering one.** With that separation:
introduction only adds information about the old accounts whenever its result is inhabited (the
Owner regularity hypothesis, at its exact scope); and it adds *no* information exactly when the new
family covers the old one, for the full question vocabulary. The sufficiency halves are instances of
`Cascade.Grain.status_of_represented` and the two one-way `Correspondence` transfers. The necessity
half of the no-information law (a short proof, using account-identifying questions), the
introduce/answer separation, and the coupled, witness, record and re-partition results are new.

## Results

1. **Forms (D1–D4).** On a fixed account type an answer map `σ → ρ` (D3), a partition of the accounts
   into cells (D1 as a family of sets) and a functional total relation (D4 restricted) are equivalent
   encodings (`cell_isPartition`, `cell_ofPartition`, `ofPartition_cell`). A single set is the
   two-cell case (`cell_qualDist`). A `Readings.Interp` is a distinction exactly when its cells
   partition; overlapping or empty readings are not (`overlapping_reading_not_partition`,
   `empty_reading_not_partition`). Partition is over the whole type; `IsPartitionOn` is the
   admitted-family form (`partitionOn_not_partition`). An *operation* (D2) is not a further kind of
   distinction. Operations on distinctions include answering (restriction), introducing (extension
   along a projection), re-partition at fixed accounts (`repartition_neither`), withdrawal,
   reinterpretation and expansion along an embedding (§7); only the first two are in the regularity
   scope.
2. **Answering on a fixed type** partitions a family without removing or moving any account
   (`mem_iff_exists_answer`, `answer_unique`), preserves settled verdicts when inhabited, never reopens
   (`answer_never_reopens`), commutes (`answer_comm`), and can settle an open question when the
   distinction is correlated with it (`correlated_answer_settles`).
3. **Introducing a distinction the accounts do not carry** (`Extends`, `CoversOld`).
   *Regularity (H-I) at its exact scope:* on an inhabited extension, entailed and excluded unrelated
   verdicts persist and no unrelated possibility is created (`introduction_only_adds_information`);
   open questions may become settled (`disqualifying_extension`); an extension with no admitted account
   is inconsistent (`empty_extension`). *No-information law:* every pulled-back question keeps all four
   statuses, open ones included, **iff** every admitted old account has an admitted extension
   (`pullback_statuses_iff_covers`; product form `extend_statuses_iff`). The necessity half needs the
   full question vocabulary; a case's own restricted questions can keep every status without coverage
   (`restricted_vocab_no_coverage`). A distinction already carried by the accounts always covers
   (`carried_covers`), and its witnessed answer is the fixed-type answer (`witnessed_carried`).
4. **Witnessing an answer of an introduced distinction** keeps every unrelated status iff every old
   account admits that answer (`witnessed_statuses_iff`): an independent distinction's answers are
   inert (`independent_answer_inert`); a correlated one can eliminate possibilities and by
   `introduction_only_adds_information` (with `witnessed_extends`) never reopens or flips.
5. **Interaction.** Coverage and extension compose (`Extends.trans`, `CoversOld.trans`), so introducing
   distinctions in sequence preserves every question about the original accounts when each step
   covers (`sequential_statuses`). This is **not** a law for questions about an earlier-introduced
   distinction: a later coupled distinction can settle them while every original question is unchanged
   (`coupled_second_settles_first`), and the composite can cover the original accounts while the second
   step does not cover the first. "Unrelated" is relative to the projection, not a property of a
   distinction.
6. **Witnesses.** `EachWitness` (∀ account ∃ witness) and `CommonWitness` (∃ witness ∀ account):
   common gives each (`each_of_common`), not conversely (`each_not_common`), except on a single
   account (`common_of_each_single`); individually possible attributions need not be jointly possible
   (`individual_not_joint`), nor pairwise co-possible ones (`pairwise_not_joint`); a label common to all accounts need not name a common bearer
   (`label_common_not_bearer_common`). Both witness notions transfer across a covered extension
   (`eachWitness_pullback_iff`, `commonWitness_pullback_iff`). These are statuses of attributions, not
   evidence for them; warrant remains with `Attribution` and `Evidence`.
7. **Records across an introduced distinction.** For a *single* record, its image on the old accounts
   answers every pulled-back question (`image_adequate_unrelated`); this holds by construction, since
   computing the image already read the record jointly with the constraint, so it does not show the
   joint reading is dispensable. For a question that reads the new distinction jointly the image can
   fail (`image_inadequate_joint`, one example). Once a second record reads the same distinction,
   the images can be jointly consistent while the joint reading is inconsistent, an unrelated status
   (`second_record_image_loses`; the `Readings.marginal_hides_inconsistency` pattern). The joint
   reading must be retained whenever another record may later read the same distinction.
8. **Re-partition** (§7, `repartition_neither`): replacing a distinction by one that neither refines
   nor is refined by it changes neither the family nor the account type, and the old settled answer
   does not settle the new question.

## Scope and limits

* Proved for a **projection** (each new account determines one old account, so referents are kept by
  the premise `π`, not established). For a relation that is not functional backward (coarsening,
  redescription, reidentification of candidates), the transfer needs `Correspondence` agreement and the
  laws here do not apply; expansion along an embedding can reopen (`Revision.expansion_reopens`),
  withdrawal can reopen (`Revision.withdraw_reopens`), reinterpretation can flip
  (`Revision.reinterpret_changes_settled`), and re-partition is neither restriction nor extension.
* State, condition and time indices (`Records.atCondition`) are representable as introduced
  coordinates, but a question about the changed state is then joint, not pulled back; no order of
  records is represented.
* Nothing here gives a distinction physical content (room, floor, state, location), identifies a
  bearer, or supplies observational warrant for an extension constraint `C`. Coverage is a premise
  about admitted accounts; in a case it must be warranted.
* No order among accounts or among records (time) is represented.

## Review history

r0 (7cae47f3…) was reviewed in two information-separated stages (stage-1 neutral readings of draw
1M10-E1 frozen before exposure). Stage 2 found no false Lean statement and five material prose or
interpretation findings: the iff mislabelled as the regularity law; necessity needing the full
vocabulary; the record-image prose ("exactly", "only") false under a second record; the operation list
omitting re-partition and withdrawal; uncited reuse. r1 relabels and adds
`introduction_only_adds_information`, `restricted_vocab_no_coverage`, `second_record_image_loses`,
`repartition_neither`, `IsPartitionOn`, `pairwise_not_joint` (three attributions; the r0 two-attribution
theorem is renamed `individual_not_joint`), replaces the circular `d := id` example, strengthens
`carried_covers`, and routes `pullback_entailed`/`pullback_possible` through the `Correspondence`
theorems they instantiate.
-/

namespace CascadeGen9.BookI.Distinctions

open Cascade.QuestionStatus CascadeGen9.BookI.Records

universe u v w x

/-- All four statuses of `φ` over `F` coincide with those of `ψ` over `G`. -/
def SameStatuses {σ : Type u} {τ : Type v} (F φ : σ → Prop) (G ψ : τ → Prop) : Prop :=
  (Inconsistent F ↔ Inconsistent G) ∧ (Entailed F φ ↔ Entailed G ψ) ∧
    (Excluded F φ ↔ Excluded G ψ) ∧ (MixedAnswers F φ ↔ MixedAnswers G ψ)

/-! ## §1 Forms of a distinction on a fixed account type -/

section Forms

variable {σ : Type u} {ρ : Type v}

/-- **D3.** A distinction on a fixed account type, read as its answer map. -/
abbrev Distinction (σ : Type u) (ρ : Type v) := σ → ρ

/-- **D1.** The cell of an answer: the accounts giving it (`Records.fiber`). -/
def cell (d : Distinction σ ρ) (r : ρ) : Qualification σ := fiber d r

/-- A family of qualifications partitions the accounts: each account lies in exactly one cell. -/
def IsPartition (P : ρ → Qualification σ) : Prop := ∀ s, ∃! r, P r s

/-- A partition of the admitted accounts only. `IsPartition` is over the whole type; case readings
are often relative to the admitted family, and a reading can partition the admitted accounts while
leaving an inadmissible account without a cell. -/
def IsPartitionOn (F : σ → Prop) (P : ρ → Qualification σ) : Prop := ∀ s, F s → ∃! r, P r s

theorem IsPartition.on {P : ρ → Qualification σ} (h : IsPartition P) (F : σ → Prop) :
    IsPartitionOn F P := fun s _ => h s

/-- **Control.** A reading can partition the admitted accounts without being a distinction on the
type. -/
theorem partitionOn_not_partition :
    IsPartitionOn (fun s : Bool => s = true) (fun (_ : Unit) (s : Bool) => s = true) ∧
      ¬ IsPartition (fun (_ : Unit) (s : Bool) => s = true) := by
  refine ⟨fun s hs => ⟨(), hs, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨_, h0, -⟩ := h false
  exact Bool.noConfusion h0

theorem cell_isPartition (d : Distinction σ ρ) : IsPartition (cell d) :=
  fun s => ⟨d s, (rfl : d s = d s), fun _ h => (h : d s = _).symm⟩

/-- The answer map of a partition. -/
noncomputable def ofPartition {P : ρ → Qualification σ} (h : IsPartition P) : Distinction σ ρ :=
  fun s => (h s).exists.choose

theorem cell_ofPartition {P : ρ → Qualification σ} (h : IsPartition P) :
    cell (ofPartition h) = P := by
  funext r s
  apply propext
  constructor
  · intro hc
    have hs : P (ofPartition h s) s := (h s).exists.choose_spec
    have hc' : ofPartition h s = r := hc
    rw [hc'] at hs
    exact hs
  · intro hp
    exact ((h s).unique (h s).exists.choose_spec hp)

theorem ofPartition_cell (d : Distinction σ ρ) : ofPartition (cell_isPartition d) = d := by
  funext s
  exact ((cell_isPartition d s).exists.choose_spec : d s = _).symm

/-- **D4 restricted.** A distinction as an incidence relation between accounts and answers. -/
def toRel (d : Distinction σ ρ) : σ → ρ → Prop := fun s r => d s = r

/-- A relation is a distinction's incidence exactly when it is functional and total. -/
theorem toRel_functional_total (d : Distinction σ ρ) : ∀ s, ∃! r, toRel d s r :=
  cell_isPartition d

/-- **A single set is the two-cell case.** -/
noncomputable def qualDist (q : Qualification σ) : Distinction σ Bool :=
  fun s => @decide (q s) (Classical.dec _)

theorem cell_qualDist (q : Qualification σ) : cell (qualDist q) true = q := by
  funext s
  apply propext
  simp [cell, fiber, qualDist]

/-- A reading in the sense of `Readings.Interp` is a distinction when its cells partition. -/
theorem interp_partition_iff (ι : Readings.Interp σ ρ) :
    IsPartition ι ↔ ∃ d : Distinction σ ρ, cell d = ι :=
  ⟨fun h => ⟨ofPartition h, cell_ofPartition h⟩, fun ⟨d, hd⟩ => hd ▸ cell_isPartition d⟩

/-- **Control.** Overlapping readings (both answers fit every account) are not a distinction. -/
theorem overlapping_reading_not_partition :
    ¬ IsPartition (fun (_ : Bool) (_ : Unit) => True) := by
  intro h
  obtain ⟨r, -, hu⟩ := h ()
  have h1 := hu true trivial
  have h2 := hu false trivial
  rw [← h2] at h1
  exact Bool.noConfusion h1

/-- **Control.** A reading with no cell for some account is not a distinction. -/
theorem empty_reading_not_partition :
    ¬ IsPartition (fun (_ : Bool) (_ : Unit) => False) := by
  intro h
  obtain ⟨_, h0, -⟩ := h ()
  exact h0

/-- Pairing two distinctions; its cells are the meets of cells. -/
def pair {ρ' : Type w} (d : Distinction σ ρ) (e : Distinction σ ρ') : Distinction σ (ρ × ρ') :=
  fun s => (d s, e s)

theorem cell_pair {ρ' : Type w} (d : Distinction σ ρ) (e : Distinction σ ρ') (r : ρ) (r' : ρ') :
    cell (pair d e) (r, r') = cell d r ⊓ cell e r' := by
  funext s
  apply propext
  simp [cell, fiber, pair, Prod.ext_iff]

/-- Refinement: `e` refines `d` when `d` is read off `e`. -/
def Refines {ρ' : Type w} (e : Distinction σ ρ') (d : Distinction σ ρ) : Prop :=
  ∃ f : ρ' → ρ, ∀ s, d s = f (e s)

theorem pair_refines_left {ρ' : Type w} (d : Distinction σ ρ) (e : Distinction σ ρ') :
    Refines (pair d e) d := ⟨Prod.fst, fun _ => rfl⟩

end Forms

/-! ## §2 Answering a distinction on a fixed account type -/

section Answer

variable {σ : Type u} {ρ : Type v}

/-- The family restricted to the accounts that give answer `r`. -/
def answer (F : σ → Prop) (d : Distinction σ ρ) (r : ρ) : σ → Prop := qualify F (cell d r)

/-- **A distinction alone moves and removes nothing.** Every account of the family lies in the cell
of its own answer. -/
theorem mem_iff_exists_answer (F : σ → Prop) (d : Distinction σ ρ) (s : σ) :
    F s ↔ ∃ r, answer F d r s :=
  ⟨fun h => ⟨d s, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem answer_unique {F : σ → Prop} {d : Distinction σ ρ} {s : σ} {r r' : ρ}
    (h : answer F d r s) (h' : answer F d r' s) : r = r' :=
  (h.2 : d s = r).symm.trans h'.2

theorem answer_preserves_entailed {F φ : σ → Prop} {d : Distinction σ ρ} {r : ρ}
    (h : Entailed F φ) (hne : ∃ s, answer F d r s) : Entailed (answer F d r) φ :=
  qualify_preserves_entailed h hne

theorem answer_preserves_excluded {F φ : σ → Prop} {d : Distinction σ ρ} {r : ρ}
    (h : Excluded F φ) (hne : ∃ s, answer F d r s) : Excluded (answer F d r) φ :=
  qualify_preserves_excluded h hne

/-- **An answer never reopens.** -/
theorem answer_never_reopens {F φ : σ → Prop} {d : Distinction σ ρ} {r : ρ} (h : Excluded F φ) :
    ¬ ∃ s, answer F d r s ∧ φ s :=
  fun ⟨s, hs, hp⟩ => h.2 s hs.1 hp

theorem answer_comm {ρ' : Type w} (F : σ → Prop) (d : Distinction σ ρ) (e : Distinction σ ρ')
    (r : ρ) (r' : ρ') : answer (answer F d r) e r' = answer (answer F e r') d r :=
  qualify_comm F (cell d r) (cell e r')

/-- **A correlated answer settles an open question** (a newly warranted fact eliminates a
possibility). The distinction (`Prod.fst`) is not the question (`·.2 = true`); the correlation is the
family's coupling `s.1 = s.2`, which is a premise. (r1: replaces the r0 example `d := id`, which made
the distinction the question, the circular form `Records.entailed_of_qualify_by_query`.) -/
theorem correlated_answer_settles :
    let F : Bool × Bool → Prop := fun s => s.1 = s.2
    let d : Distinction (Bool × Bool) Bool := Prod.fst
    let φ : Bool × Bool → Prop := fun s => s.2 = true
    MixedAnswers F φ ∧ Entailed (answer F d true) φ := by
  intro F d φ
  refine ⟨⟨⟨(true, true), rfl, rfl⟩, ⟨(false, false), rfl, by simp [φ]⟩⟩,
    ⟨⟨(true, true), rfl, rfl⟩, fun s hs => ?_⟩⟩
  have h1 : s.1 = s.2 := hs.1
  have h2 : s.1 = true := hs.2
  show s.2 = true
  rw [← h1]; exact h2

end Answer

/-! ## §3 Introducing a distinction the accounts do not carry: extension along a projection -/

section Extension

variable {σ : Type u} {σ' : Type v}

/-- New accounts project to old ones, and admitted new accounts project into the old family. -/
def Extends (π : σ' → σ) (F : σ → Prop) (F' : σ' → Prop) : Prop := ∀ t, F' t → F (π t)

/-- Every admitted old account has an admitted extension. -/
def CoversOld (π : σ' → σ) (F : σ → Prop) (F' : σ' → Prop) : Prop :=
  ∀ s, F s → ∃ t, F' t ∧ π t = s

/-- **Sufficiency (instantiation of the inherited theorem).** Under coverage every pulled-back
question keeps its four statuses. -/
theorem pullback_statuses_of_covers {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') (hc : CoversOld π F F') (φ : σ → Prop) :
    SameStatuses F φ F' (fun t => φ (π t)) := by
  obtain ⟨hi, he, hx', hm⟩ :=
    Cascade.Grain.status_of_represented (π := π) (F := F') (G := F) (q := fun t => φ (π t))
      (qc := φ) hx hc (fun _ _ => Iff.rfl)
  exact ⟨hi.symm, he.symm, hx'.symm, hm.symm⟩

/-- **Necessity.** If every pulled-back question keeps its four statuses, the extension covers. -/
theorem covers_of_pullback_statuses {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    (h : ∀ φ : σ → Prop, SameStatuses F φ F' (fun t => φ (π t))) : CoversOld π F F' := by
  intro s hs
  by_contra hno
  have hno' : ∀ t, F' t → π t ≠ s := fun t ht he => hno ⟨t, ht, he⟩
  obtain ⟨hi, -, hex, -⟩ := h (fun x => x = s)
  by_cases hne : ∃ t, F' t
  · have hE : Excluded F' (fun t => π t = s) := ⟨hne, fun t ht hp => hno' t ht hp⟩
    exact (hex.mpr hE).2 s hs rfl
  · exact (hi.mpr hne) ⟨s, hs⟩

/-- **The no-information law.** Along a projection, introducing a distinction keeps all four
statuses of *every* pulled-back question (so open questions stay open: nothing is learned about the
old accounts) if and only if every admitted old account has an admitted extension. The necessity half
uses the full question vocabulary, including account-identifying questions; for a restricted
vocabulary it fails (`restricted_vocab_no_coverage`). The Owner regularity hypothesis is the weaker
`introduction_only_adds_information`. (r1: relabelled; r0 called this "the regularity law".) -/
theorem pullback_statuses_iff_covers {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') :
    (∀ φ : σ → Prop, SameStatuses F φ F' (fun t => φ (π t))) ↔ CoversOld π F F' :=
  ⟨covers_of_pullback_statuses, fun hc φ => pullback_statuses_of_covers hx hc φ⟩

/-- Without coverage, an inhabited extension keeps entailment. -/
theorem pullback_entailed {π : σ' → σ} {F φ : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') (hne : ∃ t, F' t) (h : Entailed F φ) : Entailed F' (fun t => φ (π t)) :=
  Correspondence.entailed_of_entailed_coveredBy (Rel := fun s t => π t = s)
    (fun t ht => ⟨π t, hx t ht, rfl⟩) (fun _ _ _ _ hr hp => hr ▸ hp) hne h

/-- Without coverage, an inhabited extension keeps exclusion. -/
theorem pullback_excluded {π : σ' → σ} {F φ : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') (hne : ∃ t, F' t) (h : Excluded F φ) : Excluded F' (fun t => φ (π t)) :=
  ⟨hne, fun t ht => h.2 _ (hx t ht)⟩

/-- An extension never creates a possibility for an unrelated question. -/
theorem pullback_possible {π : σ' → σ} {F φ : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') (h : ∃ t, F' t ∧ φ (π t)) : ∃ s, F s ∧ φ s :=
  Correspondence.possible_of_possible_covers (Rel := fun t s => π t = s) (φ := fun t => φ (π t))
    (fun t ht => ⟨π t, hx t ht, rfl⟩) (fun _ _ _ _ hr hp => hr ▸ hp) h

/-- **The Owner regularity hypothesis at its exact scope (H-I).** Introducing a distinction along a
projection with an inhabited result only adds information about the old accounts: entailed and
excluded unrelated verdicts persist, and no unrelated possibility is created. Coverage is not needed;
without it an open question may become settled (`disqualifying_extension`). Instances of
`Correspondence.entailed_of_entailed_coveredBy` and `Correspondence.possible_of_possible_covers`. -/
theorem introduction_only_adds_information {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    (hx : Extends π F F') (hne : ∃ t, F' t) (φ : σ → Prop) :
    (Entailed F φ → Entailed F' (fun t => φ (π t))) ∧
      (Excluded F φ → Excluded F' (fun t => φ (π t))) ∧
      ((∃ t, F' t ∧ φ (π t)) → ∃ s, F s ∧ φ s) :=
  ⟨pullback_entailed hx hne, pullback_excluded hx hne, pullback_possible hx⟩

theorem Extends.trans {σ'' : Type w} {π : σ' → σ} {π' : σ'' → σ'} {F : σ → Prop}
    {F' : σ' → Prop} {F'' : σ'' → Prop} (h : Extends π F F') (h' : Extends π' F' F'') :
    Extends (fun t => π (π' t)) F F'' :=
  fun t ht => h _ (h' t ht)

theorem CoversOld.trans {σ'' : Type w} {π : σ' → σ} {π' : σ'' → σ'} {F : σ → Prop}
    {F' : σ' → Prop} {F'' : σ'' → Prop} (h : CoversOld π F F') (h' : CoversOld π' F' F'') :
    CoversOld (fun t => π (π' t)) F F'' := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := h s hs
  obtain ⟨u, hu, rfl⟩ := h' t ht
  exact ⟨u, hu, rfl⟩

/-- **Sequential introduction.** If each step covers, every question about the original accounts
keeps its four statuses after both introductions. -/
theorem sequential_statuses {σ'' : Type w} {π : σ' → σ} {π' : σ'' → σ'} {F : σ → Prop}
    {F' : σ' → Prop} {F'' : σ'' → Prop} (h : Extends π F F') (h' : Extends π' F' F'')
    (hc : CoversOld π F F') (hc' : CoversOld π' F' F'') (φ : σ → Prop) :
    SameStatuses F φ F'' (fun u => φ (π (π' u))) :=
  pullback_statuses_of_covers (h.trans h') (hc.trans hc') φ

end Extension

/-! ### Product form: a new answer type with an admissibility constraint -/

section Product

variable {σ : Type u} {ρ : Type v}

/-- Introduce a distinction with answers in `ρ`; `C s r` says answer `r` is admissible at old account
`s` (the joint constraint, a premise to be warranted). -/
def extend (F : σ → Prop) (C : σ → ρ → Prop) : σ × ρ → Prop := fun p => F p.1 ∧ C p.1 p.2

theorem extend_extends (F : σ → Prop) (C : σ → ρ → Prop) : Extends Prod.fst F (extend F C) :=
  fun _ h => h.1

theorem coversOld_extend_iff (F : σ → Prop) (C : σ → ρ → Prop) :
    CoversOld Prod.fst F (extend F C) ↔ ∀ s, F s → ∃ r, C s r :=
  ⟨fun h s hs => let ⟨⟨_, r⟩, ⟨_, hc⟩, he⟩ := h s hs; ⟨r, he ▸ hc⟩,
   fun h s hs => let ⟨r, hr⟩ := h s hs; ⟨(s, r), ⟨hs, hr⟩, rfl⟩⟩

/-- **Product form of the regularity law.** -/
theorem extend_statuses_iff (F : σ → Prop) (C : σ → ρ → Prop) :
    (∀ φ : σ → Prop, SameStatuses F φ (extend F C) (fun p => φ p.1)) ↔ ∀ s, F s → ∃ r, C s r :=
  (pullback_statuses_iff_covers (extend_extends F C)).trans (coversOld_extend_iff F C)

/-- **Countermodel: a disqualifying introduction.** An account with no admissible answer is
eliminated, so an open unrelated question becomes settled. -/
theorem disqualifying_extension :
    let F : Bool → Prop := fun _ => True
    let C : Bool → Unit → Prop := fun s _ => s = true
    let φ : Bool → Prop := fun s => s = true
    MixedAnswers F φ ∧ Entailed (extend F C) (fun p => φ p.1) := by
  intro F C φ
  exact ⟨⟨⟨true, trivial, rfl⟩, ⟨false, trivial, by simp [φ]⟩⟩,
    ⟨⟨(true, ()), trivial, rfl⟩, fun _ hp => hp.2⟩⟩

/-- **Necessity is vocabulary-relative.** For constant questions every status survives a
non-covering introduction: preserving a case's own restricted questions does not show coverage. -/
theorem restricted_vocab_no_coverage :
    let F : Bool → Prop := fun _ => True
    let F' : Bool × Unit → Prop := extend F (fun s _ => s = true)
    (∀ c : Prop, SameStatuses F (fun _ => c) F' (fun _ => c)) ∧ ¬ CoversOld Prod.fst F F' := by
  intro F F'
  have hF : ∃ s, F s := ⟨true, trivial⟩
  have hF' : ∃ t, F' t := ⟨(true, ()), trivial, rfl⟩
  refine ⟨fun c => ⟨⟨fun h => absurd hF h, fun h => absurd hF' h⟩,
      ⟨fun ⟨_, h⟩ => ⟨hF', fun _ _ => h true trivial⟩,
        fun ⟨_, h⟩ => ⟨hF, fun _ _ => h (true, ()) ⟨trivial, rfl⟩⟩⟩,
      ⟨fun ⟨_, h⟩ => ⟨hF', fun _ _ => h true trivial⟩,
        fun ⟨_, h⟩ => ⟨hF, fun _ _ => h (true, ()) ⟨trivial, rfl⟩⟩⟩,
      ⟨fun ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ => absurd h1 h2, fun ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ => absurd h1 h2⟩⟩,
    fun h => ?_⟩
  obtain ⟨⟨s, _⟩, ⟨_, hs⟩, he⟩ := h false trivial
  simp only at he hs
  rw [he] at hs
  exact Bool.noConfusion hs

/-- **Countermodel: an extension with no admitted account.** -/
theorem empty_extension (F : σ → Prop) : Inconsistent (extend F (fun _ (_ : ρ) => False)) :=
  fun ⟨_, h⟩ => h.2

/-- **A distinction the accounts already carry always covers** (its graph is the constraint). -/
theorem carried_covers (F : σ → Prop) (d : Distinction σ ρ) :
    CoversOld Prod.fst F (extend F (fun s r => d s = r)) :=
  (coversOld_extend_iff _ _).mpr fun s _ => ⟨d s, rfl⟩

/-- Witness answer `r` of the introduced distinction. -/
def witnessed (F : σ → Prop) (C : σ → ρ → Prop) (r : ρ) : σ × ρ → Prop :=
  fun p => extend F C p ∧ p.2 = r

theorem witnessed_extends (F : σ → Prop) (C : σ → ρ → Prop) (r : ρ) :
    Extends Prod.fst F (witnessed F C r) := fun _ h => h.1.1

/-- **Witnessing an answer keeps every unrelated status iff every old account admits it.** -/
theorem witnessed_statuses_iff (F : σ → Prop) (C : σ → ρ → Prop) (r : ρ) :
    (∀ φ : σ → Prop, SameStatuses F φ (witnessed F C r) (fun p => φ p.1)) ↔
      ∀ s, F s → C s r := by
  rw [pullback_statuses_iff_covers (witnessed_extends F C r)]
  constructor
  · intro h s hs
    obtain ⟨⟨s', r'⟩, ⟨⟨_, hc⟩, hr⟩, he⟩ := h s hs
    simp only at he hr
    subst he; subst hr
    exact hc
  · intro h s hs
    exact ⟨(s, r), ⟨⟨hs, h s hs⟩, rfl⟩, rfl⟩

/-- **An independent distinction's answers are inert** for every unrelated question. -/
theorem independent_answer_inert (F : σ → Prop) (r : ρ) (φ : σ → Prop) :
    SameStatuses F φ (witnessed F (fun _ _ => True) r) (fun p => φ p.1) :=
  (witnessed_statuses_iff F (fun _ _ => True) r).mpr (fun _ _ => trivial) φ

/-- **A carried distinction's witnessed answer is the fixed-type answer**, read through the
projection. -/
theorem witnessed_carried (F : σ → Prop) (d : Distinction σ ρ) (r : ρ) (s : σ) :
    (∃ r', witnessed F (fun s r => d s = r) r (s, r')) ↔ answer F d r s := by
  constructor
  · rintro ⟨r', ⟨hs, hd⟩, hr⟩
    simp only at hd hr
    exact ⟨hs, (hd.trans hr : d s = r)⟩
  · rintro ⟨hs, hd⟩
    exact ⟨r, ⟨hs, hd⟩, rfl⟩

end Product

/-! ## §4 Coupled distinctions: "unrelated" is relative to the projection -/

/-- **Countermodel to a universal persistence law.** Introduce `d₁ : Bool` freely, then a second
distinction whose admissibility depends on `d₁`'s answer. The composite still covers the original
accounts, so every question about them keeps its four statuses; but the second step does not cover
the first-stage accounts, and the question "`d₁` answers `true`", open after the first step, is
settled after the second. -/
theorem coupled_second_settles_first :
    let F : Unit → Prop := fun _ => True
    let F₁ : Unit × Bool → Prop := extend F (fun _ _ => True)
    let F₂ : (Unit × Bool) × Unit → Prop := extend F₁ (fun p _ => p.2 = true)
    (∀ φ : Unit → Prop, SameStatuses F φ F₂ (fun q => φ q.1.1)) ∧
      ¬ CoversOld Prod.fst F₁ F₂ ∧
      MixedAnswers F₁ (fun p => p.2 = true) ∧ Entailed F₂ (fun q => q.1.2 = true) := by
  intro F F₁ F₂
  refine ⟨fun φ => pullback_statuses_of_covers ((extend_extends F _).trans (extend_extends F₁ _))
      (fun _ _ => ⟨(((), true), ()), ⟨⟨trivial, trivial⟩, rfl⟩, rfl⟩) φ, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨⟨p, _⟩, ⟨_, hp⟩, he⟩ := h ((), false) ⟨trivial, trivial⟩
    simp only at he
    subst he
    exact Bool.noConfusion hp
  · exact ⟨⟨((), true), ⟨trivial, trivial⟩, rfl⟩, ⟨((), false), ⟨trivial, trivial⟩, by simp⟩⟩
  · exact ⟨⟨(((), true), ()), ⟨trivial, trivial⟩, rfl⟩, fun _ hq => hq.2⟩

/-! ## §5 Witnesses -/

section Witness

variable {σ : Type u} {β : Type v}

/-- **W1.** In every admitted account some witness satisfies `P` (possibly a different one). -/
def EachWitness (F : σ → Prop) (P : σ → β → Prop) : Prop := Entailed F (fun s => ∃ b, P s b)

/-- **W2.** One witness satisfies `P` in every admitted account. -/
def CommonWitness (F : σ → Prop) (P : σ → β → Prop) : Prop := ∃ b, Entailed F (fun s => P s b)

theorem each_of_common {F : σ → Prop} {P : σ → β → Prop} (h : CommonWitness F P) :
    EachWitness F P :=
  let ⟨b, hne, hb⟩ := h; ⟨hne, fun s hs => ⟨b, hb s hs⟩⟩

/-- **∀∃ does not give ∃∀.** -/
theorem each_not_common :
    EachWitness (fun _ : Bool => True) (fun s (b : Bool) => b = s) ∧
      ¬ CommonWitness (fun _ : Bool => True) (fun s (b : Bool) => b = s) := by
  refine ⟨⟨⟨true, trivial⟩, fun s _ => ⟨s, rfl⟩⟩, ?_⟩
  rintro ⟨b, -, hb⟩
  have h1 := hb true trivial
  have h2 := hb false trivial
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- On a single admitted account the two coincide. -/
theorem common_of_each_single {F : σ → Prop} {P : σ → β → Prop}
    (hsub : ∀ s t, F s → F t → s = t) (h : EachWitness F P) : CommonWitness F P := by
  obtain ⟨⟨s₀, hs₀⟩, hall⟩ := h
  obtain ⟨b, hb⟩ := hall s₀ hs₀
  exact ⟨b, ⟨s₀, hs₀⟩, fun s hs => (hsub s₀ s hs₀ hs) ▸ hb⟩

/-- **Individually possible attributions need not be jointly possible.** (r1: renamed from r0
`pairwise_not_joint`.) -/
theorem individual_not_joint :
    let F : Bool → Prop := fun _ => True
    (∃ s, F s ∧ s = true) ∧ (∃ s, F s ∧ s = false) ∧ ¬ ∃ s, F s ∧ s = true ∧ s = false := by
  intro F
  exact ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, rfl⟩, fun ⟨s, _, h1, h2⟩ => by rw [h1] at h2; exact Bool.noConfusion h2⟩

/-- **Pairwise possible attributions need not be jointly possible** (three attributions, each pair
co-possible). The two-reading form is `Readings.lifts_iff_rect`. -/
theorem pairwise_not_joint :
    let F : Bool × Bool → Prop := fun _ => True
    let P₁ : Bool × Bool → Prop := fun s => s.1 = true
    let P₂ : Bool × Bool → Prop := fun s => s.2 = true
    let P₃ : Bool × Bool → Prop := fun s => s.1 ≠ s.2
    (∃ s, F s ∧ P₁ s ∧ P₂ s) ∧ (∃ s, F s ∧ P₁ s ∧ P₃ s) ∧ (∃ s, F s ∧ P₂ s ∧ P₃ s) ∧
      ¬ ∃ s, F s ∧ P₁ s ∧ P₂ s ∧ P₃ s := by
  intro F P₁ P₂ P₃
  refine ⟨⟨(true, true), trivial, rfl, rfl⟩, ⟨(true, false), trivial, rfl, by decide⟩,
    ⟨(false, true), trivial, rfl, by decide⟩, ?_⟩
  rintro ⟨s, -, h1, h2, h3⟩
  exact h3 ((h1 : s.1 = true).trans (h2 : s.2 = true).symm)

/-- **A label common to all accounts need not name a common bearer.** Each account names its own
witness with the one label `()`; at the label level the witness is common, at the bearer level it
is not. -/
theorem label_common_not_bearer_common :
    let F : Bool → Prop := fun _ => True
    let name : Bool → Unit → Bool := fun s _ => s
    let P : Bool → Bool → Prop := fun s b => b = s
    CommonWitness F (fun s l => P s (name s l)) ∧ ¬ CommonWitness F P := by
  intro F name P
  exact ⟨⟨(), ⟨true, trivial⟩, fun _ _ => rfl⟩, each_not_common.2⟩

/-- Both witness notions transfer across a covered extension. -/
theorem eachWitness_pullback_iff {σ' : Type w} {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    {P : σ → β → Prop} (hx : Extends π F F') (hc : CoversOld π F F') :
    EachWitness F P ↔ EachWitness F' (fun t b => P (π t) b) :=
  (pullback_statuses_of_covers hx hc (fun s => ∃ b, P s b)).2.1

theorem commonWitness_pullback_iff {σ' : Type w} {π : σ' → σ} {F : σ → Prop} {F' : σ' → Prop}
    {P : σ → β → Prop} (hx : Extends π F F') (hc : CoversOld π F F') :
    CommonWitness F P ↔ CommonWitness F' (fun t b => P (π t) b) :=
  ⟨fun ⟨b, hb⟩ => ⟨b, (pullback_statuses_of_covers hx hc (fun s => P s b)).2.1.mp hb⟩,
   fun ⟨b, hb⟩ => ⟨b, (pullback_statuses_of_covers hx hc (fun s => P s b)).2.1.mpr hb⟩⟩

end Witness

/-! ## §6 Records across an introduced distinction -/

section Records

variable {σ : Type u} {ρ : Type v}

/-- The image of a record on the old accounts. -/
def recordImage (F : σ → Prop) (C : σ → ρ → Prop) (q : Qualification (σ × ρ)) : σ → Prop :=
  fun s => ∃ r, extend F C (s, r) ∧ q (s, r)

/-- **For unrelated questions the image is adequate.** -/
theorem image_adequate_unrelated (F : σ → Prop) (C : σ → ρ → Prop) (q : Qualification (σ × ρ))
    (φ : σ → Prop) :
    SameStatuses (recordImage F C q) φ (qualify (extend F C) q) (fun p => φ p.1) :=
  pullback_statuses_of_covers (fun _ h => ⟨_, h⟩)
    (fun s ⟨r, hr⟩ => ⟨(s, r), hr, rfl⟩) φ

/-- **For a question that reads the distinction jointly it is not.** Two records with the same image
on the old accounts give opposite verdicts on the joint question. -/
theorem image_inadequate_joint :
    let F : Unit → Prop := fun _ => True
    let C : Unit → Bool → Prop := fun _ _ => True
    let q : Qualification (Unit × Bool) := fun p => p.2 = true
    let q' : Qualification (Unit × Bool) := fun p => p.2 = false
    recordImage F C q = recordImage F C q' ∧
      Entailed (qualify (extend F C) q) (fun p => p.2 = true) ∧
      Excluded (qualify (extend F C) q') (fun p => p.2 = true) := by
  intro F C q q'
  refine ⟨?_, ⟨⟨((), true), ⟨trivial, trivial⟩, rfl⟩, fun _ h => h.2⟩,
    ⟨⟨((), false), ⟨trivial, trivial⟩, rfl⟩, fun p h hp => ?_⟩⟩
  · funext u
    apply propext
    exact ⟨fun _ => ⟨false, ⟨trivial, trivial⟩, rfl⟩, fun _ => ⟨true, ⟨trivial, trivial⟩, rfl⟩⟩
  · have h2 : p.2 = false := h.2
    have h3 : p.2 = true := hp
    rw [h2] at h3
    exact Bool.noConfusion h3

/-- **Images are adequate one record at a time, not in combination.** Two records on the introduced
distinction have jointly consistent images on the old accounts, yet read jointly they are
inconsistent, an *unrelated* status. This is the `Readings.marginal_hides_inconsistency` pattern
across an introduced distinction. (r1, from stage-2 rival R1.) -/
theorem second_record_image_loses :
    let F : Unit → Prop := fun _ => True
    let C : Unit → Bool → Prop := fun _ _ => True
    let q : Qualification (Unit × Bool) := fun p => p.2 = true
    let q' : Qualification (Unit × Bool) := fun p => p.2 = false
    (∃ s, recordImage F C q s ∧ recordImage F C q' s) ∧
      Inconsistent (qualify (qualify (extend F C) q) q') := by
  intro F C q q'
  refine ⟨⟨(), ⟨true, ⟨trivial, trivial⟩, rfl⟩, ⟨false, ⟨trivial, trivial⟩, rfl⟩⟩, ?_⟩
  rintro ⟨p, ⟨_, h1⟩, h2⟩
  have e1 : p.2 = true := h1
  have e2 : p.2 = false := h2
  rw [e1] at e2
  exact Bool.noConfusion e2

end Records

/-! ## §7 Operations that are neither answering nor introducing -/

/-- **Re-partition at fixed accounts.** Replacing one distinction by another that neither refines nor
is refined by it leaves the family unchanged (no restriction, no extension), yet a settled answer of
the first distinction does not settle the replacement's question. This is the operation behind the
stage-1 Case 5 regrouping of rival explanations; Book I already records it as
`Correspondence.Examples.distinction_variation`. Withdrawal (`Revision.withdraw_reopens`),
reinterpretation (`Revision.reinterpret_changes_settled`) and expansion along an embedding
(`Revision.expansion_reopens`) are the other operations outside the regularity scope. (r1, from
stage-2 rival R4.) -/
theorem repartition_neither :
    let F : Bool × Bool → Prop := answer (fun _ => True) Prod.fst true
    let d : Distinction (Bool × Bool) Bool := Prod.fst
    let e : Distinction (Bool × Bool) Bool := Prod.snd
    Entailed F (cell d true) ∧ MixedAnswers F (cell e true) ∧ ¬ Refines e d ∧ ¬ Refines d e := by
  intro F d e
  refine ⟨⟨⟨(true, true), trivial, rfl⟩, fun _ hs => hs.2⟩,
    ⟨⟨(true, true), ⟨trivial, rfl⟩, rfl⟩, ⟨(true, false), ⟨trivial, rfl⟩, by simp [cell, fiber, e]⟩⟩,
    ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have a := hf (true, false)
    have b := hf (false, false)
    simp only [d, e] at a b
    rw [← a] at b
    exact Bool.noConfusion b
  · rintro ⟨f, hf⟩
    have a := hf (false, true)
    have b := hf (false, false)
    simp only [d, e] at a b
    rw [← a] at b
    exact Bool.noConfusion b

end CascadeGen9.BookI.Distinctions
