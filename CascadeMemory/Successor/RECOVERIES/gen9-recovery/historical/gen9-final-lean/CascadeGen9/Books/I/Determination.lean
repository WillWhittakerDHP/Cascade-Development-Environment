import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records

/-!
# Book I · Determination, answer keys, transfer and record composition (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated.

## Question (I10, I11, I12, I13 partial)

When does a record settle a query across a family, how does that relate to a verdict at one record
value, which operations preserve it, and when does combining records answer what neither does?

## Account

* **Reused, pinned.** `Cascade.Determination.Determines` (fiber factoring), `Conflates` and
  `not_determines_of_conflates`, `determines_of_constFamily`, `Cascade.AnswerKey.HasAnswerKey` and
  `hasAnswerKey_not_implied_by_determines`, `Cascade.QuestionStatus.determines_iff_no_mixed_fiber`,
  `Cascade.FamilyTransfer.CoversPairs`, `determines_lift`, `Examples.both_projections_do_not_lift`,
  `Cascade.Reconstruction.Rejoin`, `NoSpurious`, `MixingClosed`, `noSpurious_iff_mixingClosed`.
  This chapter instantiates them on Book I families `F : σ → Prop` (`DeterminesOn`).
* **Family-wide versus one value.** A verdict at one realized record value is a status of one fiber;
  determination is "no fiber mixed". One entailed fiber does not give determination
  (`value_verdict_not_determination`); determination gives a settled verdict at every realized value
  (`determinesOn_realized_settled`); the empty family determines vacuously (`determinesOn_empty`).
* **Answer keys.** For yes/no queries a total key exists whenever the record determines the query,
  using `False` at unrealized values (`hasAnswerKey_of_determinesOn`); the pinned counterexample to
  "determination gives a key" needs an empty answer type. The key's values off the realized record
  values are a default, not information (`key_default_arbitrary`).
* **Preservation.** Determination survives restriction (`determinesOn_mono`), a finer record
  (`determinesOn_of_finer`), and coarsening of the query (`determinesOn_coarsen`).
* **Transfer (I11).** `CoversPairs` lifts the verdict from a sample to the ambient family (pinned);
  separate coverage of records and answers does not (pinned control re-exported).
* **Composition (I12).** Two records that each fail can determine the query jointly
  (`pair_determines_neither_alone`). Keeping only the separate images of two readouts loses which
  values occur together (`separate_images_lose_joint`). Rejoining by a common key recovers the joint
  image exactly under the pinned mixing-closure premise (`rejoin_recovers_iff`).
* **Minimal records (I13 partial).** Determining records are not totally ordered by factoring: two
  determining records can be incomparable (`incomparable_determining_records`, repaired in r2: the
  c1 proof used an injective second record and did not establish incomparability). A coarsest
  determining record nevertheless always exists, namely the query's own indicator: it determines
  the query and factors through every determining record on the family (`indicator_coarsest`).
  So unrestricted minimality is trivial and circular (the coarsest record is the answer itself);
  a non-trivial minimality question needs an admissible class of available readouts that excludes
  the query, and no such class is formalized here. (Revision r3, pre-freeze; review F01: the r2 doc
  said the coarsest determining record "need not exist", which is false.)
* **Changes through a readout (I13 partial).** If a change `T` of accounts commutes on the family
  with a change `T'` of readout values (`obs (T s) = T' (obs s)`), the post-change readout is a
  function of the pre-change readout on the family, so `obs` determines every query
  "post-change readout is `c`" (`change_descends_of_commute`). The commuting premise is a premise,
  not derived; without it the post-change readout need not be determined by the pre-change one
  (`change_not_descends_without_commute`). Two changes can look the same on the readout without
  agreeing on accounts (`same_visible_effect_different_change`). (Revision r3, pre-freeze; review
  F03: the r2 doc asserted the commuting-premise claim with no declaration.)

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Determination

open Cascade.QuestionStatus Cascade.Determination

universe u v w

variable {σ : Type u} {β : Type v}

/-- Determination of a yes/no query by a record on a Book I family. -/
def DeterminesOn (F : σ → Prop) (obs : σ → β) (φ : σ → Prop) : Prop :=
  Determines (fun p : {s // F s} => p.1) obs φ

theorem determinesOn_iff (F : σ → Prop) (obs : σ → β) (φ : σ → Prop) :
    DeterminesOn F obs φ ↔ ∀ s t, F s → F t → obs s = obs t → (φ s ↔ φ t) := by
  constructor
  · intro h s t hs ht he
    have := h (a := ⟨s, hs⟩) (b := ⟨t, ht⟩) he
    exact Iff.of_eq this
  · intro h ⟨s, hs⟩ ⟨t, ht⟩ he
    exact propext (h s t hs ht he)

/-- Pinned fiber form. -/
theorem determinesOn_iff_no_mixed_fiber (F : σ → Prop) (obs : σ → β) (φ : σ → Prop) :
    DeterminesOn F obs φ ↔ ∀ c, ¬ MixedAnswers (F ⊓ fun s => obs s = c) φ :=
  determines_iff_no_mixed_fiber F φ obs

/-- An explicit conflating pair refutes determination (pinned). -/
theorem not_determinesOn_of_pair {F : σ → Prop} {obs : σ → β} {φ : σ → Prop} {s t : σ}
    (hs : F s) (ht : F t) (he : obs s = obs t) (hφ : φ s) (hψ : ¬ φ t) :
    ¬ DeterminesOn F obs φ :=
  not_determines_of_conflates ⟨⟨s, hs⟩, ⟨t, ht⟩, fun h => hψ (h ▸ hφ), he⟩

/-- **Vacuity.** The empty family determines every query (pinned `determines_of_constFamily`). -/
theorem determinesOn_empty (obs : σ → β) (φ : σ → Prop) :
    DeterminesOn (fun _ => False) obs φ :=
  determines_of_constFamily _ obs φ (fun _ ⟨i, _⟩ => i.2.elim)

/-- **Determination settles every realized value.** -/
theorem determinesOn_realized_settled {F : σ → Prop} {obs : σ → β} {φ : σ → Prop}
    (h : DeterminesOn F obs φ) {s : σ} (hs : F s) :
    Entailed (F ⊓ fun t => obs t = obs s) φ ∨ Excluded (F ⊓ fun t => obs t = obs s) φ := by
  rw [determinesOn_iff] at h
  by_cases hφ : φ s
  · exact Or.inl ⟨⟨s, hs, rfl⟩, fun t ht => (h s t hs ht.1 ht.2.symm).mp hφ⟩
  · exact Or.inr ⟨⟨s, hs, rfl⟩, fun t ht hφt => hφ ((h s t hs ht.1 ht.2.symm).mpr hφt)⟩

/-- **A verdict at one value is not determination.** Accounts `Fin 3`, record "is it `0`", query
"is it `2`": the fiber at `true` entails `¬`query (excluded), while the fiber at `false` is mixed. -/
theorem value_verdict_not_determination :
    let obs : Fin 3 → Bool := fun s => decide (s = 0)
    let φ : Fin 3 → Prop := fun s => s = 2
    Excluded ((fun _ => True) ⊓ fun s => obs s = true) φ ∧
      ¬ DeterminesOn (fun _ : Fin 3 => True) obs φ := by
  intro obs φ
  refine ⟨⟨⟨0, trivial, rfl⟩, fun s hs h => ?_⟩,
    not_determinesOn_of_pair (s := 2) (t := 1) trivial trivial rfl rfl (by decide)⟩
  have := hs.2; simp only [obs, decide_eq_true_eq] at this; rw [this] at h; exact absurd h (by decide)

/-- Determination survives restriction of the family. -/
theorem determinesOn_mono {F G : σ → Prop} {obs : σ → β} {φ : σ → Prop}
    (hGF : G ≤ F) (h : DeterminesOn F obs φ) : DeterminesOn G obs φ := by
  rw [determinesOn_iff] at h ⊢
  exact fun s t hs ht he => h s t (hGF s hs) (hGF t ht) he

/-- Determination survives a finer record: if `obs` factors through `obs'`, then `obs'` determines
whatever `obs` determines. -/
theorem determinesOn_of_finer {γ : Type w} {F : σ → Prop} {obs : σ → β} {obs' : σ → γ}
    {φ : σ → Prop} (g : γ → β) (hg : ∀ s, F s → obs s = g (obs' s))
    (h : DeterminesOn F obs φ) : DeterminesOn F obs' φ := by
  rw [determinesOn_iff] at h ⊢
  intro s t hs ht he
  exact h s t hs ht (by rw [hg s hs, hg t ht, he])

/-- Determination survives coarsening the query. -/
theorem determinesOn_coarsen {F : σ → Prop} {obs : σ → β} {φ ψ : σ → Prop}
    (hψ : ∀ s t, F s → F t → (φ s ↔ φ t) → (ψ s ↔ ψ t))
    (h : DeterminesOn F obs φ) : DeterminesOn F obs ψ := by
  rw [determinesOn_iff] at h ⊢
  exact fun s t hs ht he => hψ s t hs ht (h s t hs ht he)

/-! ## Answer keys -/

/-- **A yes/no query determined by a record has a total key** (default `False` off the realized
values). -/
theorem hasAnswerKey_of_determinesOn {F : σ → Prop} {obs : σ → β} {φ : σ → Prop}
    (h : DeterminesOn F obs φ) :
    Cascade.AnswerKey.HasAnswerKey (fun p : {s // F s} => p.1) obs φ := by
  classical
  rw [determinesOn_iff] at h
  refine ⟨fun c => ∃ s, F s ∧ obs s = c ∧ φ s, fun ⟨s, hs⟩ => propext ⟨fun hφ => ⟨s, hs, rfl, hφ⟩,
    fun ⟨t, ht, he, hφt⟩ => (h t s ht hs he).mp hφt⟩⟩

/-- **The key is arbitrary off the realized values.** On a family whose record never takes value
`true`, the keys `fun _ => True` and `fun _ => False` both agree with the query on the family. -/
theorem key_default_arbitrary :
    let F : Bool → Prop := fun s => s = false
    let obs : Bool → Bool := id
    let φ : Bool → Prop := fun _ => False
    (∀ p : {s // F s}, φ p.1 = (fun c : Bool => c = true) (obs p.1)) ∧
      (∀ p : {s // F s}, φ p.1 = (fun _ : Bool => False) (obs p.1)) := by
  intro F obs φ
  refine ⟨fun ⟨s, hs⟩ => ?_, fun _ => rfl⟩
  simp only [F] at hs; subst hs; simp [φ, obs]

/-! ## Transfer from a sample (pinned, I11) -/

/-- Pinned: coverage of record–answer pairs lifts the verdict from the sample. -/
theorem sample_lift {I : Type u} {U : Type v} {B : Type w} {V : Type u}
    (ι : I → U) (b : U → B) (q : U → V) (hcov : Cascade.FamilyTransfer.CoversPairs ι b q) :
    Determines ι b q ↔ Determines id b q :=
  Cascade.FamilyTransfer.determines_lift ι b q hcov

/-- Pinned control: separate coverage of records and of answers does not lift. -/
alias separate_coverage_fails := Cascade.FamilyTransfer.Examples.both_projections_do_not_lift

/-! ## Composition of records (I12) -/

/-- **Neither record alone, both together.** On `Bool × Bool` the query "the coordinates differ" is
determined by the pair of coordinates and by neither coordinate alone. -/
theorem pair_determines_neither_alone :
    let F : Bool × Bool → Prop := fun _ => True
    let φ : Bool × Bool → Prop := fun s => s.1 ≠ s.2
    ¬ DeterminesOn F Prod.fst φ ∧ ¬ DeterminesOn F Prod.snd φ ∧
      DeterminesOn F (fun s => (s.1, s.2)) φ := by
  intro F φ
  refine ⟨not_determinesOn_of_pair (s := (true, false)) (t := (true, true)) trivial trivial rfl
      (by decide) (by simp [φ]),
    not_determinesOn_of_pair (s := (false, true)) (t := (true, true)) trivial trivial rfl
      (by decide) (by simp [φ]), ?_⟩
  rw [determinesOn_iff]
  intro s t _ _ he
  have : s = t := by
    obtain ⟨a, b⟩ := s; obtain ⟨c, d⟩ := t; simp only [Prod.mk.injEq] at he ⊢; exact he
  subst this; exact Iff.rfl

/-- **Separate images lose joint possibilities.** On the diagonal family the product of the two
readout images contains `(true, false)`, which no account realizes. -/
theorem separate_images_lose_joint :
    let O : Type := Bool
    let f : O → Bool := id
    let g : O → Bool := id
    (true, false) ∈ (Set.range f) ×ˢ (Set.range g) ∧ ¬ Relation.Map Eq f g true false := by
  intro O f g
  refine ⟨⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩, ?_⟩
  rintro ⟨o, o', h, h1, h2⟩; subst h; simp only [f, g, id] at h1 h2; rw [h1] at h2; cases h2

/-- **Rejoin by key (pinned criterion).** The keyed rejoin equals the joint image exactly under
mixing closure. -/
theorem rejoin_recovers_iff {O : Type u} {K : Type v} {X : Type w} {Y : Type u}
    (key : O → K) (f : O → X) (g : O → Y) :
    Cascade.Reconstruction.NoSpurious key f g ↔ Cascade.Reconstruction.MixingClosed key f g :=
  Cascade.Reconstruction.noSpurious_iff_mixingClosed key f g

/-! ## Minimal records and changes (I13 partial) -/

/-- **Incomparable determining records** (repair r2: the c1 statement used an injective second
record, so the first factored through it; case-application finding F11). On `Fin 4` with query
"below 2", `r₁` (merges 0 and 1) and `r₂` (merges 2 and 3) both determine the query, and neither
factors through the other. So determining records are not totally ordered by factoring.

This does **not** show that a coarsest determining record can fail to exist: the query's indicator
is always one, and here `decide (s.val < 2)` factors through both `r₁` and `r₂`
(`indicator_coarsest`). (Revision r3, pre-freeze; review F01: the r2 docstring claimed the
coarsest determining record "need not exist", which is false.) -/
theorem incomparable_determining_records :
    let F : Fin 4 → Prop := fun _ => True
    let φ : Fin 4 → Prop := fun s => s.val < 2
    let r₁ : Fin 4 → Nat := fun s => if s.val < 2 then 0 else s.val
    let r₂ : Fin 4 → Nat := fun s => if s.val < 2 then s.val else 2
    DeterminesOn F r₁ φ ∧ DeterminesOn F r₂ φ ∧
      (¬ ∃ g : Nat → Nat, ∀ s, r₁ s = g (r₂ s)) ∧ (¬ ∃ g : Nat → Nat, ∀ s, r₂ s = g (r₁ s)) := by
  intro F φ r₁ r₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [determinesOn_iff]; intro s t _ _ he
    fin_cases s <;> fin_cases t <;> simp_all [r₁, φ]
  · rw [determinesOn_iff]; intro s t _ _ he
    fin_cases s <;> fin_cases t <;> simp_all [r₂, φ]
  · rintro ⟨g, hg⟩
    have h2 := hg 2; have h3 := hg 3
    simp [r₁, r₂] at h2 h3; omega
  · rintro ⟨g, hg⟩
    have h0 := hg 0; have h1 := hg 1
    simp [r₁, r₂] at h0 h1; omega

/-- **The query's indicator is the coarsest determining record** (revision r3, pre-freeze; review
F01). For any family `F` and query `φ`, the Boolean indicator of `φ` determines `φ` on `F`, and for
every record `r` that determines `φ` on `F` the indicator factors through `r` on `F`. The indicator is
the answer itself; this is why unrestricted minimality of determining records has no content. -/
theorem indicator_coarsest {γ : Type w} (F : σ → Prop) (φ : σ → Prop) :
    DeterminesOn F (fun s => @decide (φ s) (Classical.propDecidable _)) φ ∧
      ∀ r : σ → γ, DeterminesOn F r φ →
        ∃ g : γ → Bool, ∀ s, F s → @decide (φ s) (Classical.propDecidable _) = g (r s) := by
  classical
  refine ⟨?_, fun r hr => ?_⟩
  · rw [determinesOn_iff]
    intro s t _ _ he
    have h1 := @decide_eq_true_iff (φ s) (Classical.propDecidable _)
    have h2 := @decide_eq_true_iff (φ t) (Classical.propDecidable _)
    rw [← h1, ← h2, he]
  · rw [determinesOn_iff] at hr
    refine ⟨fun c => @decide (∃ t, F t ∧ r t = c ∧ φ t) (Classical.propDecidable _),
      fun s hs => ?_⟩
    have key : φ s ↔ ∃ t, F t ∧ r t = r s ∧ φ t :=
      ⟨fun hφ => ⟨s, hs, rfl, hφ⟩, fun ⟨t, ht, he, hφt⟩ => (hr t s ht hs he).mp hφt⟩
    simp only [key]

/-- **A change descends through a readout under a commuting premise** (revision r3, pre-freeze;
review F03). If on `F` the readout after the change `T` is `T'` of the readout before it, then the
post-change readout factors through the pre-change readout on `F`, and the pre-change readout
determines every query "the post-change readout is `c`". The commuting premise is supplied, not
derived. -/
theorem change_descends_of_commute {F : σ → Prop} {T : σ → σ} {obs : σ → β}
    (hc : ∃ T' : β → β, ∀ s, F s → obs (T s) = T' (obs s)) :
    (∃ g : β → β, ∀ s, F s → obs (T s) = g (obs s)) ∧
      ∀ c : β, DeterminesOn F obs (fun s => obs (T s) = c) := by
  obtain ⟨T', hT'⟩ := hc
  refine ⟨⟨T', hT'⟩, fun c => ?_⟩
  rw [determinesOn_iff]
  intro s t hs ht he
  rw [hT' s hs, hT' t ht, he]

/-- **Commuting is determination** (revision r4, pre-freeze; review F03/N4). For a nonempty
readout type, the pre-change readout determines every query "the post-change readout is `c`" exactly
when a commuting `T'` exists on the family. So `change_descends_of_commute` restates its premise in
its first conjunct; the content is this equivalence. The converse is the reviewer's S4 proof.
Both sides take the commuting premise or the determination as given; neither says that a case
supplies it. The `Nonempty β` hypothesis excludes only the degenerate case of an empty readout
type `β` (which forces an empty `σ`, where both sides hold trivially); it is not needed for the
equivalence (1March05 review), and the frozen statement keeps it. -/
theorem commute_iff_determines [Nonempty β] {F : σ → Prop} {T : σ → σ} {obs : σ → β} :
    (∃ T' : β → β, ∀ s, F s → obs (T s) = T' (obs s)) ↔
      ∀ c : β, DeterminesOn F obs (fun s => obs (T s) = c) := by
  constructor
  · exact fun h => (change_descends_of_commute h).2
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ t, F t ∧ obs t = v then obs (T hv.choose) else Classical.arbitrary β,
      fun s hs => ?_⟩
    have hv : ∃ t, F t ∧ obs t = obs s := ⟨s, hs, rfl⟩
    simp only [hv, dite_true]
    have hd := (determinesOn_iff _ _ _).mp (h (obs (T s)))
    exact ((hd s hv.choose hs hv.choose_spec.1 hv.choose_spec.2.symm).mp rfl).symm

/-- **Without the commuting premise the change need not descend** (revision r3, pre-freeze; review
F03 control). Accounts `Fin 3`, readout "is it `0`" (merging `1` and `2`), change `T` sending `1` to
`0` and fixing the others. Accounts `1` and `2` share the pre-change readout and differ after the
change, so the pre-change readout does not determine "post-change readout is `true`", and no
commuting `T'` exists. -/
theorem change_not_descends_without_commute :
    let obs : Fin 3 → Bool := fun s => decide (s = 0)
    let T : Fin 3 → Fin 3 := fun s => if s = 1 then 0 else s
    ¬ DeterminesOn (fun _ => True) obs (fun s => obs (T s) = true) ∧
      ¬ ∃ T' : Bool → Bool, ∀ s, obs (T s) = T' (obs s) := by
  intro obs T
  have hd : ¬ DeterminesOn (fun _ => True) obs (fun s => obs (T s) = true) :=
    not_determinesOn_of_pair (s := 1) (t := 2) trivial trivial (by decide) (by decide) (by decide)
  refine ⟨hd, fun ⟨T', hT'⟩ => ?_⟩
  have h1 := hT' 1; have h2 := hT' 2
  have e1 : obs (T 1) = true := by decide
  have e2 : obs (T 2) = false := by decide
  have o1 : obs 1 = false := by decide
  have o2 : obs 2 = false := by decide
  rw [e1, o1] at h1; rw [e2, o2] at h2; rw [← h1] at h2; cases h2

/-- **Same visible effect, different change.** Two changes of `Bool` accounts, identity and
negation, have the same effect on the constant readout and differ on accounts. -/
theorem same_visible_effect_different_change :
    let obs : Bool → Unit := fun _ => ()
    (∀ s, obs (id s) = obs (!s)) ∧ (fun s : Bool => s) ≠ (fun s => !s) := by
  intro obs
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have := congrFun h true; cases this

end CascadeGen9.BookI.Determination
