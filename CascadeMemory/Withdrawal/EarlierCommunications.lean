import CascadeMemory.Inquiry.Revision.Justification
import CascadeMemory.Withdrawal.Exclusion

/-!
# Earlier communications that a withdrawal undoes

A communication makes several claims at a moment, each a set of situations said to contain the actual one, on the
grounds in the stock of that moment. Withdrawing grounds undoes those of its claims that were warranted then and are not
warranted without them; they are the claims each of whose least warrants meets the withdrawal (`mem_undone_iff`). A
ground may be a premise or a report. In both cases withdrawing `g` undoes a claim exactly when `g` lies in every support
then held (`mem_undone_premise_iff`, `mem_undone_report_iff`), but the tests differ: a report that carries two premises
can lie in every support when neither premise does (`report_undoes_more`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Support Inquiry.Revision.Justification

variable {T M G P : Type}

/-- What is said at a moment: each claim is a set of situations said to contain the actual one. -/
structure Communication (T M : Type) where
  moment : T
  claims : Set (Set M)

/-- The sets of grounds that warrant the claim `c`, when a set `D` of grounds puts the premises `carried D` in force.
`carried` is the identity when the grounds are the premises, and gives everything the reports justify when they are
reports. -/
def WarrantingSets (base : Set M) (prem : P → M → Prop) (carried : Set G → Set P) (c : Set M) : Set (Set G) :=
  {D | fam base prem (carried D) ⊆ c}

/-- The claims of `v` that were warranted by the grounds of its moment and are not warranted without `W`. -/
def undone (base : Set M) (prem : P → M → Prop) (carried : Set G → Set P) (stock : T → Set G) (v : Communication T M)
    (W : Set G) : Set (Set M) :=
  {c ∈ v.claims | stock v.moment ∈ WarrantingSets base prem carried c ∧
    stock v.moment \ W ∉ WarrantingSets base prem carried c}

variable {base : Set M} {prem : P → M → Prop} {carried : Set G → Set P} {stock : T → Set G} {v : Communication T M}
  {c : Set M}

theorem mem_undone_iff (hm : Monotone carried)
    (hs : MinComplete (WarrantingSets base prem carried c) (stock v.moment))
    (W : Set G) : c ∈ undone base prem carried stock v W ↔
      c ∈ v.claims ∧ stock v.moment ∈ WarrantingSets base prem carried c ∧
        ∀ S ∈ Grounds (WarrantingSets base prem carried c) (stock v.moment), (S ∩ W).Nonempty := by
  have hU : IsUpperSet (WarrantingSets base prem carried c) := fun _ _ h hD => (fam_anti (hm h)).trans hD
  rw [← dies_iff hU hs]
  rfl

theorem mem_undone_premise_iff {stock : T → Set P} (hs : (stock v.moment).Finite) (g : P) :
    c ∈ undone base prem id stock v {g} ↔ c ∈ v.claims ∧ Excludes base prem id cᶜ (stock v.moment) ∧
      ∀ S, IsSupport base prem id cᶜ (stock v.moment) S → g ∈ S := by
  have h : WarrantingSets base prem id c = Excluding base prem id cᶜ := by
    ext D; simp [WarrantingSets, Excluding, Excludes, Set.subset_def]
  rw [mem_undone_iff monotone_id (minComplete_of_finite _ hs), h]
  simp only [Set.inter_singleton_nonempty]
  rfl

theorem mem_undone_report_iff {J : JInquiry M G} (hs : (stock v.moment).Finite) (g : G) :
    c ∈ undone J.base J.content (fun D => {t | In J D t}) stock v {g} ↔
      c ∈ v.claims ∧ Inquiry.Revision.Justification.fam J (stock v.moment) ⊆ c ∧
        ∀ S ⊆ stock v.moment, Inquiry.Revision.Justification.fam J S ⊆ c →
          (∀ R ⊂ S, ¬ Inquiry.Revision.Justification.fam J R ⊆ c) → g ∈ S := by
  rw [mem_undone_iff (fun _ _ h _ ht => Inquiry.Revision.Justification.Derives.mono ht h) (minComplete_of_finite _ hs)]
  simp only [Set.inter_singleton_nonempty, Grounds, IsGround, Set.mem_ofPred_eq, and_imp]
  rfl

theorem report_undoes_more : ∃ (J : JInquiry Bool (Fin 3)) (v : Communication Unit Bool) (c : Set Bool),
    c ∈ undone J.base J.content (fun D => {t | In J D t}) (fun _ => {0}) v {0} ∧
      ∀ g, c ∉ undone J.base J.content id (fun _ => {t | In J {0} t}) v {g} := by
  let J : JInquiry Bool (Fin 3) := ⟨Set.univ, fun t m => t = 0 ∨ m = true, fun t => if t = 0 then ∅ else {{0}}⟩
  have h : ∀ t, In J {0} t := fun t => by
    by_cases ht : t = 0
    · exact .asserted ht
    · exact .derived (A := {0}) (by simp [J, ht]) fun s hs => .asserted hs
  have h' : ∀ t, ¬ In J ({0} \ {0}) t := fun t ht => by
    induction ht with
    | asserted h => exact h.2 h.1
    | @derived t A hA _ ih =>
      by_cases ht : t = 0
      · simp [J, ht] at hA
      · exact ih 0 (by simp_all [J])
  refine ⟨J, ⟨(), {{true}}⟩, {true}, ⟨Set.mem_singleton _, fun m hm => ?_, fun hs => ?_⟩,
    fun g hg => hg.2.2 fun m hm => ?_⟩
  · simpa [J] using hm.2 1 (h 1)
  · exact absurd (hs (a := false) ⟨trivial, fun t ht => (h' t ht).elim⟩) (by simp)
  · by_cases hg1 : g = 1
    · simpa [J] using hm.2 2 ⟨h 2, by simp [hg1]⟩
    · simpa [J] using hm.2 1 ⟨h 1, by simpa using Ne.symm hg1⟩

end Cascade.Withdrawal
