import CascadeMemory.Choice.Transversal.ExactConverses
import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests

/-!
# Disturbing tests redescribed so the hitting theorem applies

States `S`, readings `r i : S → O`, effects `e i : S → S`. A history `(τ, i)`
is the non-disturbing test `hist r e (τ, i) s = r i (after e τ s)`. Reading a sequence `σ` in order
(`readSeq`) has the same cells as reading all histories of its nonempty prefixes (`prefSet σ`),
so sequence sufficiency is an instance of `sufficient_iff_hits` over histories (`seqSufficient_iff_hits`), and is
monotone under prefix extension (`seqSufficient_mono_prefix`). The `ExactConverses.tEx` example is the order
`[b, a]`; the order `[a, b]` is sufficient, and so is `[a]` (`order_lost`). Under non-disturbing effects, history tests
depend only on the last test and every joint observation that reads exactly the chosen tests in some order satisfies
`MeetAt` (`meetAt_ordered_of_nonDisturbing`).
-/

namespace Cascade.Choice.Transversal.Redescription

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal ExactConverses

/-! ## Histories -/

section Histories

variable {S ι O : Type}

open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model after preset)

/-- The history test `(τ, i)`: perform `τ` (only its effects matter), then read test `i`. -/
def hist (r : ι → S → O) (e : ι → S → S) : List ι × ι → S → O :=
  fun h s => r h.2 (after e h.1 s)

/-- Reading a sequence in order: the record of every reading, each after the earlier effects. -/
def readSeq (r : ι → S → O) (e : ι → S → S) (σ : List ι) (s : S) : List O := (Model.mk r e).run (preset σ) s

theorem readSeq_nil (r : ι → S → O) (e : ι → S → S) (s : S) : readSeq r e [] s = [] := rfl

theorem readSeq_cons (r : ι → S → O) (e : ι → S → S) (i : ι) (σ : List ι) (s : S) :
    readSeq r e (i :: σ) s = r i s :: readSeq r e σ (e i s) := rfl

/-- The histories of the nonempty prefixes of `σ`. -/
def prefSet : List ι → Set (List ι × ι)
  | [] => ∅
  | i :: σ => insert ([], i) ((fun h => (i :: h.1, h.2)) '' prefSet σ)

theorem mem_prefSet_iff (σ : List ι) (h : List ι × ι) : h ∈ prefSet σ ↔ h.1 ++ [h.2] <+: σ := by
  induction σ generalizing h with
  | nil => simp [prefSet]
  | cons i σ ih =>
    obtain ⟨τ, j⟩ := h
    simp only [prefSet, Set.mem_insert_iff, Set.mem_image, Prod.mk.injEq, List.prefix_cons_iff]
    cases τ with
    | nil =>
      simp only [List.nil_append, List.cons_ne_nil, false_or, List.cons.injEq, true_and]
      constructor
      · rintro (h | ⟨_, -, h1, -⟩)
        · exact ⟨[], ⟨h, rfl⟩, List.nil_prefix⟩
        · exact h1.elim
      · rintro ⟨t, ⟨h, -⟩, -⟩
        exact Or.inl h
    | cons k τ =>
      simp only [List.cons_append, List.cons_ne_nil, false_or, List.cons.injEq, false_and]
      constructor
      · rintro ⟨⟨τ', j'⟩, hm, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨τ' ++ [j'], ⟨rfl, rfl⟩, (ih _).1 hm⟩
      · rintro ⟨t, ⟨rfl, rfl⟩, ht⟩
        exact ⟨(τ, j), (ih _).2 ht, ⟨rfl, rfl⟩, rfl⟩

variable (r : ι → S → O) (e : ι → S → S)

theorem readSeq_eq_iff (σ : List ι) (x y : S) :
    readSeq r e σ x = readSeq r e σ y ↔ ∀ h ∈ prefSet σ, hist r e h x = hist r e h y := by
  simp only [readSeq, Model.run_preset_eq_iff, mem_prefSet_iff, Prod.forall]
  rfl

/-- The sequential cell of `x` in `Γ`: initial states whose in-order record matches `x`'s. -/
def seqCell (σ : List ι) (Γ : Set S) (x : S) : Set S :=
  {y | y ∈ Γ ∧ readSeq r e σ y = readSeq r e σ x}

/-- The sequence `σ`, performed in order, suffices for `I` on `Γ`. -/
def SeqSufficient (I : Issue S) (σ : List ι) (Γ : Set S) : Prop :=
  ∀ x ∈ Γ, seqCell r e σ Γ x ∈ I

theorem seqCell_eq_jointCell (σ : List ι) (Γ : Set S) (x : S) :
    seqCell r e σ Γ x = jointCell (hist r e) (prefSet σ) Γ x := by
  ext y
  simp only [seqCell, jointCell, Set.mem_setOf_eq, readSeq_eq_iff]

theorem seqSufficient_iff_sufficient {I : Issue S} (σ : List ι) (Γ : Set S) :
    SeqSufficient r e I σ Γ ↔ Sufficient I (hist r e) (prefSet σ) Γ := by
  simp only [SeqSufficient, Sufficient, seqCell_eq_jointCell]

theorem seqSufficient_iff_hits {I : Issue S} (hI : IsLowerSet I) (σ : List ι) (Γ : Set S) :
    SeqSufficient r e I σ Γ ↔
      ∀ T ⊆ Γ, T.Nonempty → T ∉ I → ∃ h, h.1 ++ [h.2] <+: σ ∧ Breaks (hist r e) h T := by
  rw [seqSufficient_iff_sufficient, sufficient_iff_hits hI]
  simp only [mem_prefSet_iff]

theorem prefSet_mono {σ σ' : List ι} (h : σ <+: σ') : prefSet σ ⊆ prefSet σ' := by
  intro p hp
  rw [mem_prefSet_iff] at hp ⊢
  exact hp.trans h

theorem seqSufficient_mono_prefix {I : Issue S} (hI : IsLowerSet I) {σ σ' : List ι} {Γ : Set S}
    (h : σ <+: σ') (hs : SeqSufficient r e I σ Γ) : SeqSufficient r e I σ' Γ := by
  rw [seqSufficient_iff_sufficient] at hs ⊢
  exact sufficient_mono hI (prefSet_mono h) hs

/-! ### Non-disturbing effects: history tests depend only on the last test -/

/-- Effects leave every reading unchanged. -/
def NonDisturbing : Prop := ∀ i j s, r j (e i s) = r j s

variable {r e}

theorem hist_of_nonDisturbing (hnd : NonDisturbing r e) (h : List ι × ι) (s : S) :
    hist r e h s = r h.2 s := by
  obtain ⟨τ, j⟩ := h
  induction τ generalizing s with
  | nil => rfl
  | cons i τ ih =>
    show r j (after e τ (e i s)) = r j s
    exact (ih (e i s)).trans (hnd i j s)

theorem readSeq_eq_iff_of_nonDisturbing (hnd : NonDisturbing r e) (σ : List ι) (x y : S) :
    readSeq r e σ x = readSeq r e σ y ↔ ∀ i ∈ σ, r i x = r i y :=
  Model.run_preset_eq_iff_of_read_effect (M := .mk r e) hnd

theorem seqSufficient_iff_of_nonDisturbing {I : Issue S} (hnd : NonDisturbing r e) (σ : List ι)
    (Γ : Set S) : SeqSufficient r e I σ Γ ↔ Sufficient I r {i | i ∈ σ} Γ := by
  rw [seqSufficient_iff_sufficient]
  exact sufficient_congr fun x _ y _ => by
    rw [← readSeq_eq_iff, readSeq_eq_iff_of_nonDisturbing hnd]; rfl

/-! ### Ordered joint observations and the meet condition -/

variable (r e)

/-- A disturbing joint observation obtained by fixing an order `ord J` for each choice `J`. -/
def ordered (ord : Set ι → List ι) : Set ι → S → List O := fun J => readSeq r e (ord J)

variable {r e}

theorem meetAt_ordered_of_nonDisturbing (hnd : NonDisturbing r e) (ord : Set ι → List ι)
    (hord : ∀ J i, i ∈ ord J ↔ i ∈ J) (J : Set ι) (Γ : Set S) : MeetAt (ordered r e ord) J Γ := by
  intro x _ y _
  simp only [ordered, readSeq_eq_iff_of_nonDisturbing hnd, hord, Set.mem_singleton_iff,
    forall_eq]

/-! ### The `ExactConverses.tEx` example as two orders -/

/-- Two tests on `S = Bool`: `a = false` reads the state and leaves it; `b = true` reads `false`
and resets the state to `false`. -/
def rEx : Bool → Bool → Bool := fun i s => if i then false else s
def eEx : Bool → Bool → Bool := fun i s => if i then false else s

theorem ex_ab_sufficient :
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false, true] Set.univ := by
  intro x _
  refine ⟨x, fun w hw => ?_⟩
  have h : readSeq rEx eEx [false, true] w = readSeq rEx eEx [false, true] x := hw.2
  simpa [readSeq_nil, readSeq_cons, rEx, eEx] using h

theorem ex_ba_not_sufficient :
    ¬ SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [true, false] Set.univ := by
  intro h
  obtain ⟨a, ha⟩ := h false trivial
  have h1 : id true = a := ha true ⟨trivial, by simp [readSeq_nil, readSeq_cons, rEx, eEx]⟩
  have h2 : id false = a := ha false ⟨trivial, rfl⟩
  exact absurd (h1.trans h2.symm) (by decide)

theorem ex_a_sufficient :
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false] Set.univ := by
  intro x _
  refine ⟨x, fun w hw => ?_⟩
  have h : readSeq rEx eEx [false] w = readSeq rEx eEx [false] x := hw.2
  simpa [readSeq_nil, readSeq_cons, rEx, eEx] using h

theorem tEx_cells_eq_ba (x y : Bool) :
    (tEx {false} x = tEx {false} y ↔ readSeq rEx eEx [false] x = readSeq rEx eEx [false] y) ∧
    (tEx {false, true} x = tEx {false, true} y ↔
      readSeq rEx eEx [true, false] x = readSeq rEx eEx [true, false] y) := by
  simp [tEx_false, tEx_both, readSeq_nil, readSeq_cons, rEx, eEx]

theorem order_lost :
    {i | i ∈ [false, true]} = ({false, true} : Set Bool) ∧
    {i | i ∈ [true, false]} = ({false, true} : Set Bool) ∧
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false] Set.univ ∧
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false, true] Set.univ ∧
    ¬ SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [true, false] Set.univ ∧
    ¬ ([false] <+: [true, false]) := by
  refine ⟨?_, ?_, ex_a_sufficient, ex_ab_sufficient, ex_ba_not_sufficient, ?_⟩
  · ext i; simp
  · ext i; simp [or_comm]
  · simp

end Histories

end Cascade.Choice.Transversal.Redescription
