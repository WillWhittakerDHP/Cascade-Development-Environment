import CascadeMemory.Histories.JointReturns.DeterministicRuns

/-!
# Joint returns of deterministic parts that may stop

Without asking that the parts execute their whole words, some joint word has a joint return exactly when there are two
consistent cuts, one before the other, at which both presents are defined and equal (`exists_jointReturns_iff_cuts`).
`exists_jointReturns_iff_blocks_of_partial` says this by blocks: each of the two cuts has its two sides in one block.
If only one part moves between the cuts (`b₁ = b₂`), this is a return of that part within a block, at a position of
which the idle part still has a present.

If two parts share exactly one occurrence and each returns, some joint word has a joint return
(`jointReturns_of_one_shared`).

For one given joint word, `jointReturns_iff` does need the whole runs
(`Examples.DeadComponent.jointReturns_iff_needs_full_run`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.DeterministicRuns

open OrderedCuts BlockReturns
open DeterministicComposition (CompReturns DLTS DLTS.exec JointReturns JointWord P jointPresent present)

variable {L σ τ : Type}

theorem optPair_return_iff {p q : Option σ × Option τ} :
    ((optPair p).isSome ∧ optPair p = optPair q) ↔ p.1.isSome ∧ p.2.isSome ∧ p = q := by
  obtain ⟨_ | s, _ | t⟩ := p <;> obtain ⟨_ | s', _ | t'⟩ := q <;> simp [optPair]

theorem exists_jointReturns_iff_cuts (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v : List L}
    (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      ∃ c₁ c₂, c₁ < c₂ ∧ ConsistentCut (P A) (P B) u v c₁ ∧ ConsistentCut (P A) (P B) u v c₂ ∧
        (present S u c₁.1).isSome ∧ (present T v c₁.2).isSome ∧
        (present S u c₁.1, present T v c₁.2) = (present S u c₂.1, present T v c₂.2) := by
  rw [← exists_word_pair_iff (P A) (P B) hu hv hj]
  refine exists_congr fun w => and_congr_right fun hw => exists₂_congr fun k₁ k₂ => ?_
  rw [jointPresent_eq A B S T hw, jointPresent_eq A B S T hw, optPair_return_iff]
  rfl

theorem exists_jointReturns_iff_blocks_of_partial (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : proj (P B) u = proj (P A) v) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      ∃ a₁ a₂ b₁ b₂, a₁ ≤ a₂ ∧ a₂ ≤ u.length ∧ b₁ ≤ b₂ ∧ b₂ ≤ v.length ∧ (a₁ < a₂ ∨ b₁ < b₂) ∧
        block (P A) (P B) u a₁ = block (P A) (P B) v b₁ ∧ block (P A) (P B) u a₂ = block (P A) (P B) v b₂ ∧
        (present S u a₁).isSome ∧ (present T v b₁).isSome ∧
        present S u a₁ = present S u a₂ ∧ present T v b₁ = present T v b₂ := by
  have hj' : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v := by
    rw [shared_eq_proj_right _ _ hu, shared_eq_proj_left _ _ hv, hj]
  rw [exists_jointReturns_iff_cuts A B S T hu hv hj']
  simp only [consistentCut_iff_block _ _ hj', IsCut, Prod.exists, Prod.lt_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, h, h₁, h₂, h₃⟩
    exact ⟨a₁, a₂, b₁, b₂, by omega, h₂.1.1, by omega, h₂.1.2, by omega, h₁.2, h₂.2, h₃⟩
  · rintro ⟨a₁, a₂, b₁, b₂, h, h', g, g', hne, e₁, e₂, h₃⟩
    exact ⟨a₁, b₁, a₂, b₂, by omega, ⟨by omega, e₁⟩, ⟨by omega, e₂⟩, h₃⟩

theorem jointReturns_of_one_shared (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : proj (P B) u = proj (P A) v)
    (h1 : (proj (P B) u).length = 1)
    (hS : CompReturns S u) (hT : CompReturns T v) :
    ∃ w, JointWord A B u v w ∧ JointReturns A B S T w := by
  have hj' : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v := by
    rw [shared_eq_proj_right _ _ hu, shared_eq_proj_left _ _ hv, hj]
  obtain ⟨a₁, a₂, ha, ha₂, sa, ea⟩ := hS
  obtain ⟨b₁, b₂, hb, hb₂, sb, eb⟩ := hT
  -- the state after the empty prefix is always defined
  obtain ⟨c₁, c₂, h, h₁, h₂, d, e, x, y⟩ := exists_cuts_of_one_shared (P A) (P B)
    (D := fun a => (present S u a).isSome) (E := fun b => (present T v b).isSome) hj'
    (by rwa [shared_eq_proj_right _ _ hu]) (by simp [present, DLTS.exec]) (by simp [present, DLTS.exec])
    ha ha₂ hb hb₂ sa (ea ▸ sa) sb (eb ▸ sb)
  exact (exists_jointReturns_iff_cuts A B S T hu hv hj').2 ⟨c₁, c₂, h, h₁, h₂, d, e, Prod.ext
    (x.elim (congrArg (present S u)) fun x => by simp only [x.1, x.2, ea])
    (y.elim (congrArg (present T v)) fun y => by simp only [y.1, y.2, eb])⟩

/-! ## `jointReturns_iff` fails for a run that stops

`S` can do nothing, `u = [true, true]` and `v = []`.  Along the joint word `[true, true]` the `jointState` is the same,
undefined, at prefixes 1 and 2. -/

namespace Examples.DeadComponent

/-- A component that can do nothing. -/
def Dead : DLTS Unit Bool where
  init := ()
  δ := fun _ _ => none

/-- `A` takes `true`, `B` takes `false`; nothing shared. -/
def Aa : Bool → Bool := fun b => b
def Bb : Bool → Bool := fun b => !b

theorem jointReturns_iff_needs_full_run :
    JointWord Aa Bb [true, true] [] [true, true] ∧
    (jointState (P Aa) (P Bb) (present Dead [true, true]) (present Dead ([] : List Bool))
        [true, true] 1 =
      jointState (P Aa) (P Bb) (present Dead [true, true]) (present Dead ([] : List Bool))
        [true, true] 2) ∧
    ¬ JointReturns Aa Bb Dead Dead [true, true] := by
  refine ⟨⟨by decide, rfl, rfl⟩, by decide, ?_⟩
  rintro ⟨i, j, hij, hj, hs, he⟩
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> interval_cases i <;> revert hs he <;> decide

end Examples.DeadComponent

end Cascade.Histories.JointReturns.DeterministicRuns
