import Cascade.Bracket
import Cascade.Support
import Cascade.Language.Canonical
import Cascade.Language.Locality
import Cascade.Language.Explain
import Research.B1B90.ExplainCopy

/-!
# B1-A04 critic-1 — checks on the lead's C6, C7, C8

Research Lean, not adopted.  Cascade 1.0.1.
-/

namespace B1A04C1

section C6
variable {M : Type*}

/-- **C6, sharpened: `True ∈ Q` is idle.**  For a nonempty finite list and a conjunction-closed
class, meet-closed possibility gives a member deciding possibility. -/
theorem member_decider_of_meet_closed {Q : Set (M → Prop)}
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, (fun x => q x ∧ q' x) ∈ Q) (Γ : List M) (hne : Γ ≠ [])
    (hP : ∀ q ∈ Q, ∀ q' ∈ Q, (∃ m ∈ Γ, q m) → (∃ m ∈ Γ, q' m) → ∃ m ∈ Γ, q m ∧ q' m) :
    ∃ t ∈ Γ, ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t := by
  classical
  by_contra hno
  have hbad : ∀ m ∈ Γ, ∃ q ∈ Q, (∃ m' ∈ Γ, q m') ∧ ¬ q m := by
    intro m hm
    by_contra hc
    apply hno
    refine ⟨m, hm, fun q hq => ⟨fun hp => ?_, fun hqm => ⟨m, hm, hqm⟩⟩⟩
    by_contra hqm
    exact hc ⟨q, hq, hp, hqm⟩
  have key : ∀ l : List M, l ≠ [] → (∀ m ∈ l, m ∈ Γ) →
      ∃ q ∈ Q, (∃ m' ∈ Γ, q m') ∧ ∀ m ∈ l, ¬ q m := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _ hl
      obtain ⟨q', hq', hpq', hna⟩ := hbad a (hl a List.mem_cons_self)
      by_cases hl0 : l = []
      · subst hl0
        exact ⟨q', hq', hpq', fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hna
          · exact absurd hm List.not_mem_nil⟩
      obtain ⟨q, hq, hpq, hnl⟩ := ih hl0 fun m hm => hl m (List.mem_cons_of_mem _ hm)
      refine ⟨_, hQ q hq q' hq', hP q hq q' hq' hpq hpq', ?_⟩
      intro m hm hc
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hna hc.2
      · exact hnl m hm hc.1
  obtain ⟨q, -, ⟨m, hm, hqm⟩, hall⟩ := key Γ hne fun m hm => hm
  exact hall m hm hqm

/-- **C6, finiteness is needed.**  On `ℕ` with the class of up-rays `{x | n ≤ x}` (contains `True`,
closed under conjunction), possibility over all of `ℕ` is meet-closed, yet no point decides
possibility. -/
theorem no_decider_infinite :
    let Q : Set (ℕ → Prop) := {q | ∃ n, q = fun x => n ≤ x}
    (fun _ => True) ∈ Q ∧ (∀ q ∈ Q, ∀ q' ∈ Q, (fun x => q x ∧ q' x) ∈ Q) ∧
    (∀ q ∈ Q, ∀ q' ∈ Q, (∃ m ∈ (Set.univ : Set ℕ), q m) → (∃ m ∈ (Set.univ : Set ℕ), q' m) →
        ∃ m ∈ (Set.univ : Set ℕ), q m ∧ q' m) ∧
    ¬ ∃ t : ℕ, ∀ q ∈ Q, (∃ m ∈ (Set.univ : Set ℕ), q m) ↔ q t := by
  intro Q
  refine ⟨⟨0, funext fun x => propext ⟨fun _ => Nat.zero_le x, fun _ => trivial⟩⟩, ?_, ?_, ?_⟩
  · rintro q ⟨n, rfl⟩ q' ⟨n', rfl⟩
    exact ⟨max n n', funext fun x => propext (by simp [max_le_iff])⟩
  · rintro q ⟨n, rfl⟩ q' ⟨n', rfl⟩ - -
    exact ⟨max n n', trivial, le_max_left _ _, le_max_right _ _⟩
  · rintro ⟨t, ht⟩
    have := (ht _ ⟨t + 1, rfl⟩).1 ⟨t + 1, trivial, le_rfl⟩
    exact Nat.lt_irrefl t this

end C6

section C7
open Cascade.Language Cascade.Language.OddCycle

/-- **C7's docstring: the infinite analogue fails *relative to the family*, but the cited witness
`OddCycle.upset_not_definable` is about definability over all interpretations.**  This is the
relative witness: in the family `odd cycles ∪ {edge}`, the up-set of the odd cycles is upward closed
within the family, yet no positive existential sentence agrees with it on the family. -/
theorem relative_not_definable :
    let Γ : Set (Interp sig ℕ) := family ∪ {edge.toInterp}
    let P : Interp sig ℕ → Prop := fun I => ∃ J ∈ family, HomLE J I
    (∀ x ∈ Γ, ∀ y ∈ Γ, HomLE x y → P x → P y) ∧
      ¬ ∃ φ : Formula sig, φ.PosEx ∧ ∀ I ∈ Γ, (sat I Assign.empty φ ↔ P I) := by
  intro Γ P
  refine ⟨fun x _ y _ hxy ⟨J, hJ, hJx⟩ => ?_, ?_⟩
  · obtain ⟨f⟩ := hJx; obtain ⟨g⟩ := hxy; exact ⟨J, hJ, ⟨g.comp f⟩⟩
  · rintro ⟨φ, hφ, hdef⟩
    have hall : ∀ I ∈ family, sat I Assign.empty φ := fun I hI =>
      (hdef I (Or.inl hI)).2 ⟨I, hI, HomLE.refl I⟩
    have hedge := (forall_iff φ hφ).1 hall
    obtain ⟨J, hJ, hJe⟩ := (hdef _ (Or.inr rfl)).1 hedge
    exact not_bottoms ⟨edge_le, J, hJ, hJe⟩

end C7

section C8
open Cascade.Language Cascade.Support

variable {σ : Signature}


end C8
end B1A04C1
