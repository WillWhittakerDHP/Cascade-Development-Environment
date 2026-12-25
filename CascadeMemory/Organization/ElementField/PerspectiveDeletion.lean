import CascadeMemory.Organization.ElementField.FieldFormula
import Cascade.Substitution
import Mathlib.Logic.Function.DependsOn

/-!
# Which perspectives can be indispensable

Values are tuples of classifications, one for each perspective.  Suppose the answer is determined.  If
the record reads one perspective, all the rest is replaceable by one per-bearer fact about it, whatever is
deleted beside the licence and the record (`replaceable_of_read`).  If deleting a perspective keeps what the
admissible sets and the record each say about the others, only perspectives the record reads can be
indispensable when every fact may be substituted, also for a joint record or non-rectangular sets
(`indispensable_subset_read`); so they are at most as many as those read.  If deletion
drops every condition that mentions the perspective, the bound fails for facts about a single other
perspective: in `three_indispensable` the records read two perspectives, and each of the three is
indispensable over the view of any one other, for every grammar of facts about it.  For facts about all
the remaining perspectives together the bound still holds, by `replaceable_of_read` with `f` forgetting a
perspective the record does not read.
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.PerspectiveDeletion
open Cascade.Answer Cascade.Substitution

theorem replaceable_of_read {X V W : Type} (f : V → W) (A : X → Set V) (Lic : X → Prop) (R : W → Prop)
    {Rest : Set (X × (X → V))} (hsub : elementFamily A Lic (fun a => R (f a)) ⊆ Rest)
    (hRest : ∀ p ∈ Rest, Lic p.1 ∧ R (f (p.2 p.1))) {x₀ : X}
    (h : Field.Determined (elementFamily A Lic fun a => R (f a)) Prod.fst x₀) :
    Replaceable {φ | ∃ B : X → Set W, φ = fun w => ∀ x, w x ∈ B x}
      (elementFamily A Lic fun a => R (f a)) Rest (fun p x => f (p.2 x)) Prod.fst := by
  have hφ : ∀ p ∈ elementFamily A Lic (fun a => R (f a)), ∀ x, f (p.2 x) ∈ f '' A x :=
    fun p hp x => ⟨_, hp.2.2 x, rfl⟩
  refine ⟨hsub, h.1, _, ⟨⟨fun x => f '' A x, rfl⟩, hφ⟩, x₀, h.1.mono (subset_withFact hsub hφ), ?_⟩
  rintro p ⟨hp, hw⟩
  choose u hu e using hw
  exact h.2 (p.1, u) ⟨(hRest p hp).1, by simpa only [e] using (hRest p hp).2, hu⟩

section Projection
variable {ι : Type} [DecidableEq ι] {V : ι → Type}

/-- What `s` says about the perspectives other than `j`. -/
def forget (j : ι) (s : Set (∀ i, V i)) : Set (∀ i, V i) := {b | ∃ c, Function.update b j c ∈ s}

theorem indispensable_subset_read {X : Type} (A : X → Set (∀ i, V i)) (Lic : X → Prop)
    (R : (∀ i, V i) → Prop) {S : Set ι} (hR : DependsOn R S) {x₀ : X}
    (h : Field.Determined (elementFamily A Lic R) Prod.fst x₀) {U : ι → Type}
    (view : ∀ j, X × (X → ∀ i, V i) → U j) :
    {j | Indispensable Set.univ (elementFamily A Lic R)
      (elementFamily (fun x => forget j (A x)) Lic (· ∈ forget j {a | R a})) (view j) Prod.fst} ⊆ S := by
  rintro j ⟨hsub, hne, hno⟩
  by_contra hj
  refine hno ⟨fun _ => True, ⟨trivial, fun _ _ => trivial⟩, x₀, hne.mono fun p hp => ⟨hsub hp, trivial⟩, ?_⟩
  rintro p ⟨⟨hl, ⟨c, hc⟩, hv⟩, -⟩
  choose u hu using hv
  refine h.2 (p.1, fun x => Function.update (p.2 x) j (u x)) ⟨hl, ?_, hu⟩
  refine (hR fun i hi => ?_).mp hc
  simp [Function.update_of_ne (fun e : i = j => hj (e ▸ hi))]

end Projection

/-- Four bearers and three perspectives.  The records read perspectives `0` and `1` at the answer;
perspective `j` is false at bearer `j + 1`; and a law at bearer `3` links all three.  Only the conditions
whose perspectives all satisfy `K` are kept. -/
def linked (K : Fin 3 → Prop) : Set (Fin 4 × (Fin 4 → Fin 3 → Bool)) :=
  {p | (K 0 → p.2 p.1 0 = true) ∧ (K 1 → p.2 p.1 1 = true) ∧ (∀ j, K j → p.2 j.succ j = false) ∧
    ((∀ j, K j) → p.2 3 0 = true → p.2 3 1 = true → p.2 3 2 = true)}

theorem three_indispensable :
    Field.Determined (linked fun _ => True) Prod.fst 0 ∧
      ∀ (j i : Fin 3) (G : Set ((Fin 4 → Bool) → Prop)), i ≠ j →
        Indispensable G (linked fun _ => True) (linked (· ≠ j)) (fun p x => p.2 x i) Prod.fst := by
  let v (i j : Fin 3) (x : Fin 4) (k : Fin 3) : Bool :=
    k ≠ 2 ∧ (x = 0 ∨ x = j.succ ∧ (if j = 2 then k = i else k ≠ j))
  let w (x : Fin 4) (k : Fin 3) : Bool := k ≠ 2 ∧ (x = 0 ∨ x = 3)
  have ht : ∀ i j, (0, v i j) ∈ linked fun _ => True := by simp only [linked, Set.mem_setOf_eq]; decide
  have hs : ∀ i j, (j.succ, if j = 2 then w else v i j) ∈ linked (· ≠ j) := by
    simp only [linked, Set.mem_setOf_eq]; decide
  refine ⟨⟨⟨_, ht 0 0⟩, ?_⟩, fun j i G hij => indispensable_of_witness ?_ (hs i j) (ht i j) ?_ ?_⟩
  · rintro ⟨l, u⟩ ⟨h0, h1, h2, h3⟩
    have := h2 0; have := h2 1; have := h2 2
    fin_cases l <;> simp_all
  · exact fun p ⟨h0, h1, h2, h3⟩ =>
      ⟨fun _ => h0 trivial, fun _ => h1 trivial, fun k _ => h2 k trivial, fun h => absurd rfl (h j)⟩
  · revert i j; decide
  · exact Fin.succ_ne_zero j

end Cascade.Organization.ElementField.PerspectiveDeletion
