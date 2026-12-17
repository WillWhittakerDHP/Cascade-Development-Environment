import Cascade.Support
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import Research.B1B90.Relevance

/-!
# B1-A05 — question relevance: single-flip relevance, least determining sets, per-instance gates

Research Lean (not adopted).  Book I §14.3 defines an **essential** slot instance at a situation by
single-flip sensitivity over *all* readings of the other instances (`Form.Joint.JInput.Essential`), and
§14.5 calls an instance **needed** when it is essential somewhere on the stratum.  This file isolates
the shape of that notion on a full product `ι → β` and proves four things about it.

1. `B1B90.Relevance.flip_mem_of_determines`, `flip_least_of_finite` (and the direct proof given here
   as an example): when some finite set of coordinates determines `f`, the single-flip coordinates
   are the **least** determining set
   (the abstract form of `Form.Joint.JInput.sameOut_of_agree_essential` and `essential_mem`).
2. `B1B90.Relevance.flip_gate_sound`, `gate_contains_flip`: a per-coordinate gate "accept a supplied reading
   iff it lies in the contract box at every coordinate of `E`" is sound for **every** inhabited contract
   box iff `E` contains the relevant coordinates.  So the §14.5 standard is the least gate that is sound
   without consulting contracts.
3. `Or2.no_exact_gate`: for a fixed contract box, **no** per-coordinate gate is exact.  With two
   coordinates both fixed `true` by contract and the contribution `σ 0 ∨ σ 1`, a reading outside the box
   at one coordinate is harmless and outside at both is not: the alternatives of Book I §9.4 one level up.
4. `flip_relevant_iff_relevant`: for exclusion over a finite premise catalogue, single-flip sensitivity
   over all subcatalogues (the §14.3 notion) is exactly §9.4 **relevance** (in some support), not §9.4
   essentiality (removal from the full catalogue alone).
-/

namespace B1A05

open B1B90.Relevance (Within GateSound Flip Determines)

section Product
variable {ι β γ : Type}

/-! Single-flip relevance of a coordinate `i` on the full product `ι → β` (two readings differing
only at `i` give different values) is `Flip Set.univ f i`, and "`E` determines `f`" (readings
agreeing on `E` give the same value) is `Determines Set.univ f E`: the case `D = Set.univ` of the
family-relative notions of `Research/B1B90/Relevance.lean`.  The product theorems are there:

* every determining set contains every flip coordinate: `flip_mem_of_determines`;
* **least determining set**, given a finite determining set: `flip_least_of_finite`;
* **the flip gate is sound for every inhabited box**: `flip_gate_sound`;
* **a gate sound for every inhabited box contains every flip coordinate** (point contracts expose
  any coordinate it omits): `gate_contains_flip`. -/

/-- **The flip coordinates determine `f`** whenever some finite set does: the direct proof, flipping
one irrelevant coordinate at a time (`flip_least_of_finite` derives it from support theory). -/
example [DecidableEq ι] {f : (ι → β) → γ} (R : Finset ι)
    (hR : Determines Set.univ f ↑R) : Determines Set.univ f {i | Flip Set.univ f i} := by
  intro σ _ σ' _ h
  let τ : Finset ι → ι → β := fun L j => if j ∈ L then σ' j else σ j
  have step : ∀ L : Finset ι, f σ = f (τ L) := by
    intro L
    induction L using Finset.induction_on with
    | empty => simp [τ]
    | insert a L ha ih =>
      rw [ih]
      by_cases hr : Flip Set.univ f a
      · have e : τ L = τ (insert a L) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [τ, ha, h j hr]
          · simp [τ, Finset.mem_insert, hj]
        rw [e]
      · by_contra hne
        exact hr ⟨τ L, trivial, τ (insert a L), trivial,
          fun j hj => by simp [τ, Finset.mem_insert, hj], hne⟩
  rw [step R]
  exact hR _ trivial _ trivial (fun j hj => by simp [τ, Finset.mem_coe.mp hj])

/-- The gate is **exact** for `K`: it accepts exactly the readings whose value some reading within
`K` also gives. -/
def GateExact {ι β γ : Type*} (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) ↔ ∃ τ, Within K τ ∧ f τ = f σ₀

end Product

/-! ## No exact per-coordinate gate for a fixed box -/

namespace Or2

/-! Two instances; the contribution is their disjunction `B1B90.Relevance.Or2.ff` (e.g. a constraint
`T₁ ∨ T₂` deciding admission). -/

/-- Both instances fixed `true` by their contracts. -/
def K : Fin 2 → Bool → Prop := fun _ b => b = true

theorem faithful_iff (σ₀ : Fin 2 → Bool) : (∃ τ, Within K τ ∧ B1B90.Relevance.Or2.ff τ = B1B90.Relevance.Or2.ff σ₀) ↔ B1B90.Relevance.Or2.ff σ₀ = true := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    rw [← he]; simp [B1B90.Relevance.Or2.ff, show τ 0 = true from hτ 0]
  · intro h; exact ⟨fun _ => true, fun _ => rfl, by rw [h]; rfl⟩

/-! Both instances are flip coordinates: `B1B90.Relevance.Or2.flip_both`. -/

/-- **No per-coordinate gate is exact** for this box: a reading outside the box at one instance is
harmless, outside at both it is not. -/
theorem no_exact_gate : ¬ ∃ E : Set (Fin 2), GateExact B1B90.Relevance.Or2.ff E K := by
  rintro ⟨E, hE⟩
  have h0 : (0 : Fin 2) ∉ E := by
    intro h
    have := ((hE ![false, true]).2 ((faithful_iff _).2 (by decide))) 0 h
    simp [K] at this
  have h1 : (1 : Fin 2) ∉ E := by
    intro h
    have := ((hE ![true, false]).2 ((faithful_iff _).2 (by decide))) 1 h
    simp [K] at this
  have hacc : ∀ i ∈ E, K i (![false, false] i) := by
    intro i hi; fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1
  have := (faithful_iff _).1 ((hE ![false, false]).1 hacc)
  simp [B1B90.Relevance.Or2.ff] at this

end Or2

/-! ## §14.3 single-flip sensitivity is §9.4 relevance -/

section Catalogue
open Cascade.Support
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- **Single-flip sensitivity over subcatalogues is relevance**: within a finite catalogue `C`,
some subcatalogue `S ∌ p` fails to exclude while `S ∪ {p}` excludes iff `p` lies in some support. -/
theorem flip_relevant_iff_relevant [DecidableEq P] (C : Finset P) {p : P} (hp : p ∈ C) :
    (∃ S : Finset P, S ⊆ C ∧ p ∉ S ∧ Excludes base prem q X ↑(insert p S) ∧
        ¬ Excludes base prem q X ↑S) ↔
      Cascade.Support.Relevant base prem q X ↑C p := by
  constructor
  · rintro ⟨S, hSC, hpS, hx, hnx⟩
    have hsub : (↑(insert p S) : Set P) ⊆ ↑C := by
      intro r hr
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr) with rfl | hr
      · exact hp
      · exact hSC hr
    obtain ⟨T, hT, hsup⟩ := exists_support (C := ↑C) (insert p S) hsub hx
    refine ⟨↑T, hsup, ?_⟩
    by_contra hpT
    apply hnx
    refine hsup.2.1.mono fun r hr => ?_
    have hr' := hT (Finset.mem_coe.1 hr)
    rcases Finset.mem_insert.1 hr' with rfl | h
    · exact absurd hr hpT
    · exact h
  · rintro ⟨T, hsup, hpT⟩
    classical
    let S : Finset P := (C.filter (· ∈ T)).erase p
    have hS : (↑S : Set P) = T \ {p} := by
      ext r
      simp only [S, Finset.coe_erase, Finset.coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hr⟩, hne⟩; exact ⟨hr, hne⟩
      · rintro ⟨hr, hne⟩; exact ⟨⟨hsup.1 hr, hr⟩, hne⟩
    have hI : (↑(insert p S) : Set P) = T := by
      rw [Finset.coe_insert, hS]
      ext r; by_cases h : r = p
      · subst h; simp [hpT]
      · simp [h]
    refine ⟨S, fun r hr => ?_, by simp [S], ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.mem_of_mem_erase hr)).1
    · rw [hI]; exact hsup.2.1
    · rw [hS]; exact hsup.remove_member hpT

end Catalogue

end B1A05
