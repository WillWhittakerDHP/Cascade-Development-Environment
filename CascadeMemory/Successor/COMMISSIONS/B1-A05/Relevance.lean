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

1. `determines_relevant`, `relevant_subset_of_determines`, `relevant_least`: when some finite set of
   coordinates determines `f`, the single-flip relevant coordinates are the **least** determining set
   (the abstract form of `Form.Joint.JInput.sameOut_of_agree_essential` and `essential_mem`).
2. `relevant_gate_sound`, `gate_contains_relevant`: a per-coordinate gate "accept a supplied reading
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

section Product
variable {ι β γ : Type*}

/-- Single-flip relevance: two readings differing only at `i` give different values. -/
def Relevant (f : (ι → β) → γ) (i : ι) : Prop :=
  ∃ σ σ' : ι → β, (∀ j, j ≠ i → σ j = σ' j) ∧ f σ ≠ f σ'

/-- `E` determines `f`: readings agreeing on `E` give the same value. -/
def Determines (f : (ι → β) → γ) (E : Set ι) : Prop :=
  ∀ σ σ' : ι → β, (∀ j ∈ E, σ j = σ' j) → f σ = f σ'

/-- Every determining set contains every relevant coordinate. -/
theorem relevant_subset_of_determines {f : (ι → β) → γ} {E : Set ι} (h : Determines f E)
    {i : ι} (hi : Relevant f i) : i ∈ E := by
  by_contra hn
  obtain ⟨σ, σ', hag, hne⟩ := hi
  exact hne (h σ σ' fun j hj => hag j (fun e => hn (e ▸ hj)))

/-- **The relevant coordinates determine `f`** whenever some finite set does (flip one irrelevant
coordinate at a time). -/
theorem determines_relevant [DecidableEq ι] {f : (ι → β) → γ} (R : Finset ι)
    (hR : Determines f ↑R) : Determines f {i | Relevant f i} := by
  intro σ σ' h
  let τ : Finset ι → ι → β := fun L j => if j ∈ L then σ' j else σ j
  have step : ∀ L : Finset ι, f σ = f (τ L) := by
    intro L
    induction L using Finset.induction_on with
    | empty => simp [τ]
    | insert a L ha ih =>
      rw [ih]
      by_cases hr : Relevant f a
      · have e : τ L = τ (insert a L) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [τ, ha, h j hr]
          · simp [τ, Finset.mem_insert, hj]
        rw [e]
      · by_contra hne
        exact hr ⟨τ L, τ (insert a L), fun j hj => by simp [τ, Finset.mem_insert, hj], hne⟩
  rw [step R]
  exact hR _ _ (fun j hj => by simp [τ, Finset.mem_coe.mp hj])

/-- **Least determining set**: with a finite determining set, the relevant coordinates determine `f`
and lie in every determining set. -/
theorem relevant_least [DecidableEq ι] {f : (ι → β) → γ} (R : Finset ι) (hR : Determines f ↑R) :
    Determines f {i | Relevant f i} ∧ ∀ E, Determines f E → {i | Relevant f i} ⊆ E :=
  ⟨determines_relevant R hR, fun _ hE _ hi => relevant_subset_of_determines hE hi⟩

/-- A reading lies within a contract box. -/
def Within (K : ι → β → Prop) (σ : ι → β) : Prop := ∀ i, K i (σ i)

/-- The gate `E` is **sound** for the box `K`: a reading within `K` at every coordinate of `E`
gives a value that some reading within `K` everywhere also gives. -/
def GateSound (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) → ∃ τ, Within K τ ∧ f τ = f σ₀

/-- The gate is **exact** for `K`: it accepts exactly the readings whose value some reading within
`K` also gives. -/
def GateExact (f : (ι → β) → γ) (E : Set ι) (K : ι → β → Prop) : Prop :=
  ∀ σ₀, (∀ i ∈ E, K i (σ₀ i)) ↔ ∃ τ, Within K τ ∧ f τ = f σ₀

/-- **The relevant gate is sound for every inhabited box** (given a finite determining set). -/
theorem relevant_gate_sound [DecidableEq ι] {f : (ι → β) → γ} (R : Finset ι) (hR : Determines f ↑R)
    (K : ι → β → Prop) (hK : ∀ i, ∃ b, K i b) : GateSound f {i | Relevant f i} K := by
  classical
  intro σ₀ h0
  let τ : ι → β := fun j => if Relevant f j then σ₀ j else Classical.choose (hK j)
  refine ⟨τ, fun j => ?_, ?_⟩
  · by_cases hj : Relevant f j
    · simp only [τ, hj, ↓reduceIte]; exact h0 j hj
    · simp only [τ, hj, ↓reduceIte]; exact Classical.choose_spec (hK j)
  · exact determines_relevant R hR τ σ₀ (fun j hj => by simp [τ, show Relevant f j from hj])

/-- **A gate sound for every inhabited box contains every relevant coordinate**: point contracts
expose any coordinate it omits. -/
theorem gate_contains_relevant {f : (ι → β) → γ} {E : Set ι}
    (hs : ∀ K : ι → β → Prop, (∀ i, ∃ b, K i b) → GateSound f E K) {i : ι} (hi : Relevant f i) :
    i ∈ E := by
  by_contra hn
  obtain ⟨σ, σ', hag, hne⟩ := hi
  obtain ⟨τ, hτ, he⟩ := hs (fun j b => b = σ' j) (fun j => ⟨σ' j, rfl⟩) σ
    (fun j hj => hag j (fun e => hn (e ▸ hj)))
  have : τ = σ' := funext hτ
  subst this
  exact hne he.symm

end Product

/-! ## No exact per-coordinate gate for a fixed box -/

namespace Or2


/-- Both instances fixed `true` by their contracts. -/
def K : Fin 2 → Bool → Prop := fun _ b => b = true

theorem faithful_iff (σ₀ : Fin 2 → Bool) : (∃ τ, Within K τ ∧ B1B90.Relevance.Or2.ff τ = B1B90.Relevance.Or2.ff σ₀) ↔ B1B90.Relevance.Or2.ff σ₀ = true := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    rw [← he]; simp [B1B90.Relevance.Or2.ff, show τ 0 = true from hτ 0]
  · intro h; exact ⟨fun _ => true, fun _ => rfl, by rw [h]; rfl⟩

/-- Both instances are relevant. -/
theorem relevant_both (i : Fin 2) : Relevant B1B90.Relevance.Or2.ff i := by
  fin_cases i
  · exact ⟨![false, false], ![true, false], fun j hj => by fin_cases j <;> simp_all, by decide⟩
  · exact ⟨![false, false], ![false, true], fun j hj => by fin_cases j <;> simp_all, by decide⟩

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
