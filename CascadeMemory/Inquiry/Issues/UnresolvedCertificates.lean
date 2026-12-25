import CascadeMemory.Inquiry.Issues.AvoidedResponses

/-!
# Witness size as certificate complexity

A set `C` of situations certifies that `Γ` does not resolve when every state agreeing with `Γ` on `C` fails to resolve.
A downward-closed issue is `k`-witnessed iff every unresolved state has such a certificate of at most `k` situations
(`kWitnessed_iff_certificates`).  For a graph on finitely many vertices, every independent set has a certificate of
independence with at most `k` vertices iff every minimal vertex cover has at most `k` vertices
(`certificates_isIndepSet_iff`).

`Cascade.Inquiry.Issues.UnresolvedCertificates.certifies_isIndepSet_iff`, at the empty set, is the step in the proof
of Theorem 1 of SRC-0153 (arXiv 1310.3673v3, p. 5) that identifies the certificates of value `0` at the all-zero input
of a monotone 2-DNF with the vertex covers of its graph.  Theorem 1 is about finding the value
of a monotone DNF with the least expected number of readings, by an algorithm that handles arbitrary probabilities.  In
`Cascade.Inquiry.Issues.UnresolvedCertificates.evaluation_hard`, and for approximation in
`Cascade.Inquiry.Issues.UnresolvedCertificates.evaluation_log_approximation_hard`, the algorithm handles only a common
probability `1 / (d + 2)` for all variables, with `d` free.  The statements follow from the proof of Theorem 1,
which takes one probability close to `0` for all variables, rather than from its wording.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.UnresolvedCertificates

open _root_.Inquiry.Resolution ObstructionBreaking

theorem certifies_iff {W : Type} {I : Issue W} (hI : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (Γ C : Set W) :
    (∀ Δ, Δ ∩ C = Γ ∩ C → Δ ∉ I) ↔ Γ ∩ C ∉ I :=
  ⟨fun h => h _ (by rw [Set.inter_assoc, Set.inter_self]),
    fun h _ e hΔ => h (e ▸ hI _ _ Set.inter_subset_left hΔ)⟩

theorem kWitnessed_iff_certificates {W : Type} {I : Issue W} (hI : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (k : ℕ) :
    KWitnessed k I ↔ ∀ Γ ∉ I, ∃ C : Set W, C.encard ≤ k ∧ ∀ Δ, Δ ∩ C = Γ ∩ C → Δ ∉ I := by
  simp only [certifies_iff hI]
  refine ⟨fun h Γ hΓ => ?_, fun h Γ hT => ?_⟩
  · by_contra! hc
    exact hΓ (h Γ fun T hT hk => Set.inter_eq_right.2 hT ▸ hc T hk)
  · by_contra hΓ
    obtain ⟨C, hC, hn⟩ := h Γ hΓ
    exact hn (hT _ Set.inter_subset_left ((Set.encard_le_encard Set.inter_subset_right).trans hC))

variable {V : Type} (G : SimpleGraph V)

theorem certifies_isIndepSet_iff (X C : Set V) :
    (∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔ G.IsVertexCover (C \ X) := by
  simp only [← SimpleGraph.isVertexCover_compl]
  refine ⟨fun h => ?_, fun h Y e => h.subset fun v (hv : v ∈ C \ X) hY => hv.2 (e ▸ ⟨hY, hv.1⟩ : v ∈ X ∩ C).1⟩
  convert h (X ∪ Cᶜ) (by ext; simp; tauto) using 1
  ext; simp; tauto

theorem certifies_maximal_isIndepSet_iff {X : Set V} (hX : Maximal G.IsIndepSet X) (C : Set V) :
    (∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔ Xᶜ ⊆ C := by
  have hm := (AvoidedResponses.minimal_isVertexCover_iff G Xᶜ).2 (by rwa [compl_compl])
  rw [certifies_isIndepSet_iff]
  exact ⟨fun h => (hm.2 h fun _ hv => hv.2).trans Set.sdiff_subset, fun h => hm.1.subset fun _ hv => ⟨h hv, hv⟩⟩

theorem certificates_isIndepSet_iff [Finite V] (k : ℕ) :
    (∀ X, G.IsIndepSet X → ∃ C : Set V, C.encard ≤ k ∧ ∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔
      ∀ S, Minimal G.IsVertexCover S → S.encard ≤ k := by
  refine ⟨fun h S hS => ?_, fun h X hX => ?_⟩
  · have hm := (AvoidedResponses.minimal_isVertexCover_iff G S).1 hS
    obtain ⟨C, hC, hc⟩ := h _ hm.1
    exact (Set.encard_le_encard (by simpa using (certifies_maximal_isIndepSet_iff G hm C).1 hc)).trans hC
  · obtain ⟨S, hSX, hS⟩ := exists_minimal_le_of_wellFoundedLT G.IsVertexCover Xᶜ (SimpleGraph.isVertexCover_compl.2 hX)
    refine ⟨S, h S hS, (certifies_isIndepSet_iff G X S).2 (hS.1.subset fun v hv => ⟨hv, hSX hv⟩)⟩

/-! ## Finding the value with few readings -/

section Evaluation

open Settling.Obstructions
open Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-- The inquiry reads variables of `φ` and answers with its value. -/
def Evaluates (φ : MonotoneDNF) (T : Tree (Fin φ.n) Bool Bool) : Prop :=
  ∀ x : Fin φ.n → Bool, T.run (fun x i => x i) x = true ↔ ∃ S ∈ φ.terms, ∀ i ∈ S, x i = true

/-- The expected number of readings when each variable is `true` with chance `ε`, independently. -/
def expectedReadings {n : ℕ} (ε : ℚ) (T : Tree (Fin n) Bool Bool) : ℚ :=
  ∑ x : Fin n → Bool, (∏ i, if x i then ε else 1 - ε) * (T.path (fun x i => x i) x).length

/-- What the inquiry does after the given readings: its answer, or the next variable in unary. -/
def next {n : ℕ} : Tree (Fin n) Bool Bool → List Bool → List Bool
  | .done b, _ => [false, b]
  | .ask i _, [] => true :: unary i
  | .ask _ k, o :: h => next (k o) h

/-- For each `φ` that satisfies `P`, `f` gives the steps of an inquiry that evaluates `φ`, with expected number of
readings at most `ρ φ` times that of any other, when each variable is `true` with chance `1 / (φ.d + 2)`. -/
def EvaluatesWithin (f : MonotoneDNF × List Bool → List Bool) (P : MonotoneDNF → Prop) (ρ : MonotoneDNF → ℝ) : Prop :=
  ∀ φ, P φ → ∃ T, Evaluates φ T ∧ (∀ h, f (φ, h) = next T h) ∧ ∀ T', Evaluates φ T' →
    (expectedReadings (1 / (φ.d + 2)) T : ℝ) ≤ ρ φ * expectedReadings (1 / (φ.d + 2)) T'

/-- Set cover can be decided in polynomial time if `f` can be computed in polynomial time. -/
def DecidesCover (f : MonotoneDNF × List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (fun a : MonotoneDNF × List Bool => a.1.bits ++ a.2) id f) →
    ∃ g : CoverInstance → Bool, Nonempty (Turing.TM2ComputableInPolyTime CoverInstance.bits (fun b => [b]) g) ∧
      ∀ I, g I = true ↔ I.Covers

/-- If the steps of an inquiry with the least expected number of readings can be computed in polynomial time for all
monotone DNFs with two variables in each term and all common chances `1 / (d + 2)`, then set cover can be decided in
polynomial time. -/
def evaluation_hard : Wanted :=
  ⟨∀ f, EvaluatesWithin f (fun φ => ∀ S ∈ φ.terms, S.card = 2) (fun _ => 1) → DecidesCover f⟩

/-- For some `c > 0`: if the steps of an inquiry with expected number of readings within `c ln n` times the least one
can be computed in polynomial time for all common chances `1 / (d + 2)` and all monotone DNFs whose number `n` of
variables is large enough, then set cover can be decided in polynomial time. -/
def evaluation_log_approximation_hard : Wanted :=
  ⟨∃ c > (0 : ℝ), ∀ (N : ℕ) f, EvaluatesWithin f (fun φ => N ≤ φ.n) (fun φ => c * Real.log φ.n) → DecidesCover f⟩

end Evaluation

end Cascade.Inquiry.Issues.UnresolvedCertificates
