import Cascade.Assembly

/-!
# RR-14 lead: field locality for ANY single question, over all evidences, forces amalgamation

Book I §10.3 says the equivalence of field locality with amalgamation "is for that universal
statement with the identity readout", and that "for one arbitrary question about the inside,
amalgamation suffices but is not necessary".  Read with the evidences still universally
quantified, the second sentence is false: for *every* question `q : X → A`, the field equation
for `q ∘ ins` under every inside and outside evidence already forces amalgamation
(`fieldEq_q_iff_amalg`), because point evidences pin the inside part and the answer `q (ins m)`
is then witnessed on the right-hand side.  The identity readout plays no role.  (Non-necessity
holds only for a fixed pair of evidences: `diag_fixed_evidence`.)  Experimental; not adopted.
-/

namespace RR14
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- The field equation for the question `q ∘ ins` under evidences `i`, `o`. -/
def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

/-- **For every question, universal field locality is equivalent to amalgamation.** -/
theorem fieldEq_q_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ i o, FieldEqQ S q i o) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have key := h (fun x => x = S.ins m) (fun y => y = S.out m')
    have hin : q (S.ins m) ∈ ⋃ v ∈ {v | ∃ m₀ ∈ Γ, (S.out m₀ = S.out m') ∧ S.κ (S.out m₀) = v},
        Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) (q ∘ S.ins) := by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨S.κ (S.out m'), ⟨m', hm', rfl, rfl⟩, m, ⟨hm, rfl, he⟩, rfl⟩
    rw [FieldEqQ] at key
    rw [← key] at hin
    obtain ⟨m'', ⟨hm'', h1, h2⟩, -⟩ := hin
    exact ⟨m'', hm'', h1, h2⟩
  · intro hA i o
    exact field_of_amalg S hA q i o

/-- With a fixed pair of evidences, amalgamation is not necessary: on the diagonal of
`Bool × Bool` (which does not amalgamate over a one-point interface) the field equation holds
for the identity question under the trivial evidences. -/
theorem diag_fixed_evidence :
    FieldEqQ diagS id (fun _ => True) (fun _ => True) ∧ ¬ Amalg diagS := by
  refine ⟨?_, fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)⟩
  ext b
  constructor
  · rintro ⟨m, ⟨hm, -, -⟩, rfl⟩
    refine Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨m, hm, trivial, rfl⟩, ?_⟩⟩
    exact ⟨m, ⟨hm, trivial, rfl⟩, rfl⟩
  · intro hb
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hb
    obtain ⟨-, m, ⟨hm, -, -⟩, rfl⟩ := Set.mem_iUnion.1 hv
    exact ⟨m, ⟨hm, trivial, trivial⟩, rfl⟩

end RR14
