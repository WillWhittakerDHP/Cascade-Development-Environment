import CascadeMemory.Support.Separation.Gluing
import CascadeMemory.Withdrawal.Exclusion

/-!
# Gluable parts and irrelevant premises

In a finite catalogue a part is gluable exactly when no premise outside it is relevant to excluding any set of answers
(`gluable_iff_not_relevant`).  So the premises relevant to some exclusion form the least gluable part, and the part that
a separation gives can be larger (`separated_part_not_least`).  The essential premises of the catalogue are those of any
gluable part (`Gluable.essential_iff`).  Whether the outside part of a separation is satisfiable depends on the question
as well as on the constraints (`outsideSat_depends_on_question`).
-/

set_option autoImplicit false

namespace Cascade.Support.Separation

open Withdrawal (excludes_sub_iff minComplete_of_finite)

section Abstract

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {C I : Set P}

theorem gluable_iff_not_relevant (hC : C.Finite) :
    Gluable base prem q C I ↔ ∀ X, ∀ p ∉ I, ¬ Relevant base prem q X C p := by
  refine ⟨fun h X p hp => h.not_relevant hp, fun h S hS m hm => by_contra fun hn => ?_⟩
  have hx : Excludes base prem q {q m} S := fun m' hm' he => hn ⟨m', hm', he⟩
  obtain ⟨T, hT, hTS⟩ := (excludes_sub_iff (minComplete_of_finite _ hC) hS).1 hx
  have hTI : T ⊆ S ∩ I := fun p hp => ⟨hTS hp, by_contra fun hI => h _ p hI ⟨T, hT, hp⟩⟩
  exact hT.2.1.mono hTI m hm rfl

theorem Gluable.essential_iff (hg : Gluable base prem q C I) {X : Set A} {p : P} :
    Essential base prem q X C p ↔ p ∈ I ∧ Essential base prem q X (C ∩ I) p := by
  have h : (C \ {p}) ∩ I = (C ∩ I) \ {p} := by ext; simp; tauto
  rw [Essential, Essential, hg.excludes_iff subset_rfl, hg.excludes_iff Set.sdiff_subset, h]
  refine ⟨fun ⟨hp, hx, hn⟩ => ?_, fun ⟨_, hp, hx, hn⟩ => ⟨hp.1, hx, hn⟩⟩
  have hI : p ∈ I := by_contra fun hI => hn (by rwa [Set.sdiff_singleton_eq_self (fun k : p ∈ C ∩ I => hI k.2)])
  exact ⟨hI, ⟨hp, hI⟩, hx, hn⟩

end Abstract

namespace Examples

open _root_.Inquiry UncertifiedRelevance

theorem separated_part_not_least :
    let cs : List G := [.inSet .ans [1], .inSet .ans [0, 1]]
    Separated Pans cs ∧ OutsideSat [.ans] dom2 cs Pans ∧ (∀ c ∈ cs, inside Pans c = true) ∧
      ∀ X, ¬ Relevant (base [.ans] dom2) prem (qv .ans) X (cat cs) (.inSet .ans [0, 1]) := by
  intro cs
  refine ⟨(separated_of_sepCheck (by decide)).1, ⟨fun _ => 0, by simp [Pans], by decide⟩, by decide, ?_⟩
  rintro X ⟨S, hS, hp⟩
  refine hS.remove_member hp fun w hw => hS.2.1 w ⟨hw.1, fun c hc => ?_⟩
  by_cases h : c = .inSet .ans [0, 1]
  · subst h
    simpa [prem, G.eval, dom2] using hw.1 .ans (by simp)
  · exact hw.2 c ⟨hc, h⟩

theorem outsideSat_depends_on_question :
    let cs : List G := [.bit (.aux 0), .not (.bit (.aux 0))]
    let vs : List GV := [.aux 0, .aux 1]
    let part (i : ℕ) (u : GV) : Bool := decide (u = .aux i)
    (∀ i, Separated (part i) cs) ∧ cs.filter (fun c => !inside (part 0) c) = [] ∧
      cs.filter (fun c => !inside (part 1) c) = cs ∧ OutsideSat vs dom2 cs (part 0) ∧
      ¬ OutsideSat vs dom2 cs (part 1) ∧ ∀ u, qv u '' fam (base vs dom2) prem (cat cs) = ∅ := by
  intro cs vs part
  have hn (w : GV → ℕ) : ¬ ∀ c ∈ cs, c.eval w = true := by simp [cs, G.eval]
  refine ⟨fun i c hc => ?_, by decide, by simp [cs, part, inside, G.vars],
    ⟨fun _ => 0, fun _ _ => by simp [dom2], by decide⟩, ?_, fun u => ?_⟩
  · simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simpa [part, G.vars] using eq_or_ne 0 i
  · rintro ⟨w, -, hw⟩
    exact hn w hw
  · exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun w hw => hn w hw.2)

end Examples

end Cascade.Support.Separation
