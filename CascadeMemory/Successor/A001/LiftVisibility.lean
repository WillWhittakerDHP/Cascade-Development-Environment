import Organization.Lift

/-!
# A001 — Which lifts a positive-existential question can see

An incidence with a relation on participants: participants `P`, wholes `W`, incidence `inc`,
relation `R`.  The four lifts of `R` to a pair of wholes read the contents of the wholes.

* The some-pair lift is a positive-existential property of a pair of wholes, so it is carried
  forward along every homomorphism (`exLift_hom`).
* Every-pair and coverage are not: adding a participant with *fewer* facts (an unrelated member)
  gives a homomorphically equivalent structure on which they fail (`Weak`).
* Matching is not even invariant under adding a *twin* (a copy with exactly the same facts), which
  every-pair and coverage survive (`Twin`): matching needs inequality, as multiplicity does.
-/

namespace A001.LiftVisibility
open Organization.Lift

structure IncRel (P W : Type) where
  inc : P → W → Prop
  R : P → P → Prop

namespace IncRel
variable {P W : Type} (S : IncRel P W)
def contents (w : W) : Set P := {p | S.inc p w}
def exLift (w w' : W) : Prop := Ex S.R (S.contents w) (S.contents w')
def allLift (w w' : W) : Prop := All S.R (S.contents w) (S.contents w')
def covLift (w w' : W) : Prop := Cov S.R (S.contents w) (S.contents w')
def matchLift (w w' : W) : Prop := Matching S.R (S.contents w) (S.contents w')
end IncRel

/-- A homomorphism of incidences-with-relation. -/
structure Hom {P W P' W' : Type} (S : IncRel P W) (T : IncRel P' W') where
  fp : P → P'
  fw : W → W'
  inc : ∀ p w, S.inc p w → T.inc (fp p) (fw w)
  rel : ∀ p q, S.R p q → T.R (fp p) (fp q)

/-- **The some-pair lift is carried forward along every homomorphism.** -/
theorem exLift_hom {P W P' W' : Type} {S : IncRel P W} {T : IncRel P' W'} (h : Hom S T)
    {w w' : W} (e : S.exLift w w') : T.exLift (h.fw w) (h.fw w') := by
  obtain ⟨p, hp, q, hq, r⟩ := e
  exact ⟨h.fp p, h.inc p w hp, h.fp q, h.inc q w' hq, h.rel p q r⟩

/-- Participants 0 and 1 in whole 0, participant 2 in whole 1. -/
def inc3 (p : Fin 3) (w : Fin 2) : Prop := (w = 0 ∧ (p = 0 ∨ p = 1)) ∨ (w = 1 ∧ p = 2)
/-- Participant 0 in whole 0, participant 2 in whole 1 (1 is in no whole). -/
def inc2 (p : Fin 3) (w : Fin 2) : Prop := (w = 0 ∧ p = 0) ∨ (w = 1 ∧ p = 2)
/-- Fold participant 1 onto 0. -/
def fold (p : Fin 3) : Fin 3 := if p = 1 then 0 else p

/-! ## Weak copy: every-pair and coverage are invisible to homomorphisms -/
namespace Weak
/-- `R` only `0 → 2`; participant 1 sits in whole 0 with no relation. -/
def big : IncRel (Fin 3) (Fin 2) := ⟨inc3, fun p q => p = 0 ∧ q = 2⟩
def small : IncRel (Fin 3) (Fin 2) := ⟨inc2, fun p q => p = 0 ∧ q = 2⟩

def toBig : Hom small big where
  fp := id
  fw := id
  inc := by intro p w; simp only [small, big, inc2, inc3]; decide +revert
  rel := fun _ _ h => h
def toSmall : Hom big small where
  fp := fold
  fw := id
  inc := by intro p w; simp only [small, big, inc2, inc3, fold]; decide +revert
  rel := by intro p q; simp only [small, big, fold]; decide +revert

theorem small_all : small.allLift 0 1 := by
  intro p hp q hq
  simp only [IncRel.contents, small, inc2, Set.mem_setOf_eq] at hp hq ⊢
  revert p q; decide
theorem big_not_all : ¬ big.allLift 0 1 := by
  intro h
  have := h 1 (by simp [IncRel.contents, big, inc3]) 2 (by simp [IncRel.contents, big, inc3])
  simp [big] at this
theorem small_cov : small.covLift 0 1 := by
  intro p hp
  refine ⟨2, by simp [IncRel.contents, small, inc2], ?_⟩
  simp only [IncRel.contents, small, inc2, Set.mem_setOf_eq] at hp ⊢
  revert p; decide
theorem big_not_cov : ¬ big.covLift 0 1 := by
  intro h
  obtain ⟨q, -, r⟩ := h 1 (by simp [IncRel.contents, big, inc3])
  simp [big] at r
end Weak

/-! ## Twin copy: matching fails, every-pair and coverage survive -/
namespace Twin
/-- Participants 0 and 1 are twins: both in whole 0, both related to 2. -/
def twin : IncRel (Fin 3) (Fin 2) := ⟨inc3, fun p q => (p = 0 ∨ p = 1) ∧ q = 2⟩

def toSmall : Hom twin Weak.small where
  fp := fold
  fw := id
  inc := by intro p w; simp only [twin, Weak.small, inc2, inc3, fold]; decide +revert
  rel := by intro p q; simp only [twin, Weak.small, fold]; decide +revert
def fromSmall : Hom Weak.small twin where
  fp := id
  fw := id
  inc := by intro p w; simp only [twin, Weak.small, inc2, inc3]; decide +revert
  rel := by intro p q; simp only [twin, Weak.small]; decide +revert

theorem small_match : Weak.small.matchLift 0 1 := by
  have h2 : (2 : Fin 3) ∈ Weak.small.contents 1 := by simp [IncRel.contents, Weak.small, inc2]
  have h0 : (0 : Fin 3) ∈ Weak.small.contents 0 := by simp [IncRel.contents, Weak.small, inc2]
  have hu : ∀ x : Weak.small.contents 0, x.1 = 0 := by
    rintro ⟨x, hx⟩; show x = 0; simp only [IncRel.contents, Weak.small, inc2, Set.mem_setOf_eq] at hx
    revert x; decide
  have hv : ∀ x : Weak.small.contents 1, x.1 = 2 := by
    rintro ⟨x, hx⟩; show x = 2; simp only [IncRel.contents, Weak.small, inc2, Set.mem_setOf_eq] at hx
    revert x; decide
  refine ⟨fun _ => ⟨2, h2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a b _; exact Subtype.ext ((hu a).trans (hu b).symm)
  · intro b; exact ⟨⟨0, h0⟩, Subtype.ext (hv b).symm⟩
  · intro a; show a.1 = 0 ∧ (2 : Fin 3) = 2; exact ⟨hu a, rfl⟩
theorem twin_not_match : ¬ twin.matchLift 0 1 := by
  rintro ⟨f, hf, -⟩
  have h0 : (0 : Fin 3) ∈ twin.contents 0 := by simp [IncRel.contents, twin, inc3]
  have h1 : (1 : Fin 3) ∈ twin.contents 0 := by simp [IncRel.contents, twin, inc3]
  have hv : ∀ x : twin.contents 1, x.1 = 2 := by
    rintro ⟨x, hx⟩; show x = 2; simp only [IncRel.contents, twin, inc3, Set.mem_setOf_eq] at hx
    revert x; decide
  have := hf.1 (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩)
    (Subtype.ext ((hv (f ⟨0, h0⟩)).trans (hv (f ⟨1, h1⟩)).symm))
  simp at this
theorem twin_all : twin.allLift 0 1 := by
  intro p hp q hq
  simp only [IncRel.contents, twin, inc3, Set.mem_setOf_eq] at hp hq ⊢
  revert p q; decide
theorem twin_cov : twin.covLift 0 1 := by
  intro p hp
  refine ⟨2, by simp [IncRel.contents, twin, inc3], ?_⟩
  simp only [IncRel.contents, twin, inc3, Set.mem_setOf_eq] at hp ⊢
  revert p; decide
end Twin

end A001.LiftVisibility
