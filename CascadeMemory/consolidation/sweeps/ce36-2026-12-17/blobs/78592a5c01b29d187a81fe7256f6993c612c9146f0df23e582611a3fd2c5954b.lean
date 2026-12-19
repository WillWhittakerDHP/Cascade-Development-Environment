import Organization.Occurrence
import Cascade.Language.Preservation

/-!
# Organization.Language.Occurrence — occurrence structures as interpretations of the general language

An occurrence structure `ends : O → A × B` interprets a three-sorted signature (occurrences, sources,
targets) with one ternary symbol `ends(o, a, b)` (`occInterp`).

* **The endpoint relation is positive existential**: `img ends a b` is `∃ o. ends(o, a, b)`
  (`img_iff_sat`, `imgFml_posEx`).
* **Maps of occurrences over the endpoints are homomorphisms** (`OccHom.toHom`).
* **Multiplicity needs `≠`.**  Two parallel occurrences and one occurrence on the same endpoint pair
  are homomorphically equivalent (`ParallelOccurrences.homEquiv`), so they answer every positive
  existential sentence alike (`ParallelOccurrences.posEx_iff`) and have the same image relation
  (`ParallelOccurrences.img_equal`, derived from the homomorphisms), while the counting sentence "two
  distinct occurrences with the same endpoints" separates them (`ParallelOccurrences.counted`).  This
  is the language-level form of `Organization.Occurrence.Parallel.parallel_not_iso`.
-/

namespace Organization.Language

open Cascade.Language

/-! ## Occurrence structures -/

/-- The sorts of an occurrence structure: occurrences, sources, targets. -/
inductive OccSort where
  | occurrence
  | source
  | target
  deriving DecidableEq, Repr

/-- The single ternary symbol: `ends(o, a, b)`. -/
inductive OccRel where
  | ends
  deriving DecidableEq, Repr

/-- **The occurrence signature.** -/
def occSig : Signature := ⟨OccSort, OccRel, fun _ => [.occurrence, .source, .target]⟩

/-- The extent of `ends`. -/
def occHolds {O A B : Type} (ends : O → A × B) : List (O ⊕ A ⊕ B) → Prop
  | [.inl o, .inr (.inl a), .inr (.inr b)] => ends o = (a, b)
  | _ => False

/-- **An occurrence structure as an interpretation**, in `O ⊕ A ⊕ B`. -/
def occInterp {O A B : Type} (ends : O → A × B) : Interp occSig (O ⊕ A ⊕ B) where
  dom s := match s with
    | .occurrence => Set.range Sum.inl
    | .source => Set.range (fun a => Sum.inr (Sum.inl a))
    | .target => Set.range (fun b => Sum.inr (Sum.inr b))
  const _ := none
  holds _ es := occHolds ends es

/-- The assignment sending variable `1` to the source `a` and variable `2` to the target `b`. -/
def endpoints {O A B : Type} (a : A) (b : B) : Assign (O ⊕ A ⊕ B) := fun x =>
  if x = 1 then some (.inr (.inl a)) else if x = 2 then some (.inr (.inr b)) else none

/-- **The endpoint relation**: `∃ o. ends(o, a, b)`. -/
def imgFml : Formula occSig :=
  .ex 0 (OccSort.occurrence : occSig.sort) (.rel (OccRel.ends : occSig.rel) [.var 0, .var 1, .var 2])

theorem imgFml_posEx : imgFml.PosEx := by simp [imgFml, Formula.PosEx]

/-- **The image relation of an occurrence structure is a positive existential formula.** -/
theorem img_iff_sat {O A B : Type} (ends : O → A × B) (a : A) (b : B) :
    Organization.Occurrence.img ends a b ↔ sat (occInterp ends) (endpoints a b) imgFml := by
  simp only [imgFml, sat, Term.evalList, Term.eval, occInterp]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨.inl o, ⟨o, rfl⟩, [.inl o, .inr (.inl a), .inr (.inr b)], by simp [endpoints, Function.update],
      by simpa [occHolds] using ho⟩
  · rintro ⟨e, ⟨o, rfl⟩, es, hes, h⟩
    simp [endpoints, Function.update] at hes
    subst hes
    exact ⟨o, h⟩

/-- **A map of occurrence structures over the endpoints.** -/
structure OccHom {O O' A B : Type} (ends : O → A × B) (ends' : O' → A × B) where
  toFun : O → O'
  ends_eq : ∀ o, ends' (toFun o) = ends o

/-- **A map of occurrences over the endpoints is a homomorphism of interpretations.** -/
def OccHom.toHom {O O' A B : Type} {ends : O → A × B} {ends' : O' → A × B} (h : OccHom ends ends') :
    Hom (occInterp ends) (occInterp ends') where
  toFun := Sum.map h.toFun id
  dom s e he := by
    cases s
    · obtain ⟨o, rfl⟩ := he; exact ⟨h.toFun o, rfl⟩
    · obtain ⟨a, rfl⟩ := he; exact ⟨a, rfl⟩
    · obtain ⟨b, rfl⟩ := he; exact ⟨b, rfl⟩
  const c e he := by cases he
  holds r es he := by
    match es, he with
    | [.inl o, .inr (.inl a), .inr (.inr b)], he =>
      show ends' (h.toFun o) = (a, b)
      rw [h.ends_eq]; exact he

/-- **Two distinct occurrences with the same endpoints** — a counting sentence. -/
def parallelFml : Formula occSig :=
  .ex 0 (OccSort.occurrence : occSig.sort) (.ex 3 (OccSort.occurrence : occSig.sort)
    (.and (.not (.eq (.var 0) (.var 3)))
      (.ex 1 (OccSort.source : occSig.sort) (.ex 2 (OccSort.target : occSig.sort)
        (.and (.rel (OccRel.ends : occSig.rel) [.var 0, .var 1, .var 2])
              (.rel (OccRel.ends : occSig.rel) [.var 3, .var 1, .var 2]))))))

namespace ParallelOccurrences

/-- Two occurrences on one endpoint pair. -/
def e₂ : Fin 2 → Unit × Unit := fun _ => ((), ())
/-- One occurrence on the same endpoint pair. -/
def e₁ : Fin 1 → Unit × Unit := fun _ => ((), ())

-- REUSE whole-goal probe: Organization.Language.ParallelOccurrences.homEquiv
set_option maxHeartbeats 80000 in
#time example : HomEquiv (occInterp e₂) (occInterp e₁) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Language.ParallelOccurrences.homEquiv
/-- **Parallel occurrences and a single occurrence are homomorphically equivalent.** -/
theorem homEquiv : HomEquiv (occInterp e₂) (occInterp e₁) :=
  ⟨⟨(⟨fun _ => 0, fun _ => rfl⟩ : OccHom e₂ e₁).toHom⟩,
   ⟨(⟨fun _ => 0, fun _ => rfl⟩ : OccHom e₁ e₂).toHom⟩⟩

-- REUSE whole-goal probe: Organization.Language.ParallelOccurrences.posEx_iff
set_option maxHeartbeats 80000 in
#time example {φ : Formula occSig} (hφ : φ.PosEx) :
    sat (occInterp e₂) Assign.empty φ ↔ sat (occInterp e₁) Assign.empty φ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Language.ParallelOccurrences.posEx_iff
/-- **So they answer every positive existential sentence alike.** -/
theorem posEx_iff {φ : Formula occSig} (hφ : φ.PosEx) :
    sat (occInterp e₂) Assign.empty φ ↔ sat (occInterp e₁) Assign.empty φ :=
  posEx_sat_iff_of_homEquiv homEquiv hφ

-- REUSE whole-goal probe: Organization.Language.ParallelOccurrences.counted
set_option maxHeartbeats 80000 in
#time example :
    sat (occInterp e₂) Assign.empty parallelFml ∧ ¬ sat (occInterp e₁) Assign.empty parallelFml := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Organization.Language.ParallelOccurrences.counted
/-- **Multiplicity needs `≠`**: the counting sentence holds with two parallel occurrences and fails
with one. -/
theorem counted :
    sat (occInterp e₂) Assign.empty parallelFml ∧ ¬ sat (occInterp e₁) Assign.empty parallelFml := by
  constructor
  · refine ⟨.inl 0, ⟨0, rfl⟩, .inl 1, ⟨1, rfl⟩, ?_, .inr (.inl ()), ⟨(), rfl⟩, .inr (.inr ()), ⟨(), rfl⟩, ?_, ?_⟩
    · rintro ⟨e, h1, h2⟩
      simp [Term.eval, Function.update] at h1 h2
      rw [← h1] at h2
      exact absurd h2 (by decide)
    · exact ⟨[.inl 0, .inr (.inl ()), .inr (.inr ())], by simp [Term.evalList, Term.eval, Function.update],
        by simp [occInterp, occHolds, e₂]⟩
    · exact ⟨[.inl 1, .inr (.inl ()), .inr (.inr ())], by simp [Term.evalList, Term.eval, Function.update],
        by simp [occInterp, occHolds, e₂]⟩
  · rintro ⟨e, ⟨o, rfl⟩, e', ⟨o', rfl⟩, hne, -⟩
    apply hne
    refine ⟨.inl o', ?_, ?_⟩ <;> simp [Term.eval, Function.update, Fin.fin_one_eq_zero o, Fin.fin_one_eq_zero o']

/-- The same separation, with the endpoint relations equal: the image relation cannot tell the two
structures apart (`Organization.Occurrence.Parallel.parallel_not_iso`). -/
theorem img_equal (a b : Unit) :
    Organization.Occurrence.img e₂ a b ↔ Organization.Occurrence.img e₁ a b := by
  rw [img_iff_sat, img_iff_sat]
  constructor
  · intro h
    have := (⟨fun _ => 0, fun _ => rfl⟩ : OccHom e₂ e₁).toHom.sat_of_posEx imgFml _ imgFml_posEx h
    convert this using 1
    funext x; simp only [mapAssign, endpoints, OccHom.toHom]; split_ifs <;> simp
  · intro h
    have := (⟨fun _ => 0, fun _ => rfl⟩ : OccHom e₁ e₂).toHom.sat_of_posEx imgFml _ imgFml_posEx h
    convert this using 1
    funext x; simp only [mapAssign, endpoints, OccHom.toHom]; split_ifs <;> simp

end ParallelOccurrences

end Organization.Language
