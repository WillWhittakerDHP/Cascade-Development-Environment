import Organization.Integrated
import Organization.Laws

/-!
# Organization.IntegratedLaws — the classification premises of the integrated case as laws

The integrated case (`Organization.Integrated`) has three premises about how its two perspectives
classify portions: `p₁` is not in the supply whole (`Persp`), every anonymous portion of the open
interior is of liner class (`Interior`), and the typed relation `Cross` between assembly class and
supply incidence holds of every portion (`CrossLaw`).  Here each is an `Organization.Laws` law — a
constraint on the admissible classifications of **all** portions, named or not — on the
classification a situation carries (`classifOf`: perspective `false` is assembly, with classes
`AClass`; perspective `true` is supply, with the single class "in `S`").

* `perspLaw_iff`, `interiorLaw_iff`, `crossLaw_iff`: the laws hold of a situation's classification
  exactly when the corresponding premises hold.
* `famL_all`: the integrated family is the family under the three laws (with the assembly
  premises `Lic`, `Compat`, `OutEv`), so the determined landing holds over the law family
  (`landing_by_laws`, `landing_determined` rewritten along `famL_all`).
* **Deletion.**  Deleting a law re-admits exactly the situations violating it (`famL_diff_cons`,
  from `Organization.Laws.adm_diff_cons`), and each single deletion reopens the landing
  (`drop_cross_law`, `drop_interior_law`, `drop_persp_law` — the integrated case's deletion witnesses,
  read as law deletions).  Order and repetition of laws do not matter (`famL_congr`).
* **Two kinds of law.**  The cross law is pointwise — an allowability constraint on signatures
  (`crossLaw_pointwise`) — while the interior law is **not** (`interiorLaw_not_pointwise`): it
  treats named and anonymous portions differently, so no set of allowed signatures expresses it.
  This is a second, universal, way for a law to escape allowability, beside the existential laws of
  `Organization.Laws.exists_not_pointwise`.

A law constrains classifications only.  The landing is determined because the assembly premises
read the supply classification at the landing; no law here supplies a connection.
-/

namespace Organization.IntegratedLaws
open Organization.Integrated Organization.Laws Organization.Perspectives Cascade.Answer

/-- The classes of the two perspectives: assembly classes (`inl`) and the supply class (`inr`). -/
abbrev ICl := AClass ⊕ Unit

/-- The classification a situation carries: perspective `false` (assembly) puts portion `x` in
class `s.cls x`; perspective `true` (supply) puts it in the supply class iff `s.inS x`. -/
def classifOf (s : Sit) : Classif ℕ Bool ICl := fun p x c =>
  match p, c with
  | false, .inl a => s.cls x = a
  | true, .inr _ => s.inS x = true
  | _, _ => False

/-- `p₁` is not in the supply whole. -/
def perspLaw : Law ℕ Bool ICl := fun c => ¬ c true 0 (.inr ())

/-- Every anonymous portion of the open interior is of liner class. -/
def interiorLaw : Law ℕ Bool ICl := fun c => ∀ n, ¬ Named n → c false n (.inl .liner)

/-- The typed relation between the perspectives: liner portions are not in the supply whole,
external portions are. -/
def crossLaw : Law ℕ Bool ICl := fun c => ∀ x,
  (c false x (.inl .liner) → ¬ c true x (.inr ())) ∧ (c false x (.inl .ext) → c true x (.inr ()))

theorem perspLaw_iff (s : Sit) : perspLaw (classifOf s) ↔ Persp s := by
  simp [perspLaw, classifOf, Persp]

theorem interiorLaw_iff (s : Sit) : interiorLaw (classifOf s) ↔ Interior s := by
  simp [interiorLaw, classifOf, Interior]

theorem crossLaw_iff (s : Sit) : crossLaw (classifOf s) ↔ CrossLaw s := by
  unfold crossLaw CrossLaw
  refine forall_congr' fun x => ?_
  cases h : s.cls x <;> simp [classifOf, Cross, h]

/-- Membership in a law family without named data is satisfaction of every law. -/
theorem mem_adm_none {c₀ c : Classif ℕ Bool ICl} {Ls : List (Law ℕ Bool ICl)} :
    c ∈ Adm ∅ c₀ Ls ↔ ∀ L ∈ Ls, L c :=
  ⟨fun h => h.2, fun h => ⟨fun _ b hb => absurd hb (Set.notMem_empty b), h⟩⟩

/-- **The integrated family under a list of laws**: the assembly premises, and the classification
premises supplied as laws (no named data). -/
def famL (Ls : List (Law ℕ Bool ICl)) : Set Sit :=
  {s | Lic s ∧ Compat s ∧ OutEv s ∧ classifOf s ∈ Adm ∅ (classifOf base) Ls}

/-- **The integrated family is the family under the three laws.** -/
theorem famL_all : famL [perspLaw, interiorLaw, crossLaw] = Γ := by
  ext s
  simp only [famL, Γ, Set.mem_setOf_eq, mem_adm_none, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, perspLaw_iff, interiorLaw_iff, crossLaw_iff]

/-- **The landing, derived from the laws.** -/
theorem landing_by_laws : Field.Determined (famL [perspLaw, interiorLaw, crossLaw]) Sit.land 1 := by
  rw [famL_all]; exact landing_determined

/-- Deleting a law only enlarges the family. -/
theorem famL_cons_sub (L : Law ℕ Bool ICl) (Ls : List (Law ℕ Bool ICl)) : famL (L :: Ls) ⊆ famL Ls :=
  fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, adm_cons_sub _ _ L Ls h4⟩

/-- **Deleting a law re-admits exactly the situations whose classification violates it.** -/
theorem famL_diff_cons (L : Law ℕ Bool ICl) (Ls : List (Law ℕ Bool ICl)) :
    famL Ls \ famL (L :: Ls) = {s | s ∈ famL Ls ∧ ¬ L (classifOf s)} := by
  ext s
  simp only [famL, Set.mem_diff, Set.mem_setOf_eq, mem_adm_none, List.mem_cons, forall_eq_or_imp,
    not_and]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h⟩; exact ⟨⟨h1, h2, h3, h4⟩, fun hL => h h1 h2 h3 hL h4⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩; exact ⟨⟨h1, h2, h3, h4⟩, fun _ _ _ hL _ => hn hL⟩

/-- Only which laws are supplied matters. -/
theorem famL_congr {Ls Ls' : List (Law ℕ Bool ICl)} (h : ∀ L, L ∈ Ls ↔ L ∈ Ls') : famL Ls = famL Ls' := by
  ext s; simp only [famL, Set.mem_setOf_eq, adm_congr ∅ (classifOf base) h]

theorem famL_drop_cross :
    famL [perspLaw, interiorLaw] = {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ Interior s} := by
  ext s
  simp only [famL, Set.mem_setOf_eq, mem_adm_none, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, perspLaw_iff, interiorLaw_iff]

theorem famL_drop_interior :
    famL [perspLaw, crossLaw] = {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ CrossLaw s} := by
  ext s
  simp only [famL, Set.mem_setOf_eq, mem_adm_none, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, perspLaw_iff, crossLaw_iff]

theorem famL_drop_persp :
    famL [interiorLaw, crossLaw] = {s | Lic s ∧ Compat s ∧ OutEv s ∧ Interior s ∧ CrossLaw s} := by
  ext s
  simp only [famL, Set.mem_setOf_eq, mem_adm_none, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, interiorLaw_iff, crossLaw_iff]

/-- **Deleting the cross law reopens the landing.** -/
theorem drop_cross_law : Field.Underdetermined (famL [perspLaw, interiorLaw]) Sit.land := by
  rw [famL_drop_cross]; exact drop_cross

/-- **Deleting the interior law reopens the landing** (an anonymous portion can receive it). -/
theorem drop_interior_law : Field.Underdetermined (famL [perspLaw, crossLaw]) Sit.land := by
  rw [famL_drop_interior]; exact drop_interior

/-- **Deleting the law about `p₁` reopens the landing.** -/
theorem drop_persp_law : Field.Underdetermined (famL [interiorLaw, crossLaw]) Sit.land := by
  rw [famL_drop_persp]; exact drop_persp

/-! ## Two kinds of law -/

/-- **The cross law is an allowability constraint**: it says exactly that every portion's
signature lies in one set of allowed signatures. -/
theorem crossLaw_pointwise : Pointwise (β := ℕ) crossLaw :=
  ⟨{s | (Sum.inl AClass.liner ∈ s false → Sum.inr () ∉ s true) ∧
      (Sum.inl AClass.ext ∈ s false → Sum.inr () ∈ s true)}, fun _ => Iff.rfl⟩

/-- **The interior law is not an allowability constraint**: it exempts the named portions, so the
signature that makes `p₁` admissible makes an anonymous portion inadmissible. -/
theorem interiorLaw_not_pointwise : ¬ Pointwise (β := ℕ) interiorLaw := by
  rintro ⟨A, hA⟩
  let c₁ : Classif ℕ Bool ICl := fun p x c => p = false ∧ c = .inl (if x = 0 then .body else .liner)
  let c₂ : Classif ℕ Bool ICl := fun p x c => p = false ∧ c = .inl (if x = 2 then .body else .liner)
  have h₁ : interiorLaw c₁ := by
    intro n hn
    have hn0 : n ≠ 0 := fun h => hn (Or.inl h)
    exact ⟨rfl, by simp [hn0]⟩
  have hs : ∀ b, sig (Cl := fun _ => ICl) c₁ b ∈ A := (hA c₁).1 h₁
  have h₂ : ∀ b, sig (Cl := fun _ => ICl) c₂ b ∈ A := by
    intro b
    by_cases hb : b = 2
    · have e : sig (Cl := fun _ => ICl) c₂ b = sig (Cl := fun _ => ICl) c₁ 0 := by
        subst hb; funext p; ext c; simp [sig, c₁, c₂]
      rw [e]; exact hs 0
    · have e : sig (Cl := fun _ => ICl) c₂ b = sig (Cl := fun _ => ICl) c₁ 1 := by
        funext p; ext c; simp [sig, c₁, c₂, hb]
      rw [e]; exact hs 1
  have := (hA c₂).2 h₂ 2 (by decide)
  simp [c₂] at this

end Organization.IntegratedLaws
