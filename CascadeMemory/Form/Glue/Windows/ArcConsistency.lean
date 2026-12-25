import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# Values that every window supports

Arc consistency keeps a value of a constituent while each window allows a reading that has it and whose other values
are kept.  It keeps the values that wholes take (`mem_kept_of_whole`).  It can keep more: when the window that fixes a
value is withdrawn from a cycle of three inequalities between bits, every value deleted before is kept again, yet no
assignment satisfies the three windows left (`withdrawal_restores_values_without_whole`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.ArcConsistency

open JoinDependency

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- The values kept by arc consistency: those of the largest choice of values in which each value has, on every window
that sees its constituent, an allowed reading with values from the choice. -/
def kept (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) (p : P) : Set (V p) :=
  {v | ∃ D : ∀ p, Set (V p), v ∈ D p ∧
    ∀ i (q : U i), ∀ u ∈ D q, ∃ x ∈ e i, x q = u ∧ ∀ r : U i, x r ∈ D r}

theorem mem_kept_of_whole {e : ∀ i, Set (∀ p : U i, V p)} {g : ∀ p, V p} (hg : ∀ i, res (U i) g ∈ e i) (p : P) :
    g p ∈ kept U e p :=
  ⟨fun p => {g p}, rfl, fun i _ _ hu => ⟨_, hg i, hu.symm, fun _ => rfl⟩⟩

open JoinDependency.Examples.NoRunningIntersection (B differ)

/-- The three windows of the triangle and the first constituent alone. -/
def window : Option (Fin 3) → Set (Fin 3)
  | none => {0}
  | some i => JoinDependency.Examples.NoRunningIntersection.U i

/-- On the triangle the values differ, and the first value is `true`. -/
def allowed : ∀ i, Set (∀ p : window i, B p)
  | none => {x | ∀ p, x p = true}
  | some i => differ i

set_option synthInstance.maxSize 1000 in
theorem withdrawal_restores_values_without_whole :
    (∀ p, kept window allowed p = ∅) ∧ (∀ p, kept _ (fun i : Fin 3 => allowed (some i)) p = Set.univ) ∧
      ¬ ∃ g : ∀ p, B p, ∀ i : Fin 3, res (window (some i)) g ∈ allowed (some i) := by
  refine ⟨fun p => Set.eq_empty_of_forall_notMem fun v ⟨D, hv, hD⟩ => ?_,
    fun p => Set.eq_univ_of_forall fun v => ?_, ?_⟩
  · have flip {a b u} (hab : a ≠ b) (hu : u ∈ D a) : (!u) ∈ D b := by
      obtain ⟨i, hia, hib⟩ := JoinDependency.Examples.NoRunningIntersection.third a b
      obtain ⟨x, hx, rfl, h⟩ := hD (some i) ⟨a, hia.symm⟩ u hu
      have : x ⟨b, hib.symm⟩ = !x ⟨a, hia.symm⟩ :=
        Bool.eq_not.2 (hx _ _ fun e => hab (congrArg Subtype.val e).symm)
      exact this ▸ h ⟨b, hib.symm⟩
    have first {u} (hu : u ∈ D 0) : u = true := by
      obtain ⟨x, hx, rfl, -⟩ := hD none ⟨0, rfl⟩ u hu
      exact hx _
    obtain ⟨u, hu⟩ : ∃ u, u ∈ D 0 := by
      by_cases h : p = 0
      exacts [⟨v, h ▸ hv⟩, ⟨_, flip h hv⟩]
    have hu' := flip (b := 0) (by decide) (flip (b := 2) (by decide) (flip (b := 1) (by decide) hu))
    simpa [first hu] using first hu'
  · refine ⟨fun _ => Set.univ, trivial, fun i q u _ => ⟨fun r => if r.1 = q.1 then u else !u, fun a b hab => ?_,
      if_pos rfl, fun _ => trivial⟩⟩
    have key : ∀ i q a b : Fin 3, q ≠ i → a ≠ i → b ≠ i → a ≠ b → (a = q ↔ b ≠ q) := by decide
    have := key i q a b q.2 a.2 b.2 fun h => hab (Subtype.ext h)
    by_cases hb : b.1 = q.1 <;> simp [this, hb]
  · rintro ⟨g, hg⟩
    have ne {a b : Fin 3} (hab : a ≠ b) : g a ≠ g b := by
      obtain ⟨i, hia, hib⟩ := JoinDependency.Examples.NoRunningIntersection.third a b
      exact hg i ⟨a, hia.symm⟩ ⟨b, hib.symm⟩ fun e => hab (congrArg Subtype.val e)
    exact ne (a := 0) (b := 2) (by decide) (by
      rw [Bool.eq_not.2 (ne (a := 0) (b := 1) (by decide)), Bool.eq_not.2 (ne (a := 1) (b := 2) (by decide)),
        Bool.not_not])

end Cascade.Form.Glue.Windows.ArcConsistency
