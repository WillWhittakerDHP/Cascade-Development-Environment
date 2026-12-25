import CascadeMemory.Organization.Supplier.Realization

/-!
# Splicing organizations whole by whole

Every law of `Organizational` is about one whole.  So organizations can be chosen whole by whole: for any
well-formed organization `F X` at each whole `X` there is one well-formed organization that says of every whole
`X < N` what `F X` says of it, at every key and every bearer (`exists_org_byWhole`).  It keeps what they say of
the wholes, not their blobs: containment between wholes is no key, and is not kept.

The clauses of the laws, seven when the one on components is taken in its three parts, are independent
(`laws_independent`).
-/

namespace Cascade.Organization.Supplier.Splicing
open Cascade Cascade.Reference Realization

/-- The supplier that says of each whole `X` what `F X` says of it. -/
def byWhole (F : ℕ → Atoms) : Atoms where
  constituent X b := (F X).constituent X b
  member X b := (F X).member X b
  inComponent X c b := (F X).inComponent X c b
  reaches b X ℓ := (F X).reaches b X ℓ

theorem byWhole_holds (F : ℕ → Atoms) (k : Key) (b : ℕ) :
    (byWhole F).holds k b ↔ (F k.whole).holds k b := by cases k <;> rfl

theorem organizational_byWhole {F : ℕ → Atoms} (h : ∀ X, Organizational (F X)) : Organizational (byWhole F) :=
  ⟨fun X => (h X).reaches_zero X, fun X => (h X).reaches_succ X, fun X => (h X).constituent_of_member X,
    fun X => (h X).components X, fun X => (h X).overlap X⟩

theorem exists_bounds {O : Org} (h : O.wellFormed = true) : ∃ R L, (∀ k b, O.atoms.holds k b → b < R) ∧
    ∀ X b ℓ, O.atoms.reaches b X ℓ → O.atoms.reaches b X L := by
  classical
  have hR : ∀ k b, O.atoms.holds k b → b < ((List.finRange O.n).flatMap O.μ).sum + 1 := fun k b hk => by
    obtain ⟨y, hy⟩ := exists_mem_of_holds h hk
    have := List.single_le_sum (by simp) _ (List.mem_flatMap.2 ⟨y, List.mem_finRange y, hy⟩)
    omega
  let f : ℕ × ℕ → ℕ := fun p => if e : ∃ ℓ, O.atoms.reaches p.2 p.1 ℓ then Nat.find e else 0
  refine ⟨_, (Finset.range O.n ×ˢ Finset.range (((List.finRange O.n).flatMap O.μ).sum + 1)).sup f, hR, ?_⟩
  intro X b ℓ hr
  have e : ∃ ℓ, O.atoms.reaches (X, b).2 (X, b).1 ℓ := ⟨ℓ, hr⟩
  have hX : X < O.n := hr.1
  have hb := hR (.reaches X ℓ) b hr
  refine reaches_mono (organizational_atoms h) ?_ (Nat.find_spec e)
  have := Finset.le_sup (f := f) (Finset.mk_mem_product (Finset.mem_range.2 hX) (Finset.mem_range.2 hb))
  simpa only [f, dite_eq_left e] using this

theorem exists_org_byWhole {F : ℕ → Org} (hF : ∀ X, (F X).wellFormed = true) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ((∀ X, (F X).H.disjointStar = true) → O.H.disjointStar = true) ∧
      ∀ k, k.whole < N → ∀ b, (O.atoms.holds k b ↔ (F k.whole).atoms.holds k b) := by
  choose R L hR hL using fun X => exists_bounds (hF X)
  obtain ⟨O, hO, hn, hs, hag⟩ := exists_org_eq
    (organizational_byWhole fun X => organizational_atoms (hF X)) (N := N)
    (L := (Finset.range N).sup L) (R := (Finset.range N).sup R)
    (fun k b hk h => (hR _ k b ((byWhole_holds _ k b).1 h)).trans_le (Finset.le_sup (Finset.mem_range.2 hk)))
    (fun X b ℓ hX h => reaches_mono (organizational_atoms (hF X)) (Finset.le_sup (Finset.mem_range.2 hX))
      (hL X X b ℓ h))
  exact ⟨O, hO, hn ▸ Nat.le_add_right _ _,
    fun h => hs fun X => componentsDisjoint_atoms (hF X) (h X) X,
    fun k hk b => (hag k hk b).trans (byWhole_holds _ k b)⟩

/-! ## The laws one by one -/

/-- The clauses of `Organizational`, the one on components in its three parts. -/
def laws (A : Atoms) : Fin 7 → Prop :=
  ![∀ X b, A.reaches b X 0 ↔ A.constituent X b,
    ∀ X b ℓ, A.reaches b X ℓ → A.reaches b X (ℓ + 1),
    ∀ X b, A.member X b → A.constituent X b,
    ∀ X c b b', A.inComponent X c b → ¬ A.member X b',
    ∀ X c b, A.inComponent X c b → A.constituent X b,
    ∀ X c b b', A.inComponent X c b → A.constituent X b' → ∃ c', A.inComponent X c' b',
    ∀ X b c₁ c₂ c₃, A.inComponent X c₁ b → A.inComponent X c₂ b → A.inComponent X c₃ b →
      c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃]

theorem organizational_iff_laws (A : Atoms) : Organizational A ↔ ∀ i, laws A i := by
  constructor
  · intro h i
    fin_cases i
    · exact h.reaches_zero
    · exact h.reaches_succ
    · exact h.constituent_of_member
    · exact fun X c b b' hc => (h.components X ⟨c, b, hc⟩ b').1
    · exact fun X c b hc => (h.components X ⟨c, b, hc⟩ b).2.2 ⟨c, hc⟩
    · exact fun X c b b' hc => (h.components X ⟨c, b, hc⟩ b').2.1
    · exact h.overlap
  · intro h
    exact ⟨h 0, h 1, h 2, fun X ⟨c, b, hc⟩ b' => ⟨h 3 X c b b' hc, h 5 X c b b' hc, fun ⟨c', h'⟩ => h 4 X c' b' h'⟩,
      h 6⟩

theorem laws_independent (i : Fin 7) : ∃ A, ∀ j, laws A j ↔ j ≠ i := by
  let T : ℕ → ℕ → Prop := fun _ _ => True
  let F : ℕ → ℕ → Prop := fun _ _ => False
  let T' : ℕ → ℕ → ℕ → Prop := fun _ _ _ => True
  let F' : ℕ → ℕ → ℕ → Prop := fun _ _ _ => False
  refine ⟨![⟨F, F, F', T'⟩, ⟨T, F, F', fun _ _ ℓ => ℓ = 0⟩, ⟨F, T, F', F'⟩, ⟨T, T, fun _ c _ => c = 0, T'⟩,
    ⟨F, F, fun _ c _ => c = 0, F'⟩, ⟨T, F, fun _ c b => c = 0 ∧ b = 0, T'⟩, ⟨T, F, T', T'⟩] i, fun j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [laws, T, F, T', F'] <;>
    first
      | omega
      | exact ⟨1, by omega⟩
      | exact ⟨0, 1, by omega, 2, by omega, by omega⟩

end Cascade.Organization.Supplier.Splicing
