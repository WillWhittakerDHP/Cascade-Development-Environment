import CascadeMemory.Form.Splits.RootSpectrum

/-!
# Boolean rivals on the square with two holes

On four bits, with AND along `AB | CD` and OR along `AC | BD`, every rival family with a flip in each bit omits at
least two configurations, and those that omit two are the pump example up to negating bits (`eq_pump`).  Negating bits
permutes the configurations, so the two holes of each are complementary, every AND completion passes them and every OR
completion fails them (`hole_forced`), and all eight complementary pairs occur (`exists_holes_eq`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots.Examples.Pump

open Square

/-- Negate the bits of `x` marked in `s`. -/
def neg (s x : B4) : B4 := (s.1 ^^ x.1, s.2.1 ^^ x.2.1, s.2.2.1 ^^ x.2.2.1, s.2.2.2 ^^ x.2.2.2)

/-- The parts of `f, p` at one value of `A` and of `g, q` at one value of `D`: values at `true` and `false`. -/
private abbrev Part := (Bool × Bool) × (Bool × Bool)

private def at' (u : Bool × Bool) (b : Bool) : Bool := cond b u.1 u.2

private def and' (α δ : Part) (b c : Bool) : Bool := at' α.1 b && at' δ.1 c

private def or' (α δ : Part) (b c : Bool) : Bool := at' α.2 c || at' δ.2 b

private def holes (α δ : Part) : ℕ :=
  ∑ b : Bool, ∑ c : Bool, if and' α δ b c = or' α δ b c then 0 else 1

/-- The conjunction and the disjunction with parts `α, α'` for `A` and `δ, δ'` for `D`. -/
private def andOf (α α' δ δ' : Part) (x : B4) : Bool := and' (cond x.1 α α') (cond x.2.2.2 δ δ') x.2.1 x.2.2.1

private def orOf (α α' δ δ' : Part) (x : B4) : Bool := or' (cond x.1 α α') (cond x.2.2.2 δ δ') x.2.1 x.2.2.1

/-- The four changes of one bit. -/
def oneBit : List B4 := [(true, false, false, false), (false, true, false, false), (false, false, true, false),
  (false, false, false, true)]

set_option synthInstance.maxSize 2000 in
private theorem table : ∀ α δ, holes α δ ≤ 2 → ∀ δ', holes α δ + holes α δ' ≤ 2 → ∀ α',
    holes α δ + holes α δ' + (holes α' δ + holes α' δ') ≤ 2 →
    (∀ s ∈ oneBit, ∃ y, andOf α α' δ δ' y = orOf α α' δ δ' y ∧ andOf α α' δ δ' (neg s y) = orOf α α' δ δ' (neg s y) ∧
      andOf α α' δ δ' y ≠ andOf α α' δ δ' (neg s y)) →
    ∃ s, ∀ x, (andOf α α' δ δ' x = orOf α α' δ δ' x ↔ F (neg s x) = Pump.G (neg s x)) ∧
      (andOf α α' δ δ' x = orOf α α' δ δ' x → andOf α α' δ δ' x = F (neg s x)) := by
  decide +kernel

theorem eq_pump {Γ : Set B4} {T : B4 → Bool} (hA : AndRoot row1 row2 Γ T) (hO : OrRoot col1 col2 Γ T)
    (hf : ∀ s ∈ oneBit, ∃ y ∈ Γ, neg s y ∈ Γ ∧ T y ≠ T (neg s y)) (hΓ : Γᶜ.ncard ≤ 2) :
    Γᶜ.ncard = 2 ∧ ∃ s, ∀ x, (x ∈ Γ ↔ neg s x ∈ Γp) ∧ (x ∈ Γ → T x = F (neg s x)) := by
  classical
  obtain ⟨f, g, hA⟩ := hA
  obtain ⟨p, q, hO⟩ := hO
  let α (a : Bool) : Part := ((f (a, true), f (a, false)), (p (a, true), p (a, false)))
  let δ (d : Bool) : Part := ((g (true, d), g (false, d)), (q (true, d), q (false, d)))
  let F' (x : B4) := f (row1 x) && g (row2 x)
  let G' (x : B4) := p (col1 x) || q (col2 x)
  have hF (x : B4) : andOf (α true) (α false) (δ true) (δ false) x = F' x := by
    obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := x <;> rfl
  have hG (x : B4) : orOf (α true) (α false) (δ true) (δ false) x = G' x := by
    obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := x <;> rfl
  have sub (x) (hx : x ∈ Γ) : F' x = G' x := (hA x hx).symm.trans (hO x hx)
  have hle : ({x | F' x ≠ G' x} : Set B4) ⊆ Γᶜ := fun x hx h => hx (sub x h)
  have hc : ({x | F' x ≠ G' x} : Set B4).ncard = holes (α true) (δ true) + holes (α true) (δ false) +
      (holes (α false) (δ true) + holes (α false) (δ false)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, holes, ite_not, ← hF, ← hG, andOf, orOf, cond]
    ring
  have h2 := hc ▸ (Set.ncard_le_ncard hle).trans hΓ
  obtain ⟨s, hs⟩ := table (α true) (δ true) (by omega) (δ false) (by omega) (α false) h2 fun s hs => by
    obtain ⟨y, hy, hy', e⟩ := hf s hs
    simp only [hF, hG]
    exact ⟨y, sub y hy, sub _ hy', by rwa [hA y hy, hA _ hy'] at e⟩
  simp only [hF, hG] at hs
  have inv (s x : B4) : neg s (neg s x) = x := by simp [neg]
  have two : 2 ≤ ({x | F' x ≠ G' x} : Set B4).ncard := by
    rw [← Set.ncard_pair (show neg s (true, false, false, true) ≠ neg s (false, true, true, false) from
      fun h => by simpa [inv] using congrArg (neg s) h)]
    refine Set.ncard_le_ncard ?_
    rintro _ (rfl | rfl) <;> simp only [Set.mem_setOf_eq, ne_eq, (hs _).1, inv] <;> decide
  have e := Set.eq_of_subset_of_ncard_le hle (hΓ.trans two)
  refine ⟨hΓ.antisymm (two.trans (Set.ncard_le_ncard hle)), s, fun x => ?_⟩
  have hx : x ∈ Γ ↔ F' x = G' x := by simpa using (Set.ext_iff.1 e x).not.symm
  exact ⟨hx.trans (hs x).1, fun h => (hA x h).trans ((hs x).2 (hx.1 h))⟩

theorem exists_holes_eq (x : B4) : ∃ (Γ : Set B4) (T : B4 → Bool), AndRoot row1 row2 Γ T ∧ OrRoot col1 col2 Γ T ∧
    (∀ s ∈ oneBit, ∃ y ∈ Γ, neg s y ∈ Γ ∧ T y ≠ T (neg s y)) ∧ Γᶜ = {x, neg (true, true, true, true) x} := by
  let s := neg x (true, false, false, true)
  refine ⟨{y | F (neg s y) = Pump.G (neg s y)}, F ∘ neg s,
    ⟨fun p => (s.1 ^^ p.1) || (s.2.1 ^^ p.2), fun p => (s.2.2.1 ^^ p.1) || (s.2.2.2 ^^ p.2), fun _ _ => rfl⟩,
    ⟨fun p => (s.1 ^^ p.1) && (s.2.2.1 ^^ p.2), fun p => (s.2.1 ^^ p.1) && (s.2.2.2 ^^ p.2), fun _ h => h⟩, ?_, ?_⟩
  · simp only [s, Set.mem_ofPred_eq, Function.comp]
    revert x; decide
  · ext y
    simp only [s, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide

end Cascade.Form.Splits.RivalRoots.Examples.Pump
