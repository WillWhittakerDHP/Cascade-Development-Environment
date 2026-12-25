import CascadeMemory.Settling.Obstructions.Characterization

/-!
# Settling a question with an instrument of unknown behaviour

A situation is a case together with the behaviour of an instrument, and calibration tests read something about the
behaviour alone, possibly without determining it.  When every live case can occur with every live behaviour and the
cases have no common acceptable response, the instrument may be read first: `n + 1` readings settle a question about the
case iff, whatever the instrument reads, `n` calibration readings settle it on the situations that give that reading
(`settleable_unknown_behaviour_iff`).

This fails for several instruments (`calibration_first`): there calibrating first settles in two readings, and no
instrument read first does.  If `k` calibration readings leave only sets of behaviours on each of which `m` readings
settle the question, then `k + m` readings settle it (`settleable_prod_of_calibration`).  With `k = 1` the extra reading
can be needed: in `Examples.Uncalibrated` one reading settles the question for each behaviour, two settle it jointly,
and one does not (`one_reading_not_settles`).

When several responses may be acceptable, a question can stay unsettled at every allowance although it is settled for
each behaviour and any two situations share an acceptable response (`jointly_blocked`).
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X E Y ι O : Type}

theorem settleable_of_insert_constant {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {j : ι} {o : O} :
    ∀ {n : ℕ} {Γ : Set X}, (∀ x ∈ Γ, t j x = o) → Settleable R t (insert j A) n Γ → Settleable R t A n Γ
  | 0, _, _, h => (settleable_zero_iff ..).2 ((settleable_zero_iff ..).1 h)
  | n + 1, Γ, hj, h => by
    obtain h | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_succ_iff ..).2 (.inl h)
    · exact settleable_mono (Γ := cell t Γ i o) R t subset_rfl n.le_succ (fun x hx => ⟨hx, hj x hx⟩)
        (settleable_of_insert_constant (fun x hx => hj x hx.1) (h o))
    · exact (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o' =>
        settleable_of_insert_constant (fun x hx => hj x hx.1) (h o')⟩)

theorem settleable_unknown_behaviour_iff {R : X → Y → Prop} {t : ι → X × E → O} {K : Set ι} {j : ι} {Γ : Set X}
    (hK : ∀ i ∈ K, ∃ c : E → O, ∀ s, t i s = c s.2) (hΓ : Γ ∉ mentionSome R) {n : ℕ} {B : Set E} :
    Settleable (fun s => R s.1) t (insert j K) (n + 1) (Γ ×ˢ B) ↔
      ∀ o, Settleable (fun s => R s.1) t K n (cell t (Γ ×ˢ B) j o) := by
  refine ⟨fun h => ?_, fun h => (settleable_succ_iff ..).2
    (.inr ⟨j, .inl rfl, fun o => settleable_mono _ t (Set.subset_insert j K) le_rfl subset_rfl (h o)⟩)⟩
  induction n generalizing B with
  | zero =>
    intro o
    obtain ⟨y, hy⟩ | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_zero_iff ..).2 ⟨y, fun s hs => hy s hs.1⟩
    · exact settleable_of_insert_constant (fun s hs => hs.2) (h o)
    · obtain ⟨c, hc⟩ := hK i hi
      obtain ⟨y, -⟩ := (settleable_zero_iff ..).1 (h o)
      refine (settleable_zero_iff ..).2 ⟨y, fun s hs => (hΓ ?_).elim⟩
      obtain ⟨z, hz⟩ := (settleable_zero_iff ..).1 (h (c s.2))
      exact ⟨z, fun x hx => hz (x, s.2) ⟨⟨hx, hs.1.2⟩, hc _⟩⟩
  | succ n ih =>
    intro o
    obtain ⟨y, hy⟩ | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_succ_iff ..).2 (.inl ⟨y, fun s hs => hy s hs.1⟩)
    · exact settleable_of_insert_constant (fun s hs => hs.2) (h o)
    · obtain ⟨c, hc⟩ := hK i hi
      refine (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o' => ?_⟩)
      have e : cell t (Γ ×ˢ B) i o' = Γ ×ˢ {e | e ∈ B ∧ c e = o'} := by
        ext s; simp [cell, hc, and_assoc]
      refine settleable_mono _ t subset_rfl le_rfl ?_ (ih (e ▸ h o') o)
      exact e ▸ fun s hs => ⟨⟨hs.1.1, hs.2⟩, hs.1.2⟩

theorem settleable_prod_of_calibration {R : X → Y → Prop} {t : ι → X × E → O} {c : ι → E → O} {K A : Set ι} {Γ : Set X}
    (hK : ∀ i ∈ K, ∀ s, t i s = c i s.2) (hKA : K ⊆ A) {m k : ℕ} {B : Set E}
    (h : Settleable (fun e (C : {C : Set E // Settleable (fun s => R s.1) t A m (Γ ×ˢ C)}) => e ∈ C.1) c K k B) :
    Settleable (fun s => R s.1) t A (k + m) (Γ ×ˢ B) := by
  rw [Nat.add_comm]
  refine settleable_add (Q := fun s (C : {C : Set E // Settleable (fun s => R s.1) t A m (Γ ×ˢ C)}) => s.2 ∈ C.1) ?_
    fun C => settleable_mono _ _ subset_rfl le_rfl (by exact fun s hs => ⟨hs.1.1, hs.2⟩) C.2
  induction k generalizing B with
  | zero => exact (settleable_zero_iff ..).2 (((settleable_zero_iff ..).1 h).imp fun C hC s hs => hC _ hs.2)
  | succ k ih =>
    refine (settleable_succ_iff ..).2 (((settleable_succ_iff ..).1 h).imp (.imp fun C hC s hs => hC _ hs.2) ?_)
    rintro ⟨i, hi, h⟩
    exact ⟨i, hKA hi, fun o => settleable_mono _ _ subset_rfl le_rfl
      (by exact fun s hs => ⟨hs.1.1, hs.1.2, (hK i hi s).symm.trans hs.2⟩) (ih (h o))⟩

/- Three instruments and a calibration test, `none`, that reads the behaviour `e`.  Instrument `i` reports the case when
`e = i` and otherwise reads `0`. -/
theorem calibration_first :
    let R := fun (s : Bool × Fin 3) (y : Bool) => s.1 = y
    let t : Option (Fin 3) → Bool × Fin 3 → Fin 3 := fun i s =>
      i.elim s.2 fun i => if s.2 = i ∧ s.1 = true then 1 else 0
    (∀ e, Settleable R t {some e} 1 (Set.univ ×ˢ {e})) ∧ Settleable R t Set.univ 2 Set.univ ∧
      ∀ j : Fin 3, ¬ ∀ o, Settleable R t Set.univ 1 (cell t Set.univ (some j) o) := by
  intro R t
  refine ⟨fun e => ⟨.ask (some e) fun o => .done (o = 1), ⟨rfl, fun _ => trivial⟩, ?_⟩,
    ⟨.ask none fun e => .ask (some e) fun o => .done (o = 1), ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩,
    fun j h => ?_⟩
  · rintro o ⟨x, e'⟩ ⟨⟨-, h⟩, rfl⟩
    obtain rfl : e' = e := h
    revert x e'; decide
  · rintro e o ⟨x, e'⟩ ⟨⟨-, rfl⟩, rfl⟩
    revert x e'; decide
  · have key : ∀ (j : Fin 3) (i : Option (Fin 3)), ∃ e, t (some j) (true, e) = 0 ∧ t (some j) (false, e) = 0 ∧
        t i (true, e) = t i (false, e) := by decide
    obtain ⟨y, hy⟩ | ⟨i, -, hi⟩ := (settleable_succ_iff ..).1 (h 0)
    · obtain ⟨e, a, b, -⟩ := key j none
      exact absurd ((hy (true, e) ⟨trivial, a⟩).trans (hy (false, e) ⟨trivial, b⟩).symm) (by simp)
    · obtain ⟨e, a, b, d⟩ := key j i
      obtain ⟨y, hy⟩ := (settleable_zero_iff ..).1 (hi (t i (false, e)))
      exact absurd ((hy (true, e) ⟨⟨trivial, a⟩, d⟩).trans (hy (false, e) ⟨⟨trivial, b⟩, rfl⟩).symm) (by simp)

/- The situation is `(x, e)`, the reading `x + e`, and every response but `x` is acceptable. -/
theorem jointly_blocked :
    let R := fun (s : Fin 3 × Fin 3) (y : Fin 3) => y ≠ s.1
    let t := fun (_ : Unit) (s : Fin 3 × Fin 3) => s.1 + s.2
    (∀ e, Settleable R t Set.univ 1 (Set.univ ×ˢ {e})) ∧ (∀ s s', ∃ y, R s y ∧ R s' y) ∧
      ∀ n, ¬ Settleable R t Set.univ n Set.univ := by
  intro R t
  refine ⟨fun e => ⟨.ask () fun o => .done (o - e + 1), ⟨trivial, fun _ => trivial⟩, ?_⟩, by decide, fun n =>
    not_settleable_of_obstruction R t Set.univ (Δ := {s | s.1 + s.2 = 0}) (Set.subset_univ _) ⟨(0, 0), rfl⟩
      (fun _ _ _ hx _ hx' => hx.trans hx'.symm) (fun ⟨y, hy⟩ => hy (y, -y) (add_neg_cancel y) rfl) n⟩
  rintro o ⟨x, e'⟩ ⟨⟨-, rfl⟩, rfl⟩
  revert x e'; decide

end Cascade.Settling
