import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# How many rounds of splitting are enough

A decreasing sequence of partitions of a nonempty finite set that stays put once it repeats is constant from the step
one below the number of elements on (`setoid_chain_stationary`).  So on a finite state space the coarsest stable
refinement is reached one round before the number of states (`approx_eq_csr`, `approx_card_eq_csr`), and with finitely
many labels, decidable steps and a decidable initial partition each round is decidable (`decidableApprox`).  On an
infinite state space no finite number of rounds need be enough, even when no state has more than one successor
(`countdown_no_round_enough`).

For a deterministic system, `n` rounds from the partition by outputs relate the states whose outputs agree after every
word of length at most `n` (`Deterministic.approx_iff_words`).  Future equivalence of total deterministic operations,
for the words over an allowed alphabet, is the coarsest stable refinement of the partition by present reports
(`fut_iff_csr`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation

variable {S L O : Type*}

theorem setoid_chain_stationary [Finite S] [Nonempty S] (E : ℕ → Setoid S)
    (hle : ∀ n, E (n + 1) ≤ E n) (hfix : ∀ n, E (n + 1) = E n → E (n + 2) = E (n + 1)) (n : ℕ)
    (hn : Nat.card S ≤ n + 1) : E (n + 1) = E n := by
  have key (n : ℕ) : E (n + 1) = E n ∨ n < Nat.card (Quotient (E n)) := by
    induction n with
    | zero => have : Nonempty (Quotient (E 0)) := ‹Nonempty S›.map (Quotient.mk _); exact .inr Nat.card_pos
    | succ n ih =>
      rcases ih with h | h
      · exact .inl (hfix n h)
      by_cases e : E (n + 1) = E n
      · exact .inl (hfix n e)
      let f : Quotient (E (n + 1)) → Quotient (E n) := Quotient.map' id fun _ _ => (hle n ·)
      have hf : f.Surjective := fun x => x.inductionOn' fun a => ⟨Quotient.mk'' a, rfl⟩
      refine .inr (Nat.lt_of_le_of_lt h ((Nat.card_le_card_of_surjective f hf).lt_of_ne fun hc => e ?_))
      have hi := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc.symm⟩
      exact le_antisymm (hle n) fun x y h => Quotient.exact (hi.1 (Quotient.sound h))
  rcases key n with h | h
  · exact h
  have hc := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := E n))
  have hi := (Nat.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, le_antisymm (hn.trans h) hc⟩
  refine le_antisymm (hle n) fun x y h => ?_
  rw [hi.1 (Quotient.sound h)]

theorem approx_eq_csr [Finite S] (T : LTS S L) (p : Setoid S) {n : ℕ} (hn : Nat.card S ≤ n + 1) :
    approx T p n = coarsestStableRefinement T p := by
  rcases isEmpty_or_nonempty S with h | h
  · exact Setoid.ext fun x => h.elim x
  exact approx_fixed_eq_csr T p n (setoid_chain_stationary (approx T p) (approx_succ_le T p)
    (fun _ h => congrArg (split T) h) n hn)

theorem approx_card_eq_csr [Finite S] (T : LTS S L) (p : Setoid S) :
    approx T p (Nat.card S) = coarsestStableRefinement T p := approx_eq_csr T p (Nat.le_succ _)

instance decidableApprox [Fintype S] [Fintype L] (T : LTS S L) [∀ a x y, Decidable (T.step a x y)]
    (p : Setoid S) [DecidableRel p] : ∀ n, DecidableRel (approx T p n)
  | 0 => ‹DecidableRel p›
  | n + 1 => fun x y => by
    have := decidableApprox T p n
    exact inferInstanceAs (Decidable (approx T p n x y ∧ ∀ a,
      (∀ x', T.step a x x' → ∃ y', T.step a y y' ∧ approx T p n x' y') ∧
      ∀ y', T.step a y y' → ∃ x', T.step a x x' ∧ approx T p n x' y'))

theorem countdown_no_round_enough (n : ℕ) :
    let T : LTS ℕ Unit := ⟨fun _ x y => x = y + 1⟩
    approx T ⊤ n ≠ coarsestStableRefinement T ⊤ := by
  intro T h
  have together (k : ℕ) : ∀ x y, k ≤ x → k ≤ y → approx T ⊤ k x y := by
    induction k with
    | zero => exact fun _ _ _ _ => trivial
    | succ k ih =>
      refine fun x y hx hy => ⟨ih x y (by omega) (by omega), fun _ => ⟨?_, ?_⟩⟩
      · rintro x' rfl
        exact ⟨y - 1, show y = y - 1 + 1 by omega, ih _ _ (by omega) (by omega)⟩
      · rintro y' rfl
        exact ⟨x - 1, show x = x - 1 + 1 by omega, ih _ _ (by omega) (by omega)⟩
  have apart (x : ℕ) : ¬ coarsestStableRefinement T ⊤ x (x + 1) := by
    induction x with
    | zero => exact fun h => by obtain ⟨x', hx, -⟩ := (csr_isBisim T ⊤ _ _ h ()).2 0 rfl; cases hx
    | succ x ih =>
      exact fun h => by
        obtain ⟨x', hx, h'⟩ := (csr_isBisim T ⊤ _ _ h ()).2 (x + 1) rfl
        cases hx; exact ih h'
  exact apart n (h ▸ together n n (n + 1) le_rfl (by omega))

theorem Deterministic.approx_iff_words (D : Deterministic S L O) (n : ℕ) (x y : S) :
    approx D.toLTS (Setoid.ker D.out) n x y ↔ ∀ w : List L, w.length ≤ n → D.beh x w = D.beh y w := by
  induction n generalizing x y with
  | zero =>
    exact ⟨fun h w hw => by obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw); exact h, fun h => h [] le_rfl⟩
  | succ n ih =>
    constructor
    · rintro ⟨h, h'⟩ (_ | ⟨a, w⟩) hw
      · exact (ih _ _).1 h [] (Nat.zero_le _)
      · obtain ⟨y', rfl, hy⟩ := (h' a).1 _ rfl
        exact (ih _ _).1 hy w (Nat.le_of_succ_le_succ hw)
    · intro h
      have hs a : approx D.toLTS (Setoid.ker D.out) n (D.next a x) (D.next a y) :=
        (ih _ _).2 fun w hw => h (a :: w) (Nat.succ_le_succ hw)
      exact ⟨(ih _ _).2 fun w hw => h w (hw.trans n.le_succ),
        fun a => ⟨by rintro _ rfl; exact ⟨_, rfl, hs a⟩, by rintro _ rfl; exact ⟨_, rfl, hs a⟩⟩⟩

section Fut
open Withdrawal.Ledgers.EntryLedger (Fut runOps)

theorem run_coe (act : S → O → S) (obs : S → L) (Ω : Set O) (w : List Ω) (s : S) :
    Deterministic.run ⟨obs, fun (o : Ω) s => act s o⟩ w s = runOps act s (w.map (↑)) := List.foldl_map.symm

theorem fut_iff_csr (act : S → O → S) (obs : S → L) (Ω : Set O) (x y : S) :
    Fut act obs Ω x y ↔
      coarsestStableRefinement (Deterministic.toLTS ⟨obs, fun (o : Ω) s => act s o⟩) (Setoid.ker obs) x y := by
  refine Iff.trans ?_ (Deterministic.csr_iff_beh _ x y).symm
  constructor
  · intro h
    funext w
    simpa only [Deterministic.beh, run_coe] using h (w.map (↑)) (by simp +contextual)
  · intro h w hw
    lift w to List Ω using hw
    simpa only [Deterministic.beh, run_coe] using congrFun h w

end Fut

end Cascade.Dynamics.Bisimulation
