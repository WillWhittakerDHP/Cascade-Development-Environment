import Mathlib

/-!
# Carrying a reversal bit between occasions

Reference bit `r`, subject bit `x`; the instrument reports `u = r ^^ a` and `v = x ^^ b`.
-/

namespace B042.CarryOver

/-- The comparison identity. -/
theorem xor_identity (r x a b : Bool) :
    ((r ^^ a) ^^ (x ^^ b)) = ((r ^^ x) ^^ (a ^^ b)) := by
  cases r <;> cases x <;> cases a <;> cases b <;> rfl

/-- With carry-over (`a = b`) the reports determine whether the samples differ ... -/
theorem differ_determined (r x a r' x' a' : Bool)
    (hu : (r ^^ a) = (r' ^^ a')) (hv : (x ^^ a) = (x' ^^ a')) :
    (r ^^ x) = (r' ^^ x') := by
  cases r <;> cases x <;> cases a <;> cases r' <;> cases x' <;> cases a' <;> simp_all

/-- ... but not the subject: for any reports, two carry-over histories give them with
opposite subject bits (and opposite reference bits). -/
theorem subject_not_determined (u v : Bool) :
    ∃ r x a r' x' a', (r ^^ a) = u ∧ (x ^^ a) = v ∧ (r' ^^ a') = u ∧ (x' ^^ a') = v ∧ x ≠ x' :=
  ⟨u, v, false, !u, !v, true, by cases u <;> cases v <;> decide⟩

/-- A warranted reference value then gives the subject. -/
theorem subject_of_reference (r x a r' x' a' : Bool) (hr : r = r')
    (hu : (r ^^ a) = (r' ^^ a')) (hv : (x ^^ a) = (x' ^^ a')) : x = x' := by
  subst hr
  cases r <;> cases x <;> cases a <;> cases x' <;> cases a' <;> simp_all

/-- What carry-over is used for: only `a ^^ b`, not `a`. The estimate `r ^^ u ^^ v` equals `x`
exactly when `a = b`, whatever `a` is. -/
theorem estimate_correct_iff (r x a b : Bool) :
    ((r ^^ (r ^^ a)) ^^ (x ^^ b)) = x ↔ a = b := by
  cases r <;> cases x <;> cases a <;> cases b <;> decide

/-- Circular certification: if the reference value was itself taken from a reading of the reference
by the same procedure on the same occasion (`rhat = u`), the estimate is the raw subject reading. -/
theorem circular_certification (u v : Bool) : ((u ^^ u) ^^ v) = v := by
  cases u <;> cases v <;> rfl

/-- If the certifying reading had reversal `c`, the estimate errs by `c ^^ a ^^ b`. -/
theorem certified_estimate (r x a b c : Bool) :
    (((r ^^ c) ^^ (r ^^ a)) ^^ (x ^^ b)) = (x ^^ ((c ^^ a) ^^ b)) := by
  cases r <;> cases x <;> cases a <;> cases b <;> cases c <;> rfl

end B042.CarryOver

/-!
# Two instruments that calibrate on a shared reference

Each reads the reference (claimed `0`, true value `z`) and then the subject `x`.
Instrument `i` has reversal `a i` at calibration and `b i` at the subject; its corrected reading is
`(z ^^ a i) ^^ (x ^^ b i) = x ^^ z ^^ (a i ^^ b i)`.
-/
namespace B042.Mutual

def corrected (z x a b : Bool) : Bool := (z ^^ a) ^^ (x ^^ b)

theorem corrected_eq (z x a b : Bool) : corrected z x a b = ((x ^^ z) ^^ (a ^^ b)) := by
  cases z <;> cases x <;> cases a <;> cases b <;> rfl

/-- Agreement is compatible with both instruments changing. -/
theorem agree_both_change :
    corrected false false false true = corrected false false true false ∧
    corrected false false false true = true := by decide

/-- Bound of one change, reference correct: agreement settles the subject. -/
theorem agree_settles (x a₁ b₁ a₂ b₂ : Bool)
    (hbound : ¬ ((a₁ ≠ b₁) ∧ (a₂ ≠ b₂)))
    (hagree : corrected false x a₁ b₁ = corrected false x a₂ b₂) :
    corrected false x a₁ b₁ = x := by
  cases x <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [corrected]

/-- A shared reference error is not counted by the per-instrument bound: with no instrument changing
at all, the two agree, and the common answer is `x ^^ z`. Two histories with zero changes, the same
transcript, and opposite subjects. -/
theorem shared_reference_error :
    let t := fun (z x : Bool) => (corrected z x false false, corrected z x false false)
    t false false = t true true := by decide

end B042.Mutual

/-!
# Three instruments: majority and its mirror

A history over `n` subjects: subject bits `x j` and change vectors `d j : Fin 3 → Bool`;
the corrected triple for subject `j` is `fun k => x j ^^ d j k`.
The global flip `(x, d) ↦ (¬x, ¬d)` preserves every transcript.
-/
namespace B042.Mirror

def triple (x : Bool) (d : Fin 3 → Bool) : Fin 3 → Bool := fun k => x ^^ d k

theorem flip_preserves (x : Bool) (d : Fin 3 → Bool) :
    triple (!x) (fun k => !d k) = triple x d := by
  funext k; simp [triple]

def weight (d : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun k => d k = true).card

/-- "At most one change" and "at most one retains" are exchanged by the flip. -/
theorem flip_exchanges (d : Fin 3 → Bool) :
    weight d ≤ 1 ↔ 2 ≤ weight (fun k => !d k) := by
  revert d; decide

/-- Under "at most one change", the triple determines the subject. -/
theorem atMostOneChange_determines (x x' : Bool) (d d' : Fin 3 → Bool)
    (hd : weight d ≤ 1) (hd' : weight d' ≤ 1) (h : triple x d = triple x' d') : x = x' := by
  revert x x' d d'; decide

/-- Every triple is possible under each account, and the two accounts give opposite subjects. -/
theorem every_triple_both (t : Fin 3 → Bool) :
    ∃ x d x' d', weight d ≤ 1 ∧ 2 ≤ weight d' ∧ triple x d = t ∧ triple x' d' = t ∧ x' = !x := by
  revert t; decide

/-- Fixed possible exception `k`: each subject's change vector is zero or the unit vector at `k`.
Two subjects with corrected triples `001` and `010` are infeasible for every `k`. -/
def unit (k : Fin 3) : Fin 3 → Bool := fun j => decide (j = k)

theorem fixed_exception_refuted (k : Fin 3) (x₁ x₂ : Bool) (d₁ d₂ : Fin 3 → Bool)
    (h₁ : d₁ = (fun _ => false) ∨ d₁ = unit k) (h₂ : d₂ = (fun _ => false) ∨ d₂ = unit k) :
    ¬ (triple x₁ d₁ = ![false, false, true] ∧ triple x₂ d₂ = ![false, true, false]) := by
  rintro ⟨e₁, e₂⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    · have a := congrFun e₁ 0; have b := congrFun e₁ 1; have c := congrFun e₁ 2
      have a' := congrFun e₂ 0; have b' := congrFun e₂ 1; have c' := congrFun e₂ 2
      fin_cases k <;> cases x₁ <;> cases x₂ <;> simp_all [triple, unit]

/-- With a moving exception the same pair is feasible (both subjects `0`). -/
theorem moving_exception_feasible :
    triple false (unit 2) = ![false, false, true] ∧ triple false (unit 1) = ![false, true, false] := by
  constructor <;> funext j <;> fin_cases j <;> rfl

/-- If the change vector is fixed across subjects, the corrected triples of two subjects differ by
`000` or `111`; so `001`, `010` refute fixed behavior on its own, under either account. -/
theorem fixed_behavior_refuted (x₁ x₂ : Bool) (d : Fin 3 → Bool) :
    ¬ (triple x₁ d = ![false, false, true] ∧ triple x₂ d = ![false, true, false]) := by
  rintro ⟨e₁, e₂⟩
  have a := congrFun e₁ 0; have b := congrFun e₁ 1
  have a' := congrFun e₂ 0; have b' := congrFun e₂ 1
  cases x₁ <;> cases x₂ <;> simp_all [triple]

/-- The mirror preserves whether two subjects differ. -/
theorem flip_preserves_difference (x₁ x₂ : Bool) : ((!x₁) ^^ (!x₂)) = (x₁ ^^ x₂) := by
  cases x₁ <;> cases x₂ <;> rfl

/-- A reference of known value read on the subject's occasion (same change vector) reveals the
change vector, so it breaks the mirror: the flip would have to reverse the known value. -/
theorem reference_reveals (z : Bool) (d d' : Fin 3 → Bool)
    (h : triple z d = triple z d') : d = d' := by
  funext k; have := congrFun h k; simp [triple] at this; exact this

/-- Two (subject, change-vector) pairs give the same triple iff they are equal or mirror images. -/
theorem triple_eq_iff (x x' : Bool) (d d' : Fin 3 → Bool) :
    triple x d = triple x' d' ↔ (x = x' ∧ d = d') ∨ (x' = !x ∧ d' = fun k => !d k) := by
  constructor
  · intro h
    cases x <;> cases x'
    · left; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simpa [triple] using this
    · right; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simp [triple] at this; simp [this]
    · right; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simp [triple] at this; simp [this]
    · left; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simpa [triple] using this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (flip_preserves x d).symm

/-- An account (a set of admitted change vectors) settles the subject from the corrected triple iff
it never admits both a change vector and its complement (coset-leader decoding for the repetition
code). -/
theorem account_settles_iff (D : Set (Fin 3 → Bool)) :
    (∀ x x' d d', d ∈ D → d' ∈ D → triple x d = triple x' d' → x = x') ↔
      ∀ d ∈ D, (fun k => !d k) ∉ D := by
  constructor
  · intro h d hd hd'
    have := h false true d (fun k => !d k) hd hd' (by
      rw [triple_eq_iff]; right; exact ⟨rfl, rfl⟩)
    exact absurd this (by decide)
  · intro h x x' d d' hd hd' e
    rcases (triple_eq_iff x x' d d').1 e with ⟨hx, _⟩ | ⟨_, rfl⟩
    · exact hx
    · exact absurd hd' (h d hd)

/-- Mirror accounts give mirror answers: if `D'` is the complement-image of `D`, every history under
`D` has a history under `D'` with the same triple and the opposite subject. -/
theorem mirror_account (D : Set (Fin 3 → Bool)) (x : Bool) (d : Fin 3 → Bool) (hd : d ∈ D) :
    (fun k => !d k) ∈ (fun e => fun k => !e k) '' D ∧ triple (!x) (fun k => !d k) = triple x d :=
  ⟨⟨d, hd, rfl⟩, flip_preserves x d⟩

end B042.Mirror
