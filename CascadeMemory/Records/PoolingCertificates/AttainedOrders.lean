import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# The order a claim needs, and that the path bounds are attained

By `invariant_certain_iff` the order a claim `C` needs over `B` is the least `d` with `LocallyRefutable d B C`.  A
failing case from which a change in any single one of `n` bays leads to a case of `B` where `C` holds forces order at
least `n` (`card_le_of_single_changes`).  This is sufficient, not necessary: `crossed` reads two bays and needs order 3
over all cases, though no failing case has more than two bays whose change alone repairs it (`crossed_order`).

Over all cases the order of a plan that reads bays can be computed from its tree (`succeeds_locallyRefutable_iff`): bays
`s` refute a failing case `x` exactly when every branch that `x` leaves open once only its values on `s` are known ends
at a bay known there to be bad (`FailsOn`).

Over all cases, "some bay of `s` is good" needs the full record of `s` (`someIn_locallyRefutable_iff`).

The bound `k * m + 1` for `k` observations of `m` bays each is attained by some plan for every `k` and `m`
(`screen_locallyRefutable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {I V : Type*}

theorem card_le_of_single_changes {d : ℕ} {B : Family I V} {C : Case I V → Prop} (h : LocallyRefutable d B C)
    {x : Case I V} (hx : B x) (hC : ¬ C x) (s : Finset I)
    (hs : ∀ i ∈ s, ∃ y, B y ∧ C y ∧ ∀ j, j ≠ i → x j = y j) : s.card ≤ d := by
  obtain ⟨t, ht, ref⟩ := h x hx hC
  refine (Finset.card_le_card fun i hi => ?_).trans ht
  obtain ⟨y, hy, hCy, e⟩ := hs i hi
  by_contra hit
  exact ref y hy hCy fun j hj => e j (ne_of_mem_of_not_mem hj hit)

theorem someIn_locallyRefutable_iff {d : ℕ} (s : Finset I) :
    LocallyRefutable d (fun _ : Case I Bool => True) (fun x => ∃ i ∈ s, x i = true) ↔ s.card ≤ d := by
  classical
  refine ⟨fun h => card_le_of_single_changes h (x := fun _ => false) trivial (by simp) s fun i hi =>
    ⟨fun j => decide (j = i), trivial, ⟨i, hi, by simp⟩, fun j hj => by simp [hj]⟩, fun h x _ hx => ⟨s, h, ?_⟩⟩
  rintro y - ⟨i, hi, hy⟩ e
  exact hx ⟨i, hi, (e i hi).trans hy⟩

/-- The plan names a bad bay at the end of every branch open to a case whose value at each bay `i` lies in `ρ i`; a
branch that reads `i` and finds `v` leaves only `v` there. -/
def FailsOn [DecidableEq I] (good : V → Prop) : Tree I V I → (I → Set V) → Prop
  | .done i, ρ => ∀ v ∈ ρ i, ¬ good v
  | .ask i next, ρ => ∀ v ∈ ρ i, FailsOn good (next v) (Function.update ρ i {v})

theorem failsOn_iff [DecidableEq I] (good : V → Prop) (p : Tree I V I) (ρ : I → Set V)
    (hρ : ∀ i, (ρ i).Nonempty) : FailsOn good p ρ ↔ ∀ y, (∀ i, y i ∈ ρ i) → ¬ Succeeds good bay p y := by
  induction p generalizing ρ with
  | done i =>
    refine ⟨fun h y hy => h _ (hy i), fun h v hv => ?_⟩
    choose x hx using hρ
    have := h (Function.update x i v) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hv
      · simpa [hj] using hx j
    simpa [Succeeds, run, Tree.run] using this
  | ask i next ih =>
    have hu (v : V) (j : I) : (Function.update ρ i {v} j).Nonempty := by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using hρ j
    simp only [FailsOn, ih _ _ (hu _)]
    constructor
    · intro h y hy
      refine h (y i) (hy i) y fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using hy j
    · intro h v hv y hy
      obtain rfl : y i = v := by simpa using hy i
      refine h y fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact hv
      · simpa [hj] using hy j

theorem succeeds_locallyRefutable_iff [DecidableEq I] (good : V → Prop) {d : ℕ} (p : Tree I V I) :
    LocallyRefutable d (fun _ => True) (Succeeds good bay p) ↔
      ∀ x, ¬ Succeeds good bay p x → ∃ s : Finset I, s.card ≤ d ∧ FailsOn good p fun i => {v | i ∈ s → x i = v} := by
  simp only [LocallyRefutable, true_implies]
  refine forall₂_congr fun x _ => exists_congr fun s => and_congr_right fun _ => ?_
  rw [failsOn_iff _ _ _ fun i => ⟨x i, fun _ => rfl⟩]
  exact forall_congr' fun y => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- Read bay 0.  If it is bad, read bay 1 and name 0 or 2 as it is good or bad; if it is good, read bay 2 and name 3 or
1 as it is good or bad. -/
def crossed : Tree (Fin 4) Bool (Fin 4) :=
  .ask 0 fun a => if a then .ask 2 fun b => if b then .done 3 else .done 1
    else .ask 1 fun b => if b then .done 0 else .done 2

theorem crossed_within : crossed.Within Set.univ 2 :=
  ⟨trivial, by rintro (_ | _) <;> exact ⟨trivial, by rintro (_ | _) <;> trivial⟩⟩

theorem crossed_order :
    ¬ LocallyRefutable 2 (fun _ => True) (Succeeds (· = true) bay crossed) ∧
    ∀ x, ¬ Succeeds (· = true) bay crossed x → ∀ s : Finset (Fin 4),
      (∀ i ∈ s, ∃ y, Succeeds (· = true) bay crossed y ∧ ∀ j, j ≠ i → x j = y j) → s.card ≤ 2 := by
  simp only [LocallyRefutable, Succeeds, true_implies]
  constructor <;> decide +kernel

section Screen

variable {O : Type*} {m : ℕ}

/-- The reply to observation `o`: whether some bay of its block of `m` is good. -/
def blockReply (o : O) (x : Case (O × Fin m ⊕ Bool) Bool) : Bool := decide (∃ j, x (.inl (o, j)) = true)

/-- Observe the blocks in `l` in turn.  At the first good reply name the extra bay `true`; if there is none, name the
extra bay `false`. -/
def screen : List O → Tree O Bool (O × Fin m ⊕ Bool)
  | [] => .done (.inr false)
  | o :: l => .ask o fun b => if b then .done (.inr true) else screen l

theorem screen_within : ∀ l : List O, (screen (m := m) l).Within Set.univ l.length
  | [] => trivial
  | _ :: l => ⟨trivial, by rintro (_ | _); exacts [screen_within l, trivial]⟩

theorem run_screen (l : List O) (x : Case (O × Fin m ⊕ Bool) Bool) :
    run blockReply (screen l) x = .inr (decide (∃ o ∈ l, ∃ j, x (.inl (o, j)) = true)) := by
  induction l with
  | nil => simp [screen, run, Tree.run]
  | cons o l ih =>
    by_cases h : ∃ j, x (.inl (o, j)) = true
    · simp [screen, run, Tree.run, blockReply, h]
    · simp only [screen, run, Tree.run, blockReply, h, decide_false, Bool.false_eq_true, if_false, List.mem_cons,
        exists_eq_or_imp, false_or]
      exact ih

theorem screen_locallyRefutable_iff {d : ℕ} {l : List O} (hl : l.Nodup) :
    LocallyRefutable d (fun _ : Case (O × Fin m ⊕ Bool) Bool => True)
      (fun x => x (run blockReply (screen l) x) = true) ↔ l.length * m + 1 ≤ d := by
  classical
  constructor
  · intro h
    let s : Finset (O × Fin m ⊕ Bool) := (l.toFinset ×ˢ Finset.univ).disjSum {false}
    have hs : s.card = l.length * m + 1 := by simp [s, List.toFinset_card_of_nodup hl]
    rw [← hs]
    refine card_le_of_single_changes h (x := fun i => decide (i = .inr true)) trivial (by simp [run_screen]) s ?_
    intro i hi
    refine ⟨fun j => decide (j = .inr true ∨ j = i), trivial, ?_, fun j hj => by simp [hj]⟩
    rcases i with ⟨o, j⟩ | b
    · have : o ∈ l := by simpa [s] using hi
      simp [run_screen, this]
    · obtain rfl : b = false := by simpa [s] using hi
      simp [run_screen]
  · intro h x hx hC
    have hsupp (o : O) : Supported (fun _ => True) (blockReply (m := m) o)
        (Finset.univ.image fun j => .inl (o, j)) := by
      intro x y _ _ e
      simp only [blockReply]
      congr! 3 with j
      rw [e (.inl (o, j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    obtain ⟨s, hs, r⟩ := menu_locallyRefutable (· = true) (m := m) hsupp
      (fun _ => Finset.card_image_le.trans (by simp)) (screen_within l) x hx hC
    exact ⟨s, hs.trans h, r⟩

end Screen

end Cascade.Records.PoolingCertificates
