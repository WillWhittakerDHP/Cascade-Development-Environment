import CascadeMemory.Settling.Obstructions.BlockSensitivity

/-!
# The parity criterion for settling with independent switches

Situations are assignments `x : κ → Bool` of independent switches. The live family `live U v`
leaves the switches in the finite set `U` unread and fixes every other switch to the background
`v`. Test `j` reads switch `j`. The question is the parity of the switches in `S`.

Main result `settleable_iff`: parity on `S` is settleable with accessible tests `A` within `b`
readings iff every unread relevant switch is accessible and there are at most `b` of them.

* `slack_conservation`: reading an accessible relevant unread switch uses up exactly one unit of allowance, on either
  outcome.
* `no_early_warrant`: while a relevant switch stays unread, no response is warranted.  OR on two switches also takes
  two readings (`Examples.OrQuestion.settleable_univ_iff`), but one reading can warrant the answer
  (`Examples.OrQuestion.lucky_branch`).
* `Examples.DependentSwitches`: two switches constrained to agree have parity settled without a reading, so the switches
  must be independent.
* `Examples.Presentations`: with the test `x 0 xor x 1` one reading settles the parity of two switches.
-/

namespace Cascade.Settling.Parity

open Settling BlockSensitivity _root_.Inquiry.Resolution

set_option linter.unusedSectionVars false

variable {κ : Type} [DecidableEq κ]

/-- Live family: switches outside `U` are fixed to the background `v`. -/
def live (U : Finset κ) (v : κ → Bool) : Set (κ → Bool) := {x | ∀ j, j ∉ U → x j = v j}

/-- Test `j` reads switch `j`. -/
def sw : κ → (κ → Bool) → Bool := fun j x => x j

/-- Number of switches of `S` that are on. -/
def psum (S : Finset κ) (x : κ → Bool) : ℕ := ∑ j ∈ S, if x j then 1 else 0

/-- Parity of `x` on `S`, as a Boolean (`true` iff an odd number of switches of `S` are on). -/
def par (S : Finset κ) (x : κ → Bool) : Bool := decide (psum S x % 2 = 1)

/-- The parity question: the acceptable response is the parity. -/
def R (S : Finset κ) (x : κ → Bool) (y : Bool) : Prop := y = par S x

theorem mem_live {U : Finset κ} {v x : κ → Bool} : x ∈ live U v ↔ ∀ j, j ∉ U → x j = v j :=
  Iff.rfl

theorem mem_cell {t : κ → (κ → Bool) → Bool} {Γ : Set (κ → Bool)} {i : κ} {o : Bool}
    {x : κ → Bool} : x ∈ cell t Γ i o ↔ x ∈ Γ ∧ t i x = o := Iff.rfl

theorem cell_live_of_mem {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∈ U) (o : Bool) :
    cell sw (live U v) j o = live (U.erase j) (Function.update v j o) := by
  ext x
  rw [mem_cell, mem_live, mem_live]
  constructor
  · rintro ⟨h, rfl⟩ k hk
    by_cases hkj : k = j
    · subst hkj; simp [sw]
    · rw [Function.update_of_ne hkj]
      exact h k (fun hk' => hk (Finset.mem_erase.2 ⟨hkj, hk'⟩))
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hkj : k ≠ j := fun e => hk (e ▸ hj)
      rw [h k (fun hk' => hk (Finset.mem_of_mem_erase hk')), Function.update_of_ne hkj]
    · show x j = o
      rw [h j (fun h' => (Finset.notMem_erase j U) h')]; simp

theorem cell_live_of_not_mem {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∉ U) :
    cell sw (live U v) j (v j) = live U v := by
  ext x
  rw [mem_cell]
  exact ⟨fun h => h.1, fun h => ⟨h, h j hj⟩⟩

theorem cell_live_of_not_mem_ne {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∉ U) {o : Bool}
    (ho : o ≠ v j) : cell sw (live U v) j o = ∅ := by
  ext x
  rw [mem_cell]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  intro h hx
  exact ho (hx.symm.trans (h j hj))

theorem psum_update (S : Finset κ) (x : κ → Bool) {j : κ} (hj : j ∈ S) (b : Bool) :
    psum S (Function.update x j b) = psum (S.erase j) x + (if b then 1 else 0) := by
  unfold psum
  rw [← Finset.sum_erase_add S _ hj]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

theorem parity_flip (P : ℕ) (b : Bool) :
    decide ((P + (if b then 1 else 0)) % 2 = 1) ≠
      decide ((P + (if (!b) then 1 else 0)) % 2 = 1) := by
  rw [Ne, decide_eq_decide]
  rcases Nat.mod_two_eq_zero_or_one P with hP | hP <;> cases b <;> simp <;> omega

omit [DecidableEq κ] in
theorem par_congr {S : Finset κ} {x x' : κ → Bool} (h : ∀ i ∈ S, x i = x' i) : par S x = par S x' := by
  rw [par, par, psum, psum, Finset.sum_congr rfl fun i hi => by rw [h i hi]]

theorem par_update_not {S : Finset κ} (x : κ → Bool) {j : κ} (hj : j ∈ S) :
    par S (Function.update x j (!x j)) = !par S x := by
  have := parity_flip (psum (S.erase j) x) (x j)
  rw [← psum_update S x hj, ← psum_update S x hj, Function.update_eq_self] at this
  exact Bool.eq_not.2 this.symm

theorem not_common_update_not {S : Finset κ} (x : κ → Bool) {i : κ} (hi : i ∈ S) (y : Bool) :
    ¬ (R S x y ∧ R S (Function.update x i (!x i)) y) := fun ⟨h, h'⟩ => by simp_all [R, par_update_not x hi]

theorem not_warranted (S U : Finset κ) (v : κ → Bool) (h : (S ∩ U).Nonempty) :
    live U v ∉ mentionSome (R S) := by
  rw [mem_mentionSome_iff]
  rintro ⟨y, hy⟩
  obtain ⟨j, hj⟩ := h
  obtain ⟨hS, hU⟩ := Finset.mem_inter.1 hj
  exact not_common_update_not v hS y ⟨hy v fun _ _ => rfl, hy _ fun k hk =>
    Function.update_of_ne (by rintro rfl; exact hk hU) _ _⟩

theorem settleable_iff (S U : Finset κ) (v : κ → Bool) (A : Set κ) (b : ℕ) :
    Settleable (R S) sw A b (live U v) ↔ ((↑(S ∩ U) : Set κ) ⊆ A ∧ (S ∩ U).card ≤ b) :=
  settleable_iff_of_sensitive (fun x hx => ⟨par S x, fun x' hx' h => (par_congr fun i hi => by
      by_cases hU : i ∈ U
      · exact h i (Finset.mem_inter.2 ⟨hi, hU⟩)
      · rw [hx i hU, hx' i hU]).symm⟩) (x := v) (fun _ _ => rfl) fun i hi =>
    ⟨Function.update v i (!v i),
      fun k hk => Function.update_of_ne (by rintro rfl; exact hk (Finset.mem_inter.1 hi).2) _ _,
      fun k hk => by simp [sw, Function.update_of_ne hk], not_common_update_not v (Finset.mem_inter.1 hi).1⟩

theorem slack_conservation {S U : Finset κ} {v : κ → Bool} {A : Set κ} {j : κ}
    (hjS : j ∈ S) (hjU : j ∈ U) (hjA : j ∈ A) (b : ℕ) (o : Bool) :
    Settleable (R S) sw A b (cell sw (live U v) j o) ↔
      Settleable (R S) sw A (b + 1) (live U v) := by
  have hj : j ∈ S ∩ U := Finset.mem_inter.2 ⟨hjS, hjU⟩
  rw [cell_live_of_mem hjU, settleable_iff, settleable_iff, Finset.inter_erase,
    Finset.card_erase_of_mem hj]
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  constructor
  · rintro ⟨hA, hb⟩
    refine ⟨fun k hk => ?_, by omega⟩
    by_cases hkj : k = j
    · rw [hkj]; exact hjA
    · exact hA (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hkj, Finset.mem_coe.1 hk⟩))
  · rintro ⟨hA, hb⟩
    exact ⟨fun k hk => hA (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hk))),
      by omega⟩

theorem no_early_warrant {S U : Finset κ} {v : κ → Bool} {j : κ} (hjU : j ∈ U)
    (h : (S ∩ U.erase j).Nonempty) (o : Bool) :
    cell sw (live U v) j o ∉ mentionSome (R S) := by
  rw [cell_live_of_mem hjU]; exact not_warranted S _ _ h

theorem psum_two (x : Fin 2 → Bool) :
    psum Finset.univ x = (if x 0 then 1 else 0) + (if x 1 then 1 else 0) :=
  Fin.sum_univ_two _

theorem par_eq_xor (x : Fin 2 → Bool) : par Finset.univ x = xor (x 0) (x 1) := by
  rw [par, psum_two]
  cases x 0 <;> cases x 1 <;> rfl

/-! ## OR has lucky branches -/

namespace Examples.OrQuestion

/-- The OR question on two switches. -/
def ROr (x : Fin 2 → Bool) (y : Bool) : Prop := y = (x 0 || x 1)

theorem settleable_univ_iff {n : ℕ} : Settleable ROr sw Set.univ n Set.univ ↔ 2 ≤ n := by
  refine (settleable_iff_of_sensitive (B := Finset.univ) (fun x _ => ⟨x 0 || x 1, fun x' _ h => ?_⟩)
    (x := fun _ => false) trivial fun i _ => ⟨Function.update (fun _ => false) i true, trivial, fun k hk => ?_,
      ?_⟩).trans (by simp)
  · have h0 : x' 0 = x 0 := h 0 (Finset.mem_univ _)
    have h1 : x' 1 = x 1 := h 1 (Finset.mem_univ _)
    simp [ROr, h0, h1]
  · simp [sw, hk]
  · fin_cases i <;> simp [ROr]

theorem lucky_branch :
    cell sw (Set.univ : Set (Fin 2 → Bool)) 0 true ∈ mentionSome ROr := by
  rw [mem_mentionSome_iff]
  refine ⟨true, fun x hx => ?_⟩
  have : x 0 = «true» := hx.2
  simp [ROr, this]

theorem univ_eq_live : (Set.univ : Set (Fin 2 → Bool)) = live Finset.univ (fun _ => false) := by
  ext x; simp [live]

end Examples.OrQuestion

/-! ## Without independence the criterion fails -/

namespace Examples.DependentSwitches

/-- Two switches constrained to agree. -/
def Γdep : Set (Fin 2 → Bool) := {x | x 0 = x 1}

theorem settleable_zero :
    Settleable (R Finset.univ) sw (∅ : Set (Fin 2)) 0 Γdep := by
  rw [settleable_zero_iff, mem_mentionSome_iff]
  refine ⟨false, fun x hx => ?_⟩
  have hx : x 0 = x 1 := hx
  show false = par Finset.univ x
  rw [par, psum_two, hx]
  cases x 1 <;> rfl

end Examples.DependentSwitches

/-! ## The same question with a different test -/

namespace Examples.Presentations

/-- Tests: `none` reads `x 0 xor x 1`; `some j` reads switch `j`. -/
def tP : Option (Fin 2) → (Fin 2 → Bool) → Bool
  | none, x => xor (x 0) (x 1)
  | some j, x => x j

theorem settleable_one_xor :
    Settleable (R Finset.univ) tP ({none} : Set (Option (Fin 2))) 1
      (Set.univ : Set (Fin 2 → Bool)) := by
  refine ⟨.ask none (fun o => .done o), ⟨Set.mem_singleton _, fun _ => trivial⟩, ?_⟩
  intro o x hx
  have : tP none x = o := hx.2
  show o = par Finset.univ x
  rw [par_eq_xor]
  exact this.symm

end Examples.Presentations

end Cascade.Settling.Parity
