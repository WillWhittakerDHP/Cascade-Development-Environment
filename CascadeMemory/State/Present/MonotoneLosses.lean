import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FinCases

/-!
# Answers at places that are lost one after another

Things `i` are at places, or nowhere.  Each place has fixed answers to the questions `q` until it is lost, after which
a thing there is answered no to everything; places lost at a demand or time `t` stay lost at later ones.  A finding
`(t, q, v)` about `i` says that `i` was answered `v` to `q` at `t`.

* `k` places account for given findings (`Explained`) iff the things ever answered yes can be given `k` colours so that
  no three of one colour, `i`, `j`, `l`, are found as follows: `i` answered no to `q` at some `t`, `j` answered yes to
  `q` at some time, and `l` answered yes to something at `t` or later (`explained_iff`).
* When all findings are made at once this is a condition on pairs: no two of one colour are answered differently
  (`explained_at_once_iff`).
* In general pairs are not enough: one place can account for the findings about any two of three things and not for all
  three (`Examples.pairs_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Losses

variable {I ι Q : Type*} [Preorder I]

/-- `k` places with fixed answers `col`, of which those in `dead t` are lost at `t`, and things `i` at `σ i` give the
findings `ρ`. -/
def Explained (k : ℕ) (ρ : ι → Set (I × Q × Bool)) : Prop :=
  ∃ (col : Q → Set (Fin k)) (dead : I → Set (Fin k)) (σ : ι → Option (Fin k)), Monotone dead ∧
    ∀ i, ∀ f ∈ ρ i, (∃ x, σ i = some x ∧ x ∉ dead f.1 ∧ x ∈ col f.2.1) ↔ f.2.2 = true

theorem explained_iff {k : ℕ} (ρ : ι → Set (I × Q × Bool)) :
    Explained k ρ ↔ ∃ c : {i // ∃ t q, (t, q, true) ∈ ρ i} → Fin k,
      ∀ i j l, c i = c j → c j = c l → ∀ t q, (t, q, false) ∈ ρ i.1 → ∀ t', (t', q, true) ∈ ρ j.1 →
        ∀ u q', (u, q', true) ∈ ρ l.1 → ¬ t ≤ u := by
  constructor
  · rintro ⟨col, dead, σ, mono, h⟩
    have at_ : ∀ i : {i // ∃ t q, (t, q, true) ∈ ρ i}, ∃ x, σ i.1 = some x := fun ⟨i, t, q, hi⟩ =>
      let ⟨x, hx, _⟩ := (h i _ hi).2 rfl; ⟨x, hx⟩
    choose x hx using at_
    refine ⟨x, fun i j l hij hjl t q ha t' hb u q' hd le => ?_⟩
    obtain ⟨y, hy, _, hq⟩ := (h j.1 _ hb).2 rfl
    obtain ⟨z, hz, hu, _⟩ := (h l.1 _ hd).2 rfl
    obtain rfl : x j = y := Option.some.inj ((hx j).symm.trans hy)
    obtain rfl : x l = z := Option.some.inj ((hx l).symm.trans hz)
    exact Bool.false_ne_true ((h i.1 _ ha).1 ⟨x i, hx i, fun hm => hu (hjl ▸ hij ▸ mono le hm), hij ▸ hq⟩)
  · rintro ⟨c, hc⟩
    classical
    refine ⟨fun q => {j | ∃ i, c i = j ∧ ∃ t, (t, q, true) ∈ ρ i.1},
      fun t => {j | ∃ i, c i = j ∧ ∃ s ≤ t, ∃ q, (s, q, false) ∈ ρ i.1 ∧ ∃ i', c i' = j ∧ ∃ t', (t', q, true) ∈ ρ i'.1},
      fun i => if h : ∃ t q, (t, q, true) ∈ ρ i then some (c ⟨i, h⟩) else none,
      fun s t hst j ⟨i, hi, s', hs, r⟩ => ⟨i, hi, s', hs.trans hst, r⟩, fun i f hf => ?_⟩
    obtain ⟨t, q, v⟩ := f
    by_cases hi : ∃ t q, (t, q, true) ∈ ρ i
    · simp only [dite_eq_left hi]
      cases v
      · refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨x, hx, hd, i', e, t', h'⟩
        exact hd ⟨⟨i, hi⟩, Option.some.inj hx, t, le_rfl, q, hf, i', e, t', h'⟩
      · refine iff_of_true ⟨_, rfl, ?_, ⟨i, hi⟩, rfl, t, hf⟩ rfl
        rintro ⟨a, ea, s, hs, q', ha, b, eb, t', hb⟩
        exact hc a b ⟨i, hi⟩ (ea.trans eb.symm) eb s q' ha t' hb t q hf hs
    · simp only [dite_eq_right hi]
      cases v
      · exact iff_of_false (fun ⟨_, h, _⟩ => by cases h) Bool.false_ne_true
      · exact absurd ⟨t, q, hf⟩ hi

theorem explained_at_once_iff {k : ℕ} (ρ : ι → Set (Unit × Q × Bool)) :
    Explained k ρ ↔ ∃ c : {i // ∃ t q, (t, q, true) ∈ ρ i} → Fin k,
      ∀ i j, c i = c j → ∀ q, ((), q, false) ∈ ρ i.1 → ((), q, true) ∉ ρ j.1 := by
  rw [explained_iff]
  refine exists_congr fun c => ⟨fun h i j e q hq hq' => h i j j e rfl () q hq () hq' () q hq' le_rfl,
    fun h i j l e _ t q hq t' hq' _ _ _ _ => h i j e q hq hq'⟩

namespace Examples

/-- The first thing is answered yes to `2` at time 0 and no to `0` at time 1, the second yes to `0` at time 0, the third
yes to `1` at time 2. -/
def three : Fin 3 → Set (ℕ × Fin 3 × Bool) := ![{(0, 2, true), (1, 0, false)}, {(0, 0, true)}, {(2, 1, true)}]

theorem pairs_not_enough : ¬Explained 1 three ∧ ∀ m, Explained 1 fun i : {i // i ≠ m} => three i.1 := by
  constructor
  · rw [explained_iff]
    rintro ⟨c, h⟩
    exact h ⟨0, 0, 2, by simp [three]⟩ ⟨1, 0, 0, by simp [three]⟩ ⟨2, 2, 1, by simp [three]⟩ (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) 1 0 (by simp [three]) 0 (by simp [three]) 2 1 (by simp [three]) (by omega)
  · intro m
    rw [explained_iff]
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨⟨i, hi⟩, _⟩ ⟨⟨j, hj⟩, _⟩ ⟨⟨l, hl⟩, _⟩ - - t q ha t' hb u q' hd le
    fin_cases i <;> simp [three] at ha
    obtain ⟨rfl, rfl⟩ := ha
    fin_cases j <;> simp [three] at hb
    fin_cases l <;> simp [three] at hd
    · omega
    · omega
    · fin_cases m <;> simp at hi hj hl

end Examples

end Cascade.State.Present.Losses
