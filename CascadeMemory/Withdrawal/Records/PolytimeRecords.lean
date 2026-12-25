import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Withdrawal.Records.ExactRecords
import CascadeMemory.Settling.Obstructions.MonotoneHardness
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Records near the bound that are computable in polynomial time

A record that answers which `h`-sets of the `d` sources are survived has at least `2 ^ d.choose h` states
(`record_card_ge`).  At `h = d / 2`, `nearRecord` keeps a short input as it is and makes the table of answers for a long
one; if it is computable in polynomial time, some such record has at most `3 * 2 ^ d.choose (d / 2)` states
(`polytimeRecord_of_nearRecord`).  Given Kleitman's theorem, the minimal grounds take `1 + o(1)` times the bits of the
bound when `h` differs from `d / 2` by `o(√d)` (`tendsto_minimals_bits_of_antichain_bits`).

Wanted: `antichain_bits`, Kleitman's theorem on the number of antichains (SRC-0323), whole, as reported by SRC-0333,
arXiv 1602.05870v4, Theorem 7.1 (p. 18), where `Cascade.Withdrawal.Grounds.antichain_bits` takes logarithms;
`nearRecord_polytime`, that `nearRecord` is computable in polynomial time; `minimals_polytime`, that some function
computable in polynomial time gives two lists of grounds the same word iff they have the same minimal grounds;
`polytime_record_near_bound`, that some record computable in polynomial time is within a constant factor of the bound;
and `cover_of_exact_polytimeRecord`, that one with at most `2 ^ d.choose (d / 2)` words would decide set cover in
polynomial time.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Filter Topology

/-- The bits of an input: `d` in unary, then for each ground a mark and its membership word.  Its length is
`(d + 1) * (l.length + 1)`. -/
def inputBits (x : Σ d, List (Finset (Fin d))) : List Bool :=
  List.replicate x.1 true ++ false :: x.2.flatMap fun A => true :: List.ofFn fun i => decide (i ∈ A)

/-- Some function computable in polynomial time gives, for grounds that survive every loss of fewer than `d / 2`
sources, a word that determines which sets of `d / 2` sources they survive, and gives at most `N d` words to them. -/
def PolytimeRecord (N : ℕ → ℕ) : Prop :=
  ∃ r : (Σ d, List (Finset (Fin d))) → List Bool, Nonempty (Turing.TM2ComputableInPolyTime inputBits id r) ∧ ∀ d,
    (∀ l l' : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset → ResilientBelow (d / 2) l'.toFinset →
      r ⟨d, l⟩ = r ⟨d, l'⟩ → ∀ S : Finset (Fin d), S.card = d / 2 → (survivesL l S ↔ survivesL l' S)) ∧
    {w | ∃ l : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset ∧ r ⟨d, l⟩ = w}.encard ≤ N d

/-- Kleitman's theorem on the Dedekind numbers (1969): the binary logarithm of the number of antichains of sets of `d`
sources, divided by `d.choose (d / 2)`, tends to one. -/
def antichain_bits : Wanted := ⟨Tendsto (fun d : ℕ =>
  Real.logb 2 (Nat.card {G : Finset (Finset (Fin d)) // IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))}) /
    d.choose (d / 2)) atTop (𝓝 1)⟩

/-- An input of at most `d.choose (d / 2)` bits as it stands, and for a longer one the table of which sets of `d / 2`
sources are survived, a set being read off the binary digits of its place.  The two are told apart by the first bit. -/
def nearRecord (x : Σ d, List (Finset (Fin d))) : List Bool :=
  if (inputBits x).length ≤ x.1.choose (x.1 / 2) then true :: inputBits x
  else false :: List.ofFn fun i : Fin (2 ^ x.1) =>
    let S : Finset (Fin x.1) := {j | (i : ℕ).testBit j}
    decide (S.card = x.1 / 2 ∧ survivesL x.2 S)

theorem inputBits_injective (d : ℕ) : Function.Injective fun l : List (Finset (Fin d)) => inputBits ⟨d, l⟩ := by
  intro l l' h
  replace h := (List.cons.inj (List.append_cancel_left h)).2
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons A l ih =>
    obtain _ | ⟨B, l'⟩ := l'
    · simp at h
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [ih (l' := l') h2, show A = B from Finset.ext fun i => by simpa using congrFun (List.ofFn_injective h1) i]

theorem encard_short_words (c : ℕ) : {w : List Bool | w.length ≤ c}.encard ≤ (2 * 2 ^ c : ℕ) := by
  have e : {w : List Bool | w.length ≤ c} = ⋃ k ∈ Finset.range (c + 1), Set.range (List.ofFn (n := k) (α := Bool)) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨_, h, _, List.ofFn_get w⟩, by rintro ⟨k, h, f, rfl⟩; simpa⟩
  rw [e, ← Nat.pow_succ']
  refine (Finset.set_encard_biUnion_le _ _).trans ?_
  simp only [List.ofFn_injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  exact_mod_cast (Nat.geomSum_lt le_rfl fun _ => Finset.mem_range.1).le

def nearRecord_polytime : Wanted := ⟨Nonempty (Turing.TM2ComputableInPolyTime inputBits id nearRecord)⟩

theorem polytimeRecord_of_nearRecord (h : Nonempty (Turing.TM2ComputableInPolyTime inputBits id nearRecord)) :
    PolytimeRecord fun d => 3 * 2 ^ d.choose (d / 2) := by
  refine ⟨nearRecord, h, fun d => ⟨fun l l' _ _ e S hS => ?_, ?_⟩⟩
  · by_cases h1 : (inputBits ⟨d, l⟩).length ≤ d.choose (d / 2) <;>
      by_cases h2 : (inputBits ⟨d, l'⟩).length ≤ d.choose (d / 2) <;>
      simp only [nearRecord, h1, h2, if_true, if_false, List.cons.injEq, true_and, reduceCtorEq, false_and] at e
    · rw [inputBits_injective d e]
    · have := congrFun (List.ofFn_injective e) ⟨Nat.ofBits fun j => decide (j ∈ S), Nat.ofBits_lt_two_pow _⟩
      simpa [hS] using this
  · let table (W : Finset (Finset (Fin d))) : List Bool :=
      false :: List.ofFn fun i : Fin (2 ^ d) => decide (({j | (i : ℕ).testBit j} : Finset (Fin d)) ∈ W)
    have sub : {w | ∃ l : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset ∧ nearRecord ⟨d, l⟩ = w} ⊆
        (true :: ·) '' {w | w.length ≤ d.choose (d / 2)} ∪
          table '' (Finset.powersetCard (d / 2) (Finset.univ : Finset (Fin d))).powerset := by
      rintro _ ⟨l, -, rfl⟩
      by_cases h1 : (inputBits ⟨d, l⟩).length ≤ d.choose (d / 2)
      · exact .inl ⟨_, h1, by simp [nearRecord, h1]⟩
      · refine .inr ⟨{S ∈ Finset.powersetCard (d / 2) (Finset.univ : Finset (Fin d)) | survivesL l S},
          Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
        simp [nearRecord, h1, table]
    refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
    refine (add_le_add ((Set.encard_image_le _ _).trans (encard_short_words _)) (Set.encard_image_le _ _)).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_powerset, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    norm_cast
    exact (by ring : 2 * _ + _ = 3 * _).le

def minimals_polytime : Wanted := ⟨∃ r : (Σ d, List (Finset (Fin d))) → List Bool,
  Nonempty (Turing.TM2ComputableInPolyTime inputBits id r) ∧ ∀ d, ∀ l l' : List (Finset (Fin d)),
    r ⟨d, l⟩ = r ⟨d, l'⟩ ↔ minimals l.toFinset = minimals l'.toFinset⟩

def polytime_record_near_bound : Wanted := ⟨∃ K, PolytimeRecord fun d => K * 2 ^ d.choose (d / 2)⟩

def cover_of_exact_polytimeRecord : Wanted := ⟨PolytimeRecord (fun d => 2 ^ d.choose (d / 2)) →
  ∃ f : Settling.Obstructions.CoverInstance → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime Settling.Obstructions.CoverInstance.bits (fun b => [b]) f) ∧
    ∀ I, f I = true ↔ I.Covers⟩

theorem choose_add_ge {d s : ℕ} (hd : 0 < d) (hs : d ≤ 2 * s) (hs' : 2 * s ≤ d + 1) (j : ℕ) :
    (d.choose s : ℝ) * (1 - 2 * (j * (j + 1)) / d) ≤ d.choose (s + j) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  induction j with
  | zero => simp
  | succ j ih =>
    have hs1 : (d : ℝ) ≤ 2 * s := by exact_mod_cast hs
    have hs2 : (2 * s : ℝ) ≤ d + 1 := by exact_mod_cast hs'
    have step : (d.choose (s + (j + 1)) : ℝ) * (s + j + 1) = d.choose (s + j) * (d - (s + j) : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq d (s + j)
    have hsub : (d : ℝ) - (s + j) ≤ (d - (s + j) : ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : d ≤ (d - (s + j)) + (s + j))
    push_cast
    by_cases hb : (4 * (j + 1) : ℝ) ≤ d
    · have hr : (1 - 4 * (j + 1) / d : ℝ) * (s + j + 1) ≤ (d - (s + j) : ℕ) := by
        refine le_trans ?_ hsub
        have : (2 * (j + 1) : ℝ) ≤ 4 * (j + 1) / d * (s + j + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd']; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        linarith
      have h0 : (0 : ℝ) ≤ 1 - 4 * (j + 1) / d := by rw [sub_nonneg, div_le_one hd']; exact hb
      refine le_of_mul_le_mul_right (a := (s + j + 1 : ℝ)) ?_ (by positivity)
      rw [step]
      calc _ ≤ (d.choose s : ℝ) * ((1 - 2 * (j * (j + 1)) / d) * (1 - 4 * (j + 1) / d)) * (s + j + 1) := by
            gcongr
            have : (0 : ℝ) ≤ 2 * (j * (j + 1)) / d * (4 * (j + 1) / d) := by positivity
            have e : (2 * ((j + 1) * (j + 1 + 1)) / d : ℝ) = 2 * (j * (j + 1)) / d + 4 * (j + 1) / d := by ring
            rw [e]; linarith
        _ = (d.choose s : ℝ) * (1 - 2 * (j * (j + 1)) / d) * ((1 - 4 * (j + 1) / d) * (s + j + 1)) := by ring
        _ ≤ (d.choose (s + j) : ℝ) * ((1 - 4 * (j + 1) / d) * (s + j + 1)) := by gcongr
        _ ≤ _ := by gcongr
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) (by positivity)
      rw [sub_nonpos, one_le_div hd']
      push Not at hb
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem tendsto_choose_div_central {h : ℕ → ℕ}
    (hh : Tendsto (fun d : ℕ => ((h d : ℝ) - d / 2) / √d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (d.choose (h d) : ℝ) / d.choose (d / 2)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun d : ℕ => √(d : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun d : ℕ => 1 - 2 * (|((h d : ℝ) - d / 2) / √d| + 2 / √d) ^ 2) atTop (𝓝 1) := by
    have := (((hh.abs.add (hsq.const_div_atTop 2)).pow 2).const_mul 2).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ (.of_forall fun d => ?_)
  · filter_upwards [eventually_gt_atTop 0,
      hh.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd hlt
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hle : h d ≤ d := by
      replace hlt : ((h d : ℝ) - d / 2) / √d < 1 / 2 := hlt
      rw [div_lt_iff₀ (Real.sqrt_pos.2 hd')] at hlt
      have : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨hd'.le, by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                                            nlinarith⟩
      exact_mod_cast (by linarith : (h d : ℝ) ≤ d)
    have hC : (0 : ℝ) < d.choose (d / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
    have hs : d.choose (d - d / 2) = d.choose (d / 2) := Nat.choose_symm (Nat.div_le_self d 2)
    have hm : (d / 2 : ℝ) - 1 / 2 ≤ (d / 2 : ℕ) := by
      have : (d : ℝ) ≤ 2 * (d / 2 : ℕ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * (d / 2) + 1)
      linarith
    have hm' : ((d / 2 : ℕ) : ℝ) ≤ d / 2 := by
      have : (2 * (d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
      linarith
    obtain ⟨j, hj, hx⟩ : ∃ j : ℕ, d.choose (h d) = d.choose (d - d / 2 + j) ∧ (j : ℝ) ≤ |(h d : ℝ) - d / 2| + 1 := by
      obtain hc | hc := lt_or_ge (h d) (d - d / 2)
      · have hc : h d ≤ d / 2 := by omega
        refine ⟨d / 2 - h d, by rw [← Nat.choose_symm hle]; congr 1; omega, ?_⟩
        rw [Nat.cast_sub hc]
        linarith [neg_le_abs ((h d : ℝ) - d / 2)]
      · refine ⟨h d - (d - d / 2), by congr 1; omega, ?_⟩
        rw [Nat.cast_sub hc, Nat.cast_sub (Nat.div_le_self d 2)]
        linarith [le_abs_self ((h d : ℝ) - d / 2)]
    rw [le_div_iff₀ hC, hj, mul_comm, ← hs]
    refine le_trans ?_ (choose_add_ge hd (by omega) (by omega) j)
    gcongr
    rw [abs_div,
      abs_of_pos (Real.sqrt_pos.2 hd'), ← add_div, div_pow, Real.sq_sqrt hd'.le, mul_div_assoc]
    gcongr
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Nat.choose_le_middle _ _

theorem tendsto_minimals_bits_of_antichain_bits (H : antichain_bits.statement) {h : ℕ → ℕ}
    (hh : Tendsto (fun d : ℕ => ((h d : ℝ) - d / 2) / √d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => Real.logb 2 (Nat.card (Set.range (minimals (d := d)))) / d.choose (h d)) atTop (𝓝 1) := by
  have := H.div (tendsto_choose_div_central hh) one_ne_zero
  rw [div_one] at this
  refine this.congr fun d => ?_
  have hC : (d.choose (d / 2) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.div_le_self d 2)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hC, range_minimals]
  rfl

end Cascade.Withdrawal.Grounds
