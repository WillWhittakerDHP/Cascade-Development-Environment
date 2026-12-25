import Cascade.Language.Implication
import CascadeMemory.Quantities.ThresholdFacts

/-!
# Threshold facts supplied as known, open or excluded

The facts `t i ≤ x` are supplied by an interval: those in `K` are known, those in `O` are open, and the others are known
not to hold.  The implications from each higher threshold to the lower ones are the constraints.  If the thresholds
strictly increase, are finitely many and leave some value below them, the family is that of the values compatible with
the supply (`thresholdSupply_eq`).  So every question about the facts has the same answers over both
(`Answer.Field.comp`).
Without the constraints the family can contain patterns that no value has (`band_independent_spurious`).
-/

set_option autoImplicit false

namespace Cascade.Quantities
open Language

variable {ι V : Type} [LinearOrder ι] {E : Type}

/-- One sentence symbol for each threshold. -/
abbrev thresholdSig (ι : Type) : Signature := ⟨Unit, ι, fun _ => []⟩

/-- The interpretation in which exactly the facts in `b` hold. -/
def thresholdFacts (base : Interp (thresholdSig ι) E) (b : ι → Prop) : Interp (thresholdSig ι) E :=
  { base with holds := fun i es => es = [] ∧ b i }

/-- The interval supply of threshold facts, `K` known and `O` open, under the chain law. -/
def thresholdSupply (base : Interp (thresholdSig ι) E) (K O : Set ι) : Set (Interp (thresholdSig ι) E) :=
  Implication.family base (fun i es => es = [] ∧ i ∈ K) (fun i es => es = [] ∧ i ∈ K ∪ O)
    {c | ∃ i j, i ≤ j ∧ c = ⟨(j, []), (i, [])⟩}

variable {base : Interp (thresholdSig ι) E} {K O : Set ι}

theorem mem_thresholdSupply_iff {J : Interp (thresholdSig ι) E} : J ∈ thresholdSupply base K O ↔
    ∃ b : ι → Prop, Antitone b ∧ (∀ i ∈ K, b i) ∧ (∀ i, b i → i ∈ K ∪ O) ∧ J = thresholdFacts base b := by
  constructor
  · rintro ⟨⟨hd, hc, hlo, hup⟩, hJ⟩
    refine ⟨fun i => J.holds i [], fun i j h => hJ _ ⟨i, j, h, rfl⟩, fun i hi => hlo i [] ⟨rfl, hi⟩,
      fun i hi => (hup i [] hi).2, ?_⟩
    obtain ⟨d, c, h⟩ := J
    obtain rfl : d = base.dom := hd
    obtain rfl : c = base.const := hc
    simp only [thresholdFacts, Interp.mk.injEq, true_and]
    funext i es
    exact propext ⟨fun h => by obtain ⟨rfl, -⟩ := hup i es h; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact h⟩
  · rintro ⟨b, hb, hK, hO, rfl⟩
    refine ⟨⟨rfl, rfl, fun i es h => ⟨h.1, hK i h.2⟩, fun i es h => ⟨h.1, hO i h.2⟩⟩, ?_⟩
    rintro _ ⟨i, j, h, rfl⟩ hj
    exact ⟨rfl, hb h hj.2⟩

theorem thresholdSupply_eq [Finite ι] [LinearOrder V] {t : ι → V} (ht : StrictMono t) {x₀ : V} (h₀ : ∀ i, x₀ < t i) :
    thresholdSupply base K O = (fun x => thresholdFacts base (t · ≤ x)) ''
      {x | (∀ i ∈ K, t i ≤ x) ∧ ∀ i ∉ K ∪ O, x < t i} := by
  ext J
  rw [mem_thresholdSupply_iff]
  constructor
  · rintro ⟨b, hb, hK, hO, rfl⟩
    obtain ⟨x, hx⟩ := (thresholds_realised_iff ht h₀ b).2 hb
    obtain rfl : (t · ≤ x) = b := funext fun i => propext (hx i)
    exact ⟨x, ⟨hK, fun i hi => not_le.1 (mt (hO i) hi)⟩, rfl⟩
  · rintro ⟨x, ⟨hK, hO⟩, rfl⟩
    exact ⟨_, (thresholds_realised_iff ht h₀ _).1 ⟨x, fun _ => .rfl⟩, hK,
      fun i hi => by_contra fun h => (hO i h).not_ge hi, rfl⟩

theorem thresholdSupply_nonempty_iff : (thresholdSupply base K O).Nonempty ↔ ∀ j ∈ K, ∀ i ≤ j, i ∈ K ∪ O := by
  constructor
  · rintro ⟨J, hJ⟩ j hj i hij
    obtain ⟨b, hb, hK, hO, -⟩ := mem_thresholdSupply_iff.1 hJ
    exact hO i (hb hij (hK j hj))
  · exact fun h => ⟨_, mem_thresholdSupply_iff.2 ⟨fun i => ∃ j ∈ K, i ≤ j,
      fun i i' h ⟨j, hj, h'⟩ => ⟨j, hj, h.trans h'⟩, fun i hi => ⟨i, hi, le_rfl⟩,
      fun i ⟨j, hj, hij⟩ => h j hj i hij, rfl⟩⟩

end Cascade.Quantities
