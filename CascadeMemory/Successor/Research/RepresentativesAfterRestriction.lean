import Mathlib.Data.Finset.Card
import Cascade.Standin
import Research.Representatives.Core
import Research.WitnessFamilyExtremes

/-! # Representatives after restriction and hidden-member caps

The first section proves that the readable-union condition preserves witness families
under filtering. The second works over the released slot stand-in and gives a bound
on the number of distinct hidden members needed for a positive bounded-route answer.

(Copied unchanged from workspace `representatives-after-evidence`,
`Research/RepresentativesAfterRestriction.lean`, for commission B017.)
-/


namespace RestrictionDiscussion

/-! A yes answer is possible when some admitted member witnesses it: `Poss` of
`Research/Representatives/Core.lean`. -/
open Cascade.Research.Representatives (Poss)
variable {M Q : Type} (sat : M → Q → Prop) (Qs : Set Q) (e : Q)

/-! Two families give the same existence answers on the question class: `WitnessExtremes.Same`
of `Research/WitnessFamilyExtremes.lean` (this file formerly carried its own copy). -/
open WitnessExtremes (Same)

/-- A witness family with the old profile can itself be filtered under readable evidence. -/
theorem filter_witness_family (A W : Set M) (hw : Same sat Qs W A)
    (hread : ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q →
      ∃ u ∈ Qs, sat x u ∧ ∀ y, sat y u → sat y e ∧ sat y q) :
    Same sat Qs (W ∩ {x | sat x e}) (A ∩ {x | sat x e}) := by
  have transfer {B C : Set M} (h : Same sat Qs B C) (q : Q) (hq : q ∈ Qs) :
      Poss sat (B ∩ {x | sat x e}) q → Poss sat (C ∩ {x | sat x e}) q := by
    rintro ⟨x, ⟨hx, he⟩, hq'⟩
    obtain ⟨u, hu, hxu, himp⟩ := hread q hq x ⟨he, hq'⟩
    obtain ⟨y, hy, hyu⟩ := (h u hu).1 ⟨x, hx, hxu⟩
    exact ⟨y, ⟨hy, (himp y hyu).1⟩, (himp y hyu).2⟩
  intro q hq
  exact ⟨transfer hw q hq, transfer (fun u hu => (hw u hu).symm) q hq⟩

/-- A deciding singleton in the carrier survives readable evidence whenever some yes survives. -/
theorem surviving_yes_keeps_singleton {A : Set M} {t : M}
    (hw : Same sat Qs {t} A)
    (hread : ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q →
      ∃ u ∈ Qs, sat x u ∧ ∀ y, sat y u → sat y e ∧ sat y q)
    {q : Q} (hq : q ∈ Qs) (hy : Poss sat (A ∩ {x | sat x e}) q) : sat t e := by
  obtain ⟨y, ⟨hyt, hye⟩, _⟩ :=
    (filter_witness_family sat Qs e A {t} hw hread q hq).2 hy
  have h : y = t := hyt
  exact h ▸ hye

end RestrictionDiscussion

namespace HiddenRoute
open Cascade Cascade.Standin Prep Reduce
variable {n : Nat}

theorem edge_on {P : List (Fin n)} {e : GEdge} {a b : Fin n}
    (ha : a ∈ P) (hb : b ∈ P) (hs : e.src = a.val) (hd : e.dst = b.val) :
    onSlots P e = true := by
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨⟨a, ha, hs.symm⟩, ⟨b, hb, hd.symm⟩⟩

/-- Record the source of each step so that retaining these slots and the last endpoint
retains the whole walk. Applied to the tail, these are exactly the internal positions. -/
private theorem walk_sources (p : Standin n) {a z : Fin n} {k : Nat}
    (w : GEdge.Walk (fun _ => True) n p.hiN k a z) :
    ∃ xs : List (Fin n), xs.length = k ∧ (∀ u ∈ xs, u ∈ p.upSlots) ∧
      ∀ P : List (Fin n), z ∈ P → (∀ u ∈ xs, u ∈ P) →
        a ∈ P ∧ GEdge.Walk (fun _ => True) n (p.hiN.filter (onSlots P)) k a z := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, fun _ ha _ => ⟨ha, GEdge.Walk.nil a⟩⟩
  | @cons k a m z e he hs hd _ tail ih =>
    obtain ⟨xs, hlen, hup, hwalk⟩ := ih
    have ok := (List.mem_filter.mp he).2
    have hp := ((edgeOK_iff p e).mp ok).1
    simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨u, hu, hus⟩ := hp.1
    have hua : u = a := Fin.ext (hus.trans hs)
    refine ⟨a :: xs, by simp [hlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hua ▸ hu
      · exact hup _ hv
    · intro P hz hall
      have ha := hall a (by simp)
      obtain ⟨hm, htail⟩ := hwalk P hz (fun v hv => hall v (by simp [hv]))
      exact ⟨ha,
        GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd trivial htail⟩

/-- Over an ungated slot stand-in, take an admissible baseline completion and a bounded
route with both endpoints on that baseline. Adding at most ℓ - 1 slots suffices. -/
theorem member_bound (p : Standin n) {B : List (Fin n)} {baseEdges : List GEdge}
    (hB : (B, baseEdges) ∈ p.Γ) {S T : List (Fin n)} {ℓ : Nat}
    (hS : ∀ u ∈ S, u ∈ B) (hT : ∀ u ∈ T, u ∈ B)
    (hy : Ops.LinkQ (fun _ => True) n ℓ S T p.hiN) :
    ∃ xs : List (Fin n), xs.length ≤ ℓ - 1 ∧
      ∃ es, (B ++ xs, es) ∈ p.Γ ∧ Ops.LinkQ (fun _ => True) n ℓ S T es := by
  obtain ⟨a, ha, z, hz, k, hk, hℓ, w⟩ := hy
  cases w with
  | nil => omega
  | @cons j a m z e he hs hd _ tail =>
    obtain ⟨xs, hlen, hup, hrest⟩ := walk_sources p tail
    let P := B ++ xs
    have inB : ∀ u ∈ B, u ∈ P := fun _ h => List.mem_append_left _ h
    have inX : ∀ u ∈ xs, u ∈ P := fun _ h => List.mem_append_right _ h
    obtain ⟨hm, wt⟩ := hrest P (inB _ (hT _ hz)) inX
    let es := p.hiN.filter (onSlots P)
    have w' : GEdge.Walk (fun _ => True) n es (j + 1) a z :=
      GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd
        trivial wt
    have hok : p.loOK = true := ((edges_family p baseEdges).mp ⟨B, hB⟩).1
    obtain ⟨hlo, hbu, hkn, _, _, hbon⟩ := hB
    refine ⟨xs, by omega, es, ⟨fun u hu => inB u (hlo _ hu), ?_, ?_, ?_, ?_, ?_⟩,
      a, ha, z, hz, j+1, by omega, hℓ, w'⟩
    · intro u hu
      exact (List.mem_append.mp hu).elim (hbu u) (hup u)
    · intro f hf
      exact List.mem_filter.mpr ⟨known_sub_hiN p hok f hf, onSlots_mono inB (hbon f (hkn f hf))⟩
    · intro f hf
      exact List.mem_append.mp (List.mem_filter.mp (List.mem_filter.mp hf).1).1
    · intro f hf
      exact ((edgeOK_iff p f).mp (List.mem_filter.mp (List.mem_filter.mp hf).1).2).2
    · intro f hf
      exact (List.mem_filter.mp hf).2


/-- Count distinct present slots among those classified as hidden. -/
def hiddenCount (hidden : Finset (Fin n)) (slots : List (Fin n)) : Nat :=
  (slots.toFinset ∩ hidden).card

/-- Admissible completions using at most the given number of distinct hidden slots. -/
def capped (p : Standin n) (hidden : Finset (Fin n)) (cap : Nat) :
    Set (List (Fin n) × List GEdge) :=
  {c | c ∈ p.Γ ∧ hiddenCount hidden c.1 ≤ cap}

theorem hiddenCount_append_le (hidden : Finset (Fin n)) (B xs : List (Fin n)) :
    hiddenCount hidden (B ++ xs) ≤ hiddenCount hidden B + xs.length := by
  have hsub : (B ++ xs).toFinset ∩ hidden ⊆ (B.toFinset ∩ hidden) ∪ xs.toFinset := by
    intro u hu
    obtain ⟨hu, hh⟩ := Finset.mem_inter.mp hu
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with hb | hx
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, hh⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hx : xs.toFinset.card ≤ xs.length := List.toFinset_card_le xs
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hx _))

/-- The cap may exclude the upper graph. Its positive bounded-route answers still hold
in the capped family, one admissible witness per question. -/
theorem capped_possible_yes_iff (p : Standin n) (hidden : Finset (Fin n))
    {B : List (Fin n)} {baseEdges : List GEdge} (hB : (B, baseEdges) ∈ p.Γ)
    {S T : List (Fin n)} {ℓ cap : Nat}
    (hS : ∀ u ∈ S, u ∈ B) (hT : ∀ u ∈ T, u ∈ B)
    (budget : hiddenCount hidden B + (ℓ - 1) ≤ cap) :
    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔
      ∃ c ∈ p.Γ, Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by
  constructor
  · rintro ⟨c, ⟨hc, _⟩, hq⟩
    exact ⟨c, hc, hq⟩
  · intro hy
    obtain ⟨xs, hlen, es, hc, hq⟩ :=
      member_bound p hB hS hT ((possYes_iff p S T ℓ).mp hy).2
    exact ⟨(B ++ xs, es), ⟨hc, (hiddenCount_append_le hidden B xs).trans
      ((Nat.add_le_add_left hlen _).trans budget)⟩, hq⟩

/-- For a possible negative answer the baseline slots alone suffice. -/
theorem capped_possible_no_iff (p : Standin n) (hidden : Finset (Fin n))
    {B : List (Fin n)} {baseEdges : List GEdge} (hB : (B, baseEdges) ∈ p.Γ)
    (S T : List (Fin n)) (ℓ cap : Nat) (budget : hiddenCount hidden B ≤ cap) :
    (∃ c ∈ capped p hidden cap, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔
      ∃ c ∈ p.Γ, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by
  constructor
  · rintro ⟨c, ⟨hc, _⟩, hq⟩
    exact ⟨c, hc, hq⟩
  · intro hn
    have hq := ((possNo_iff p S T ℓ).mp hn).2
    obtain ⟨hlo, hup, hknown, _, hexcl, hon⟩ := hB
    have hc : (B, p.known) ∈ p.Γ :=
      ⟨hlo, hup, fun _ he => he, fun _ he => Or.inl he,
        fun f he => hexcl f (hknown f he), fun f he => hon f (hknown f he)⟩
    exact ⟨(B, p.known), ⟨hc, budget⟩, hq⟩

end HiddenRoute
