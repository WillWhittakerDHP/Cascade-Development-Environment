import Mathlib.Data.Finset.Card
import Cascade.Standin
import CascadeMemory.Representatives.Verdicts.Basic
import CascadeMemory.Standin.Representatives.WitnessFamilies

/-!
# Filtered witness families, and caps on hidden slots

If every question conjoined with the evidence is, at each member satisfying both, implied by a question of the class
true there, then filtering a witness family by the evidence gives a witness family of the filtered carrier
(`filter_witness_family`), and a singleton witness family survives the evidence whenever some yes does
(`surviving_yes_keeps_singleton`).

Over an ungated slot stand-in, take a completion with slots `B` that contain the endpoint lists of a route question
bounded by `ℓ`.  If yes is possible, adding at most `ℓ - 1` slots to `B` gives a completion that answers yes
(`member_bound`).  So a cap on hidden slots leaves a possible yes in place if it is at least the hidden count of `B`
plus `ℓ - 1` (`capped_possible_yes_iff`).
-/


namespace Cascade.Standin.Representatives.AfterRestriction

open Cascade.Representatives (Poss)
variable {M Q : Type} (sat : M → Q → Prop) (Qs : Set Q) (e : Q)

open WitnessFamilies (Same)

theorem filter_witness_family (A W : Set M) (hw : Same sat Qs W A)
    (hread : ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q →
      ∃ u ∈ Qs, sat x u ∧ ∀ y, sat y u → sat y e ∧ sat y q) :
    Same sat Qs (W ∩ {x | sat x e}) (A ∩ {x | sat x e}) := by
  have transfer {B C : Set M} (h : Same sat Qs B C) (q : Q) (hq : q ∈ Qs) :
      Representatives.Poss sat (B ∩ {x | sat x e}) q → Representatives.Poss sat (C ∩ {x | sat x e}) q := by
    rintro ⟨x, ⟨hx, he⟩, hq'⟩
    obtain ⟨u, hu, hxu, himp⟩ := hread q hq x ⟨he, hq'⟩
    obtain ⟨y, hy, hyu⟩ := (h u hu).1 ⟨x, hx, hxu⟩
    exact ⟨y, ⟨hy, (himp y hyu).1⟩, (himp y hyu).2⟩
  intro q hq
  exact ⟨transfer hw q hq, transfer (fun u hu => (hw u hu).symm) q hq⟩

theorem surviving_yes_keeps_singleton {A : Set M} {t : M}
    (hw : Same sat Qs {t} A)
    (hread : ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q →
      ∃ u ∈ Qs, sat x u ∧ ∀ y, sat y u → sat y e ∧ sat y q)
    {q : Q} (hq : q ∈ Qs) (hy : Representatives.Poss sat (A ∩ {x | sat x e}) q) : sat t e := by
  obtain ⟨y, ⟨hyt, hye⟩, _⟩ :=
    (filter_witness_family sat Qs e A {t} hw hread q hq).2 hy
  have h : y = t := hyt
  exact h ▸ hye

end Cascade.Standin.Representatives.AfterRestriction

namespace Cascade.Standin.HiddenRoutes
open Cascade Cascade.Standin Prep Reduce
variable {n : Nat}

theorem edge_on {P : List (Fin n)} {e : GEdge} {a b : Fin n}
    (ha : a ∈ P) (hb : b ∈ P) (hs : e.src = a.val) (hd : e.dst = b.val) :
    onSlots P e = «true» := by
  simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨⟨a, ha, hs.symm⟩, ⟨b, hb, hd.symm⟩⟩

private theorem walk_sources (p : Standin n) {a z : Fin n} {k : Nat}
    (w : UWalk n p.hiN k a z) :
    ∃ xs : List (Fin n), xs.length = k ∧ (∀ u ∈ xs, u ∈ p.upSlots) ∧
      ∀ P : List (Fin n), z ∈ P → (∀ u ∈ xs, u ∈ P) →
        a ∈ P ∧ UWalk n (p.hiN.filter (onSlots P)) k a z := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, fun _ ha _ => ⟨ha, UWalk.nil a⟩⟩
  | @cons k a m z e he hs hd tail ih =>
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
      exact ⟨ha, UWalk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd htail⟩

theorem member_bound (p : Standin n) {B : List (Fin n)} {baseEdges : List GEdge}
    (hB : (B, baseEdges) ∈ p.Γ) {S T : List (Fin n)} {ℓ : Nat}
    (hS : ∀ u ∈ S, u ∈ B) (hT : ∀ u ∈ T, u ∈ B)
    (hy : ULinkQ n ℓ S T p.hiN) :
    ∃ xs : List (Fin n), xs.length ≤ ℓ - 1 ∧
      ∃ es, (B ++ xs, es) ∈ p.Γ ∧ ULinkQ n ℓ S T es := by
  obtain ⟨a, ha, z, hz, k, hk, hℓ, w⟩ := hy
  cases w with
  | nil => omega
  | @cons j a m z e he hs hd tail =>
    obtain ⟨xs, hlen, hup, hrest⟩ := walk_sources p tail
    let P := B ++ xs
    have inB : ∀ u ∈ B, u ∈ P := fun _ h => List.mem_append_left _ h
    have inX : ∀ u ∈ xs, u ∈ P := fun _ h => List.mem_append_right _ h
    obtain ⟨hm, wt⟩ := hrest P (inB _ (hT _ hz)) inX
    let es := p.hiN.filter (onSlots P)
    have w' : UWalk n es (j + 1) a z :=
      UWalk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd wt
    have hok : p.loOK = «true» := ((edges_family p baseEdges).mp ⟨B, hB⟩).1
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

theorem capped_possible_yes_iff (p : Standin n) (hidden : Finset (Fin n))
    {B : List (Fin n)} {baseEdges : List GEdge} (hB : (B, baseEdges) ∈ p.Γ)
    {S T : List (Fin n)} {ℓ cap : Nat}
    (hS : ∀ u ∈ S, u ∈ B) (hT : ∀ u ∈ T, u ∈ B)
    (budget : hiddenCount hidden B + (ℓ - 1) ≤ cap) :
    (∃ c ∈ capped p hidden cap, ULinkQ n ℓ S T c.2) ↔ ∃ c ∈ p.Γ, ULinkQ n ℓ S T c.2 := by
  constructor
  · rintro ⟨c, ⟨hc, _⟩, hq⟩
    exact ⟨c, hc, hq⟩
  · intro hy
    obtain ⟨xs, hlen, es, hc, hq⟩ :=
      member_bound p hB hS hT ((possYes_iff p S T ℓ).mp hy).2
    exact ⟨(B ++ xs, es), ⟨hc, (hiddenCount_append_le hidden B xs).trans
      ((Nat.add_le_add_left hlen _).trans budget)⟩, hq⟩

end Cascade.Standin.HiddenRoutes
