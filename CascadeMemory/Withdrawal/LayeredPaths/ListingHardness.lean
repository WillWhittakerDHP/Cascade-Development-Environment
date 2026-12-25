import CascadeMemory.Withdrawal.LayeredPaths.LayeredProfiles
import CascadeMemory.Withdrawal.LayeredPaths.ReachFormulas
import CascadeMemory.Choice.Transversal.SupplyEnumeration
import CascadeMemory.Settling.Obstructions.MonotoneHardness

/-!
# Minimal withdrawals when transitions share reports and when they do not

Take a formula in conjunctive normal form with three literals per clause, `c ≥ 1` clauses and `v` variables, no literal
lying in every clause, and let the literals be the reports. A layered path with `c + 1 + 2 * v` links, six values at
each layer and blocker sets of at most one report opens exactly when the withdrawal contains both literals of some
variable or meets every clause, and both its ends open separately (`clauseGates_separate`). The `v` pairs of opposite
literals are minimal withdrawals (`minimal_pair`), and there is another exactly when the formula is satisfiable
(`exists_other_minimal_iff`).

When distinct links (pairs of values at consecutive layers, possible or not) have disjoint blocker sets and `lo` does
not reach `ro` with nothing withdrawn, the minimal withdrawals are the unions of blocker sets along the chordless paths
from `lo` to `ro` in an acyclic graph on the possible links with nonempty blocker set, one for each path
(`Layered.bijOn_chordless_minimal`).

`listing_outputPolynomial_disjoint` states that the minimal withdrawals of such paths, when their ends open separately,
can be listed in time polynomial in the input and the list. `listing_shared_hard` states that a listing of this kind for
paths that may share reports, even with at most six values at each layer and blocker sets of at most one report, would
decide set cover in polynomial time.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {c v : ℕ} (cl : Fin c → Fin 3 → Fin v × Bool)

/-- A withdrawal of literals holds both literals of some variable or meets every clause. -/
def PairOrMeets (W : Finset (Fin v × Bool)) : Prop :=
  (∃ i, (i, true) ∈ W ∧ (i, false) ∈ W) ∨ ∀ j, ∃ t, cl j t ∈ W

theorem minimal_pair (h : ∀ a, ∃ j, ∀ t, cl j t ≠ a) (i : Fin v) :
    Minimal (PairOrMeets cl) {(i, true), (i, false)} := by
  refine ⟨.inl ⟨i, by simp, by simp⟩, fun W hW hle => ?_⟩
  by_cases h2 : (i, true) ∈ W ∧ (i, false) ∈ W
  · simp [insert_subset_iff, h2]
  · rcases hW with ⟨i', h1, h1'⟩ | hW
    · obtain rfl : i' = i := by simpa using hle h1
      exact absurd ⟨h1, h1'⟩ h2
    · obtain ⟨a, ha⟩ : ∃ a, W ⊆ {a} := by
        rw [not_and_or] at h2
        rcases h2 with h2 | h2
        · exact ⟨_, fun x hx => by have := hle hx; simp only [mem_insert, mem_singleton] at this ⊢; aesop⟩
        · exact ⟨_, fun x hx => by have := hle hx; simp only [mem_insert, mem_singleton] at this ⊢; aesop⟩
      obtain ⟨j, hj⟩ := h a
      obtain ⟨t, ht⟩ := hW j
      exact absurd (mem_singleton.1 (ha ht)) (hj t)

theorem exists_other_minimal_iff (h : ∀ a, ∃ j, ∀ t, cl j t ≠ a) :
    (∃ W, Minimal (PairOrMeets cl) W ∧ ∀ i, W ≠ {(i, true), (i, false)}) ↔
      ∃ σ : Fin v → Bool, ∀ j, ∃ t, σ (cl j t).1 = (cl j t).2 := by
  classical
  constructor
  · rintro ⟨W, hW, hne⟩
    have np i : ¬ ((i, true) ∈ W ∧ (i, false) ∈ W) := fun hi =>
      hne i ((hW.2 (minimal_pair cl h i).1 (by simp [insert_subset_iff, hi])).antisymm
        (by simp [insert_subset_iff, hi]))
    refine ⟨fun i => decide ((i, true) ∈ W), fun j => ?_⟩
    obtain ⟨t, ht⟩ := (hW.1.resolve_left fun ⟨i, hi⟩ => np i hi) j
    refine ⟨t, ?_⟩
    rcases e : cl j t with ⟨i, b⟩
    rw [e] at ht
    cases b
    · simpa using fun h' => np i ⟨h', ht⟩
    · simpa using ht
  · rintro ⟨σ, hσ⟩
    obtain ⟨W, hle, hW⟩ := exists_minimal_le_of_wellFoundedLT (PairOrMeets cl) (univ.filter fun a => σ a.1 = a.2)
      (.inr fun j => (hσ j).imp fun t ht => by simpa using ht)
    refine ⟨W, hW, fun i hi => ?_⟩
    have h1 := hle (hi ▸ mem_insert_self _ _ : (i, true) ∈ W)
    have h2 := hle (hi ▸ by simp : (i, false) ∈ W)
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact absurd (h1.symm.trans h2) (by simp)

/-- The values of the gadget: waiting before (`s`) and after (`f`), the middle of a pair, and the literal chosen in the
current clause. -/
inductive ClauseGate
  | s | m | f | lit (t : Fin 3)
  deriving DecidableEq, Fintype

/-- Link `j < c` enters a literal of clause `j`, link `c` leaves the last clause free, and links `c + 1 + 2 * i` and
`c + 2 + 2 * i` pass through the middle of pair `i` under the positive and the negative literal of variable `i`. -/
def clauseGates (l : Fin (c + 1 + 2 * v)) : ClauseGate → ClauseGate → Option (Finset (Fin v × Bool))
  | .s, .s | .f, .f => some ∅
  | .s, .lit t => if h : (l : ℕ) = 0 ∧ 0 < c then some {cl ⟨0, h.2⟩ t} else none
  | .lit _, .lit t => if h : 0 < (l : ℕ) ∧ (l : ℕ) < c then some {cl ⟨l, h.2⟩ t} else none
  | .lit _, .f => if (l : ℕ) = c then some ∅ else none
  | .s, .m => if h : c < (l : ℕ) ∧ ((l : ℕ) - c) % 2 = 1 then some {(⟨((l : ℕ) - c - 1) / 2, by omega⟩, true)} else none
  | .m, .f => if h : c + 1 < (l : ℕ) ∧ ((l : ℕ) - c) % 2 = 0 then some {(⟨((l : ℕ) - c - 2) / 2, by omega⟩, false)}
      else none
  | _, _ => none

theorem clauseGates_avail_iff (hc : 0 < c) (W : Finset (Fin v × Bool)) :
    (ofTable (clauseGates cl) .s .f).Avail W ↔ PairOrMeets cl W := by
  constructor
  · rintro ⟨q, hq, h0, hn⟩
    have inv : ∀ L : Fin (c + 1 + 2 * v + 1), q L = .s ∨
        (∃ t, q L = .lit t ∧ 0 < (L : ℕ) ∧ (L : ℕ) ≤ c ∧ ∀ j : Fin c, (j : ℕ) < L → ∃ t, cl j t ∈ W) ∨
        (∃ i : Fin v, q L = .m ∧ (L : ℕ) = c + 2 + 2 * i ∧ (i, true) ∈ W) ∨ (q L = .f ∧ PairOrMeets cl W) := by
      intro L
      induction L using Fin.induction with
      | zero => exact .inl h0
      | succ j ih =>
        have hj := hq j
        rcases ih with h | ⟨t, h, h1, h2, h3⟩ | ⟨i, h, h1, h2⟩ | ⟨h, h1⟩ <;> rw [h] at hj <;>
          rcases hs : q j.succ with _ | _ | _ | t' <;> rw [hs] at hj <;> simp [clauseGates] at hj ⊢
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          exact ⟨_, by simp only; omega, singleton_subset_iff.1 hj⟩
        · obtain ⟨⟨rfl, hc'⟩, hj⟩ := hj
          rw [dif_pos ⟨rfl, hc'⟩] at hj
          refine ⟨hc', fun j1 hj1 => ⟨t', ?_⟩⟩
          obtain rfl : j1 = ⟨0, hc'⟩ := Fin.ext (by simpa using hj1)
          exact singleton_subset_iff.1 hj
        · exact .inr fun j1 => h3 j1 (by simp [hj.1])
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          refine ⟨hc'.2, fun j1 hj1 => ?_⟩
          rcases hj1.lt_or_eq with hj1 | hj1
          · exact h3 j1 (by simpa using hj1)
          · exact ⟨t', by rw [show j1 = ⟨j, hc'.2⟩ from Fin.ext hj1]; exact singleton_subset_iff.1 hj⟩
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          simp only [Fin.coe_castSucc] at h1
          refine .inl ⟨i, h2, ?_⟩
          rw [show i = ⟨((j : ℕ) - c - 2) / 2, by omega⟩ from Fin.ext (by simp only; omega)]
          exact singleton_subset_iff.1 hj
        · exact h1
    rcases inv (Fin.last _) with h | ⟨t, h, -⟩ | ⟨i, h, -⟩ | ⟨-, h⟩ <;> try rw [hn] at h
    · simp at h
    · simp at h
    · simp at h
    · exact h
  · rintro (⟨i, hi1, hi2⟩ | hW)
    · refine ⟨fun L => if (L : ℕ) ≤ c + 1 + 2 * i then .s else if (L : ℕ) = c + 2 + 2 * i then .m else .f,
        fun j => ?_, by simp, by have := i.isLt; simp only [Fin.val_last]; split_ifs <;> first | rfl | omega⟩
      simp only [Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> simp [clauseGates]
      all_goals first | omega | (refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [dif_pos ⟨by omega, by omega⟩, Option.getD_some,
        singleton_subset_iff])
      · convert hi1 using 2
        exact Fin.ext (by simp only; omega)
      · convert hi2 using 2
        exact Fin.ext (by simp only; omega)
    · choose τ hτ using hW
      refine ⟨fun L => if (L : ℕ) = 0 then .s else if h : (L : ℕ) ≤ c then .lit (τ ⟨L - 1, by omega⟩) else .f,
        fun j => ?_, by simp, by simp only [Fin.val_last]; split_ifs <;> first | rfl | omega⟩
      simp only [Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> simp [clauseGates]
      all_goals try first | contradiction | omega
      · obtain rfl : j = 0 := Fin.ext ‹(j : ℕ) = 0›
        simpa [hc] using hτ ⟨0, hc⟩
      · have h1 : 0 < j := Fin.pos_iff_ne_zero.2 fun h => ‹¬(j : ℕ) = 0› (by simp [h])
        have h2 : (j : ℕ) < c := by omega
        simpa [h1, h2] using hτ ⟨j, h2⟩
      · have : (j : ℕ) = c := by omega
        simp [this]

theorem clauseGates_separate (hc : 0 < c) :
    let S := ofTable (clauseGates cl) .s .f
    S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 6 ∧ (∀ i x y, (S.B i x y).card ≤ 1) ∧ S.Avail = PairOrMeets cl := by
  refine ⟨⟨fun _ => .s, fun _ => by simp [clauseGates], rfl⟩, ⟨fun _ => .f, fun _ => by simp [clauseGates], rfl⟩,
    fun h => ?_, fun _ _ _ => (by decide : Fintype.card ClauseGate ≤ 6), fun i x y => ?_,
    funext fun W => propext (clauseGates_avail_iff cl hc W)⟩
  · obtain ⟨_, h⟩ | h := (clauseGates_avail_iff cl hc ∅).1 h
    · simp at h
    · simpa using h ⟨0, hc⟩
  · cases x <;> cases y <;> simp only [clauseGates] <;> try split_ifs
    all_goals simp

/-! ## Disjoint blocker sets and chordless paths -/

namespace Layered

variable {n : ℕ} {ρ : Type*} (S : Layered n ρ)

/-- A pair of values at consecutive layers. -/
abbrev Link := Σ i : Fin n, S.V i.castSucc × S.V i.succ

/-- The blocker set of a link. -/
abbrev linkB (t : S.Link) : Finset ρ := S.B t.1 t.2.1 t.2.2

/-- With nothing withdrawn `lo` reaches the start of `t`. -/
def Enters (t : S.Link) : Prop := S.Seg ∅ 0 t.1.castSucc S.lo t.2.1

/-- With nothing withdrawn the end of `t` reaches the start of `t'`, at the same layer or a later one. -/
def Follows (t t' : S.Link) : Prop := t.1.succ ≤ t'.1.castSucc ∧ S.Seg ∅ t.1.succ t'.1.castSucc t.2.2 t'.2.1

/-- With nothing withdrawn the end of `t` reaches `ro`. -/
def Leaves (t : S.Link) : Prop := S.Seg ∅ t.1.succ (Fin.last n) t.2.2 S.ro

/-- `L` lists the inner vertices of a chordless path from `lo` to `ro` in the graph whose other vertices are the
possible links with nonempty blocker set and whose arcs are `Enters`, `Follows` and `Leaves`: the arcs among `lo`, the
members of `L` and `ro` are those between neighbours. -/
structure Chordless (L : List S.Link) : Prop where
  ne : L ≠ []
  link : ∀ t ∈ L, S.poss t.1 t.2.1 t.2.2 ∧ (S.linkB t).Nonempty
  enters : ∀ (j : ℕ) (h : j < L.length), S.Enters L[j] ↔ j = 0
  follows : ∀ (j j' : ℕ) (h : j < L.length) (h' : j' < L.length), S.Follows L[j] L[j'] ↔ j' = j + 1
  leaves : ∀ (j : ℕ) (h : j < L.length), S.Leaves L[j] ↔ j + 1 = L.length

variable {S}

lemma Seg.mono {W W' : Finset ρ} (h : W ⊆ W') {a b : Fin (n + 1)} {x : S.V a} {y : S.V b} (hs : S.Seg W a b x y) :
    S.Seg W' a b x y := by
  obtain ⟨p, h0, h1, h2⟩ := hs
  exact ⟨p, h0, h1, fun i hi hi' => ⟨(h2 i hi hi').1, (h2 i hi hi').2.trans h⟩⟩

lemma seg_of_chain [∀ l, Nonempty (S.V l)] {W : Finset ρ} (L : List S.Link) (t : S.Link)
    (hl : ∀ s ∈ t :: L, S.poss s.1 s.2.1 s.2.2 ∧ S.linkB s ⊆ W) (hc : (t :: L).IsChain S.Follows)
    (he : ∀ s ∈ (t :: L).getLast?, S.Leaves s) : S.Seg W t.1.castSucc (Fin.last n) t.2.1 S.ro := by
  refine (S.seg_split Fin.castSucc_lt_succ.le (Fin.le_last _) _ _).2
    ⟨t.2.2, (S.seg_link W _ _ _).2 (hl t (.head _)), ?_⟩
  induction L generalizing t with
  | nil => exact Seg.mono (empty_subset _) (he t (by simp))
  | cons s L ih =>
    rw [List.isChain_cons_cons] at hc
    refine (S.seg_split hc.1.1 (Fin.le_last _) _ _).2 ⟨s.2.1, Seg.mono (empty_subset _) hc.1.2, ?_⟩
    exact (S.seg_split Fin.castSucc_lt_succ.le (Fin.le_last _) _ _).2
      ⟨s.2.2, (S.seg_link W _ _ _).2 (hl s (by simp)),
        ih s (fun r hr => hl r (.tail _ hr)) hc.2 fun r hr => he r (by simpa [List.getLast?_cons_cons] using hr)⟩

lemma chain_of_seg [∀ l, Nonempty (S.V l)] {W : Finset ρ} (l : Fin (n + 1)) (z : S.V l)
    (h : S.Seg W l (Fin.last n) z S.ro) : S.Seg ∅ l (Fin.last n) z S.ro ∨ ∃ t L,
      (∀ s ∈ t :: L, (S.poss s.1 s.2.1 s.2.2 ∧ (S.linkB s).Nonempty) ∧ S.linkB s ⊆ W) ∧
      (l ≤ t.1.castSucc ∧ S.Seg ∅ l t.1.castSucc z t.2.1) ∧ (t :: L).IsChain S.Follows ∧
      ∀ s ∈ (t :: L).getLast?, S.Leaves s := by
  induction l using Fin.reverseInduction with
  | last =>
    obtain ⟨p, h0, h1, -⟩ := h
    exact .inl ⟨p, h0, h1, fun i hi hi' => absurd (hi.trans_lt Fin.castSucc_lt_succ) (not_lt.2 hi')⟩
  | cast i ih =>
    obtain ⟨y, h1, h2⟩ := (S.seg_split Fin.castSucc_lt_succ.le (Fin.le_last _) _ _).1 h
    rw [S.seg_link] at h1
    rcases (S.B i z y).eq_empty_or_nonempty with hB | hB
    · have h1' : S.Seg ∅ i.castSucc i.succ z y := (S.seg_link ∅ _ _ _).2 ⟨h1.1, hB.le⟩
      rcases ih y h2 with h3 | ⟨t, L, a, b, c⟩
      · exact .inl ((S.seg_split Fin.castSucc_lt_succ.le (Fin.le_last _) _ _).2 ⟨y, h1', h3⟩)
      · exact .inr ⟨t, L, a, ⟨Fin.castSucc_lt_succ.le.trans b.1,
          (S.seg_split Fin.castSucc_lt_succ.le b.1 _ _).2 ⟨y, h1', b.2⟩⟩, c⟩
    · have hz : S.Seg ∅ i.castSucc i.castSucc z z := by
        obtain ⟨p, h0, -⟩ := h
        exact ⟨p, h0, h0, fun j hj hj' => absurd (hj.trans_lt Fin.castSucc_lt_succ) (not_lt.2 hj')⟩
      rcases ih y h2 with h3 | ⟨t, L, a, b, c, d⟩
      · exact .inr ⟨⟨i, z, y⟩, [], by simpa using ⟨⟨h1.1, hB⟩, h1.2⟩, ⟨le_rfl, hz⟩, by simp, fun s hs => by
          cases (Option.mem_def.1 hs); exact h3⟩
      · refine .inr ⟨⟨i, z, y⟩, t :: L, ?_, ⟨le_rfl, hz⟩, List.isChain_cons_cons.2 ⟨b, c⟩, by
          simpa [List.getLast?_cons_cons] using d⟩
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ⟨⟨h1.1, hB⟩, h1.2⟩
        · exact a s hs

lemma Avail.nonempty {W : Finset ρ} (h : S.Avail W) (l : Fin (n + 1)) : Nonempty (S.V l) := ⟨h.choose l⟩

lemma avail_iff_seg {W : Finset ρ} : S.Avail W ↔ S.Seg W 0 (Fin.last n) S.lo S.ro :=
  ⟨fun ⟨p, h, h0, h1⟩ => ⟨p, h0, h1, fun i _ _ => h i⟩,
    fun ⟨p, h0, h1, h⟩ => ⟨p, fun i => h i (Fin.zero_le _) (Fin.le_last _), h0, h1⟩⟩

variable (S) in
/-- `L` lists the inner vertices of a path from `lo` to `ro` in the graph of `Chordless`, by links with their blocker
sets in `W`. -/
structure Walk (W : Finset ρ) (L : List S.Link) : Prop where
  ne : L ≠ []
  link : ∀ t ∈ L, (S.poss t.1 t.2.1 t.2.2 ∧ (S.linkB t).Nonempty) ∧ S.linkB t ⊆ W
  enters : ∀ t ∈ L.head?, S.Enters t
  chain : L.IsChain S.Follows
  leaves : ∀ t ∈ L.getLast?, S.Leaves t

lemma avail_iff_walk (H3 : ¬ S.Avail ∅) {W : Finset ρ} : S.Avail W ↔ ∃ L, S.Walk W L := by
  constructor
  · intro h
    have := h.nonempty
    rcases chain_of_seg 0 S.lo (avail_iff_seg.1 h) with h | ⟨t, L, a, b, c, d⟩
    · exact absurd (avail_iff_seg.2 h) H3
    · exact ⟨t :: L, by simp, a, fun s hs => by cases (Option.mem_def.1 hs); exact b.2, c, d⟩
  · rintro ⟨_ | ⟨t, L⟩, h⟩
    · exact absurd rfl h.ne
    have he : S.Seg ∅ 0 t.1.castSucc S.lo t.2.1 := h.enters t (by simp)
    have : ∀ l, Nonempty (S.V l) := fun l => ⟨he.choose l⟩
    exact avail_iff_seg.2 ((S.seg_split (Fin.zero_le _) (Fin.le_last _) _ _).2 ⟨_, he.mono (empty_subset _),
      seg_of_chain L t (fun s hs => ⟨(h.link s hs).1.1, (h.link s hs).2⟩) h.chain h.leaves⟩)

lemma Chordless.walk {L : List S.Link} (h : S.Chordless L) {W : Finset ρ} (hW : ∀ t ∈ L, S.linkB t ⊆ W) :
    S.Walk W L := by
  have h0 := List.length_pos_iff.2 h.ne
  refine ⟨h.ne, fun t ht => ⟨h.link t ht, hW t ht⟩, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [List.head?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at ht
    obtain ⟨h', rfl⟩ := ht
    exact (h.enters 0 h').2 rfl
  · exact List.isChain_iff_getElem.2 fun i hi => (h.follows i (i + 1) (by omega) hi).2 rfl
  · rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at ht
    obtain ⟨h', rfl⟩ := ht
    exact (h.leaves _ h').2 (by omega)

lemma Chordless.eq_of_subset {L L' : List S.Link} (h : S.Chordless L) {W : Finset ρ} (h' : S.Walk W L')
    (hs : L' ⊆ L) : L' = L := by
  have h0 := List.length_pos_iff.2 h'.ne
  have key : ∀ j (hj : j < L'.length), ∃ hj' : j < L.length, L'[j] = L[j] := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨a, ha, e⟩ := List.getElem_of_mem (hs (List.getElem_mem hj))
      have := h'.enters L'[0] (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj]; rfl)
      rw [← e, h.enters a ha] at this
      subst this; exact ⟨ha, e.symm⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, ha, e⟩ := List.getElem_of_mem (hs (List.getElem_mem hj))
      obtain ⟨hj', e'⟩ := ih (by omega)
      have := List.isChain_iff_getElem.1 h'.chain j hj
      rw [← e, e', h.follows j a hj' ha] at this
      subst this; exact ⟨ha, e.symm⟩
  obtain ⟨hl, e⟩ := key (L'.length - 1) (by omega)
  have := h'.leaves (L'[L'.length - 1]) (by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl)
  rw [e, h.leaves _ hl] at this
  exact List.ext_getElem (by omega) fun j h1 h2 => (key j h1).2

lemma chain_lt {L : List S.Link} (h : L.IsChain S.Follows) (j j' : ℕ) (hj' : j' < L.length) (hlt : j < j') :
    L[j].1 < L[j'].1 := by
  have : (L.map Sigma.fst).IsChain (· < ·) := (List.isChain_map _).2 (h.imp fun a b hab => by
    have := hab.1; rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at this; exact Fin.lt_def.2 (by omega))
  have := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 this) j j' (by simp; omega) (by simpa) hlt
  simpa using this

lemma Walk.chordless {W : Finset ρ} {L : List S.Link} (h : S.Walk W L)
    (hm : ∀ L', S.Walk W L' → L.length ≤ L'.length) : S.Chordless L := by
  have hh (j : ℕ) (hj : j < L.length) : (L.drop j).head? = some L[j] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hj]
  have hl (j : ℕ) (hj : j < L.length) : (L.take (j + 1)).getLast? = some L[j] := by
    rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega), Nat.add_sub_cancel,
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
  have hd (j : ℕ) (hj : j < L.length) : (L.drop j).getLast? = L.getLast? := by
    rw [List.getLast?_drop, if_neg (by omega)]
  have ht (j : ℕ) : (L.take (j + 1)).head? = L.head? := by
    rw [List.head?_take, if_neg (by omega)]
  refine ⟨h.ne, fun t ht => (h.link t ht).1, fun j hj => ⟨fun he => ?_, ?_⟩, fun j j' hj hj' => ⟨fun hf => ?_, ?_⟩,
    fun j hj => ⟨fun he => ?_, ?_⟩⟩
  · have := hm (L.drop j) ⟨by simpa using hj, fun t ht => h.link t (List.mem_of_mem_drop ht),
      fun t ht => by rw [hh j hj] at ht; cases ht; exact he, h.chain.drop j, by rw [hd j hj]; exact h.leaves⟩
    rw [List.length_drop] at this; omega
  · rintro rfl; exact h.enters _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj]; rfl)
  · have h1 : j < j' := by
      by_contra hn
      have h2 : L[j].1 < L[j'].1 := by
        have := hf.1; rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at this; exact Fin.lt_def.2 (by omega)
      rcases (not_lt.1 hn).lt_or_eq with h3 | rfl
      · exact lt_asymm h2 (chain_lt h.chain j' j hj h3)
      · exact lt_irrefl _ h2
    have := hm (L.take (j + 1) ++ L.drop j') ⟨by simp; omega, fun t ht => h.link t ((List.mem_append.1 ht).elim
        List.mem_of_mem_take List.mem_of_mem_drop), ?_, List.isChain_append.2 ⟨h.chain.take _, h.chain.drop _, ?_⟩, ?_⟩
    · simp at this; omega
    · rw [List.head?_append_of_ne_nil _ (by simpa using h.ne), ht]; exact h.enters
    · intro x hx y hy
      rw [hl j hj] at hx; rw [hh j' hj'] at hy
      cases hx; cases hy; exact hf
    · rw [List.getLast?_append_of_ne_nil _ (by simpa using hj'), hd j' hj']; exact h.leaves
  · rintro rfl; exact List.isChain_iff_getElem.1 h.chain j hj'
  · have := hm (L.take (j + 1)) ⟨by simpa using h.ne, fun t ht => h.link t (List.mem_of_mem_take ht),
      by rw [ht]; exact h.enters, h.chain.take _, fun t ht => by rw [hl j hj] at ht; cases ht; exact he⟩
    rw [List.length_take] at this; omega
  · intro e; exact h.leaves _ (by rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff]; exact
      ⟨by omega, by congr 1; omega⟩)

theorem bijOn_chordless_minimal [DecidableEq ρ] (H3 : ¬ S.Avail ∅)
    (hd : ∀ t t' : S.Link, t ≠ t' → Disjoint (S.linkB t) (S.linkB t')) :
    Set.BijOn (fun L : List S.Link => L.toFinset.biUnion S.linkB) {L | S.Chordless L} {W | Minimal S.Avail W} := by
  have sub (L : List S.Link) : ∀ t ∈ L, S.linkB t ⊆ L.toFinset.biUnion S.linkB := fun t ht =>
    subset_biUnion_of_mem S.linkB (List.mem_toFinset.2 ht)
  have mem {W : Finset ρ} {L L' : List S.Link} (h' : S.Walk W L') (hW : W ⊆ L.toFinset.biUnion S.linkB) :
      L' ⊆ L := by
    intro t ht
    obtain ⟨⟨-, r, hr⟩, htW⟩ := h'.link t ht
    obtain ⟨s, hs, hrs⟩ := mem_biUnion.1 (hW (htW hr))
    by_cases e : t = s
    · exact e ▸ List.mem_toFinset.1 hs
    · exact absurd hrs (disjoint_left.1 (hd t s e) hr)
  refine ⟨fun L hL => ⟨(avail_iff_walk H3).2 ⟨L, hL.walk (sub L)⟩, fun W hW hle => ?_⟩, fun L hL L' hL' e => ?_,
    fun W hW => ?_⟩
  · obtain ⟨L', h'⟩ := (avail_iff_walk H3).1 hW
    obtain rfl := hL.eq_of_subset h' (mem h' hle)
    exact biUnion_subset.2 fun t ht => (h'.link t (List.mem_toFinset.1 ht)).2
  · exact hL'.eq_of_subset (hL.walk (sub L)) (mem (hL.walk (sub L)) (by simp only at e; rw [e]))
  · classical
    have hex : ∃ m L, S.Walk W L ∧ L.length = m := by
      obtain ⟨L, h⟩ := (avail_iff_walk H3).1 hW.1; exact ⟨_, L, h, rfl⟩
    obtain ⟨L, hL, hlen⟩ := Nat.find_spec hex
    have hc := hL.chordless fun L' h' => hlen ▸ Nat.find_min' hex ⟨L', h', rfl⟩
    have hle : L.toFinset.biUnion S.linkB ⊆ W :=
      biUnion_subset.2 fun t ht => (hL.link t (List.mem_toFinset.1 ht)).2
    exact ⟨L, hc, hle.antisymm (hW.2 ((avail_iff_walk H3).2 ⟨L, hc.walk (sub L)⟩) hle)⟩

end Layered

/-! ## Listing by machine -/

/-- A layered path by its table: `k` values at each of the `n + 1` layers, the reports `Fin r`, for each transition
`none` when it is impossible and otherwise its blocker set, and the two ends. -/
structure PathTable where
  (n k r : ℕ)
  table : Fin n → Fin k → Fin k → Option (Finset (Fin r))
  lo : Fin k
  ro : Fin k

/-- The three sizes in unary, the ends one-hot, and the table entry by entry: `false` for an impossible transition,
otherwise `true` and the membership word of its blocker set. -/
def PathTable.bits (P : PathTable) : List Bool :=
  ([P.n, P.k, P.r].flatMap fun m => List.replicate m true ++ [false]) ++ List.ofFn (fun x => decide (x = P.lo)) ++
    List.ofFn (fun x => decide (x = P.ro)) ++
    (List.finRange P.n).flatMap fun i => (List.finRange P.k).flatMap fun x => (List.finRange P.k).flatMap fun y =>
      match P.table i x y with
      | none => [false]
      | some B => true :: Choice.Transversal.word B

/-- Some machine lists the minimal withdrawals of every layered path whose ends open separately and whose blocker sets
are pairwise disjoint (some may be empty), each once and each after a mark, in time polynomial in the length of the
table and of the list. -/
def listing_outputPolynomial_disjoint : Cascade.Wanted := ⟨∃ (M : Turing.TM2ComputableAux Bool Bool) (d : ℕ),
  ∀ P : PathTable, (ofTable P.table P.lo P.ro).H1 → (ofTable P.table P.lo P.ro).H2 →
    ¬ (ofTable P.table P.lo P.ro).Avail ∅ →
    (∀ i x y i' x' y', (i, x, y) ≠ (i', x', y') →
      Disjoint ((ofTable P.table P.lo P.ro).B i x y) ((ofTable P.table P.lo P.ro).B i' x' y')) →
    ∃ L : List (Finset (Fin P.r)), L.Nodup ∧ (∀ W, W ∈ L ↔ Minimal (ofTable P.table P.lo P.ro).Avail W) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm (P.bits.map M.inputAlphabet.invFun)
        (some ((L.flatMap fun W => true :: Choice.Transversal.word W).map M.outputAlphabet.invFun))
        ((P.bits.length + (L.flatMap fun W => true :: Choice.Transversal.word W).length + 2) ^ d))⟩

def listing_shared_hard : Cascade.Wanted := ⟨(∃ (M : Turing.TM2ComputableAux Bool Bool) (d : ℕ),
  ∀ P : PathTable, (ofTable P.table P.lo P.ro).H1 → (ofTable P.table P.lo P.ro).H2 →
    ¬ (ofTable P.table P.lo P.ro).Avail ∅ → P.k ≤ 6 →
    (∀ i x y, ((ofTable P.table P.lo P.ro).B i x y).card ≤ 1) →
    ∃ L : List (Finset (Fin P.r)), L.Nodup ∧ (∀ W, W ∈ L ↔ Minimal (ofTable P.table P.lo P.ro).Avail W) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm (P.bits.map M.inputAlphabet.invFun)
        (some ((L.flatMap fun W => true :: Choice.Transversal.word W).map M.outputAlphabet.invFun))
        ((P.bits.length + (L.flatMap fun W => true :: Choice.Transversal.word W).length + 2) ^ d))) →
  ∃ f : Settling.Obstructions.CoverInstance → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime Settling.Obstructions.CoverInstance.bits (fun b => [b]) f) ∧
      ∀ I, f I = true ↔ I.Covers⟩

end Cascade.Withdrawal.LayeredPaths
