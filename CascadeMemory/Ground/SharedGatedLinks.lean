import CascadeMemory.FinHigraph.Descendants.Cyclic
import CascadeMemory.Ground.GatedLinks
import Ops.Catalogue

/-!
# Auxiliary bits for links along gated edges, in polynomial size

One bit for each step and pair of blobs says whether the first is linked to the second within that many steps.
Together the constraints defining these bits are polynomial in the blobs, the edges with their gates and the smaller of
the step bound and the number of blobs, however many parallel gated edges there are (`exists_linked_constraints`).
With containment as the edges, all with the true gate, and `n` steps, the links are the strict descendants
(`linked_containment`).
`Cascade.Ops.LinkQ`, which the formula `Cascade.Standin.routeFml` states, is the same relation (`linkQ_iff_linked`).
-/

set_option autoImplicit false

namespace Cascade.Ground
open G Chain

variable {n : ℕ} {es : List (Fin n × Fin n × G)}

theorem linked_succ {ℓ : ℕ} {w : GV → ℕ} {a z : Fin n} : Linked es (ℓ + 1) w a z ↔
    ∃ e ∈ es, e.2.1 = z ∧ e.2.2.eval w = true ∧ (e.1 = a ∨ Linked es ℓ w a e.1) := by
  constructor
  · rintro ⟨k, h1, hk, h⟩
    induction h generalizing ℓ with
    | nil => omega
    | @cons k a m z h₀ h ih =>
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · cases h
        obtain ⟨e, he, hs, ht, hg⟩ := h₀
        exact ⟨e, he, ht, hg, .inl hs⟩
      obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
      obtain ⟨e, he, ht, hg, h'⟩ := ih (ℓ := l) h0 (by omega)
      refine ⟨e, he, ht, hg, .inr ?_⟩
      rcases h' with rfl | ⟨j, h1, hj, h'⟩
      exacts [⟨1, le_rfl, by omega, .cons h₀ (.nil _)⟩, ⟨j + 1, by omega, by omega, .cons h₀ h'⟩]
  · rintro ⟨e, he, rfl, hg, rfl | ⟨k, h1, hk, h⟩⟩
    · exact ⟨1, le_rfl, by omega, .cons ⟨e, he, rfl, rfl, hg⟩ (.nil _)⟩
    · exact ⟨k + 1, by omega, by omega, h.append (.cons ⟨e, he, rfl, rfl, hg⟩ (.nil _))⟩

theorem linked_congr {ℓ : ℕ} {w w' : GV → ℕ} {a z : Fin n} (h : ∀ e ∈ es, e.2.2.eval w = e.2.2.eval w') :
    Linked es ℓ w a z ↔ Linked es ℓ w' a z := by
  have (x y : Fin n) : (∃ e ∈ es, e.1 = x ∧ e.2.1 = y ∧ e.2.2.eval w = true) ↔
      ∃ e ∈ es, e.1 = x ∧ e.2.1 = y ∧ e.2.2.eval w' = true :=
    exists_congr fun e => and_congr_right fun he => by rw [h e he]
  simp only [Linked, this]

theorem linked_min {ℓ : ℕ} {w : GV → ℕ} {a z : Fin n} : Linked es (min ℓ n) w a z ↔ Linked es ℓ w a z := by
  have mono {k m : ℕ} (h : k ≤ m) : Linked es k w a z → Linked es m w a z :=
    fun ⟨i, h1, h2, s⟩ => ⟨i, h1, h2.trans h, s⟩
  refine ⟨mono (min_le_left _ _), fun h => ?_⟩
  rcases le_total ℓ n with hn | hn
  · rwa [min_eq_left hn]
  · rw [min_eq_right hn]
    refine FinHigraph.Descendants.fuel_of_card_le (f := fun k z => Linked es k w a z)
      (base := fun z => ∃ e ∈ es, e.2.1 = z ∧ e.2.2.eval w = true ∧ e.1 = a)
      (r := fun z y => ∃ e ∈ es, e.2.1 = z ∧ e.2.2.eval w = true ∧ e.1 = y) ?_ (fun k z => ?_) h (by simp)
    · rintro x ⟨k, h1, h2, -⟩; omega
    · rw [linked_succ]
      constructor
      · rintro ⟨e, he, h1, h2, h | h⟩
        exacts [.inl ⟨e, he, h1, h2, h⟩, .inr ⟨e.1, ⟨e, he, h1, h2, rfl⟩, h⟩]
      · rintro (⟨e, he, h1, h2, h⟩ | ⟨_, ⟨e, he, h1, h2, rfl⟩, h⟩)
        exacts [⟨e, he, h1, h2, .inl h⟩, ⟨e, he, h1, h2, .inr h⟩]

theorem linked_containment (H : FinHigraph n) {w : GV → ℕ} {a z : Fin n} :
    Linked ((List.finRange n).flatMap fun x => (H.sub x).map fun y => (x, y, .tt)) n w a z ↔ H.SubPlus a z := by
  set es : List (Fin n × Fin n × G) := (List.finRange n).flatMap fun x => (H.sub x).map fun y => (x, y, .tt)
  have step ℓ z : Linked es (ℓ + 1) w a z ↔ ∃ y, H.SubRel y z ∧ (y = a ∨ Linked es ℓ w a y) := by
    rw [linked_succ]
    constructor
    · rintro ⟨e, he, rfl, -, h⟩
      simp only [es, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨x, y, hy, rfl⟩ := he
      exact ⟨x, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨(y, z, .tt), by simpa [es] using show z ∈ H.sub y from hy, rfl, rfl, h⟩
  constructor
  · suffices ∀ ℓ z, Linked es ℓ w a z → H.SubPlus a z from this n z
    intro ℓ
    induction ℓ with
    | zero => rintro z ⟨k, h1, h2, -⟩; omega
    | succ ℓ ih =>
      intro z h
      obtain ⟨y, hy, rfl | h⟩ := (step ℓ z).1 h
      exacts [.single hy, .tail (ih y h) hy]
  · intro h
    obtain ⟨ℓ, h⟩ : ∃ ℓ, Linked es ℓ w a z := by
      induction h with
      | single h => exact ⟨1, (step 0 _).2 ⟨a, h, .inl rfl⟩⟩
      | tail _ h ih => exact ih.imp' (· + 1) fun ℓ hl => (step ℓ _).2 ⟨_, h, .inr hl⟩
    obtain ⟨k, h1, h2, s⟩ := linked_min.2 h
    exact ⟨k, h1, h2.trans (min_le_right _ _), s⟩

/-- The bit that says whether `a` is linked to `z` within `k` steps. -/
def linkBit (k : ℕ) (a z : Fin n) : ℕ := Nat.pair k (Nat.pair a z)

/-- The disjunction, over the edges into `z`, of the gate together with the bit of the source one step earlier. -/
def linkStep (es : List (Fin n × Fin n × G)) (a z : Fin n) : ℕ → G
  | 0 => .ff
  | k + 1 => (es.map fun e => if e.2.1 = z then
      .and e.2.2 (if e.1 = a then .tt else .bit (.aux (linkBit k a e.1))) else .ff).foldr .or .ff

/-- The defining constraints of the bits up to step `m`. -/
def linkConstraints (es : List (Fin n × Fin n × G)) (m : ℕ) : List G :=
  (List.range (m + 1)).flatMap fun k => (List.finRange n).flatMap fun a => (List.finRange n).map fun z =>
    iffG (.bit (.aux (linkBit k a z))) (linkStep es a z k)

theorem eval_linkStep {w : GV → ℕ} {a z : Fin n} {k : ℕ}
    (h : ∀ y, w (.aux (linkBit k a y)) ≠ 0 ↔ Linked es k w a y) :
    (linkStep es a z (k + 1)).eval w = true ↔ Linked es (k + 1) w a z := by
  have fold (l : List G) : (l.foldr G.or G.ff).eval w = true ↔ ∃ g ∈ l, g.eval w = true := by
    induction l <;> simp_all [eval]
  rw [linked_succ, linkStep, fold]
  simp only [List.mem_map, exists_exists_and_eq_and, ← h]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases h1 : e.2.1 = z <;> by_cases h2 : e.1 = a <;> simp [h1, h2, eval]

theorem not_linked_zero {w : GV → ℕ} {a z : Fin n} : ¬ Linked es 0 w a z := by
  rintro ⟨k, h1, h2, -⟩; omega

theorem mem_linkConstraints {m : ℕ} {w : GV → ℕ} : (∀ g ∈ linkConstraints es m, g.eval w = true) ↔
    ∀ k ≤ m, ∀ a z, (w (.aux (linkBit k a z)) ≠ 0 ↔ (linkStep es a z k).eval w = true) := by
  simp only [linkConstraints, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and,
    Nat.lt_succ_iff]
  constructor
  · intro h k hk a z
    have := h _ ⟨k, hk, a, z, rfl⟩
    rwa [eval_iffG, beq_iff_eq, Bool.eq_iff_iff, eval, bne_iff_ne] at this
  · rintro h _ ⟨k, hk, a, z, rfl⟩
    rw [eval_iffG, beq_iff_eq, Bool.eq_iff_iff, eval, bne_iff_ne]
    exact h k hk a z

theorem size_linkConstraints (m : ℕ) : ((linkConstraints es m).map size).sum ≤
    (m + 1) * n ^ 2 * (8 * (es.map fun e => e.2.2.size).sum + 9) := by
  have step a z k : (linkStep es a z k).size ≤ 4 * (es.map fun e => e.2.2.size).sum + 1 := by
    cases k with
    | zero => simp [linkStep, size]
    | succ k =>
      rw [linkStep]
      induction es with
      | nil => simp [size]
      | cons e es ih =>
        have : 1 ≤ e.2.2.size := by cases e.2.2 <;> simp [size]
        simp only [List.map_cons, List.foldr_cons, List.sum_cons, size]
        split_ifs <;> simp only [size] <;> omega
  have sum {α : Type} (l : List α) (f : α → List G) (B : ℕ) (h : ∀ x, ((f x).map size).sum ≤ B) :
      ((l.flatMap f).map size).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]
      linarith [h x]
  calc _ ≤ (List.range (m + 1)).length * ((List.finRange n).length * ((List.finRange n).length *
          (8 * (es.map fun e => e.2.2.size).sum + 9))) := by
        refine sum _ _ _ fun k => sum _ _ _ fun a => ?_
        rw [List.map_eq_flatMap (l := List.finRange n)]
        refine sum _ _ _ fun z => ?_
        have := step a z k
        simp only [List.map_cons, List.map_nil, List.sum_singleton, iffG, size]
        omega
    _ = _ := by simp only [List.length_range, List.length_finRange]; ring

theorem exists_linked_constraints (es : List (Fin n × Fin n × G)) (ℓ : ℕ)
    (haux : ∀ e ∈ es, ∀ u ∈ e.2.2.vars, ∀ j, u ≠ .aux j) :
    ∃ (cs : List G) (r : Fin n → Fin n → ℕ),
      (∀ w : GV → ℕ, ∃ w' : GV → ℕ, (∀ u, (∀ j, u ≠ .aux j) → w' u = w u) ∧ (∀ j, w' (.aux j) ∈ [0, 1]) ∧
        ∀ g ∈ cs, g.eval w' = true) ∧
      (∀ w : GV → ℕ, (∀ g ∈ cs, g.eval w = true) → ∀ a z, w (.aux (r a z)) ≠ 0 ↔ Linked es ℓ w a z) ∧
      (cs.map size).sum ≤ (min ℓ n + 1) * n ^ 2 * (8 * (es.map fun e => e.2.2.size).sum + 9) := by
  classical
  refine ⟨linkConstraints es (min ℓ n), linkBit (min ℓ n), fun w => ?_, fun w h a z => ?_, size_linkConstraints _⟩
  · let w' : GV → ℕ
      | .aux j => if ∃ k, ∃ a z : Fin n, j = linkBit k a z ∧ Linked es k w a z then 1 else 0
      | u => w u
    have ho u (hu : ∀ j, u ≠ .aux j) : w' u = w u := by cases u <;> first | rfl | exact absurd rfl (hu _)
    have hg e (he : e ∈ es) : e.2.2.eval w' = e.2.2.eval w := eval_congr _ fun u hu => ho u (haux e he u hu)
    have hb k (a z : Fin n) : w' (.aux (linkBit k a z)) ≠ 0 ↔ Linked es k w' a z := by
      rw [linked_congr hg]
      simp only [w', ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      constructor
      · rintro ⟨k', a', z', e, h⟩
        simp only [linkBit, Nat.pair_eq_pair, Fin.val_inj] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact h
      · exact fun h => ⟨k, a, z, rfl, h⟩
    refine ⟨w', ho, fun j => ?_, mem_linkConstraints.2 fun k _ a z => (hb k a z).trans ?_⟩
    · by_cases h : ∃ k, ∃ a z : Fin n, j = linkBit k a z ∧ Linked es k w a z <;> simp [w', h]
    · cases k with
      | zero => exact iff_of_false not_linked_zero (by simp [linkStep, eval])
      | succ k => exact (eval_linkStep (hb k a)).symm
  · rw [mem_linkConstraints] at h
    have key : ∀ k ≤ min ℓ n, ∀ z, w (.aux (linkBit k a z)) ≠ 0 ↔ Linked es k w a z := by
      intro k
      induction k with
      | zero => exact fun hk z => (h 0 hk a z).trans (iff_of_false (by simp [linkStep, eval]) not_linked_zero)
      | succ k ih => exact fun hk z => (h _ hk a z).trans (eval_linkStep (ih (by omega)))
    exact (key _ le_rfl z).trans linked_min

theorem linkQ_iff_linked {W : World} {w : GV → ℕ} {ℓ : ℕ} {S T : List (Fin n)} {gs : List Prep.GEdge}
    (h : ∀ x y : Fin n, (∃ e ∈ es, e.1 = x ∧ e.2.1 = y ∧ e.2.2.eval w = true) ↔
      ∃ e ∈ gs, e.src = x ∧ e.dst = y ∧ e.gate.Holds W) :
    Ops.LinkQ W n ℓ S T gs ↔ ∃ a ∈ S, ∃ z ∈ T, Linked es ℓ w a z := by
  suffices ∀ k a z, Prep.GWalk W n gs k a z ↔
      Excursion.Steps (fun x y => ∃ e ∈ es, e.1 = x ∧ e.2.1 = y ∧ e.2.2.eval w = true) k a z by
    simp only [Ops.LinkQ, Linked, this]
  simp only [h]
  refine fun k a z => ⟨fun H => ?_, fun H => ?_⟩
  · induction H with
    | nil a => exact .nil a
    | cons e he h1 h2 hg _ ih => exact .cons ⟨e, he, h1, h2, hg⟩ ih
  · induction H with
    | nil a => exact .nil a
    | cons e _ ih =>
      obtain ⟨e, he, h1, h2, hg⟩ := e
      exact .cons e he h1 h2 hg ih

end Cascade.Ground
