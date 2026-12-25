import Cascade.Standin.Presence
import CascadeMemory.Ground.SharedGatedLinks
import Combined.Summary

/-!
# Tables for the routes of gated parts

The table of a part (`gatedTable`) gives each pair of slots one bit for each length and constrains the bits, together
with the variables that describe the world, so that in every world the bit says whether a route of at most that length
joins the pair there (`linkQ_iff_gatedBit`).  One table serves every bound up to the one it is built for, and its size
is polynomial in the slots and the compiled gates (`size_gatedTable`).

The bits of a part carry its tag, so the tables of differently tagged parts hold together over every world
(`exists_gatedTables`).  When an edge of one part continues into another part only at a port, a bounded route of the
union in one world is a chain of entries between ports, read under one assignment, whose lengths add up to at most the
bound (`linkQ_iff_gatedEntries`).  For a stand-in whose admissible worlds `Adm` are the same for every completion, this
decides which of the answers yes and no are possible, endpoints that may be absent included: yes from parts that divide
its upper edges, no from parts that divide its known edges (`possible_yes_iff_gatedEntries`,
`possible_no_iff_gatedEntries`).
-/

set_option autoImplicit false

namespace Cascade.Standin
open Prep Ground Combined

variable {n : ℕ} {I : Input}

/-! ## The table of one part -/

/-- The variable `u` in the copy tagged `t`: auxiliary bits are kept apart, the variables of the world are shared. -/
def tagVar (t : ℕ) : GV → GV
  | .aux j => .aux (Nat.pair t j)
  | u => u

/-- The formula `g` with its auxiliary bits tagged by `t`. -/
def tagged (t : ℕ) : G → G
  | .tt => .tt
  | .ff => .ff
  | .not g => .not (tagged t g)
  | .and g h => .and (tagged t g) (tagged t h)
  | .or g h => .or (tagged t g) (tagged t h)
  | .inSet v ks => .inSet (tagVar t v) ks
  | .bit v => .bit (tagVar t v)

theorem eval_tagged (t : ℕ) (w : GV → ℕ) (g : G) : (tagged t g).eval w = g.eval (w ∘ tagVar t) := by
  induction g <;> simp_all [tagged, G.eval]

theorem size_tagged (t : ℕ) (g : G) : (tagged t g).size = g.size := by
  induction g <;> simp_all [tagged, G.size]

/-- The edges between slots, each with its gate compiled. -/
def compiledEdges (n : ℕ) (I : Input) (es : List GEdge) : List (Fin n × Fin n × G) :=
  es.filterMap fun e => if h : e.src < n ∧ e.dst < n then
    some (⟨_, h.1⟩, ⟨_, h.2⟩, compile I [] [] e.gate.toFml) else none

/-- The table of the part `es` under the tag `t`, for bounds up to `ℓ`: constraints on the bits `gatedBit t`. -/
def gatedTable (n : ℕ) (I : Input) (t : ℕ) (es : List GEdge) (ℓ : ℕ) : List G :=
  (linkConstraints (compiledEdges n I es) (min ℓ n)).map (tagged t)

/-- The bit that says whether a gated route of length `1..k` leads from `a` to `z` in the part tagged `t`. -/
def gatedBit (t k : ℕ) (a z : Fin n) : GV := .aux (Nat.pair t (linkBit k a z))

theorem mem_compiledEdges {es : List GEdge} {x : Fin n × Fin n × G} : x ∈ compiledEdges n I es ↔
    ∃ e ∈ es, e.src = x.1 ∧ e.dst = x.2.1 ∧ compile I [] [] e.gate.toFml = x.2.2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, g⟩ := x
  simp only [compiledEdges, List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h
  · simp
  · simp only [false_iff]; rintro ⟨rfl, rfl, -⟩; exact h ⟨ha, hb⟩

theorem size_gatedTable (t : ℕ) (es : List GEdge) (ℓ : ℕ) : ((gatedTable n I t es ℓ).map G.size).sum ≤
    (min ℓ n + 1) * n ^ 2 * (8 * (es.map fun e => (compile I [] [] e.gate.toFml).size).sum + 9) := by
  have hs : ((compiledEdges n I es).map fun e => e.2.2.size).sum ≤
      (es.map fun e => (compile I [] [] e.gate.toFml).size).sum := by
    induction es with
    | nil => simp [compiledEdges]
    | cons e es ih =>
      rw [compiledEdges, List.filterMap_cons]
      split <;> rename_i h
      · simp only [List.map_cons, List.sum_cons]; exact ih.trans (by omega)
      · split_ifs at h
        cases h
        simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add_left ih _
  simp only [gatedTable, List.map_map, Function.comp_def, size_tagged]
  exact (size_linkConstraints _).trans (Nat.mul_le_mul_left _ (by omega))

theorem exists_gatedTables (es : ℕ → List GEdge) {W : World} (hW : ∀ d, W.ref d ∈ I.candOf d) :
    ∃ w, I.InDom w ∧ decode w = W ∧ ∀ t ℓ, ∀ g ∈ gatedTable n I t (es t) ℓ, g.eval w = true := by
  classical
  let w : GV → ℕ
    | .aux j => if ∃ t k, ∃ a z : Fin n, j = Nat.pair t (linkBit k a z) ∧
        Linked (compiledEdges n I (es t)) k (encode W 0) a z then 1 else 0
    | u => encode W 0 u
  have ho u (hu : ∀ j, u ≠ .aux j) t : (w ∘ tagVar t) u = encode W 0 u := by
    cases u <;> first | rfl | exact absurd rfl (hu _)
  have hl {t k a z} : Linked (compiledEdges n I (es t)) k (w ∘ tagVar t) a z ↔
      Linked (compiledEdges n I (es t)) k (encode W 0) a z := by
    refine linked_congr fun x hx => ?_
    obtain ⟨e, -, -, -, h⟩ := mem_compiledEdges.1 hx
    refine G.eval_congr _ fun u hu => ho u (fun j => ?_) t
    rintro rfl
    exact compile_vars I [] [] _ _ (h ▸ hu)
  have hb t k (a z : Fin n) : (w ∘ tagVar t) (.aux (linkBit k a z)) ≠ 0 ↔
      Linked (compiledEdges n I (es t)) k (w ∘ tagVar t) a z := by
    rw [hl]
    simp only [w, tagVar, Function.comp, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨t', k', a', z', e, h⟩
      simp only [linkBit, Nat.pair_eq_pair, Fin.val_inj] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact h
    · exact fun h => ⟨t, k, a, z, rfl, h⟩
  refine ⟨w, fun d => List.mem_map_of_mem (hW d), decode_encode W 0, fun t ℓ g hg => ?_⟩
  obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hg
  rw [eval_tagged]
  refine mem_linkConstraints.2 (fun k _ a z => (hb t k a z).trans ?_) g hg'
  cases k with
  | zero => exact iff_of_false not_linked_zero (by simp [linkStep, G.eval])
  | succ k => exact (eval_linkStep (hb t k a)).symm

theorem linkQ_iff_gatedBit (hc : I.org.H.acyclicCheck = true) {t ℓ k : ℕ} {es : List GEdge} {w : GV → ℕ}
    (hw : I.InDom w) (h : ∀ g ∈ gatedTable n I t es ℓ, g.eval w = true) (hk : k ≤ ℓ) (S T : List (Fin n)) :
    Ops.LinkQ (decode w) n k S T es ↔ ∃ a ∈ S, ∃ z ∈ T, w (gatedBit t (min k n) a z) ≠ 0 := by
  simp only [gatedTable, List.forall_mem_map, eval_tagged] at h
  rw [mem_linkConstraints] at h
  have key a : ∀ k ≤ min ℓ n, ∀ z, (w ∘ tagVar t) (.aux (linkBit k a z)) ≠ 0 ↔
      Linked (compiledEdges n I es) k (w ∘ tagVar t) a z := by
    intro k
    induction k with
    | zero => exact fun hk z => (h 0 hk a z).trans (iff_of_false (by simp [linkStep, G.eval]) not_linked_zero)
    | succ k ih => exact fun hk z => (h _ hk a z).trans (eval_linkStep (ih (by omega)))
  have hq := linkQ_iff_linked (es := compiledEdges n I es) (W := decode w) (w := w ∘ tagVar t) (ℓ := k)
    (S := S) (T := T) (gs := es) fun x y => by
      have hd : I.InDom (w ∘ tagVar t) := hw
      have hs (e : GEdge) : (compile I [] [] e.gate.toFml).eval (w ∘ tagVar t) = true ↔ e.gate.Holds (decode w) := by
        rw [compile_correct I hc hd, Gate.fsem_toFml]; rfl
      simp only [mem_compiledEdges]
      constructor
      · rintro ⟨x, ⟨e, he, h1, h2, h3⟩, rfl, rfl, hg⟩
        exact ⟨e, he, h1, h2, (hs e).1 (h3 ▸ hg)⟩
      · rintro ⟨e, he, h1, h2, hg⟩
        exact ⟨(x, y, _), ⟨e, he, h1, h2, rfl⟩, rfl, rfl, (hs e).2 hg⟩
  rw [hq]
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rw [← linked_min]
  exact (key a _ (by omega) z).symm

/-! ## Chaining the entries of several parts -/

/-- The entries between ports that are on under `w` in the tables tagged by `ts`, each with its length. -/
def gatedEntries (w : GV → ℕ) (ts : List ℕ) (ports : List (Fin n)) (ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  ts.flatMap fun t => ports.flatMap fun a => ports.flatMap fun z =>
    ((List.range (min ℓ n + 1)).filter fun k => w (gatedBit t k a z) != 0).map fun k => (↑a, ↑z, k)

theorem mem_gatedEntries {w : GV → ℕ} {ts : List ℕ} {ports : List (Fin n)} {ℓ : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ gatedEntries w ts ports ℓ ↔ ∃ t ∈ ts, ∃ a ∈ ports, ∃ z ∈ ports, ∃ k ≤ min ℓ n,
      w (gatedBit t k a z) ≠ 0 ∧ (↑a, ↑z, k) = x := by
  simp [gatedEntries, and_assoc]

private theorem gwalk_append {W : World} {es : List GEdge} {j k : ℕ} {a m z : Fin n} (h : GWalk W n es j a m)
    (h' : GWalk W n es k m z) : GWalk W n es (j + k) a z := by
  induction h with
  | nil => simpa using h'
  | cons e he h1 h2 hg _ ih => rw [Nat.add_right_comm]; exact .cons e he h1 h2 hg (ih h')

theorem linkQ_iff_gatedEntries (hc : I.org.H.acyclicCheck = true) {es : ℕ → List GEdge} {ts : List ℕ}
    {ports : List (Fin n)} {ℓ : ℕ} {w : GV → ℕ} (hw : I.InDom w)
    (h : ∀ t ∈ ts, ∀ g ∈ gatedTable n I t (es t) ℓ, g.eval w = true)
    (hmeet : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u → ∀ e ∈ es t, ∀ f ∈ es u, ∀ m : Fin n, e.dst = m → f.src = m → m ∈ ports)
    {S T : List (Fin n)} (hS : S ⊆ ports) (hT : T ⊆ ports) :
    Ops.LinkQ (decode w) n ℓ S T (ts.flatMap es) ↔
      ∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ SW (gatedEntries w ts ports ℓ) k a z := by
  have bit {t k} (ht : t ∈ ts) (hk : k ≤ ℓ) (a z : Fin n) : w (gatedBit t (min k n) a z) ≠ 0 ↔
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ GWalk (decode w) n (es t) j a z := by
    simpa [Ops.LinkQ] using (linkQ_iff_gatedBit hc hw (h t ht) hk [a] [z]).symm
  refine exists_congr fun a => and_congr_right fun ha => exists_congr fun z => and_congr_right fun hz => ?_
  constructor
  · rintro ⟨k, h1, h2, hk⟩
    have entry {t j} (ht : t ∈ ts) (h1 : 1 ≤ j) (h2 : j ≤ ℓ) {a m : Fin n} (ha : a ∈ ports) (hm : m ∈ ports)
        (hj : GWalk (decode w) n (es t) j a m) : (↑a, ↑m, min j n) ∈ gatedEntries w ts ports ℓ :=
      mem_gatedEntries.2 ⟨t, ht, a, ha, m, hm, _, by omega, (bit ht h2 a m).2 ⟨j, h1, le_rfl, hj⟩, rfl⟩
    -- the first segment lies in one part and ends at a port, whether or not the walk starts at one
    have cut {k a z} (hk : GWalk (decode w) n (ts.flatMap es) k a z) (hz : z ∈ ports) (h1 : 1 ≤ k) (h2 : k ≤ ℓ) :
        ∃ t ∈ ts, ∃ j m k', 1 ≤ j ∧ GWalk (decode w) n (es t) j a m ∧ m ∈ ports ∧ j + k' ≤ k ∧
          SW (gatedEntries w ts ports ℓ) k' m z := by
      induction hk with
      | nil => omega
      | @cons k a m z e he hs hd hg hk ih =>
        obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
        have one := GWalk.cons e he hs hd hg (.nil m)
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · cases hk
          exact ⟨t, ht, 1, m, 0, le_rfl, one, hz, le_rfl, .nil _⟩
        obtain ⟨u, hu, j, m', k', hj, hwalk, hm', hle, hsw⟩ := ih hz h0 (by omega)
        by_cases htu : t = u
        · subst htu
          exact ⟨t, ht, j + 1, m', k', by omega, .cons e he hs hd hg hwalk, hm', by omega, hsw⟩
        · have hm : m ∈ ports := by
            cases hwalk with
            | nil => omega
            | cons f hf hs' => exact hmeet t ht u hu htu e he f hf m hd hs'
          exact ⟨t, ht, 1, m, min j n + k', le_rfl, one, hm, by omega,
            .cons (entry hu hj (by omega) hm hm' hwalk) hsw⟩
    obtain ⟨t, ht, j, m, k', hj, hwalk, hm, hle, hsw⟩ := cut hk (hT hz) h1 h2
    have := a.pos
    exact ⟨min j n + k', by omega, by omega, .cons (entry ht hj (by omega) (hS ha) hm hwalk) hsw⟩
  · rintro ⟨k, h1, h2, hk⟩
    have lift {k p q} (hk : SW (gatedEntries w ts ports ℓ) k p q) : ∀ a z : Fin n, ↑a = p → ↑z = q →
        ∃ j ≤ k, (1 ≤ k → 1 ≤ j) ∧ GWalk (decode w) n (ts.flatMap es) j a z := by
      induction hk with
      | nil p => rintro a z rfl h; obtain rfl := Fin.ext h; exact ⟨0, le_rfl, by omega, .nil _⟩
      | @cons k s p m q hx _ ih =>
        rintro a z rfl rfl
        obtain ⟨t, ht, a', -, m', -, k', hk', hb, e⟩ := mem_gatedEntries.1 hx
        simp only [Prod.mk.injEq, Fin.val_inj] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rw [← min_eq_left (hk'.trans (min_le_right _ _)), bit ht (by omega)] at hb
        obtain ⟨j, hj, hjk, hwalk⟩ := hb
        obtain ⟨i, hi, -, hrest⟩ := ih m' z rfl rfl
        exact ⟨j + i, by omega, fun _ => by omega,
          gwalk_append (Reduce.gwalk_mono (fun e he => List.mem_flatMap.2 ⟨t, ht, he⟩) hwalk) hrest⟩
    obtain ⟨j, hj, hj1, hwalk⟩ := lift hk a z rfl rfl
    exact ⟨j, hj1 h1, hj.trans h2, hwalk⟩

/-! ## Possible answers of a stand-in -/

section Possible
variable (hc : I.org.H.acyclicCheck = true) {p : Standin n} {es : ℕ → List GEdge} {ts : List ℕ} {ports : List (Fin n)}
  {ℓ : ℕ} {Adm : World → Prop} (hA : ∀ W, Adm W → ∀ d, W.ref d ∈ I.candOf d)
  (hmeet : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u → ∀ e ∈ es t, ∀ f ∈ es u, ∀ m : Fin n, e.dst = m → f.src = m → m ∈ ports)
  {S T : List (Fin n)} (hS : S ⊆ ports) (hT : T ⊆ ports)
include hc hA hmeet hS hT

private theorem exists_world_iff {es' : List GEdge} (hes : ∀ e, e ∈ es' ↔ ∃ t ∈ ts, e ∈ es t) (P : Prop → Prop) :
    (∃ W, Adm W ∧ P (Ops.LinkQ W n ℓ S T es')) ↔
      ∃ w, I.InDom w ∧ (∀ t ∈ ts, ∀ g ∈ gatedTable n I t (es t) ℓ, g.eval w = true) ∧ Adm (decode w) ∧
        P (∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ SW (gatedEntries w ts ports ℓ) k a z) := by
  have hq W : Ops.LinkQ W n ℓ S T es' ↔ Ops.LinkQ W n ℓ S T (ts.flatMap es) :=
    ⟨linkQ_mono fun e he => List.mem_flatMap.2 ((hes e).1 he), linkQ_mono fun e he => (hes e).2 (List.mem_flatMap.1 he)⟩
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨w, hw, rfl, hcs⟩ := exists_gatedTables (n := n) es (hA W hW)
    have hcs t (_ : t ∈ ts) := hcs t ℓ
    exact ⟨w, hw, hcs, hW, propext ((hq _).trans (linkQ_iff_gatedEntries hc hw hcs hmeet hS hT)) ▸ h⟩
  · rintro ⟨w, hw, hcs, hW, h⟩
    exact ⟨_, hW, propext ((hq _).trans (linkQ_iff_gatedEntries hc hw hcs hmeet hS hT)) ▸ h⟩

theorem possible_yes_iff_gatedEntries (hes : ∀ e, e ∈ p.hiN ↔ ∃ t ∈ ts, e ∈ es t) :
    (∃ x ∈ familyWith p Adm, answerAt S T ℓ x.1 x.2 = .yes) ↔
      p.loOK = true ∧ AllPresent p.upSlots (S ++ T) ∧ ∃ w, I.InDom w ∧
        (∀ t ∈ ts, ∀ g ∈ gatedTable n I t (es t) ℓ, g.eval w = true) ∧ Adm (decode w) ∧
        ∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ SW (gatedEntries w ts ports ℓ) k a z := by
  rw [presenceYes_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_world_iff hc hA hmeet hS hT hes id

theorem possible_no_iff_gatedEntries (hes : ∀ e, e ∈ p.known ↔ ∃ t ∈ ts, e ∈ es t) :
    (∃ x ∈ familyWith p Adm, answerAt S T ℓ x.1 x.2 = .no) ↔
      p.loOK = true ∧ AllPresent p.upSlots (S ++ T) ∧ ∃ w, I.InDom w ∧
        (∀ t ∈ ts, ∀ g ∈ gatedTable n I t (es t) ℓ, g.eval w = true) ∧ Adm (decode w) ∧
        ¬ ∃ a ∈ S, ∃ z ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ SW (gatedEntries w ts ports ℓ) k a z := by
  rw [presenceNo_iff, exists_world_iff hc hA hmeet hS hT hes Not]

end Possible

end Cascade.Standin
