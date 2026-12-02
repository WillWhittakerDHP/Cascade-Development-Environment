import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Image

/-!
# Form.Graph — leaf-level connection graphs, homomorphisms and an executable bounded route test

Graphs here are lists of directed connections between natural-number **leaves** (connection
carriers).  Nothing is assumed about which numbers are "present": a leaf occurs in a graph by
occurring in its edge list or its leaf list.  Unknown numbers of members are therefore
representable as unknown sets of leaves, without a fixed ambient universe.

* `Walk E k a b` — a walk of exactly `k` connections;
* `Walk.map` — a **homomorphism** (any function on leaves sending every connection to a
  connection) carries walks to walks of the *same* length.  This is the single transfer
  principle used by the stand-in sandwich in `Form.Pres`;
* `layer` / `routeB` — an executable layered search, proved to decide the bounded
  positive-length route relation (`routeB_iff`).
-/

namespace Form

/-- A directed connection between two leaves. -/
abbrev Edge := Nat × Nat

/-- A walk of exactly `k` connections of `E` from `a` to `b`. -/
inductive Walk (E : List Edge) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : Walk E 0 a a
  | cons {k a m b : Nat} : (a, m) ∈ E → Walk E k m b → Walk E (k + 1) a b

namespace Walk
variable {E E' : List Edge}

theorem mono (h : ∀ e ∈ E, e ∈ E') {k a b : Nat} (w : Walk E k a b) : Walk E' k a b := by
  induction w with
  | nil a => exact .nil a
  | cons he _ ih => exact .cons (h _ he) ih

/-- **Homomorphism transfer.** -/
theorem map (f : Nat → Nat) (hf : ∀ e ∈ E, (f e.1, f e.2) ∈ E') {k a b : Nat}
    (w : Walk E k a b) : Walk E' k (f a) (f b) := by
  induction w with
  | nil a => exact .nil _
  | cons he _ ih => exact .cons (hf _ he) ih

theorem snoc {k a m b : Nat} (w : Walk E k a m) (h : (m, b) ∈ E) : Walk E (k + 1) a b := by
  induction w with
  | nil a => exact .cons h (.nil _)
  | cons he _ ih => exact .cons he (ih h)

theorem append {k k' a b c : Nat} (w : Walk E k a b) (w' : Walk E k' b c) :
    Walk E (k + k') a c := by
  induction w with
  | nil a => simpa using w'
  | cons he _ ih => rw [Nat.add_right_comm]; exact .cons he (ih w')

/-- The first and last leaves of a positive walk occur in the connection list. -/
theorem src_mem {k a b : Nat} (w : Walk E (k + 1) a b) : ∃ m, (a, m) ∈ E := by
  cases w with
  | cons he _ => exact ⟨_, he⟩

theorem unsnoc : ∀ {k a b : Nat}, Walk E (k + 1) a b → ∃ m, Walk E k a m ∧ (m, b) ∈ E
  | 0, a, b, .cons he w => by cases w; exact ⟨a, .nil a, he⟩
  | k + 1, a, b, .cons he w => by
    obtain ⟨m', w', h'⟩ := unsnoc w
    exact ⟨m', .cons he w', h'⟩

theorem dst_mem {k a b : Nat} (w : Walk E (k + 1) a b) : ∃ m, (m, b) ∈ E := by
  obtain ⟨m, _, h⟩ := w.unsnoc; exact ⟨m, h⟩

end Walk

/-- **Bounded positive-length route** from some leaf satisfying `S` to some leaf satisfying `T`. -/
def RouteP (E : List Edge) (S T : Nat → Prop) (ℓ : Nat) : Prop :=
  ∃ a c k, S a ∧ T c ∧ 1 ≤ k ∧ k ≤ ℓ ∧ Walk E k a c

/-- **Route transfer along a homomorphism** that respects the endpoint predicates. -/
theorem RouteP.map {E E' : List Edge} {S T S' T' : Nat → Prop} {ℓ : Nat} (f : Nat → Nat)
    (hf : ∀ e ∈ E, (f e.1, f e.2) ∈ E') (hS : ∀ a, S a → S' (f a)) (hT : ∀ c, T c → T' (f c)) :
    RouteP E S T ℓ → RouteP E' S' T' ℓ := by
  rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
  exact ⟨f a, f c, k, hS a ha, hT c hc, h1, h2, w.map f hf⟩

theorem RouteP.mono_bound {E : List Edge} {S T : Nat → Prop} {ℓ ℓ' : Nat} (h : ℓ ≤ ℓ') :
    RouteP E S T ℓ → RouteP E S T ℓ' := by
  rintro ⟨a, c, k, ha, hc, h1, h2, w⟩; exact ⟨a, c, k, ha, hc, h1, by omega, w⟩

/-- Endpoints of a positive walk lie on the connections, hence in any list covering them. -/
theorem RouteP.restrict {E : List Edge} {L : List Nat} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L)
    {S T : Nat → Prop} {ℓ : Nat} :
    RouteP E S T ℓ ↔ RouteP E (fun a => S a ∧ a ∈ L) (fun c => T c ∧ c ∈ L) ℓ := by
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, hm⟩ := w.src_mem
    obtain ⟨m', hm'⟩ := w.dst_mem
    exact ⟨a, c, k' + 1, ⟨ha, (hE _ hm).1⟩, ⟨hc, (hE _ hm').2⟩, h1, h2, w⟩
  · exact RouteP.map id (fun e he => by simpa using he) (fun _ h => h.1) (fun _ h => h.1)

/-- Route predicates may be replaced by predicates that agree on the covering list. -/
theorem RouteP.congr_on {E : List Edge} {L : List Nat} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L)
    {S T S' T' : Nat → Prop} {ℓ : Nat} (hS : ∀ a ∈ L, (S a ↔ S' a)) (hT : ∀ c ∈ L, (T c ↔ T' c)) :
    RouteP E S T ℓ ↔ RouteP E S' T' ℓ := by
  rw [RouteP.restrict hE, RouteP.restrict (S := S') hE]
  constructor
  · exact RouteP.map id (fun e he => by simpa using he)
      (fun a h => ⟨(hS a h.2).1 h.1, h.2⟩) (fun c h => ⟨(hT c h.2).1 h.1, h.2⟩)
  · exact RouteP.map id (fun e he => by simpa using he)
      (fun a h => ⟨(hS a h.2).2 h.1, h.2⟩) (fun c h => ⟨(hT c h.2).2 h.1, h.2⟩)

/-! ## Executable layered search -/

/-- Successors of a leaf set (duplicates removed). -/
def succs (E : List Edge) (X : List Nat) : List Nat :=
  ((E.filter (fun e => decide (e.1 ∈ X))).map Prod.snd).dedup

theorem mem_succs {E : List Edge} {X : List Nat} {b : Nat} :
    b ∈ succs E X ↔ ∃ a ∈ X, (a, b) ∈ E := by
  simp only [succs, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b'⟩, ⟨he, ha⟩, rfl⟩; exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩; exact ⟨(a, b), ⟨he, ha⟩, rfl⟩

/-- Leaves reached by walks of exactly `k` connections from `X`. -/
def layer (E : List Edge) (X : List Nat) : Nat → List Nat
  | 0 => X
  | k + 1 => succs E (layer E X k)

theorem mem_layer {E : List Edge} {X : List Nat} :
    ∀ (k : Nat) (b : Nat), b ∈ layer E X k ↔ ∃ a ∈ X, Walk E k a b
  | 0, b => by
    simp only [layer]
    constructor
    · intro h; exact ⟨b, h, .nil b⟩
    · rintro ⟨a, ha, w⟩; cases w; exact ha
  | k + 1, b => by
    simp only [layer, mem_succs, mem_layer k]
    constructor
    · rintro ⟨m, ⟨a, ha, w⟩, he⟩; exact ⟨a, ha, w.snoc he⟩
    · rintro ⟨a, ha, w⟩
      obtain ⟨m, w', he⟩ := w.unsnoc
      exact ⟨m, ⟨a, ha, w'⟩, he⟩

/-- The layers `0 … k`, each computed once from the previous one. -/
def layers (E : List Edge) (X : List Nat) : Nat → List (List Nat)
  | 0 => [X]
  | k + 1 => let ls := layers E X k; ls ++ [succs E (ls.getD k [])]

theorem layers_length (E : List Edge) (X : List Nat) : ∀ k, (layers E X k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [layers, layers_length E X k]

theorem layers_getD (E : List Edge) (X : List Nat) :
    ∀ k j, j ≤ k → (layers E X k).getD j [] = layer E X j
  | 0, j, hj => by obtain rfl : j = 0 := by omega
                   rfl
  | k + 1, j, hj => by
    have hlen := layers_length E X k
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · simp only [layers]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact layers_getD E X k j (by omega)
    · obtain rfl : j = k + 1 := by omega
      simp only [layers]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, layer]
      rw [layers_getD E X k k le_rfl]

/-- **Executable bounded route test** between leaf lists (each layer computed once). -/
def routeB (E : List Edge) (S T : List Nat) (ℓ : Nat) : Bool :=
  let tab := layers E S ℓ
  (List.range ℓ).any (fun i => (tab.getD (i + 1) []).any (fun c => decide (c ∈ T)))

theorem routeB_iff {E : List Edge} {S T : List Nat} {ℓ : Nat} :
    routeB E S T ℓ = true ↔ RouteP E (· ∈ S) (· ∈ T) ℓ := by
  have hg : ∀ i, i < ℓ → (layers E S ℓ).getD (i + 1) [] = layer E S (i + 1) :=
    fun i hi => layers_getD E S ℓ (i + 1) (by omega)
  simp only [routeB, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  rw [show (∃ i, i < ℓ ∧ ∃ c, c ∈ (layers E S ℓ).getD (i + 1) [] ∧ c ∈ T) ↔
      (∃ i, i < ℓ ∧ ∃ c, c ∈ layer E S (i + 1) ∧ c ∈ T) from
    ⟨fun ⟨i, hi, c, hc, hT⟩ => ⟨i, hi, c, by rwa [← hg i hi], hT⟩,
     fun ⟨i, hi, c, hc, hT⟩ => ⟨i, hi, c, by rwa [hg i hi], hT⟩⟩]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, mem_layer]
  constructor
  · rintro ⟨i, hi, c, ⟨a, ha, w⟩, hc⟩; exact ⟨a, c, i + 1, ha, hc, by omega, by omega, w⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    exact ⟨i, by omega, c, ⟨a, ha, w⟩, hc⟩

theorem routeB_false_iff {E : List Edge} {S T : List Nat} {ℓ : Nat} :
    routeB E S T ℓ = false ↔ ¬ RouteP E (· ∈ S) (· ∈ T) ℓ := by
  rw [← routeB_iff]; simp

/-! ## Dense relabelling: universes sized by use, not by numerical labels

Referent and leaf names are arbitrary numbers.  A consumer that allocates one cell per number up
to the largest name does work unrelated to the graph's size.  `usedL`
lists the names actually used; `relE`/`relL` relabel by position in it.  Routes are preserved
exactly in both directions (`route_relabel`), and the dense universe is bounded by the size of the
input, whatever the labels (`usedL_length_le`). -/

/-- The names an edge list and two endpoint lists actually use, without duplicates. -/
def usedL (E : List Edge) (S T : List Nat) : List Nat := (E.flatMap (fun e => [e.1, e.2]) ++ S ++ T).dedup

/-- Relabel connections by position in `U`. -/
def relE (U : List Nat) (E : List Edge) : List Edge := E.map (fun e => (U.idxOf e.1, U.idxOf e.2))

/-- Relabel endpoints by position in `U`. -/
def relL (U : List Nat) (S : List Nat) : List Nat := S.map U.idxOf

theorem getD_idxOf {U : List Nat} {a : Nat} (h : a ∈ U) : U.getD (U.idxOf a) 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]
  simp [List.getElem_idxOf]

theorem mem_usedL_edge {E : List Edge} {S T : List Nat} {e : Edge} (he : e ∈ E) :
    e.1 ∈ usedL E S T ∧ e.2 ∈ usedL E S T := by
  simp only [usedL, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨Or.inl (Or.inl ⟨e, he, Or.inl rfl⟩), Or.inl (Or.inl ⟨e, he, Or.inr rfl⟩)⟩

theorem mem_usedL_S {E : List Edge} {S T : List Nat} {s : Nat} (hs : s ∈ S) : s ∈ usedL E S T := by
  simp [usedL, hs]

theorem mem_usedL_T {E : List Edge} {S T : List Nat} {t : Nat} (ht : t ∈ T) : t ∈ usedL E S T := by
  simp [usedL, ht]

/-- **Relabelling preserves the bounded route question exactly.** -/
theorem route_relabel {E : List Edge} {S T U : List Nat} {ℓ : Nat}
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U) (hS : ∀ s ∈ S, s ∈ U) (hT : ∀ t ∈ T, t ∈ U) :
    RouteP E (· ∈ S) (· ∈ T) ℓ ↔ RouteP (relE U E) (· ∈ relL U S) (· ∈ relL U T) ℓ := by
  constructor
  · exact RouteP.map U.idxOf (fun e he => List.mem_map.2 ⟨e, he, rfl⟩)
      (fun a ha => List.mem_map.2 ⟨a, ha, rfl⟩) (fun c hc => List.mem_map.2 ⟨c, hc, rfl⟩)
  · refine RouteP.map (fun i => U.getD i 0) ?_ ?_ ?_
    · intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      simp only [getD_idxOf (hE e0 he0).1, getD_idxOf (hE e0 he0).2]
      exact he0
    · intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      simp only [getD_idxOf (hS s hs)]; exact hs
    · intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      simp only [getD_idxOf (hT t ht)]; exact ht

/-- Relabelled names lie below the size of the dense universe. -/
theorem relE_range {U : List Nat} {E : List Edge} (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U) :
    ∀ e ∈ relE U E, e.1 < U.length ∧ e.2 < U.length := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact ⟨List.idxOf_lt_length_of_mem (hE e0 he0).1, List.idxOf_lt_length_of_mem (hE e0 he0).2⟩

/-- Flattening an edge list into its endpoints yields exactly two names per connection. -/
theorem length_flatMap_pair : ∀ E : List Edge, (E.flatMap (fun e => [e.1, e.2])).length = 2 * E.length
  | [] => rfl
  | e :: E => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_pair E]
    omega

/-- **The dense universe is bounded by the input size, whatever the labels.** -/
theorem usedL_length_le (E : List Edge) (S T : List Nat) :
    (usedL E S T).length ≤ 2 * E.length + S.length + T.length := by
  unfold usedL
  have h2 := (List.dedup_sublist (E.flatMap (fun e => [e.1, e.2]) ++ S ++ T)).length_le
  simp only [List.length_append, length_flatMap_pair] at h2
  exact h2

end Form
