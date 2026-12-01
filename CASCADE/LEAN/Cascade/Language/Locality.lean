import Cascade.Language.Canonical

/-!
# Cascade.Language.Locality — small witnesses; odd cycles above one edge; the ray above the paths

**Small witnesses.**  A positive existential formula true in an interpretation stays true in the
restriction of the interpretation (`Interp.restrict`: domains and tuples cut down to a set of
elements, names kept) to the values of the assignment, the named elements and at most as many
further elements as the formula has existential quantifiers (`Formula.exCount`, `posEx_local`); for
sentences, `posEx_small_model`.  So a positive existential sentence with `k` existential quantifiers
that holds in a structure already holds in its part on the named elements and at most `k` further
elements.

**Odd cycles above one edge.**  Over one binary symbol and no names, take the family of the cycles of
odd length `2k + 3` (`OddCycle.cycle`) and the single edge `OddCycle.edge` (the two-element complete
graph), all finite visible tables.  The edge maps into every cycle, and every positive existential
sentence true in every cycle is true in the edge: the sentence holds in a part of a long enough cycle
that misses a vertex, and such a part is two-coloured by the distance from the missing vertex
(`OddCycle.sentence_of_forall`).  So the edge decides "everywhere" for every positive existential
sentence over the family (`OddCycle.forall_iff`).  Yet no odd cycle maps into the edge
(`OddCycle.no_hom`): the edge is not homomorphically equivalent to any member, and the "everywhere"
half of the converse of extremal decision fails for this infinite family over a finite vocabulary
(`OddCycle.not_bottoms`, `OddCycle.infinite_family_counterexample`).  By `bottoms_iff_posEx_of_least`
and `bottoms_iff_posEx_of_upset`, the family therefore has no least member and no positive
existential sentence defines its homomorphism upset (`OddCycle.no_least`,
`OddCycle.upset_not_definable`).

**The infinite ray above the finite paths.**  Dually, the candidate top must be a finite table.  Every
finite directed path maps into the infinite ray `0 → 1 → 2 → ⋯`, and a positive existential sentence
true in the ray holds in a finite path, its small model compressed by rank (`Ray.sentence_of_ray`);
so the ray decides "somewhere" for every positive existential sentence over the paths
(`Ray.exists_iff`), yet it maps into no path (`Ray.no_hom`, `Ray.not_tops`): the converse
`tops_iff_posEx` fails for a candidate that is not a table (`Ray.infinite_candidate_counterexample`).

**An infinite family where the "everywhere" half holds.**  The finite paths form an infinite family
(`Ray.path_injective`) whose least member is the one-vertex path, a visible supported table
(`Ray.point_le`).  So a visible table decides "everywhere" for every positive existential sentence
over the paths iff it is homomorphically equivalent to that least member (`Ray.bottoms_iff_posEx`,
from `bottoms_iff_posEx_of_least`): finiteness of the family is not what the half needs.
-/

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Small witnesses -/

/-- The number of existential quantifiers of a formula. -/
def Formula.exCount : Formula σ → ℕ
  | .tt | .ff | .rel _ _ | .eq _ _ => 0
  | .not φ => Formula.exCount φ
  | .and φ ψ | .or φ ψ => Formula.exCount φ + Formula.exCount ψ
  | .ex _ _ φ => Formula.exCount φ + 1
  | .all _ _ φ => Formula.exCount φ

/-- **The restriction** of an interpretation to the elements satisfying `P`: domains and tuples
within `P`, names unchanged. -/
def Interp.restrict (I : Interp σ E) (P : E → Prop) : Interp σ E where
  dom s := {e | e ∈ I.dom s ∧ P e}
  const := I.const
  holds r es := I.holds r es ∧ ∀ e ∈ es, P e

/-- A restriction maps into a restriction to a larger set by the identity. -/
def Interp.restrictHom (I : Interp σ E) {P Q : E → Prop} (h : ∀ e, P e → Q e) :
    Hom (I.restrict P) (I.restrict Q) where
  toFun e := e
  dom _ _ he := ⟨he.1, h _ he.2⟩
  const _ _ hc := hc
  holds _ es he := by
    rw [List.map_id']
    exact ⟨he.1, fun e h' => h e (he.2 e h')⟩

theorem mapAssign_id (ρ : Assign E) : mapAssign (fun e : E => e) ρ = ρ := by
  funext x; simp [mapAssign]

theorem sat_restrict_mono {I : Interp σ E} {P Q : E → Prop} (h : ∀ e, P e → Q e) {φ : Formula σ}
    (hφ : φ.PosEx) {ρ : Assign E} (hs : sat (I.restrict P) ρ φ) : sat (I.restrict Q) ρ φ := by
  have := (I.restrictHom h).sat_of_posEx φ ρ hφ hs
  rwa [show mapAssign (I.restrictHom h).toFun ρ = ρ from mapAssign_id ρ] at this

/-- The element a term evaluates to is a value of the assignment or named. -/
theorem eval_values {I : Interp σ E} {ρ : Assign E} :
    ∀ {t : Term} {e : E}, t.eval I ρ = some e → (∃ x, ρ x = some e) ∨ ∃ c, I.const c = some e
  | .var x, _, h => Or.inl ⟨x, h⟩
  | .const c, _, h => Or.inr ⟨c, h⟩

/-- The elements a list of terms evaluates to are values of the assignment or named. -/
theorem evalList_values {I : Interp σ E} {ρ : Assign E} {ts : List Term} {es : List E}
    (h : Term.evalList I ρ ts = some es) : ∀ e ∈ es, (∃ x, ρ x = some e) ∨ ∃ c, I.const c = some e := by
  rw [evalList_eq_some_iff] at h
  induction h with
  | nil => intro e he; cases he
  | cons h1 _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact eval_values h1
    · exact ih e he

/-- The elements a witness set, an assignment and the names provide. -/
def Interp.witnessed (I : Interp σ E) (W : List E) (ρ : Assign E) (e : E) : Prop :=
  e ∈ W ∨ (∃ x, ρ x = some e) ∨ ∃ c, I.const c = some e

/-- **Small witnesses.**  A positive existential formula true in `I` under `ρ` is true in the
restriction of `I` to the values of `ρ`, the named elements and at most `exCount φ` further
elements. -/
theorem posEx_local {I : Interp σ E} : ∀ (φ : Formula σ) (ρ : Assign E), φ.PosEx → sat I ρ φ →
    ∃ W : List E, W.length ≤ φ.exCount ∧ sat (I.restrict (I.witnessed W ρ)) ρ φ
  | .tt, _, _, _ => ⟨[], Nat.zero_le _, trivial⟩
  | .ff, _, _, hs => hs.elim
  | .and φ ψ, ρ, ⟨p1, p2⟩, ⟨s1, s2⟩ => by
    obtain ⟨W1, h1, t1⟩ := posEx_local φ ρ p1 s1
    obtain ⟨W2, h2, t2⟩ := posEx_local ψ ρ p2 s2
    refine ⟨W1 ++ W2, by simp only [List.length_append, Formula.exCount]; omega,
      sat_restrict_mono ?_ p1 t1, sat_restrict_mono ?_ p2 t2⟩
    · rintro e (h | h)
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr h
    · rintro e (h | h)
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
  | .or φ ψ, ρ, ⟨p1, p2⟩, hs => by
    rcases hs with s1 | s2
    · obtain ⟨W, h, t⟩ := posEx_local φ ρ p1 s1
      exact ⟨W, by simp only [Formula.exCount]; omega, Or.inl t⟩
    · obtain ⟨W, h, t⟩ := posEx_local ψ ρ p2 s2
      exact ⟨W, by simp only [Formula.exCount]; omega, Or.inr t⟩
  | .rel r ts, ρ, _, ⟨es, hes, hr⟩ => by
    refine ⟨[], Nat.zero_le _, es, ?_, hr, fun e he => Or.inr (evalList_values hes e he)⟩
    rw [evalList_congr (show (I.restrict (I.witnessed [] ρ)).const = I.const from rfl)]
    exact hes
  | .eq t u, ρ, _, ⟨e, ht, hu⟩ => by
    refine ⟨[], Nat.zero_le _, e, ?_, ?_⟩
    · rw [eval_congr (show (I.restrict (I.witnessed [] ρ)).const = I.const from rfl)]; exact ht
    · rw [eval_congr (show (I.restrict (I.witnessed [] ρ)).const = I.const from rfl)]; exact hu
  | .ex x s φ, ρ, p, ⟨e, he, hs⟩ => by
    obtain ⟨W, h, t⟩ := posEx_local φ _ p hs
    refine ⟨e :: W, by simp only [List.length_cons, Formula.exCount]; omega, e,
      ⟨he, Or.inl (List.mem_cons_self ..)⟩, sat_restrict_mono (φ := φ) ?_ p t⟩
    rintro y (hy | ⟨x', hx'⟩ | hc)
    · exact Or.inl (List.mem_cons_of_mem _ hy)
    · by_cases hxx : x' = x
      · subst hxx
        simp only [Function.update_self, Option.some.injEq] at hx'
        exact Or.inl (hx' ▸ List.mem_cons_self ..)
      · rw [Function.update_of_ne hxx] at hx'
        exact Or.inr (Or.inl ⟨x', hx'⟩)
    · exact Or.inr (Or.inr hc)
  | .not _, _, p, _ => p.elim
  | .all _ _ _, _, p, _ => p.elim

/-- **Small models of positive existential sentences**: a positive existential sentence true in `I`
is true in the restriction of `I` to the named elements and at most `exCount φ` further elements. -/
theorem posEx_small_model {I : Interp σ E} {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat I Assign.empty φ) :
    ∃ W : List E, W.length ≤ φ.exCount ∧
      sat (I.restrict fun e => e ∈ W ∨ ∃ c, I.const c = some e) Assign.empty φ := by
  obtain ⟨W, h, t⟩ := posEx_local φ _ hφ hs
  refine ⟨W, h, sat_restrict_mono ?_ hφ t⟩
  rintro e (he | ⟨x, hx⟩ | hc)
  · exact Or.inl he
  · simp [Assign.empty] at hx
  · exact Or.inr hc

/-! ## Odd cycles above one edge -/

namespace OddCycle

/-- One sort and one binary symbol. -/
def sig : Signature := ⟨Unit, Unit, fun _ => [(), ()]⟩

/-- The connections of the cycle on `0, …, 2k+2`, in both directions. -/
def edges (k : ℕ) : List (List ℕ) :=
  (List.range (2 * k + 2)).flatMap (fun i => [[i, i + 1], [i + 1, i]]) ++
    [[2 * k + 2, 0], [0, 2 * k + 2]]

/-- **The cycle of odd length `2k + 3`.** -/
def cycle (k : ℕ) : Table sig := ⟨fun _ => List.range (2 * k + 3), fun _ => none, fun _ => edges k⟩

/-- **One edge**, in both directions: the two-element complete graph. -/
def edge : Table sig := ⟨fun _ => [0, 1], fun _ => none, fun _ => [[0, 1], [1, 0]]⟩

/-- The infinite family of the odd cycles. -/
def family : Set (Interp sig ℕ) := {I | ∃ k, I = (cycle k).toInterp}

theorem mem_edges {k : ℕ} {es : List ℕ} :
    es ∈ edges k ↔ (∃ i < 2 * k + 2, es = [i, i + 1] ∨ es = [i + 1, i]) ∨
      es = [2 * k + 2, 0] ∨ es = [0, 2 * k + 2] := by
  simp only [edges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]

theorem cycle_visible (k : ℕ) : (cycle k).toInterp.Visible := by
  intro _ es hes e he
  refine Or.inl ⟨(), ?_⟩
  show e ∈ List.range (2 * k + 3)
  rw [List.mem_range]
  rcases mem_edges.1 hes with ⟨i, hi, rfl | rfl⟩ | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;> omega

/-- A support of the cycle. -/
def cycleSupport (k : ℕ) : (cycle k).Support where
  sorts := [()]
  rels := [()]
  names := []
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover _ _ _ := List.mem_singleton.2 rfl
  names_cover _ _ h := by simp [cycle] at h

theorem edge_visible : edge.toInterp.Visible := by
  intro _ es hes e he
  refine Or.inl ⟨(), ?_⟩
  show e ∈ [0, 1]
  have hes' : es = [0, 1] ∨ es = [1, 0] := by simpa [Table.toInterp, edge] using hes
  have : e = 0 ∨ e = 1 := by rcases hes' with rfl | rfl <;> simp at he <;> omega
  rcases this with rfl | rfl <;> simp

/-- A support of the edge. -/
def edgeSupport : edge.Support where
  sorts := [()]
  rels := [()]
  names := []
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover _ _ _ := List.mem_singleton.2 rfl
  names_cover _ _ h := by simp [edge] at h

/-- The identity maps the edge into every odd cycle. -/
def edgeHom (k : ℕ) : Hom edge.toInterp (cycle k).toInterp where
  toFun e := e
  dom _ e he := by
    show e ∈ List.range (2 * k + 3)
    have : e = 0 ∨ e = 1 := by simpa [Table.toInterp, edge] using he
    rw [List.mem_range]; omega
  const _ _ h := by simp [Table.toInterp, edge] at h
  holds _ es he := by
    rw [List.map_id']
    have hes : es = [0, 1] ∨ es = [1, 0] := by simpa [Table.toInterp, edge] using he
    show es ∈ edges k
    rw [mem_edges]
    rcases hes with rfl | rfl
    · exact Or.inl ⟨0, by omega, Or.inl rfl⟩
    · exact Or.inl ⟨0, by omega, Or.inr rfl⟩

theorem edge_le : ∀ I ∈ family, HomLE edge.toInterp I := by
  rintro _ ⟨k, rfl⟩; exact ⟨edgeHom k⟩

/-- **No odd cycle maps into the edge** (an odd cycle has no proper two-colouring). -/
theorem no_hom (k : ℕ) : ¬ Nonempty (Hom (cycle k).toInterp edge.toInterp) := by
  rintro ⟨f⟩
  have hdom : ∀ i, i < 2 * k + 3 → f.toFun i = 0 ∨ f.toFun i = 1 := by
    intro i hi
    have := f.dom () i (show i ∈ List.range (2 * k + 3) from List.mem_range.2 hi)
    simpa [Table.toInterp, edge] using this
  have hedge : ∀ a b, [a, b] ∈ edges k → f.toFun a ≠ f.toFun b := by
    intro a b hab
    have := f.holds () [a, b] hab
    simp only [Table.toInterp, edge, List.map_cons, List.map_nil, List.mem_cons, List.cons.injEq,
      List.not_mem_nil, and_true, or_false] at this
    omega
  have hpar : ∀ i, i ≤ 2 * k + 2 → f.toFun i = (f.toFun 0 + i) % 2 := by
    intro i hi
    induction i with
    | zero => rcases hdom 0 (by omega) with h | h <;> omega
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hedge i (i + 1) (mem_edges.2 (Or.inl ⟨i, by omega, Or.inl rfl⟩))
      have h3 := hdom (i + 1) (by omega)
      have h4 := hdom i (by omega)
      omega
  have h1 := hpar (2 * k + 2) le_rfl
  have h2 := hedge (2 * k + 2) 0 (mem_edges.2 (Or.inr (Or.inl rfl)))
  have h3 := hdom 0 (by omega)
  omega

/-- The two-colouring of the cycle without the vertex `v`, by parity of the distance from `v`
along the cycle. -/
def color (k v e : ℕ) : ℕ := if v < e then (e - v - 1) % 2 else (e + (2 * k + 3) - v - 1) % 2

theorem color_lt (k v e : ℕ) : color k v e < 2 := by unfold color; split <;> omega

theorem color_ne {k v a b : ℕ} (hv : v < 2 * k + 3) (hab : [a, b] ∈ edges k) (ha : a ≠ v)
    (hb : b ≠ v) : color k v a ≠ color k v b := by
  rcases mem_edges.1 hab with ⟨i, hi, h | h⟩ | h | h <;>
    simp only [List.cons.injEq, and_true] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    unfold color <;> split_ifs <;> omega

/-- **A positive existential sentence true in every odd cycle is true in the edge.** -/
theorem sentence_of_forall (φ : Formula sig) (hφ : φ.PosEx) (h : ∀ I ∈ family, sat I Assign.empty φ) :
    sat edge.toInterp Assign.empty φ := by
  let k := φ.exCount
  obtain ⟨W, hW, hs⟩ := posEx_small_model hφ (h _ ⟨k, rfl⟩)
  obtain ⟨v, hv, hvW⟩ : ∃ v, v < 2 * k + 3 ∧ v ∉ W := by
    refine Classical.byContradiction fun hno => ?_
    have hsub : List.range (2 * k + 3) ⊆ W := fun v hv =>
      Classical.byContradiction fun hvW => hno ⟨v, List.mem_range.1 hv, hvW⟩
    have := List.nodup_range.length_le_of_subset hsub
    simp only [List.length_range] at this
    omega
  have hnamed : ∀ e, (e ∈ W ∨ ∃ c, (cycle k).toInterp.const c = some e) → e ≠ v := by
    rintro e (he | ⟨c, hc⟩) rfl
    · exact hvW he
    · simp [Table.toInterp, cycle] at hc
  let g : Hom ((cycle k).toInterp.restrict fun e => e ∈ W ∨ ∃ c, (cycle k).toInterp.const c = some e)
      edge.toInterp :=
    { toFun := color k v
      dom := fun _ e _ => by
        show color k v e ∈ [0, 1]
        have := color_lt k v e
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      const := fun _ _ hc => by simp [Interp.restrict, Table.toInterp, cycle] at hc
      holds := fun _ es ⟨hes, hP⟩ => by
        have hes' : es ∈ edges k := hes
        obtain ⟨a, b, rfl⟩ : ∃ a b, es = [a, b] := by
          rcases mem_edges.1 hes' with ⟨i, _, h | h⟩ | h | h <;> exact ⟨_, _, h⟩
        have hne := color_ne hv hes' (hnamed a (hP a (List.mem_cons_self ..)))
          (hnamed b (hP b (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have h1 := color_lt k v a
        have h2 := color_lt k v b
        show [color k v a, color k v b] ∈ [[0, 1], [1, 0]]
        simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false]
        omega }
  exact g.sentence_of_posEx hφ hs

/-- **The edge decides "everywhere" for every positive existential sentence over the odd cycles** … -/
theorem forall_iff (φ : Formula sig) (hφ : φ.PosEx) :
    (∀ I ∈ family, sat I Assign.empty φ) ↔ sat edge.toInterp Assign.empty φ :=
  ⟨sentence_of_forall φ hφ, fun h I hI => (edge_le I hI).some.sentence_of_posEx hφ h⟩

/-- … **yet it is not homomorphically equivalent to any member.** -/
theorem not_bottoms : ¬ Cascade.Bracket.Bottoms HomLE family edge.toInterp := by
  rintro ⟨-, _, ⟨k, rfl⟩, h⟩
  exact no_hom k h

/-- **The "everywhere" half of the converse fails for this infinite family, over one binary symbol
and no names**: the odd cycles are visible supported tables, the edge is a visible table that decides
"everywhere" for every positive existential sentence over them, and the edge does not bottom the
family in the homomorphism preorder. -/
theorem infinite_family_counterexample :
    (∀ I ∈ family, ∃ U : Table sig, U.Supported ∧ U.toInterp.Visible ∧ I = U.toInterp) ∧
      edge.toInterp.Visible ∧
      (∀ φ : Formula sig, φ.PosEx →
        ((∀ I ∈ family, sat I Assign.empty φ) ↔ sat edge.toInterp Assign.empty φ)) ∧
      ¬ Cascade.Bracket.Bottoms HomLE family edge.toInterp :=
  ⟨fun _ ⟨k, hk⟩ => ⟨cycle k, ⟨cycleSupport k⟩, cycle_visible k, hk⟩, edge_visible, forall_iff,
    not_bottoms⟩

/-- **The odd cycles have no least member**: a least cycle would make the edge bottom the family
(`bottoms_iff_posEx_of_least`). -/
theorem no_least : ¬ ∃ I ∈ family, ∀ J ∈ family, HomLE I J := by
  rintro ⟨_, ⟨k, rfl⟩, h⟩
  exact not_bottoms ((bottoms_iff_posEx_of_least (Γ := family) (cycleSupport k) (cycle_visible k)
    ⟨k, rfl⟩ h edgeSupport edge_visible).1 forall_iff)

/-- **No positive existential sentence defines the homomorphism upset of the odd cycles**: it would
make the edge bottom the family (`bottoms_iff_posEx_of_upset`). -/
theorem upset_not_definable :
    ¬ ∃ ψ : Formula sig, ψ.PosEx ∧
      ∀ J : Interp sig ℕ, sat J Assign.empty ψ ↔ ∃ I ∈ family, HomLE I J := by
  rintro ⟨ψ, hψ, hdef⟩
  exact not_bottoms ((bottoms_iff_posEx_of_upset hψ hdef edgeSupport edge_visible).1 forall_iff)

end OddCycle


/-! ## The infinite ray above the finite paths -/

namespace Ray

/-- One sort and one binary symbol. -/
def sig : Signature := ⟨Unit, Unit, fun _ => [(), ()]⟩

/-- **The directed path** `0 → 1 → ⋯ → n`. -/
def path (n : ℕ) : Table sig :=
  ⟨fun _ => List.range (n + 1), fun _ => none, fun _ => (List.range n).map fun i => [i, i + 1]⟩

/-- **The infinite ray** `0 → 1 → 2 → ⋯`: an interpretation with an infinite domain, not a table. -/
def ray : Interp sig ℕ := ⟨fun _ => Set.univ, fun _ => none, fun _ es => ∃ i, es = [i, i + 1]⟩

/-- The infinite family of the finite paths. -/
def family : Set (Interp sig ℕ) := {I | ∃ n, I = (path n).toInterp}

theorem mem_path_holds {n : ℕ} {es : List ℕ} :
    es ∈ (path n).holds () ↔ ∃ i < n, es = [i, i + 1] := by
  simp only [path, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

theorem path_visible (n : ℕ) : (path n).toInterp.Visible := by
  intro r es hes e he
  have hes' : es ∈ (path n).holds () := hes
  obtain ⟨i, hi, rfl⟩ := mem_path_holds.1 hes'
  refine Or.inl ⟨(), ?_⟩
  show e ∈ List.range (n + 1)
  rw [List.mem_range]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  omega

/-- A support of the path. -/
def pathSupport (n : ℕ) : (path n).Support where
  sorts := [()]
  rels := [()]
  names := []
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover _ _ _ := List.mem_singleton.2 rfl
  names_cover _ _ h := by simp [path] at h

/-- Every finite path maps into the ray by the identity. -/
def pathHom (n : ℕ) : Hom (path n).toInterp ray where
  toFun e := e
  dom _ _ _ := trivial
  const _ _ h := by simp [Table.toInterp, path] at h
  holds _ es he := by
    rw [List.map_id']
    obtain ⟨i, -, rfl⟩ := mem_path_holds.1 he
    exact ⟨i, rfl⟩

theorem path_le : ∀ I ∈ family, HomLE I ray := by
  rintro _ ⟨n, rfl⟩; exact ⟨pathHom n⟩

/-- **The ray maps into no finite path.** -/
theorem no_hom (n : ℕ) : ¬ Nonempty (Hom ray (path n).toInterp) := by
  rintro ⟨f⟩
  have hstep : ∀ i, f.toFun (i + 1) = f.toFun i + 1 := by
    intro i
    have h := f.holds () [i, i + 1] ⟨i, rfl⟩
    obtain ⟨j, -, hj⟩ := mem_path_holds.1 h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hj
    omega
  have hval : ∀ i, f.toFun i = f.toFun 0 + i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hstep, ih]; omega
  have hd := f.dom () (n + 1) trivial
  have : f.toFun (n + 1) < n + 1 := List.mem_range.1 hd
  rw [hval] at this
  omega

theorem filter_lt_succ (i : ℕ) : ∀ L : List ℕ,
    (L.filter fun x => decide (x < i + 1)).length = (L.filter fun x => decide (x < i)).length + L.count i
  | [] => rfl
  | x :: L => by
    have ih := filter_lt_succ i L
    simp only [List.filter_cons, List.count_cons, beq_iff_eq]
    by_cases h1 : x < i
    · have h2 : x < i + 1 := by omega
      have h3 : x ≠ i := by omega
      simp [h1, h2, h3, ih]; omega
    · by_cases h3 : x = i
      · subst h3; simp [ih]; omega
      · have h2 : ¬ x < i + 1 := by omega
        simp [h1, h2, h3, ih]

theorem filter_lt_count_le (i : ℕ) : ∀ L : List ℕ,
    (L.filter fun x => decide (x < i)).length + L.count i ≤ L.length
  | [] => le_rfl
  | x :: L => by
    have ih := filter_lt_count_le i L
    simp only [List.filter_cons, List.count_cons, beq_iff_eq, List.length_cons]
    by_cases h1 : x < i
    · have h3 : x ≠ i := by omega
      simp [h1, h3]; omega
    · by_cases h3 : x = i
      · subst h3; simp; omega
      · simp [h1, h3]; omega

/-- The rank of a position among the distinct members of `W`: the number of them below it. -/
def rank (W : List ℕ) (i : ℕ) : ℕ := (W.dedup.filter fun x => decide (x < i)).length

theorem rank_succ {W : List ℕ} {i : ℕ} (hi : i ∈ W) : rank W (i + 1) = rank W i + 1 := by
  unfold rank
  rw [filter_lt_succ, List.count_eq_one_of_mem (List.nodup_dedup W) (List.mem_dedup.2 hi)]

theorem rank_lt {W : List ℕ} {i : ℕ} (hi : i ∈ W) : rank W i < W.length := by
  unfold rank
  have h1 := filter_lt_count_le i W.dedup
  have h2 := List.count_eq_one_of_mem (List.nodup_dedup W) (List.mem_dedup.2 hi)
  have h3 := (List.dedup_sublist W).length_le
  omega

/-- **A positive existential sentence true in the ray is true in a finite path**: its small model
on at most `k` positions is compressed into the path of length `k` by rank. -/
theorem sentence_of_ray (φ : Formula sig) (hφ : φ.PosEx) (h : sat ray Assign.empty φ) :
    sat (path φ.exCount).toInterp Assign.empty φ := by
  obtain ⟨W, hW, hs⟩ := posEx_small_model hφ h
  have hP : ∀ e, (e ∈ W ∨ ∃ c, ray.const c = some e) → e ∈ W := by
    rintro e (he | ⟨c, hc⟩)
    · exact he
    · simp [ray] at hc
  let g : Hom (ray.restrict fun e => e ∈ W ∨ ∃ c, ray.const c = some e) (path φ.exCount).toInterp :=
    { toFun := rank W
      dom := fun _ e he => by
        show rank W e ∈ List.range (φ.exCount + 1)
        have := rank_lt (hP e he.2)
        rw [List.mem_range]; omega
      const := fun _ _ hc => by simp [Interp.restrict, ray] at hc
      holds := fun _ es ⟨⟨i, hi⟩, hes⟩ => by
        subst hi
        have h1 := hP _ (hes i (List.mem_cons_self ..))
        have h2 := hP _ (hes (i + 1) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        show [rank W i, rank W (i + 1)] ∈ (path φ.exCount).holds ()
        rw [mem_path_holds, rank_succ h1]
        have := rank_lt h2
        rw [rank_succ h1] at this
        exact ⟨rank W i, by omega, rfl⟩ }
  exact g.sentence_of_posEx hφ hs

/-- **The ray decides "somewhere" for every positive existential sentence over the finite paths** … -/
theorem exists_iff (φ : Formula sig) (hφ : φ.PosEx) :
    (∃ I ∈ family, sat I Assign.empty φ) ↔ sat ray Assign.empty φ :=
  ⟨fun ⟨I, hI, hs⟩ => (path_le I hI).some.sentence_of_posEx hφ hs,
   fun h => ⟨_, ⟨φ.exCount, rfl⟩, sentence_of_ray φ hφ h⟩⟩

/-- … **yet it is not homomorphically equivalent to any member.** -/
theorem not_tops : ¬ Cascade.Bracket.Tops HomLE family ray := by
  rintro ⟨-, _, ⟨n, rfl⟩, h⟩
  exact no_hom n h

/-- **The candidate of `tops_iff_posEx` must be a finite table**: over the finite paths (visible
supported tables), the infinite ray decides "somewhere" for every positive existential sentence and
every path maps into it, but it maps into no path. -/
theorem infinite_candidate_counterexample :
    (∀ I ∈ family, ∃ U : Table sig, U.Supported ∧ U.toInterp.Visible ∧ I = U.toInterp) ∧
      (∀ φ : Formula sig, φ.PosEx →
        ((∃ I ∈ family, sat I Assign.empty φ) ↔ sat ray Assign.empty φ)) ∧
      (∀ I ∈ family, HomLE I ray) ∧ ¬ Cascade.Bracket.Tops HomLE family ray :=
  ⟨fun _ ⟨n, hn⟩ => ⟨path n, ⟨pathSupport n⟩, path_visible n, hn⟩, exists_iff, path_le, not_tops⟩

/-! ### The paths have a least member -/

/-- The one-vertex path maps into every path by the identity. -/
def pointHom (n : ℕ) : Hom (path 0).toInterp (path n).toInterp where
  toFun e := e
  dom _ e he := by
    have : e ∈ List.range 1 := he
    show e ∈ List.range (n + 1)
    simp only [List.mem_range] at this ⊢; omega
  const _ _ h := by simp [Table.toInterp, path] at h
  holds _ es he := by
    have : es ∈ (path 0).holds () := he
    rw [mem_path_holds] at this
    obtain ⟨i, hi, -⟩ := this; omega

/-- The one-vertex path is a least member of the paths. -/
theorem point_le : ∀ I ∈ family, HomLE (path 0).toInterp I := by
  rintro _ ⟨n, rfl⟩; exact ⟨pointHom n⟩

/-- The paths are pairwise distinct: the family is infinite. -/
theorem path_injective : Function.Injective fun n => (path n).toInterp := by
  have key : ∀ a b, (path a).toInterp = (path b).toInterp → a ≤ b := by
    intro a b h
    have ha : a ∈ (path a).toInterp.dom () := by
      show a ∈ List.range (a + 1); simp
    rw [h] at ha
    have hb : a ∈ List.range (b + 1) := ha
    simp only [List.mem_range] at hb; omega
  exact fun n m h => le_antisymm (key n m h) (key m n h.symm)

/-- **The "everywhere" half of the converse holds over the infinite family of paths**: a visible
table decides "everywhere" for every positive existential sentence over the paths iff it bottoms
the family, since the one-vertex path is a least member (`bottoms_iff_posEx_of_least`). -/
theorem bottoms_iff_posEx {B : Table sig} (S : B.Support) (hB : B.toInterp.Visible) :
    (∀ φ : Formula sig, φ.PosEx →
        ((∀ I ∈ family, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Bottoms HomLE family B.toInterp :=
  bottoms_iff_posEx_of_least (Γ := family) (pathSupport 0) (path_visible 0) ⟨0, rfl⟩ point_le S hB

end Ray

end Cascade.Language
