import Cascade.Assembly.JoinTree

/-!
# Running intersection and connected sets of nodes

The check of running intersection at each node for its subtrees agrees with the usual definition of a join tree: for
every coordinate, the nodes whose schemas contain it are connected (`RelTree.runningIntersection_iff_connected`).
Hence coordinates that occur together pairwise all occur together at one node (`RelTree.exists_node_of_pairwise`).
-/

set_option autoImplicit false

namespace Cascade.JoinTree

/-- The node at `r` lies on the path in the tree between those at `p` and `q`: `r` begins `p` or `q`, and whatever
begins both begins `r`. -/
def OnPath (p q r : List ℕ) : Prop := (r <+: p ∨ r <+: q) ∧ ∀ c, c <+: p → c <+: q → c <+: r

variable {K V : Type}

/-- The tree has a node at `p`, and its schema contains `k`. -/
def RelTree.HasAt (T : RelTree K V) (k : K) (p : List ℕ) : Prop := ∃ U, T.sub p = some U ∧ k ∈ U.S

theorem RelTree.hasAt_nil {T : RelTree K V} {k : K} : T.HasAt k [] ↔ k ∈ T.S := by simp [HasAt, sub]

theorem RelTree.hasAt_cons {T : RelTree K V} {k : K} {i : ℕ} {p : List ℕ} :
    T.HasAt k (i :: p) ↔ ∃ U, T.kids.nth i = some U ∧ U.HasAt k p := by
  cases h : T.kids.nth i <;> simp [HasAt, sub, h]

theorem RelForest.mem_vars {k : K} : ∀ F : RelForest K V,
    k ∈ F.vars ↔ ∃ i U, F.nth i = some U ∧ ∃ p, U.HasAt k p
  | .nil => by simp [vars, nth]
  | .cons S R kids rest => by
    have h1 : (k ∈ S ∨ k ∈ kids.vars) ↔ ∃ p, (⟨S, R, kids⟩ : RelTree K V).HasAt k p := by
      rw [mem_vars kids]
      constructor
      · rintro (h | ⟨i, U, hU, p, hp⟩)
        · exact ⟨[], RelTree.hasAt_nil.2 h⟩
        · exact ⟨i :: p, RelTree.hasAt_cons.2 ⟨U, hU, hp⟩⟩
      · rintro ⟨_ | ⟨i, p⟩, h⟩
        · exact .inl (RelTree.hasAt_nil.1 h)
        · obtain ⟨U, hU, hp⟩ := RelTree.hasAt_cons.1 h
          exact .inr ⟨i, U, hU, p, hp⟩
    rw [vars, List.mem_append, List.mem_append, h1, mem_vars rest]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, _, rfl, h⟩
      · exact ⟨i + 1, h⟩
    · rintro ⟨_ | i, U, hU, h⟩
      · cases hU; exact .inl h
      · exact .inr ⟨i, U, hU, h⟩

variable [DecidableEq K]

theorem RelForest.rip_iff (P : List K) : ∀ F : RelForest K V, F.rip P = true ↔
    (∀ i U, F.nth i = some U → U.RunningIntersection ∧ ∀ k p, U.HasAt k p → k ∈ P → k ∈ U.S) ∧
      ∀ i j U W, i ≠ j → F.nth i = some U → F.nth j = some W → ∀ k p q, U.HasAt k p → W.HasAt k q → k ∈ P
  | .nil => by simp [rip, nth]
  | .cons S R kids rest => by
    have hv k : k ∈ S ++ kids.vars ↔ ∃ p, (⟨S, R, kids⟩ : RelTree K V).HasAt k p := by
      have := mem_vars (k := k) (.cons S R kids .nil)
      simp only [vars, List.append_nil] at this
      rw [this]
      constructor
      · rintro ⟨_ | i, U, hU, h⟩
        · cases hU; exact h
        · cases hU
      · exact fun h => ⟨0, _, rfl, h⟩
    simp only [rip, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, ← Bool.not_eq_true, hv, mem_vars rest, rip_iff P rest]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      have h2' {j W k p q} (hW : rest.nth j = some W) (hp : (⟨S, R, kids⟩ : RelTree K V).HasAt k p)
          (hq : W.HasAt k q) : k ∈ P := (h2 k ⟨p, hp⟩).resolve_left fun h => h ⟨j, W, hW, q, hq⟩
      refine ⟨fun | 0, U, hU => ?_ | i + 1, U, hU => h4 i U hU, fun i j U W hij hU hW k p q hp hq => ?_⟩
      · cases hU
        exact ⟨h3, fun k p hp hk => (h1 k ⟨p, hp⟩).resolve_left fun h => h hk⟩
      · obtain _ | i := i <;> obtain _ | j := j
        · exact absurd rfl hij
        · cases hU; exact h2' hW hp hq
        · cases hW; exact h2' hU hq hp
        · exact h5 i j U W (by omega) hU hW k p q hp hq
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨fun k ⟨p, hp⟩ => ?_, fun k ⟨p, hp⟩ => ?_⟩, (h1 0 _ rfl).1⟩, fun i => h1 (i + 1),
        fun i j U W hij => h2 (i + 1) (j + 1) U W (by omega)⟩
      · exact (em (k ∈ P)).elim (fun h => .inr ((h1 0 _ rfl).2 k p hp h)) .inl
      · refine or_iff_not_imp_left.2 fun h => ?_
        obtain ⟨j, W, hW, q, hq⟩ := not_not.1 h
        exact h2 0 (j + 1) _ W (by omega) rfl hW k p q hp hq

omit [DecidableEq K] in
theorem RelForest.sizeOf_nth : ∀ (F : RelForest K V) (i : ℕ) (U : RelTree K V), F.nth i = some U →
    sizeOf U < sizeOf F + 1
  | .nil, _, _, h => by simp [nth] at h
  | .cons S R kids rest, 0, U, h => by cases h; simp; omega
  | .cons S R kids rest, i + 1, U, h => by have := sizeOf_nth rest i U h; simp; omega

theorem onPath_cons {i : ℕ} {p q r : List ℕ} : OnPath (i :: p) (i :: q) (i :: r) ↔ OnPath p q r := by
  simp only [OnPath, List.cons_prefix_cons, true_and]
  refine and_congr_right fun _ => ⟨fun h c h1 h2 => ?_, fun h c h1 h2 => ?_⟩
  · simpa using h (i :: c) (by simpa) (by simpa)
  · obtain _ | ⟨j, c⟩ := c
    · exact List.nil_prefix
    · rw [List.cons_prefix_cons] at h1 h2 ⊢
      exact ⟨h1.1, h c h1.2 h2.2⟩

theorem RelTree.runningIntersection_iff_connected (T : RelTree K V) :
    T.RunningIntersection ↔ ∀ k p q r, T.HasAt k p → T.HasAt k q → OnPath p q r → T.HasAt k r := by
  have ih i U (h : T.kids.nth i = some U) := RelTree.runningIntersection_iff_connected U
  rw [RunningIntersection, RelForest.rip_iff]
  constructor
  · rintro ⟨h1, h2⟩ k p q r hp hq hr
    -- from the root into a child
    have down {i p r} (hk : k ∈ T.S) (hp : T.HasAt k (i :: p)) (hr : r <+: i :: p) : T.HasAt k r := by
      obtain _ | ⟨j, r⟩ := r
      · exact hasAt_nil.2 hk
      obtain ⟨rfl, hr'⟩ := List.cons_prefix_cons.1 hr
      obtain ⟨U, hU, hp⟩ := hasAt_cons.1 hp
      exact hasAt_cons.2 ⟨U, hU, (ih _ U hU).1 (h1 _ U hU).1 k [] p r (hasAt_nil.2 ((h1 _ U hU).2 k p hp hk)) hp
        ⟨.inr hr', fun c hc _ => (List.prefix_nil.1 hc) ▸ List.nil_prefix⟩⟩
    obtain _ | ⟨i, p⟩ := p <;> obtain _ | ⟨j, q⟩ := q
    · simpa [List.prefix_nil.1 (or_self_iff.1 hr.1)] using hp
    · exact hr.1.elim (fun h => (List.prefix_nil.1 h) ▸ hp) (down (hasAt_nil.1 hp) hq)
    · exact hr.1.elim (down (hasAt_nil.1 hq) hp) fun h => (List.prefix_nil.1 h) ▸ hq
    · obtain ⟨U, hU, hp'⟩ := hasAt_cons.1 hp
      obtain ⟨W, hW, hq'⟩ := hasAt_cons.1 hq
      by_cases hij : i = j
      · subst hij
        cases hU.symm.trans hW
        obtain ⟨s, rfl⟩ := hr.2 [i] (by simp) (by simp)
        exact hasAt_cons.2 ⟨U, hU, (ih i U hU).1 (h1 i U hU).1 k p q s hp' hq' (onPath_cons.1 hr)⟩
      · have hk := h2 i j U W hij hU hW k p q hp' hq'
        exact hr.1.elim (down hk hp) (down hk hq)
  · intro h
    have into {i U k p} (hU : T.kids.nth i = some U) : T.HasAt k (i :: p) ↔ U.HasAt k p := by
      simp [hasAt_cons, hU]
    refine ⟨fun i U hU => ⟨(ih i U hU).2 fun k p q r hp hq hr => ?_, fun k p hp hk => ?_⟩,
      fun i j U W hij hU hW k p q hp hq => ?_⟩
    · exact (into hU).1 (h k _ _ _ ((into hU).2 hp) ((into hU).2 hq) (onPath_cons.2 hr))
    · exact hasAt_nil.1 ((into hU).1 (h k _ _ [i] (hasAt_nil.2 hk) ((into hU).2 hp)
        ⟨.inr (by simp), fun c hc _ => (List.prefix_nil.1 hc) ▸ List.nil_prefix⟩))
    · refine hasAt_nil.1 (h k _ _ [] ((into hU).2 hp) ((into hW).2 hq) ⟨.inl List.nil_prefix, fun c h1 h2 => ?_⟩)
      obtain _ | ⟨l, c⟩ := c
      · exact List.nil_prefix
      · exact absurd ((List.cons_prefix_cons.1 h1).1.symm.trans (List.cons_prefix_cons.1 h2).1) hij
termination_by sizeOf T
decreasing_by
  have := RelForest.sizeOf_nth _ _ _ h
  cases T
  simp at this ⊢
  omega

theorem RelTree.exists_node_of_pairwise (T : RelTree K V) (hT : T.RunningIntersection) {C : Set K}
    (hC : ∀ a ∈ C, ∀ b ∈ C, ∃ p, T.HasAt a p ∧ T.HasAt b p) : ∃ p, ∀ a ∈ C, T.HasAt a p := by
  by_cases h : ∀ a ∈ C, a ∈ T.S
  · exact ⟨[], fun a ha => hasAt_nil.2 (h a ha)⟩
  push Not at h
  obtain ⟨c, hc, hcS⟩ := h
  obtain ⟨h1, h2⟩ := (RelForest.rip_iff T.S T.kids).1 hT
  -- a node with `c` is below one child of the root
  obtain ⟨_ | ⟨i, p₀⟩, hp₀, -⟩ := hC c hc c hc
  · exact absurd (hasAt_nil.1 hp₀) hcS
  obtain ⟨U, hU, hp₀⟩ := hasAt_cons.1 hp₀
  have only {a p} (ha : T.HasAt a p) (h : ∀ q, p = i :: q → ¬ U.HasAt a q) {q} (hq : U.HasAt a q) : a ∈ T.S := by
    obtain _ | ⟨j, p⟩ := p
    · exact hasAt_nil.1 ha
    obtain ⟨W, hW, hp⟩ := hasAt_cons.1 ha
    refine h2 i j U W (fun hij => ?_) hU hW a q p hq hp
    subst hij
    exact h p rfl (Option.some.inj (hU.symm.trans hW) ▸ hp)
  have below a (ha : a ∈ C) : ∃ q, U.HasAt a q := by
    obtain ⟨p, hcp, hap⟩ := hC c hc a ha
    by_contra h
    push Not at h
    refine hcS (only hcp (fun q hq _ => h q ?_) hp₀)
    subst hq
    obtain ⟨W, hW, hp⟩ := hasAt_cons.1 hap
    exact Option.some.inj (hU.symm.trans hW) ▸ hp
  obtain ⟨p, hp⟩ := RelTree.exists_node_of_pairwise U (h1 i U hU).1 (C := C) fun a ha b hb => by
    obtain ⟨p, hap, hbp⟩ := hC a ha b hb
    by_contra h
    push Not at h
    have into {x q} (hx : T.HasAt x p) (hq : p = i :: q) : U.HasAt x q := by
      subst hq
      obtain ⟨W, hW, hp⟩ := hasAt_cons.1 hx
      exact Option.some.inj (hU.symm.trans hW) ▸ hp
    obtain ⟨qa, hqa⟩ := below a ha
    obtain ⟨qb, hqb⟩ := below b hb
    exact h [] (hasAt_nil.2 ((h1 i U hU).2 a qa hqa (only hap (fun q hq _ => h q (into hap hq) (into hbp hq)) hqa)))
      (hasAt_nil.2 ((h1 i U hU).2 b qb hqb (only hbp (fun q hq _ => h q (into hap hq) (into hbp hq)) hqb)))
  exact ⟨i :: p, fun a ha => hasAt_cons.2 ⟨U, hU, hp a ha⟩⟩
termination_by sizeOf T
decreasing_by
  have := RelForest.sizeOf_nth _ _ _ hU
  cases T
  simp at this ⊢
  omega

end Cascade.JoinTree
