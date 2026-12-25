import CascadeMemory.Withdrawal.Records.BooleanCorrections

/-!
# The operations on two states with exponentially many correction tables

On two states, with every step open to correction, the tables multiply exponentially, so that a record needs memory
linear in the length, exactly when `id` and `not` are both available (`twoLoops_bool_iff`).  Then there are at least
`2 ^ (n - 1)` at every length `n ≥ 1`: `ncard_tables_flags` counts them for `id` and `not` alone, and
`ncard_tables_bool` with constants as well, at `n ≥ 2`.  Otherwise there are at most `4 * n + 1` at length `n`
(`ncard_tables_bool_le`).  Their number is bounded exactly when there is at most one operation, or all are constant, or
all fix the start state (`tables_bool_bounded_iff`).  On three states two operations whose composites contain no group
but the trivial one can need linear memory (`aperiodic_twoLoops`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

theorem ncard_tables_flags (n : ℕ) (q : Bool) :
    (Set.range (table (n := n) q)).ncard = if Even n then 2 ^ n else 2 ^ (n - 1) := by
  rw [← Nat.card_coe_set_eq]
  split_ifs with hn
  · rw [Nat.card_range_of_injective ((table_injective_iff_even q).2 hn)]; simp
  obtain _ | m := n
  · simp at hn
  have e : Set.range (table (n := m + 1) q) = Set.range fun t : Fin m → Bool => table q (Fin.cons false t) := by
    refine Set.Subset.antisymm ?_ (Set.range_subset_iff.2 fun t => ⟨_, rfl⟩)
    rintro _ ⟨h, rfl⟩
    cases h0 : h 0
    · exact ⟨Fin.tail h, by simp only [← h0, Fin.cons_self_tail]⟩
    · refine ⟨Fin.tail fun i => !h i, ?_⟩
      have : (Fin.cons false (Fin.tail fun i => !h i) : Fin (m + 1) → Bool) = fun i => !h i := by
        conv_rhs => rw [← Fin.cons_self_tail fun i => !h i]
        simp [h0]
      funext k b
      simp only [this]
      rw [table_eq, table_eq, final_compl]
      simp [Nat.not_even_iff_odd.1 hn]
  rw [e, Nat.card_range_of_injective fun t t' h => ?_]
  · simp
  · obtain h | h := table_eq_table q h
    · exact (Fin.cons_injective2 h).2
    · simpa using congrFun h 0

private theorem cases_bool (f : Bool → Bool) : f = id ∨ f = not ∨ ∃ a, f = Function.const _ a := by
  revert f; decide

private theorem ncard_le_one {α : Type} {s : Set α} (h : s.Subsingleton) : s.ncard ≤ 1 := by
  obtain rfl | ⟨_, rfl⟩ := h.eq_empty_or_singleton <;> simp

private theorem ne_of_run_ne {h : List (Bool → Bool)} (hr : run h false ≠ run h true) : ∀ f ∈ h, f false ≠ f true := by
  induction h with
  | nil => simp
  | cons f h ih =>
    have hf : f false ≠ f true := fun e => hr (congrArg (run h) e)
    have hh : run h false ≠ run h true := fun e => hr <| by
      have key : ∀ x y, run h x = run h y := by rintro (_ | _) (_ | _) <;> simp [e]
      exact key _ _
    simpa using ⟨hf, ih hh⟩

variable {ops : Set (Bool → Bool)} {q : Bool}

theorem twoLoops_bool_iff : (∃ x u v z, TwoLoops ops id q x u v z) ↔ id ∈ ops ∧ not ∈ ops := by
  constructor
  · rintro ⟨x, u, v, z, ho, hl, hu, hv, hu', hv', hne⟩
    by_contra hn
    rw [run_append] at hu hv
    simp only [List.append_assoc, correctionTable_append, hu, hv, hu', hv'] at hne
    by_cases hz : run z false = run z true
    · have : id ∘ run z = fun _ => run z true := by funext b; cases b <;> simp [hz]
      exact hne (by rw [this]; simp only [correctionTable, hl])
    · have inj {w} (hw : run (w ++ z) = run z) : run w false ≠ run w true := fun e => hz <| by
        rw [← hw, run_append, run_append, e]
      refine hne (congrArg (fun w => _ ++ (correctionTable _ _ _ w ++ _))
        (List.ext_getElem hl fun i h h' => ?_))
      have hf := List.getElem_mem h
      have hf' := List.getElem_mem h'
      have o := ho u[i] (by simp [hf])
      have o' := ho v[i] (by simp [hf'])
      have n := ne_of_run_ne (inj hu') _ hf
      have n' := ne_of_run_ne (inj hv') _ hf'
      obtain e | e | ⟨a, e⟩ := cases_bool u[i] <;> obtain e' | e' | ⟨a', e'⟩ := cases_bool v[i] <;>
        rw [e] at o n <;> rw [e'] at o' n' <;>
        first | exact e.trans e'.symm | exact absurd rfl n | exact absurd rfl n' | exact (hn ⟨‹_›, ‹_›⟩).elim
  · rintro ⟨h, h'⟩
    refine ⟨[], [id, id], [not, not], [], by simp [h, h'], rfl, rfl, by simp [run], rfl,
      by funext b; simp [run], fun e => ?_⟩
    have := congrFun (List.cons.inj e).1 ⟨id, h⟩
    simp [run] at this

private theorem last_const {p : Bool → Bool} (hp : ∀ f ∈ ops, f = p ∨ ∃ a, f = Function.const _ a)
    (h : List (Bool → Bool)) (ho : ∀ f ∈ h, f ∈ ops) :
    h = List.replicate h.length p ∨ ∃ l a m, h = l ++ Function.const _ a :: List.replicate m p := by
  induction h with
  | nil => exact .inl rfl
  | cons f h ih =>
    rw [List.forall_mem_cons] at ho
    obtain e | ⟨l, a, m, e⟩ := ih ho.2
    · obtain rfl | ⟨a, rfl⟩ := hp f ho.1
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← e])
      · exact .inr ⟨[], a, h.length, by rw [← e]; rfl⟩
    · exact .inr ⟨f :: l, a, m, by rw [e]; rfl⟩

theorem ncard_tables_bool_le (hn : ¬ (id ∈ ops ∧ not ∈ ops)) (n : ℕ) :
    (correctionTable ops id q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ 4 * n + 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ f ∈ ops, f = p ∨ ∃ a, f = Function.const _ a := by
    by_cases h : id ∈ ops
    · refine ⟨id, fun f hf => ?_⟩
      obtain rfl | rfl | h' := cases_bool f
      exacts [.inl rfl, (hn ⟨h, hf⟩).elim, .inr h']
    · refine ⟨not, fun f hf => ?_⟩
      obtain rfl | rfl | h' := cases_bool f
      exacts [(h hf).elim, .inl rfl, .inr h']
  let G : Option (Fin n × Bool × Bool) → List (ops → Bool)
    | none => correctionTable ops id q (List.replicate n p)
    | some (j, s, a) => List.replicate j (fun _ => run (List.replicate (n - 1 - j) p) a) ++
        correctionTable ops id s (Function.const _ a :: List.replicate (n - 1 - j) p)
  have hG : correctionTable ops id q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops} ⊆ Set.range G := by
    rintro _ ⟨h, ⟨rfl, ho⟩, rfl⟩
    obtain e | ⟨l, a, m, rfl⟩ := last_const hp h ho
    · exact ⟨none, congrArg (correctionTable ops id q) e.symm⟩
    · refine ⟨some (⟨l.length, by simp⟩, run l q, a), ?_⟩
      have hm : (l ++ Function.const _ a :: List.replicate m p).length - 1 - l.length = m := by simp
      simp only [G, hm, correctionTable_append]
      refine congrArg (· ++ _) (List.eq_replicate_iff.2 ⟨by simp [correctionTable], fun x hx => ?_⟩).symm
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      rfl
  refine (Set.ncard_le_ncard hG (Set.finite_range G)).trans ?_
  rw [← Nat.card_coe_set_eq]
  refine (Finite.card_range_le G).trans_eq ?_
  simp [Nat.card_eq_fintype_card]
  omega

private theorem le_ncard {w p : Bool → Bool} {a s : Bool} (hw : w ∈ ops) (hp : p ∈ ops) (ha : Function.const _ a ∈ ops)
    (hi : p.Injective) (hs : ∀ i, run (List.replicate (i + 1) w) q = s) (hne : p s ≠ a) (m : ℕ) :
    m ≤ (correctionTable ops id q '' {h | h.length = m + 1 ∧ ∀ f ∈ h, f ∈ ops}).ncard := by
  let H (i : ℕ) := List.replicate (i + 1) w ++ Function.const _ a :: List.replicate (m - 1 - i) p
  have row {i k : ℕ} (hk : k < (H i).length) : (correctionTable ops id q (H i))[k]? =
      some fun r => run ((H i).drop (k + 1)) (r.1 (run ((H i).take k) q)) := by
    simp [correctionTable, hk, run_set _ hk]
  have key {i j : ℕ} (hij : i < j) (e : correctionTable ops id q (H i) = correctionTable ops id q (H j)) : False := by
    have e := congrArg (·[i + 1]?) e
    rw [row (by simp [H]), row (by simp [H]; omega), Option.some_inj] at e
    have hj : ∃ l l', (H j).drop (i + 1 + 1) = l ++ Function.const _ a :: l' :=
      ⟨_, _, List.drop_append_of_le_length (by simp; omega)⟩
    obtain ⟨l, l', hj⟩ := hj
    have h1 := congrFun e ⟨p, hp⟩
    have h2 := congrFun e ⟨_, ha⟩
    simp only [hj, run_append] at h1 h2
    have h := h1.trans h2.symm
    have ht : (H i).take (i + 1) = List.replicate (i + 1) w := List.take_left' (by simp)
    have hd : (H i).drop (i + 1 + 1) = List.replicate (m - 1 - i) p := by
      rw [← List.drop_drop, List.drop_left' (by simp)]; rfl
    rw [ht, hd, hs] at h
    refine hne ((?_ : ∀ k, (run (List.replicate k p)).Injective) _ h)
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih => exact fun x y h => hi (ih h)
  have := (((List.finite_length_eq (Bool → Bool) (m + 1)).subset
    (t := {h | h.length = m + 1 ∧ ∀ f ∈ h, f ∈ ops}) fun _ h => h.1).image (correctionTable ops id q)).to_subtype
  rw [← Nat.card_coe_set_eq]
  conv_lhs => rw [← Nat.card_fin m]
  refine Nat.card_le_card_of_injective (fun i : Fin m => ⟨_, H i, ⟨by simp [H]; omega, ?_⟩, rfl⟩) fun i j e => ?_
  · intro f hf
    simp only [H, List.mem_append, List.mem_cons, List.mem_replicate] at hf
    obtain ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ := hf <;> assumption
  · have e := congrArg Subtype.val e
    obtain h | h | h := lt_trichotomy i.1 j.1
    exacts [(key h e).elim, Fin.ext h, (key h e.symm).elim]

theorem tables_bool_bounded_iff :
    (∃ b, ∀ n, (correctionTable ops id q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ b) ↔
      ops.Subsingleton ∨ ops ⊆ Set.range (Function.const Bool) ∨ ∀ f ∈ ops, f q = q := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra! ⟨hs, hc, f, hf, hfq⟩
    have two : ¬ (id ∈ ops ∧ not ∈ ops) := fun h => by
      obtain ⟨x, u, v, z, h⟩ := (twoLoops_bool_iff (q := q)).2 h
      exact absurd ((h.two_pow_le_tables b).trans (hb _)) (not_le.2 b.lt_two_pow_self)
    have bad {w p a s} hw hp ha hi hs hne := not_le.2 b.lt_succ_self
      ((le_ncard (ops := ops) (q := q) (w := w) (p := p) (a := a) (s := s) hw hp ha hi hs hne (b + 1)).trans (hb _))
    obtain ⟨p, hp, hpc⟩ := Set.not_subset.1 hc
    obtain rfl | rfl | ⟨a, rfl⟩ := cases_bool p
    · obtain rfl | rfl | ⟨a, rfl⟩ := cases_bool f
      · exact hfq rfl
      · exact two ⟨hp, hf⟩
      · refine bad (s := q) hp hp hf Function.injective_id (fun i => ?_) (Ne.symm hfq)
        induction i with
        | zero => rfl
        | succ i ih => exact ih
    · obtain ⟨g, hg, hgp⟩ := hs.exists_ne not
      obtain rfl | rfl | ⟨a, rfl⟩ := cases_bool g
      · exact two ⟨hg, hp⟩
      · exact hgp rfl
      · refine bad (s := a) hg hp hg Bool.not_injective (fun i => ?_) (by simp)
        rw [List.replicate_succ', run_append]; rfl
    · exact hpc ⟨a, rfl⟩
  · rintro (h | h | h)
    · refine ⟨1, fun n => ncard_le_one (Set.Subsingleton.image ?_ _)⟩
      rintro l ⟨hl, ho⟩ l' ⟨hl', ho'⟩
      exact List.ext_getElem (hl.trans hl'.symm) fun i hi hi' => h (ho _ (List.getElem_mem hi))
        (ho' _ (List.getElem_mem hi'))
    · obtain ⟨C, rfl⟩ : ∃ C, ops = Function.const Bool '' C :=
        (Set.subset_range_iff_exists_image_eq.1 h).imp fun _ h => h.symm
      refine ⟨2, fun n => ?_⟩
      obtain _ | _ | n := n
      · refine (ncard_le_one ?_).trans one_le_two
        rintro _ ⟨l, ⟨hl, -⟩, rfl⟩ _ ⟨l', ⟨hl', -⟩, rfl⟩
        rw [List.length_eq_zero_iff.1 hl, List.length_eq_zero_iff.1 hl']
      · refine (ncard_le_one ?_).trans one_le_two
        rintro _ ⟨l, ⟨hl, -⟩, rfl⟩ _ ⟨l', ⟨hl', -⟩, rfl⟩
        obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 hl
        obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 hl'
        rfl
      · rw [ncard_tables_const]
        exact (Set.ncard_le_ncard C.subset_univ).trans (by simp)
    · refine ⟨1, fun n => ncard_le_one ?_⟩
      have fix (l : List (Bool → Bool)) (hl : ∀ f ∈ l, f ∈ ops) : run l q = q := by
        induction l with
        | nil => rfl
        | cons f l ih =>
          rw [List.forall_mem_cons] at hl
          exact (congrArg (run l) (h f hl.1)).trans (ih hl.2)
      have e (l) (hl : ∀ f ∈ l, f ∈ ops) : correctionTable ops id q l = (List.range l.length).map fun _ _ => q :=
        List.map_congr_left fun k _ => funext fun r => fix _ fun f hf =>
          (List.mem_or_eq_of_mem_set hf).elim (hl f) (· ▸ r.2)
      rintro _ ⟨l, ⟨hl, ho⟩, rfl⟩ _ ⟨l', ⟨hl', ho'⟩, rfl⟩
      rw [e l ho, e l' ho', hl, hl']

theorem aperiodic_twoLoops :
    let ops : Set (Fin 3 → Fin 3) := {![1, 1, 0], ![2, 1, 2]}
    (∀ h, (∀ f ∈ h, f ∈ ops) → run h ∘ run h ∘ run h = run h ∘ run h) ∧ ∃ x u v z, TwoLoops ops id 0 x u v z := by
  intro ops
  let a : Fin 3 → Fin 3 := ![1, 1, 0]
  let b : Fin 3 → Fin 3 := ![2, 1, 2]
  constructor
  · intro h ho
    have : run h ∈ ({id, a, b, ![0, 1, 0], ![1, 1, 1], ![1, 1, 2]} : Finset (Fin 3 → Fin 3)) := by
      induction h with
      | nil => decide
      | cons f h ih =>
        rw [List.forall_mem_cons] at ho
        have ih := ih ho.2
        change run h ∘ f ∈ _
        generalize run h = g at ih
        obtain rfl | rfl := ho.1 <;> revert g <;> decide
    generalize run h = g at this
    revert g; decide
  · have ha : a ∈ ops := .inl rfl
    have hb : b ∈ ops := .inr rfl
    refine ⟨[b], [b, a, b], [b, b, b], [b], by simp [ha, hb], rfl, by decide, by decide, by decide, by decide,
      fun e => ?_⟩
    have key h : (correctionTable ops id 0 h).map (fun t => t ⟨a, ha⟩) =
        (List.range h.length).map fun k => run (h.set k a) 0 := by
      simp [correctionTable]
    have := (key _).symm.trans ((congrArg _ e).trans (key _))
    revert this
    decide

end Cascade.Withdrawal.Revision
