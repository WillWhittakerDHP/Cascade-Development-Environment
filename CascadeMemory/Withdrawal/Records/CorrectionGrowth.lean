import CascadeMemory.Withdrawal.Records.CorrectionTables

/-!
# Growth of the number of correction tables with the length

Over finitely many states, suppose two histories of one length can stand in the same place, each returning to the state
before it and leaving the composite from there on unchanged, and give different correction tables there.  Then the
tables grow exponentially in number along the lengths `|x| + k * |u| + |z|`, so a record that answers every correction
needs memory linear in the length at these (`TwoLoops.two_pow_le_tables`), and the greatest number over lengths up to
`n` is exponential in `n` (`TwoLoops.exists_pow_le_tables`).  At other lengths the number may stay bounded: on pairs of
bits from `(false, false)`, with operations `(m, d) ↦ (!m, d)` and `(m, d) ↦ (!m, !d)` and answer `!m && d`, two such
histories exist and there is at most one table at every odd length (`twoLoops_tables_odd`).  If no two such histories
exist the number of tables is polynomial at every length, so logarithmic memory suffices (`tables_le_pow`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

variable {Q A : Type}

theorem run_append (a b : List (Q → Q)) (q : Q) : run (a ++ b) q = run b (run a q) :=
  List.foldl_append ..

theorem correctionTable_cons (ops : Set (Q → Q)) (g : Q → A) (q : Q) (f : Q → Q) (h : List (Q → Q)) :
    correctionTable ops g q (f :: h) = (fun r => g (run h (r.1 q))) :: correctionTable ops g (f q) h := by
  simp only [correctionTable, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem correctionTable_append (ops : Set (Q → Q)) (g : Q → A) (q : Q) (a b : List (Q → Q)) :
    correctionTable ops g q (a ++ b) = correctionTable ops (g ∘ run b) q a ++ correctionTable ops g (run a q) b := by
  induction a generalizing q with
  | nil => rfl
  | cons f a ih =>
    simp only [List.cons_append, correctionTable_cons, ih, run_append]
    rfl

/-- Two histories `u` and `v` of one length that can follow `x` and precede `z`, that each return to the state after `x`
and leave the composite of `z` unchanged, and that give different correction tables there. -/
def TwoLoops (ops : Set (Q → Q)) (g : Q → A) (q : Q) (x u v z : List (Q → Q)) : Prop :=
  (∀ f ∈ x ++ u ++ v ++ z, f ∈ ops) ∧ u.length = v.length ∧
    run (x ++ u) q = run x q ∧ run (x ++ v) q = run x q ∧ run (u ++ z) = run z ∧ run (v ++ z) = run z ∧
    correctionTable ops g q (x ++ u ++ z) ≠ correctionTable ops g q (x ++ v ++ z)

variable {ops : Set (Q → Q)} {g : Q → A} {q : Q}

private theorem finite_tables [Finite Q] {S : Set (List (Q → Q))} {n : ℕ} (hS : ∀ h ∈ S, h.length = n) :
    (correctionTable ops g q '' S).Finite :=
  ((List.finite_length_eq (Q → Q) n).subset hS).image _

theorem TwoLoops.two_pow_le_tables [Finite Q] {x u v z : List (Q → Q)} (h : TwoLoops ops g q x u v z) (k : ℕ) :
    2 ^ k ≤ (correctionTable ops g q ''
      {h | h.length = x.length + k * u.length + z.length ∧ ∀ f ∈ h, f ∈ ops}).ncard := by
  obtain ⟨hops, hlen, hu, hv, hu', hv', hne⟩ := h
  simp only [run_append] at hu hv
  let w (b : List Bool) := b.flatMap (cond · u v)
  have wq (b) : run (w b) (run x q) = run x q := by
    induction b with
    | nil => rfl
    | cons b l ih => cases b <;> simpa [w, run_append, hu, hv] using ih
  have wz (b) : run (w b ++ z) = run z := by
    induction b with
    | nil => rfl
    | cons b l ih =>
      funext s
      have h0 := congrFun ih; have h1 := congrFun hu'; have h2 := congrFun hv'
      have e : w (b :: l) ++ z = cond b u v ++ (w l ++ z) := List.append_assoc ..
      rw [e, run_append, h0, ← run_append]
      cases b
      exacts [h2 s, h1 s]
  let t := correctionTable ops (g ∘ run z) (run x q)
  have tw (b) : t (w b) = b.flatMap fun b => t (cond b u v) := by
    induction b with
    | nil => rfl
    | cons b l ih =>
      have e : w (b :: l) = cond b u v ++ w l := rfl
      have hs : run (cond b u v) (run x q) = run x q := by cases b <;> assumption
      have hz : (g ∘ run z) ∘ run (w l) = g ∘ run z := by
        funext s; have := congrFun (wz l) s; rw [run_append] at this; simp [this]
      rw [e]
      show correctionTable _ _ _ _ = _
      rw [correctionTable_append, hs, hz, List.flatMap_cons]
      exact congrArg _ ih
  have tne : t u ≠ t v := fun e => hne (by
    simp only [List.append_assoc, correctionTable_append, hu, hv, hu', hv']
    simp only [t] at e
    rw [e])
  have tl (b : Bool) : (t (cond b u v)).length = u.length := by cases b <;> simp [t, correctionTable, hlen]
  have inj : ∀ b b' : List Bool, b.length = b'.length → t (w b) = t (w b') → b = b' := by
    intro b
    induction b with
    | nil => intro b' h _; exact (List.length_eq_zero_iff.1 h.symm).symm
    | cons b l ih =>
      rintro (_ | ⟨b', l'⟩) h e
      · simp at h
      rw [tw, tw, List.flatMap_cons, List.flatMap_cons, ← tw, ← tw] at e
      obtain ⟨e1, e2⟩ := List.append_inj e ((tl b).trans (tl b').symm)
      rw [ih l' (by simpa using h) e2]
      cases b <;> cases b' <;> first | rfl | exact absurd e1 tne | exact absurd e1.symm tne
  rw [show 2 ^ k = Nat.card (Fin k → Bool) by simp, ← Nat.card_coe_set_eq]
  have := (finite_tables (ops := ops) (g := g) (q := q) (n := x.length + k * u.length + z.length)
    (S := {h | h.length = _ ∧ ∀ f ∈ h, f ∈ ops}) fun _ hh => hh.1).to_subtype
  refine Nat.card_le_card_of_injective (fun b => ⟨_, x ++ w (.ofFn b) ++ z, ⟨?_, ?_⟩, rfl⟩) fun b b' e => ?_
  · have : ∀ l, (w l).length = l.length * u.length := fun l => by
      induction l with
      | nil => simp [w]
      | cons b l ih => cases b <;> simp_all [w, Nat.succ_mul, Nat.add_comm]
    simp [this, Nat.add_assoc]
  · simp only [List.mem_append, w, List.mem_flatMap] at hops ⊢
    rintro f ((h | ⟨b, -, h⟩) | h)
    · exact hops f (by simp [h])
    · cases b <;> exact hops f (by simp_all)
    · exact hops f (by simp [h])
  · refine List.ofFn_injective (inj _ _ (by simp) ?_)
    have e := congrArg Subtype.val e
    simp only [correctionTable_append, List.append_assoc, wz, wq] at e
    exact List.append_cancel_right (List.append_cancel_left e)

/-- Histories over `ops` of length `n` and composite `τ` whose steps from `s` all lie, with the state before and the
composite after, in `X`. -/
private def within (ops : Set (Q → Q)) (X : Finset (Q × (Q → Q))) (s : Q) (τ : Q → Q) (n : ℕ) : Set (List (Q → Q)) :=
  {h | h.length = n ∧ (∀ f ∈ h, f ∈ ops) ∧ run h = τ ∧ ∀ a b, h = a ++ b → (run a s, run b) ∈ X}

private theorem within_le [Fintype Q] [DecidableEq Q] (g : Q → A) (X : Finset (Q × (Q → Q)))
    (hX : ∀ s τ, (s, τ) ∈ X → ∀ u v : List (Q → Q), (∀ f ∈ u ++ v, f ∈ ops) → u.length = v.length →
      run u s = s → run v s = s → τ ∘ run u = τ → τ ∘ run v = τ →
      correctionTable ops (g ∘ τ) s u = correctionTable ops (g ∘ τ) s v) (s : Q) (τ : Q → Q) (n : ℕ) :
    (correctionTable ops g s '' within ops X s τ n).ncard ≤
      (Fintype.card (Option ((Q → Q) × (Q → Q))) * (n + 1)) ^ X.card := by
  classical
  induction hk : X.card generalizing X s τ n with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hk
    rw [show within ops ∅ s τ n = ∅ from Set.eq_empty_of_forall_notMem fun h hh => by simpa using hh.2.2.2 [] h rfl]
    simp
  | succ k ih =>
    by_cases hp : (s, τ) ∈ X
    swap
    · rw [show within ops X s τ n = ∅ from Set.eq_empty_of_forall_notMem fun h hh =>
        hp (hh.2.2.1 ▸ hh.2.2.2 [] h rfl)]
      simp
    let loop (j : ℕ) (u : List (Q → Q)) := (∀ f ∈ u, f ∈ ops) ∧ u.length = j ∧ run u s = s ∧ τ ∘ run u = τ
    let L (j : ℕ) := if h : ∃ u, loop j u then correctionTable ops (g ∘ τ) s h.choose else []
    have hL {j u} (hu : loop j u) : correctionTable ops (g ∘ τ) s u = L j := by
      have h : ∃ u, loop j u := ⟨u, hu⟩
      obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
      simp only [L, dif_pos h]
      exact hX s τ hp _ _ (fun f hf => (List.mem_append.1 hf).elim (hu.1 f) (h1 f)) (hu.2.1.trans h2.symm)
        hu.2.2.1 h3 hu.2.2.2 h4
    let F (i : Option ((Q → Q) × (Q → Q)) × Fin (n + 1)) : Set (List (ops → A)) := match i.1 with
      | none => {L i.2}
      | some (f, σ) => (fun t => L i.2 ++ (fun r => g (σ (r.1 s))) :: t) ''
          (correctionTable ops g (f s) '' within ops (X.erase (s, τ)) (f s) σ (n - i.2 - 1))
    have fin (X : Finset (Q × (Q → Q))) (s τ n) : (correctionTable ops g s '' within ops X s τ n).Finite :=
      finite_tables fun _ hh => hh.1
    have hF i : (F i).Finite := by
      obtain ⟨_ | ⟨f, σ⟩, j⟩ := i
      exacts [Set.finite_singleton _, (fin ..).image _]
    have sub : correctionTable ops g s '' within ops X s τ n ⊆ ⋃ i, F i := by
      rintro _ ⟨h, ⟨hn, ho, hτ, hv⟩, rfl⟩
      let P j := (run (h.take j) s, run (h.drop j)) = (s, τ)
      have P0 : P 0 := Prod.ext rfl hτ
      let j := Nat.findGreatest P n
      have hj : j ≤ n := Nat.findGreatest_le n
      have Pj : P j := Nat.findGreatest_spec (Nat.zero_le n) P0
      have Pm {m} (h1 : j < m) (h2 : m ≤ n) : ¬ P m := Nat.findGreatest_is_greatest h1 h2
      have hd := h.take_append_drop j
      obtain ⟨p1, p2⟩ : run (h.take j) s = s ∧ run (h.drop j) = τ := Prod.ext_iff.1 Pj
      have hl : loop j (h.take j) := ⟨fun f hf => ho f (List.mem_of_mem_take hf), by simp [hn, hj], p1, by
        funext x; conv_lhs => rw [← p2, Function.comp, ← run_append, hd, hτ]⟩
      have ht : correctionTable ops g s h = L j ++ correctionTable ops g s (h.drop j) := by
        conv_lhs => rw [← hd]
        rw [correctionTable_append, p1, p2, hL hl]
      rw [Set.mem_iUnion]
      cases hb : h.drop j with
      | nil => exact ⟨(none, ⟨j, by omega⟩), by rw [ht, hb]; simp [F, correctionTable]⟩
      | cons f b =>
        have hlen : n - j = b.length + 1 := by rw [← hn, ← List.length_drop, hb, List.length_cons]
        rw [hb] at hd
        refine ⟨(some (f, run b), ⟨j, by omega⟩), _, ⟨b, ⟨by simp only; omega,
          fun f hf => ho f (hd ▸ by simp [hf]), rfl, fun a c e => Finset.mem_erase.2 ⟨fun e' => ?_, ?_⟩⟩, rfl⟩, ?_⟩
        · have hh : h = (h.take j ++ f :: a) ++ c := by simpa [e] using hd.symm
          have hln : (h.take j ++ f :: a).length = j + a.length + 1 := by simp [hn, hj]; omega
          refine Pm (m := j + a.length + 1) (by omega) (by rw [e] at hlen; simp at hlen; omega) ?_
          have h1 := (congrArg (List.take _) hh).trans (List.take_left' hln)
          have h2 := (congrArg (List.drop _) hh).trans (List.drop_left' hln)
          show (_, _) = _
          rw [h1, h2, run_append, p1]
          exact e'
        · have := hv (h.take j ++ f :: a) c (by simpa [e] using hd.symm)
          rw [run_append, p1] at this
          exact this
        · rw [ht, hb, correctionTable_cons]
    refine (Set.ncard_le_ncard sub (Set.finite_iUnion hF)).trans ((Set.ncard_iUnion_le_of_fintype F).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card (Option ((Q → Q) × (Q → Q))) * (n + 1)) ^ k) ?_).trans ?_
    · rintro ⟨_ | ⟨f, σ⟩, j⟩ -
      · simpa [F] using Nat.one_le_pow _ _ (by simp)
      · refine (Set.ncard_image_le (fin ..)).trans ((ih (X.erase (s, τ))
          (fun s' τ' h => hX s' τ' (Finset.mem_of_mem_erase h))
          (f s) σ _ (by rw [Finset.card_erase_of_mem hp, hk]; rfl)).trans ?_)
        gcongr
        simp only; omega
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      rw [pow_succ']

theorem tables_le_pow [Finite Q] (h : ¬ ∃ x u v z, TwoLoops ops g q x u v z) :
    ∃ a, ∀ n, (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ (a * (n + 1)) ^ a := by
  classical
  have := Fintype.ofFinite Q
  let X : Finset (Q × (Q → Q)) := {p | ∃ x z : List (Q → Q), (∀ f ∈ x ++ z, f ∈ ops) ∧ (run x q, run z) = p}
  set c := Fintype.card (Option ((Q → Q) × (Q → Q)))
  refine ⟨c + (X.card + 1), fun n => ?_⟩
  have hs : correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops} ⊆
      ⋃ τ, correctionTable ops g q '' within ops X q τ n := by
    rintro _ ⟨h, ⟨hn, ho⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨run h, h, ⟨hn, ho, rfl, fun a b e =>
      by simpa [X] using ⟨a, b, by simpa [e] using ho, rfl, rfl⟩⟩, rfl⟩
  have fin τ : (correctionTable ops g q '' within ops X q τ n).Finite :=
    finite_tables fun _ hh => hh.1
  refine (Set.ncard_le_ncard hs (Set.finite_iUnion fin)).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun τ _ => within_le g X ?_ q τ n).trans ?_
  · intro s τ hp u v ho hl hu hv hu' hv'
    obtain ⟨x, z, hxz, e⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    by_contra hne
    have cz {w : List (Q → Q)} (hw : run z ∘ run w = run z) : run (w ++ z) = run z := by
      funext y; rw [run_append]; exact congrFun hw y
    refine h ⟨x, u, v, z, fun f hf => ?_, hl, by rw [run_append]; exact hu, by rw [run_append]; exact hv,
      cz hu', cz hv', fun e => hne ?_⟩
    · simp only [List.mem_append] at hf hxz ho
      rcases hf with ((hf | hf) | hf) | hf
      exacts [hxz f (.inl hf), ho f (.inl hf), ho f (.inr hf), hxz f (.inr hf)]
    · simp only [List.append_assoc, correctionTable_append, cz hu', cz hv'] at e
      simp only at hu hv
      rw [hu, hv] at e
      exact List.append_cancel_right (List.append_cancel_left e)
  · rw [Finset.card_univ, smul_eq_mul]
    calc _ ≤ (c * (n + 1)) * (c * (n + 1)) ^ X.card := by
          gcongr
          refine (?_ : _ ≤ c).trans (Nat.le_mul_of_pos_right _ n.succ_pos)
          exact Fintype.card_le_of_injective (fun f => some (f, f)) fun f f' h => by simpa using h
      _ = (c * (n + 1)) ^ (X.card + 1) := (pow_succ' ..).symm
      _ ≤ ((c + (X.card + 1)) * (n + 1)) ^ (X.card + 1) := by gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

theorem twoLoops_tables_odd :
    let ops : Set (Bool × Bool → Bool × Bool) := {fun p => (!p.1, p.2), fun p => (!p.1, !p.2)}
    let g : Bool × Bool → Bool := fun p => !p.1 && p.2
    (∃ x u v z, TwoLoops ops g (false, false) x u v z) ∧
      ∀ n, Odd n → (correctionTable ops g (false, false) '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).Subsingleton := by
  intro ops g
  have fst (l : List (Bool × Bool → Bool × Bool)) (hl : ∀ f ∈ l, f ∈ ops) (p : Bool × Bool) :
      (run l p).1 = (p.1 ^^ decide (Odd l.length)) := by
    induction l generalizing p with
    | nil => simp [run]
    | cons f l ih =>
      have hf : (f p).1 = !p.1 := by rcases hl f (by simp) with rfl | rfl <;> rfl
      have := ih (fun f hf => hl f (by simp [hf])) (f p)
      rw [show run (f :: l) p = run l (f p) from rfl, this, hf, List.length_cons]
      by_cases h : Odd l.length <;> cases p.1 <;> simp [h, Nat.odd_add_one, -Nat.not_odd_iff_even]
  let a : Bool × Bool → Bool × Bool := fun p => (!p.1, p.2)
  let b : Bool × Bool → Bool × Bool := fun p => (!p.1, !p.2)
  have ha : a ∈ ops := .inl rfl
  have hb : b ∈ ops := .inr rfl
  refine ⟨⟨[], [a, a], [b, b], [], ?_, rfl, rfl, rfl, ?_, ?_, fun e => ?_⟩, fun n hn => ?_⟩
  · simp [ha, hb]
  · funext ⟨m, d⟩; simp [run, a]
  · funext ⟨m, d⟩; simp [run, b]
  · have := congrFun (List.cons.inj e).1 ⟨a, ha⟩
    simp [run, a, b, g] at this
  · have key : ∀ h ∈ {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops},
        correctionTable ops g (false, false) h = (List.range n).map fun _ _ => false := by
      rintro h ⟨hl, ho⟩
      rw [correctionTable, hl]
      refine List.map_congr_left fun k _ => funext fun r => ?_
      have := fst (h.set k r) (fun f hf => (List.mem_or_eq_of_mem_set hf).elim (ho f) fun e => e ▸ r.2) (false, false)
      simp [g, this, hl, hn]
    rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩
    rw [key h hh, key h' hh']

theorem TwoLoops.exists_pow_le_tables [Finite Q] {x u v z : List (Q → Q)} (h : TwoLoops ops g q x u v z) :
    ∃ c > (1 : ℝ), ∃ a > (0 : ℝ), ∀ n ≥ x.length + z.length, ∃ m ≤ n,
      a * c ^ n ≤ (correctionTable ops g q '' {h | h.length = m ∧ ∀ f ∈ h, f ∈ ops}).ncard := by
  have hu : 0 < u.length := by
    refine Nat.pos_of_ne_zero fun h0 => h.2.2.2.2.2.2 ?_
    rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 (h.2.1.symm.trans h0)]
  set l := u.length
  set s := x.length + z.length
  refine ⟨2 ^ (1 / l : ℝ), Real.one_lt_rpow one_lt_two (by positivity), 2 ^ (-(s / l + 1) : ℝ), by positivity,
    fun n hn => ⟨x.length + (n - s) / l * l + z.length, by have := Nat.div_mul_le_self (n - s) l; omega, ?_⟩⟩
  refine le_trans ?_ (Nat.cast_le.2 (h.two_pow_le_tables ((n - s) / l)))
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add two_pos, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : ((n - s : ℕ) : ℝ) < ((n - s) / l : ℕ) * l + l := by exact_mod_cast Nat.lt_div_mul_add hu
  rw [Nat.cast_sub hn] at h1
  have hl : (0 : ℝ) < l := by exact_mod_cast hu
  have h2 : ((n : ℝ) - s) / l < ((n - s) / l : ℕ) + 1 := by rw [div_lt_iff₀ hl]; linarith
  have : 1 / (l : ℝ) * n = n / l := by ring
  rw [sub_div] at h2
  linarith

end Cascade.Withdrawal.Revision
