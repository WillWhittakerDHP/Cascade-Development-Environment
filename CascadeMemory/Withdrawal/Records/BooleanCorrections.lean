import CascadeMemory.Withdrawal.Records.CorrectionGrowth

/-!
# The number of correction tables on two states

When the step to be corrected is known, in a history of at least two steps, the tables number 4 at the first step, 6 at
a middle one and 2 at the last, if all four operations are available (`fixedTables_ncard`); a history of one step has a
single table.  When any step may be named, constant operations alone give a
table fixed by the last operation (`ncard_tables_const`), while with `id`, `not` and the constants `C`, not empty, the
number is `2 ^ n + C.ncard * (2 ^ n - 2)` at every length `n ≥ 2` (`ncard_tables_bool`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

theorem exists_run_iff {n : ℕ} (q s : Bool) :
    (∃ h : List (Bool → Bool), h.length = n ∧ run h q = s) ↔ n = 0 → s = q := by
  rcases n with _ | n
  · exact ⟨by rintro ⟨_ | _, hl, rfl⟩ -; exacts [rfl, by simp at hl], fun h => ⟨[], rfl, (h rfl).symm⟩⟩
  · exact iff_of_true ⟨List.replicate n id ++ [fun _ => s], by simp, by simp [run]⟩ (by simp)

theorem fixedTables_ncard {n k : ℕ} (hk : k < n) (hn : 2 ≤ n) (q : Bool) :
    {t | ∃ h : List (Bool → Bool), h.length = n ∧ t = fun o => run (h.set k o) q}.ncard =
      if k = 0 then 4 else if k + 1 = n then 2 else 6 := by
  have key : {t | ∃ h : List (Bool → Bool), h.length = n ∧ t = fun o => run (h.set k o) q} =
      {t | ∃ s p, (k = 0 → s = q) ∧ (k + 1 = n → p = id) ∧ t = fun o : Bool → Bool => p (o s)} := by
    ext t
    constructor
    · rintro ⟨h, hl, rfl⟩
      refine ⟨_, _, fun h0 => ?_, fun h1 => ?_, funext fun o => run_set h (by omega) o q⟩
      · subst h0; rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
    · rintro ⟨s, p, hs, hp, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (exists_run_iff q s).2 hs
      obtain ⟨b, hb, rfl⟩ : ∃ b : List (Bool → Bool), b.length = n - (k + 1) ∧ run b = p := by
        by_cases h : k + 1 = n
        · exact ⟨[], by simp; omega, (hp h).symm⟩
        · exact ⟨p :: List.replicate (n - (k + 1) - 1) id, by simp; omega, by
            funext x; generalize n - (k + 1) - 1 = m
            induction m with
            | zero => rfl
            | succ m ih => rw [List.replicate_succ', ← List.cons_append, run_append, ih]; rfl⟩
      refine ⟨a ++ id :: b, by simp; omega, funext fun o => ?_⟩
      rw [run_set _ (by simp; omega)]
      simp [← ha]
  rw [key]
  have h' : ¬ (k = 0 ∧ k + 1 = n) := by omega
  clear key
  by_cases ha : k = 0 <;> by_cases hb : k + 1 = n <;> [exact absurd ⟨ha, hb⟩ h'; skip; skip; skip] <;>
    simp only [ha, hb, zero_add, show ¬ 1 = n by omega] <;> rw [Set.ncard_eq_toFinset_card'] <;> clear * - <;>
    revert q <;> decide

theorem ncard_tables_const {Q : Type} (C : Set Q) (q : Q) (n : ℕ) :
    (correctionTable (Function.const Q '' C) id q ''
      {h | h.length = n + 2 ∧ ∀ f ∈ h, f ∈ Function.const Q '' C}).ncard = C.ncard := by
  let ops := Function.const Q '' C
  let T (a : Q) : List (ops → Q) := List.replicate (n + 1) (fun _ => a) ++ [fun r => r.1 q]
  have ht (b : List (Q → Q)) (a : Q) (hb : b.length = n + 1) :
      correctionTable ops id q (b ++ [Function.const Q a]) = T a := by
    rw [correctionTable_append]
    refine congrArg₂ _ (List.eq_replicate_iff.2 ⟨by simp [correctionTable, hb], fun x hx => ?_⟩) ?_
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      rfl
    · refine congrArg (· :: []) (funext fun r => ?_)
      obtain ⟨_, a, -, rfl⟩ := r
      rfl
  rw [show _ '' _ = T '' C from Set.Subset.antisymm ?_ ?_]
  · refine Set.InjOn.ncard_image fun a ha b _ e => ?_
    simp only [T, List.replicate_succ, List.cons_append, List.cons.injEq] at e
    exact congrFun e.1 ⟨_, a, ha, rfl⟩
  · rintro _ ⟨h, ⟨hl, ho⟩, rfl⟩
    have hne : h ≠ [] := by rintro rfl; simp at hl
    obtain ⟨a, ha, e⟩ := ho _ (List.getLast_mem hne)
    refine ⟨a, ha, ?_⟩
    rw [← ht h.dropLast a (by simp [hl]), e, List.dropLast_append_getLast]
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨List.replicate (n + 1) (Function.const Q a) ++ [Function.const Q a], ⟨by simp, fun f hf => ?_⟩,
      ht _ a (by simp)⟩
    obtain rfl : f = Function.const Q a := by simpa using hf
    exact ⟨a, ha, rfl⟩

/-- `id`, `not` and the constants in `C`. -/
abbrev withConstants (C : Set Bool) : Set (Bool → Bool) := Set.range opOf ∪ Function.const Bool '' C

section

variable {C : Set Bool}

/-- The entries of a table at a step taken from `q`, `P` being the composite after it. -/
private def row (C : Set Bool) (P : Bool → Bool) (q : Bool) : withConstants C → Bool := fun r => P (r.1 q)

private theorem row_inj (hC : C.Nonempty) {P P' : Bool → Bool} {q q' : Bool} (h : row C P q = row C P' q') :
    P = P' ∧ (P false ≠ P true → q = q') := by
  obtain ⟨c, hc⟩ := hC
  have h1 := congrFun h ⟨_, .inl ⟨false, rfl⟩⟩
  have h2 := congrFun h ⟨_, .inl ⟨true, rfl⟩⟩
  have h3 : P c = P' c := congrFun h ⟨_, .inr ⟨c, hc, rfl⟩⟩
  simp only [row] at h1 h2
  clear * - h1 h2 h3
  revert P P' q q' c
  decide

private abbrev T (C : Set Bool) := correctionTable (withConstants C) (id : Bool → Bool)

private theorem T_cons (q : Bool) (f : Bool → Bool) (h : List (Bool → Bool)) :
    T C q (f :: h) = row C (run h) q :: T C (f q) h := correctionTable_cons ..

private theorem flags_ne (l : List Bool) : run (l.map opOf) false ≠ run (l.map opOf) true := by
  rw [← Bool.not_false, run_not_of_flags]; simp

private theorem flags_inj (hC : C.Nonempty) {l l' : List Bool} (hl : l.length = l'.length)
    (hr : run (l.map opOf) = run (l'.map opOf)) {q : Bool} (ht : T C q (l.map opOf) = T C q (l'.map opOf)) :
    l = l' := by
  induction l generalizing l' q with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons b l ih =>
    obtain _ | ⟨b', l'⟩ := l'
    · simp at hl
    simp only [List.map_cons, T_cons, List.cons.injEq] at ht
    have e := (row_inj hC ht.1).1
    have hb : b = b' := by
      have h0 : run (l.map opOf) (opOf b false) = run (l'.map opOf) (opOf b' false) := congrFun hr false
      have := flags_ne l
      rw [← e] at h0
      clear * - h0 this
      generalize run (l.map opOf) = P at *
      revert P b b'; decide
    subst hb
    rw [ih (by simpa using hl) e ht.2]

private theorem flags_of_ne {h : List (Bool → Bool)} (ho : ∀ f ∈ h, f ∈ withConstants C)
    (hr : run h false ≠ run h true) : ∃ l : List Bool, l.map opOf = h := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons f h ih =>
    obtain ⟨b, rfl⟩ | ⟨a, -, rfl⟩ := ho f List.mem_cons_self
    · obtain ⟨l, rfl⟩ := ih (fun f hf => ho f (List.mem_cons_of_mem _ hf)) fun e => hr <| by
        change run h (opOf b false) = run h (opOf b true)
        cases b
        exacts [e, e.symm]
      exact ⟨b :: l, rfl⟩
    · exact absurd rfl hr

private theorem ncard_flags (n : ℕ) : {l : List Bool | l.length = n}.ncard = 2 ^ n := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_eq_fintype_card (α := List.Vector Bool n)).trans (by simp)

/-- Composite and table of the histories of length `n` with composite not injective, from either state. -/
private def merged (C : Set Bool) (n : ℕ) : Set ((Bool → Bool) × List (withConstants C → Bool)) :=
  {p | ∃ q h, h.length = n ∧ (∀ f ∈ h, f ∈ withConstants C) ∧ run h false = run h true ∧ p = (run h, T C q h)}

private theorem merged_finite (n : ℕ) : (merged C n).Finite :=
  ((Set.finite_univ (α := Bool)).prod (List.finite_length_eq (Bool → Bool) n)).image
    (fun p => (run p.2, T C p.1 p.2)) |>.subset fun _ ⟨q, h, hl, _, _, e⟩ => ⟨(q, h), ⟨trivial, hl⟩, e.symm⟩

private theorem ncard_merged (hC : C.Nonempty) (n : ℕ) : (merged C n).ncard + 2 * C.ncard = C.ncard * 2 ^ (n + 1) := by
  induction n with
  | zero =>
    rw [show merged C 0 = ∅ from Set.eq_empty_of_forall_notMem fun p ⟨q, h, hl, _, hr, _⟩ => by
      obtain rfl := List.length_eq_zero_iff.1 hl; simp [run] at hr]
    simp [Nat.mul_comm]
  | succ n ih =>
    let Φ (p : (Bool → Bool) × List (withConstants C → Bool)) := (p.1, row C p.1 false :: p.2)
    let Ψ (p : Bool × Bool × List Bool) : (Bool → Bool) × List (withConstants C → Bool) :=
      (fun _ => run (p.2.2.map opOf) p.1, row C (run (p.2.2.map opOf)) p.2.1 :: T C p.1 (p.2.2.map opOf))
    let D : Set (Bool × Bool × List Bool) := C ×ˢ Set.univ ×ˢ {l | l.length = n}
    have hD : D.ncard = C.ncard * 2 ^ (n + 1) := by
      simp only [D, Set.ncard_prod, ncard_flags, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]; ring
    have hfin : D.Finite := C.toFinite.prod (Set.finite_univ.prod (List.finite_length_eq _ n))
    have e : merged C (n + 1) = Φ '' merged C n ∪ Ψ '' D := by
      ext p
      constructor
      · rintro ⟨q, _ | ⟨f, h⟩, hl, ho, hr, rfl⟩
        · simp at hl
        have ho' : ∀ f ∈ h, f ∈ withConstants C := fun f hf => ho f (List.mem_cons_of_mem _ hf)
        rw [T_cons]
        by_cases hc : run h false = run h true
        · have hP x y : run h x = run h y := by cases x <;> cases y <;> simp [hc]
          exact .inl ⟨_, ⟨f q, h, by simpa using hl, ho', hc, rfl⟩,
            Prod.ext (funext fun x => hP _ _) (congrArg (· :: _) (funext fun r => hP _ _))⟩
        · obtain ⟨l, rfl⟩ := flags_of_ne ho' hc
          obtain ⟨b, rfl⟩ | ⟨a, ha, rfl⟩ := ho f List.mem_cons_self
          · exact absurd hr (flags_ne (b :: l))
          · exact .inr ⟨(a, q, l), ⟨ha, trivial, by simpa using hl⟩, rfl⟩
      · rintro (⟨_, ⟨q, h, hl, ho, hr, rfl⟩, rfl⟩ | ⟨⟨a, q, l⟩, ⟨ha, -, hl⟩, rfl⟩)
        · have hP x y : run h x = run h y := by cases x <;> cases y <;> simp [hr]
          refine ⟨q, id :: h, by simp [hl], ?_, hr, ?_⟩
          · rintro f (_ | ⟨_, hf⟩)
            exacts [.inl ⟨false, rfl⟩, ho f hf]
          · rw [T_cons]
            exact Prod.ext rfl (congrArg (· :: _) (funext fun r => hP _ _))
        · refine ⟨q, Function.const _ a :: l.map opOf, by simpa using hl, ?_, rfl, ?_⟩
          · rintro f (_ | ⟨_, hf⟩)
            · exact .inr ⟨a, ha, rfl⟩
            · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hf
              exact .inl ⟨b, rfl⟩
          · rw [T_cons]; rfl
    have hdis : Disjoint (Φ '' merged C n) (Ψ '' D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨q, h, -, -, hr, rfl⟩, rfl⟩ ⟨⟨a, q', l⟩, -, e⟩
      have := (row_inj hC (List.cons.inj (congrArg Prod.snd e)).1).1
      exact flags_ne l (by simpa [this] using hr)
    have hΦ : Φ.Injective := fun p p' e =>
      Prod.ext (Prod.ext_iff.1 e).1 (List.cons.inj (Prod.ext_iff.1 e).2).2
    have hΨ : D.InjOn Ψ := by
      rintro ⟨a, q, l⟩ ⟨-, -, hl⟩ ⟨a', q', l'⟩ ⟨-, -, hl'⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e2, e3⟩ := List.cons.inj e2
      obtain ⟨hP, hq⟩ := row_inj hC e2
      have h0 : run (l.map opOf) a = run (l'.map opOf) a' := congrFun e1 false
      have hn := flags_ne l
      have ha : a = a' := by
        rw [← hP] at h0
        clear * - h0 hn
        generalize run (l.map opOf) = P at *
        revert P a a'; decide
      obtain rfl := ha
      obtain rfl : q = q' := hq hn
      obtain rfl : l = l' := flags_inj hC (hl.trans hl'.symm) hP e3
      rfl
    rw [e, Set.ncard_union_eq hdis ((merged_finite n).image _) (hfin.image _), Set.ncard_image_of_injective _ hΦ,
      Set.InjOn.ncard_image hΨ, hD,
      show C.ncard * 2 ^ (n + 1 + 1) = 2 * (C.ncard * 2 ^ (n + 1)) by ring]
    omega

theorem ncard_tables_bool (hC : C.Nonempty) (q : Bool) (n : ℕ) :
    (correctionTable (withConstants C) id q '' {h | h.length = n + 2 ∧ ∀ f ∈ h, f ∈ withConstants C}).ncard =
      2 ^ (n + 2) + C.ncard * (2 ^ (n + 2) - 2) := by
  let Φ (p : (Bool → Bool) × List (withConstants C → Bool)) := row C p.1 q :: p.2
  let Ψ (p : Bool × List Bool) := (run (p.2.map opOf), T C p.1 (p.2.map opOf))
  let D : Set (Bool × List Bool) := Set.univ ×ˢ {l | l.length = n + 1}
  have hD : D.ncard = 2 ^ (n + 2) := by
    simp only [D, Set.ncard_prod, ncard_flags, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]; ring
  have hfin : D.Finite := Set.finite_univ.prod (List.finite_length_eq _ _)
  have e : correctionTable (withConstants C) id q '' {h | h.length = n + 2 ∧ ∀ f ∈ h, f ∈ withConstants C} =
      Φ '' (Ψ '' D ∪ merged C (n + 1)) := by
    ext t
    constructor
    · rintro ⟨_ | ⟨f, h⟩, ⟨hl, ho⟩, rfl⟩
      · simp at hl
      have ho' : ∀ f ∈ h, f ∈ withConstants C := fun f hf => ho f (List.mem_cons_of_mem _ hf)
      refine ⟨(run h, T C (f q) h), ?_, (T_cons ..).symm⟩
      by_cases hc : run h false = run h true
      · exact .inr ⟨f q, h, by simpa using hl, ho', hc, rfl⟩
      · obtain ⟨l, rfl⟩ := flags_of_ne ho' hc
        exact .inl ⟨(f q, l), ⟨trivial, by simpa using hl⟩, rfl⟩
    · have key q' (h : List (Bool → Bool)) (hl : h.length = n + 1) (ho : ∀ f ∈ h, f ∈ withConstants C) :
          Φ (run h, T C q' h) ∈
            correctionTable (withConstants C) id q '' {h | h.length = n + 2 ∧ ∀ f ∈ h, f ∈ withConstants C} := by
        refine ⟨opOf (q ^^ q') :: h, ⟨by simp [hl], ?_⟩, ?_⟩
        · rintro f (_ | ⟨_, hf⟩)
          exacts [.inl ⟨_, rfl⟩, ho f hf]
        · refine (T_cons ..).trans ?_
          rw [show opOf (q ^^ q') q = q' by revert q q'; decide]
      rintro ⟨_, ⟨⟨q', l⟩, ⟨-, hl⟩, rfl⟩ | ⟨q', h, hl, ho, -, rfl⟩, rfl⟩
      · exact key q' _ (by simpa using hl) fun f hf => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hf
          exact .inl ⟨b, rfl⟩
      · exact key q' h hl ho
  have hΦ : Φ.Injective := fun p p' e =>
    Prod.ext (row_inj hC (List.cons.inj e).1).1 (List.cons.inj e).2
  have hΨ : D.InjOn Ψ := by
    rintro ⟨q, l⟩ ⟨-, hl⟩ ⟨q', l'⟩ ⟨-, hl'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain rfl : q = q' := by
      obtain _ | ⟨b, l⟩ := l
      · simp at hl
      obtain _ | ⟨b', l'⟩ := l'
      · simp at hl'
      have e2 : T C q (opOf b :: l.map opOf) = T C q' (opOf b' :: l'.map opOf) := e2
      rw [T_cons, T_cons] at e2
      exact (row_inj hC (List.cons.inj e2).1).2 (flags_ne l)
    obtain rfl : l = l' := flags_inj hC (hl.trans hl'.symm) e1 e2
    rfl
  have hdis : Disjoint (Ψ '' D) (merged C (n + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨q, l⟩, -, rfl⟩ ⟨q', h, -, -, hr, e⟩
    have e : run (l.map opOf) = run h := (Prod.ext_iff.1 e).1
    exact flags_ne l (e ▸ hr)
  have hm := ncard_merged hC (n + 1)
  rw [e, Set.ncard_image_of_injective _ hΦ, Set.ncard_union_eq hdis (hfin.image _) (merged_finite _),
    Set.InjOn.ncard_image hΨ, hD, Nat.mul_sub]
  rw [show n + 1 + 1 = n + 2 from rfl] at hm
  omega

end

end Cascade.Withdrawal.Revision
