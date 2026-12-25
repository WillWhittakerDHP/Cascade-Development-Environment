import CascadeMemory.Language.Preservation.BoundedRounds
import Mathlib.Data.Set.Finite.List

/-!
# Finitely many formulas of each depth, with any bound variables

For a finite set `F` of literals and a finite set `B` of variables with sorts, the formulas over `F` and `B` of depth at
most `k` are finitely many up to equivalence in all interpretations (`exists_finite_representatives`).

Bound variables need no bound.  Let the symbols, names, sorts and free variables come from finite sets, and let the
number of arguments of each symbol be bounded.  Numbering the bound variables by depth (`number`) leaves `k` of them, so
the formulas of depth at most `k`, with any bound variables, are finitely many up to equivalence
(`exists_finite_representatives_free`), and they are carried iff there are `k` directed rounds that use `k` variables
besides the free ones, from the assignments cut down to the free variables (`carries_free_iff_rounds`).
-/

set_option autoImplicit false

namespace Cascade.Language.BoundedRounds

open Function Dynamics.Bisimulation DisjointUnion

variable {σ : Signature} {E E' : Type}

/-! ## Fixed depth -/

theorem exists_finite_representatives {F : Set (Lit σ)} {B : Set (ℕ × σ.sort)} (hF : F.Finite) (hB : B.Finite)
    (k : ℕ) : ∃ C : Set (Formula σ), C.Finite ∧ (∀ ψ ∈ C, Over F B ψ ∧ ψ.depth ≤ k) ∧
      ∀ φ : Formula σ, Over F B φ → φ.depth ≤ k → ∃ ψ ∈ C, ∀ (E : Type) (I : Interp σ E) (ρ : Assign E),
        sat I ρ φ ↔ sat I ρ ψ := by
  have := hF.to_subtype
  have := hB.to_subtype
  obtain ⟨C, hC, hC', h⟩ := PositiveModal.exists_finite_representatives F B k
  refine ⟨ofModal '' C, hC.image _, ?_, fun φ hφ hk => ?_⟩
  · rintro _ ⟨χ, hχ, rfl⟩
    exact ⟨over_ofModal.2 (hC' χ hχ).1, (depth_ofModal χ).trans_le (hC' χ hχ).2⟩
  · obtain ⟨χ, hχ, hs⟩ := h _ hφ ((depth_toModal φ true).trans_le hk)
    refine ⟨_, ⟨χ, hχ, rfl⟩, fun E I ρ => ?_⟩
    rw [sat_ofModal, ← hs _ (assignments I), holds_toModal]
    simp

/-! ## Any bound variables -/

/-- The term with its variables replaced along `f`, if `f` is defined at them. -/
def renameTerm (f : ℕ → Option ℕ) : Term → Option Term
  | .var x => (f x).map .var
  | .const c => some (.const c)

/-- The formula with each quantified variable replaced by `N + d`, where `d` is the depth of the formula under the
quantifier, and with its free variables replaced along `f`.  Atoms with a free variable at which `f` is undefined become
false. -/
def number (N : ℕ) : (ℕ → Option ℕ) → Formula σ → Formula σ
  | _, .tt => .tt
  | _, .ff => .ff
  | f, .not φ => .not (number N f φ)
  | f, .and φ ψ => .and (number N f φ) (number N f ψ)
  | f, .or φ ψ => .or (number N f φ) (number N f ψ)
  | f, .rel r ts => (ts.mapM (renameTerm f)).elim .ff (.rel r)
  | f, .eq t u => (renameTerm f t).elim .ff fun t' => (renameTerm f u).elim .ff (.eq t')
  | f, .ex x s φ => .ex (N + φ.depth) s (number N (update f x (some (N + φ.depth))) φ)
  | f, .all x s φ => .all (N + φ.depth) s (number N (update f x (some (N + φ.depth))) φ)

theorem eval_renameTerm (I : Interp σ E) (f : ℕ → Option ℕ) (ρ : Assign E) (t : Term) :
    (renameTerm f t).bind (Term.eval I ρ) = t.eval I fun x => (f x).bind ρ := by
  cases t with
  | var x => cases h : f x <;> simp [renameTerm, Term.eval, h]
  | const c => rfl

theorem evalList_mapM_renameTerm (I : Interp σ E) (f : ℕ → Option ℕ) (ρ : Assign E) (ts : List Term) :
    (ts.mapM (renameTerm f)).bind (Term.evalList I ρ) = Term.evalList I (fun x => (f x).bind ρ) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Term.evalList, ← ih, ← eval_renameTerm]
    cases h : renameTerm f t with
    | none => simp [List.mapM_cons, h]
    | some t' =>
      cases h' : ts.mapM (renameTerm f) with
      | none => cases h'' : t'.eval I ρ <;> simp [List.mapM_cons, h, h', h'']
      | some ts' => simp [List.mapM_cons, h, h', Term.evalList]

theorem depth_number (N : ℕ) (f : ℕ → Option ℕ) (φ : Formula σ) : (number N f φ).depth = φ.depth := by
  induction φ generalizing f with
  | rel r ts => cases h : ts.mapM (renameTerm f) <;> simp [number, h, Formula.depth]
  | eq t u => cases h : renameTerm f t <;> cases h' : renameTerm f u <;> simp [number, h, h', Formula.depth]
  | _ => simp_all [number, Formula.depth]

theorem sat_number (I : Interp σ E) {N : ℕ} {f : ℕ → Option ℕ} {φ : Formula σ}
    (hf : ∀ x y, f x = some y → y < N ∨ N + φ.depth ≤ y) (ρ : Assign E) :
    sat I ρ (number N f φ) ↔ sat I (fun x => (f x).bind ρ) φ := by
  have up {f : ℕ → Option ℕ} {d : ℕ} (hf : ∀ x y, f x = some y → y < N ∨ N + (d + 1) ≤ y) (ρ : Assign E) (x : ℕ)
      (e : E) : (fun z => (update f x (some (N + d)) z).bind (update ρ (N + d) (some e))) =
        update (fun z => (f z).bind ρ) x (some e) := by
    funext z
    rcases eq_or_ne z x with rfl | hz
    · simp
    · rw [update_of_ne hz, update_of_ne hz]
      cases h : f z with
      | none => rfl
      | some y => exact update_of_ne (by have := hf z y h; omega) _ _
  have low {f : ℕ → Option ℕ} {d : ℕ} (hf : ∀ x y, f x = some y → y < N ∨ N + (d + 1) ≤ y) (x : ℕ) :
      ∀ z y, update f x (some (N + d)) z = some y → y < N ∨ N + d ≤ y := by
    intro z y h
    rcases eq_or_ne z x with rfl | hz
    · simp at h; omega
    · rw [update_of_ne hz] at h
      have := hf z y h
      omega
  induction φ generalizing f ρ with
  | tt | ff => rfl
  | not φ ih => exact not_congr (ih hf ρ)
  | and φ ψ ih ih' =>
    simp only [Formula.depth] at hf
    exact and_congr (ih (fun x y h => by have := hf x y h; omega) ρ) (ih' (fun x y h => by have := hf x y h; omega) ρ)
  | or φ ψ ih ih' =>
    simp only [Formula.depth] at hf
    exact or_congr (ih (fun x y h => by have := hf x y h; omega) ρ) (ih' (fun x y h => by have := hf x y h; omega) ρ)
  | rel r ts =>
    simp only [number, sat, ← evalList_mapM_renameTerm]
    cases h : ts.mapM (renameTerm f) <;> simp [sat]
  | eq t u =>
    simp only [number, sat, ← eval_renameTerm]
    cases h : renameTerm f t <;> cases h' : renameTerm f u <;> simp [sat]
  | ex x s φ ih | all x s φ ih =>
    simp only [number, sat, ih (low hf x), up hf]

/-- The literals whose symbol, if any, is in `P` for an atom and in `N` for a negated atom, with names in `c`, variables
in `X`, and at most `l r` arguments for the symbol `r`. -/
def vocab (P N : Set σ.rel) (c : Set ℕ) (l : σ.rel → ℕ) (X : Set ℕ) : Set (Lit σ) :=
  let T : Set Term := .var '' X ∪ .const '' c
  {a | a ∈ lits P N ∧ match a.1 with
    | .inl (r, ts) => ts.length ≤ l r ∧ ∀ t ∈ ts, t ∈ T
    | .inr (t, u) => t ∈ T ∧ u ∈ T}

variable {P Q : Set σ.rel} {c : Set ℕ} {l : σ.rel → ℕ} {X Y : Set ℕ} {S : Set σ.sort}

theorem finite_vocab (hP : P.Finite) (hQ : Q.Finite) (hc : c.Finite) (hX : X.Finite) : (vocab P Q c l X).Finite := by
  have hT : (Term.var '' X ∪ Term.const '' c).Finite := (hX.image _).union (hc.image _)
  have := hT.to_subtype
  have hL (m : ℕ) : {ts : List Term | ts.length ≤ m ∧ ∀ t ∈ ts, t ∈ Term.var '' X ∪ Term.const '' c}.Finite := by
    refine ((List.finite_length_le ↥(Term.var '' X ∪ Term.const '' c) m).image (List.map (↑))).subset ?_
    rintro ts ⟨hm, h⟩
    exact ⟨ts.attach.map fun t => ⟨t.1, h t.1 t.2⟩, by simpa using hm, by simp⟩
  refine (((((hP.union hQ).biUnion fun r _ => (hL (l r)).image (Prod.mk r)).image Sum.inl).union
    ((hT.prod hT).image Sum.inr)).prod Set.finite_univ).subset ?_
  rintro ⟨⟨r, ts⟩ | ⟨t, u⟩, b⟩ ⟨h, h'⟩
  · refine ⟨.inl ⟨_, Set.mem_biUnion (?_ : r ∈ P ∪ Q) ⟨ts, h', rfl⟩, rfl⟩, trivial⟩
    cases b
    exacts [.inr h, .inl h]
  · exact ⟨.inr ⟨_, h', rfl⟩, trivial⟩

theorem renameTerm_mem {f : ℕ → Option ℕ} (hf : ∀ x y, f x = some y → y ∈ Y) {t t' : Term}
    (ht : t ∈ Term.var '' Set.univ ∪ Term.const '' c) (h : renameTerm f t = some t') :
    t' ∈ Term.var '' Y ∪ Term.const '' c := by
  cases t with
  | var x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨y, hf x y hy, rfl⟩
  | const a =>
    cases h
    exact .inr (by simpa using ht)

theorem mapM_renameTerm_mem {f : ℕ → Option ℕ} (hf : ∀ x y, f x = some y → y ∈ Y) {ts ts' : List Term}
    (ht : ∀ t ∈ ts, t ∈ Term.var '' Set.univ ∪ Term.const '' c) (h : ts.mapM (renameTerm f) = some ts') :
    ts'.length = ts.length ∧ ∀ t ∈ ts', t ∈ Term.var '' Y ∪ Term.const '' c := by
  rw [List.mapM_eq_some_iff_forall₂] at h
  refine ⟨h.length_eq.symm, ?_⟩
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.forall_mem_cons] at ht ⊢
    exact ⟨renameTerm_mem hf ht.1 h, ih ht.2⟩

theorem over_number {N : ℕ} {f : ℕ → Option ℕ} {φ : Formula σ} (hf : ∀ x y, f x = some y → y ∈ Y)
    (hY : ∀ d < φ.depth, N + d ∈ Y) (h : Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) φ) :
    Over (vocab P Q c l Y) (Y ×ˢ S) (number N f φ) := by
  have key (b : Bool) (h : (toModal φ b).Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S)) :
      (toModal (number N f φ) b).Over (vocab P Q c l Y) (Y ×ˢ S) := by
    clear * - hf hY h
    induction φ generalizing f b with
    | tt | ff => cases b <;> trivial
    | not φ ih => exact ih hf hY _ (by cases b <;> exact h)
    | and φ ψ ih ih' | or φ ψ ih ih' =>
      simp only [Formula.depth, lt_max_iff] at hY
      cases b <;> exact ⟨ih hf (fun d hd => hY d (.inl hd)) _ h.1, ih' hf (fun d hd => hY d (.inr hd)) _ h.2⟩
    | rel r ts =>
      cases e : ts.mapM (renameTerm f) with
      | none => simp only [number, e]; cases b <;> trivial
      | some ts' =>
        simp only [number, e]
        have h : ((.inl (r, ts), b) : Lit σ) ∈ vocab P Q c l Set.univ := by cases b <;> exact h
        have := mapM_renameTerm_mem hf h.2.2 e
        have : ((.inl (r, ts'), b) : Lit σ) ∈ vocab P Q c l Y :=
          ⟨by cases b <;> exact h.1, this.1.trans_le h.2.1, this.2⟩
        cases b <;> exact this
    | eq t u =>
      cases e : renameTerm f t with
      | none => simp only [number, e]; cases b <;> trivial
      | some t' =>
        cases e' : renameTerm f u with
        | none => simp only [number, e, e']; cases b <;> trivial
        | some u' =>
          simp only [number, e, e']
          have h : ((.inr (t, u), b) : Lit σ) ∈ vocab P Q c l Set.univ := by cases b <;> exact h
          have : ((.inr (t', u'), b) : Lit σ) ∈ vocab P Q c l Y :=
            ⟨by cases b <;> trivial, renameTerm_mem hf h.2.1 e, renameTerm_mem hf h.2.2 e'⟩
          cases b <;> exact this
    | ex x s φ ih | all x s φ ih =>
      have hN : N + φ.depth ∈ Y := hY _ (Nat.lt_succ_self _)
      have hf' : ∀ z y, update f x (some (N + φ.depth)) z = some y → y ∈ Y := by
        intro z y e
        rcases eq_or_ne z x with rfl | hz
        · simp at e; exact e ▸ hN
        · exact hf z y (by rwa [update_of_ne hz] at e)
      cases b <;> exact ⟨⟨hN, h.1.2⟩, ih hf' (fun d hd => hY d (Nat.lt_succ_of_lt hd)) _ h.2⟩
  exact key true h

theorem free_renameTerm {f : ℕ → Option ℕ} {t t' : Term} {y : ℕ} (h : renameTerm f t = some t') (hy : freeT y t') :
    ∃ x, f x = some y := by
  cases t with
  | var x =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨x, hz.trans (congrArg some hy)⟩
  | const a => cases h; exact hy.elim

theorem free_number {N : ℕ} {f : ℕ → Option ℕ} {φ : Formula σ} {y : ℕ} (h : free y (number N f φ)) :
    ∃ x, f x = some y := by
  induction φ generalizing f with
  | tt | ff => exact h.elim
  | not φ ih => exact ih h
  | and φ ψ ih ih' | or φ ψ ih ih' => exact h.elim ih ih'
  | rel r ts =>
    cases e : ts.mapM (renameTerm f) with
    | none => simp [number, e, free] at h
    | some ts' =>
      simp only [number, e] at h
      obtain ⟨t', ht', hy⟩ := h
      induction List.mapM_eq_some_iff_forall₂.1 e with
      | nil => simp at ht'
      | cons h1 h2 ih =>
        rcases List.mem_cons.1 ht' with rfl | ht'
        exacts [free_renameTerm h1 hy, ih (List.mapM_eq_some_iff_forall₂.2 h2) ht']
  | eq t u =>
    cases e : renameTerm f t with
    | none => simp [number, e, free] at h
    | some t' =>
      cases e' : renameTerm f u with
      | none => simp [number, e, e', free] at h
      | some u' =>
        simp only [number, e, e'] at h
        exact h.elim (free_renameTerm e) (free_renameTerm e')
  | ex x s φ ih | all x s φ ih =>
    obtain ⟨z, hz⟩ := ih h.2
    rcases eq_or_ne z x with rfl | hzx
    · exact absurd (by simpa using hz) h.1
    · exact ⟨z, by rwa [update_of_ne hzx] at hz⟩

open Classical in
/-- The identity on `X`, undefined elsewhere. -/
noncomputable def idOn (X : Set ℕ) (x : ℕ) : Option ℕ := if x ∈ X then some x else none

/-- The assignment on `X`; the other variables have no value. -/
noncomputable def cut (X : Set ℕ) (ρ : Assign E) : Assign E := fun x => (idOn X x).bind ρ

theorem idOn_eq_some {x y : ℕ} : idOn X x = some y ↔ x = y ∧ y ∈ X := by
  unfold idOn
  split <;> simp <;> aesop

theorem sat_cut {I : Interp σ E} {ρ : Assign E} {φ : Formula σ} (h : ∀ x, free x φ → x ∈ X) :
    sat I (cut X ρ) φ ↔ sat I ρ φ :=
  sat_congr_free φ _ _ fun x hx => by simp [cut, idOn, h x hx]

theorem sat_number_idOn {N : ℕ} (hN : ∀ x ∈ X, x < N) (I : Interp σ E) (ρ : Assign E) (φ : Formula σ) :
    sat I ρ (number N (idOn X) φ) ↔ sat I (cut X ρ) φ :=
  sat_number I (fun _ y h => .inl (hN y (idOn_eq_some.1 h).2)) ρ

theorem over_number_idOn {N k : ℕ} {φ : Formula σ} (hk : φ.depth ≤ k)
    (h : Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) φ) :
    Over (vocab P Q c l (X ∪ Set.Ico N (N + k))) ((X ∪ Set.Ico N (N + k)) ×ˢ S) (number N (idOn X) φ) :=
  over_number (fun x y h => .inl (idOn_eq_some.1 h).2) (fun d hd => .inr ⟨by omega, by omega⟩) h

theorem vocab_mono (h : X ⊆ Y) : vocab P Q c l X ⊆ vocab P Q c l Y := by
  have hT : Term.var '' X ∪ Term.const '' c ⊆ Term.var '' Y ∪ Term.const '' c :=
    Set.union_subset_union_left _ (Set.image_mono h)
  rintro ⟨⟨r, ts⟩ | ⟨t, u⟩, b⟩ ⟨h1, h2⟩
  · exact ⟨h1, h2.1, fun t ht => hT (h2.2 t ht)⟩
  · exact ⟨h1, hT h2.1, hT h2.2⟩

theorem over_number_univ {N : ℕ} {φ : Formula σ} (h : Over (vocab P Q c l Y) (Y ×ˢ S) φ) :
    Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) (number N (idOn X) φ) :=
  over_number (fun _ _ _ => trivial) (fun _ _ => trivial)
    (PositiveModal.Formula.Over.mono (vocab_mono (Set.subset_univ _)) (Set.prod_mono_left (Set.subset_univ _)) h)

theorem exists_finite_representatives_free (hP : P.Finite) (hQ : Q.Finite) (hc : c.Finite) (hS : S.Finite)
    (hX : X.Finite) (l : σ.rel → ℕ) (k : ℕ) :
    ∃ C : Set (Formula σ), C.Finite ∧
      (∀ ψ ∈ C, Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) ψ ∧ (∀ x, free x ψ → x ∈ X) ∧ ψ.depth ≤ k) ∧
      ∀ φ : Formula σ, Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) φ → (∀ x, free x φ → x ∈ X) → φ.depth ≤ k →
        ∃ ψ ∈ C, ∀ (E : Type) (I : Interp σ E) (ρ : Assign E), sat I ρ φ ↔ sat I ρ ψ := by
  obtain ⟨M, hM⟩ := hX.bddAbove
  have hN : ∀ x ∈ X, x < M + 1 := fun x hx => Nat.lt_succ_of_le (hM hx)
  have hY := hX.union (Set.finite_Ico (M + 1) (M + 1 + k))
  obtain ⟨C, hC, hC', h⟩ := exists_finite_representatives (finite_vocab (l := l) hP hQ hc hY) (hY.prod hS) k
  refine ⟨number (M + 1) (idOn X) '' C, hC.image _, ?_, fun φ hφ hf hk => ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨over_number_univ (hC' ψ hψ).1, fun x hx => (free_number hx).elim fun _ h => (idOn_eq_some.1 h).2,
      (depth_number ..).trans_le (hC' ψ hψ).2⟩
  · obtain ⟨ψ, hψ, hs⟩ := h _ (over_number_idOn hk hφ) ((depth_number ..).trans_le hk)
    refine ⟨_, ⟨ψ, hψ, rfl⟩, fun E I ρ => ?_⟩
    rw [sat_number_idOn hN, ← hs, sat_number_idOn hN, sat_cut hf, sat_cut hf]

theorem carries_free_iff_rounds (hP : P.Finite) (hQ : Q.Finite) (hc : c.Finite) (hS : S.Finite) (hX : X.Finite)
    {N : ℕ} (hN : ∀ x ∈ X, x < N) {k : ℕ} {I : Interp σ E} {J : Interp σ E'} {ρ : Assign E} {ρ' : Assign E'} :
    (∀ φ : Formula σ, Over (vocab P Q c l Set.univ) (Set.univ ×ˢ S) φ → (∀ x, free x φ → x ∈ X) → φ.depth ≤ k →
        sat I ρ φ → sat J ρ' φ) ↔
      PositiveModal.Rounds (vocab P Q c l (X ∪ Set.Ico N (N + k))) ((X ∪ Set.Ico N (N + k)) ×ˢ S)
        (assignments I) (val I) (assignments J) (val J) k (cut X ρ) (cut X ρ') := by
  have hY := hX.union (Set.finite_Ico N (N + k))
  rw [← carries_over_iff_rounds (finite_vocab hP hQ hc hY) (hY.prod hS)]
  constructor
  · rintro h φ ⟨hφ, hk⟩
    rw [← sat_number_idOn hN, ← sat_number_idOn hN]
    exact h _ (over_number_univ hφ) (fun x hx => (free_number hx).elim fun _ h => (idOn_eq_some.1 h).2)
      ((depth_number ..).trans_le hk)
  · intro h φ hφ hf hk
    have := h _ ⟨over_number_idOn hk hφ, (depth_number ..).trans_le hk⟩
    rwa [sat_number_idOn hN, sat_number_idOn hN, sat_cut hf, sat_cut hf, sat_cut hf, sat_cut hf] at this

end Cascade.Language.BoundedRounds
