import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Withdrawal when constituents rest on one another

Each constituent of a finite description has a label (its pattern) and rests on at most one other, without cycles: a
finite labelled forest, given by a parent map.  `types` sends it to the multiset of its rooted dependency types, and two
forests have equal multisets iff a bijection preserves labels and parents (`types_eq_iff`).  Withdrawing a constituent
also removes whatever rests on it, and this acts on the multiset of types (`types_remove`).  Under all such withdrawals
the least reusable summary is that whole multiset (`fut_withdraw_iff`), for any present question that tells the empty
description from the others; the multiset of labels does not suffice (`labels_not_enough`: a source with one copy
resting on it, against two independent constituents).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.DependentWithdrawal

open Cascade.Withdrawal.Ledgers.EntryLedger

variable {A : Type}

/-- Isomorphism types of finite rooted trees with nodes labelled in `A` and at most `n` levels: the label of the root
and the multiset of the types that rest on it directly.  A forest is a multiset of these. -/
def Rooted (A : Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => A × Multiset (Rooted A n)

instance [DecidableEq A] : ∀ n, DecidableEq (Rooted A n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 => by
    have : DecidableEq (Rooted A n) := instDecidableEqRooted n
    exact inferInstanceAs (DecidableEq (A × Multiset (Rooted A n)))

/-- A constituent named by type: the type of its tree and, unless it is the root, its address among those resting on
the root. -/
def Address (A : Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => Rooted A (n + 1) × Option (Address A n)

/-- Withdraw one constituent with the given address, and all that rests on it, directly or not; no effect if there is
none. -/
def withdraw [DecidableEq A] : ∀ {n : ℕ}, Multiset (Rooted A n) → Address A n → Multiset (Rooted A n)
  | 0, M, _ => M
  | _ + 1, M, (τ, none) => M.erase τ
  | _ + 1, M, (τ, some a) => if τ ∈ M then (τ.1, withdraw τ.2 a) ::ₘ M.erase τ else M

/-- The labels of all constituents, with multiplicity. -/
def labels : ∀ {n : ℕ}, Multiset (Rooted A n) → Multiset A
  | 0, _ => 0
  | _ + 1, M => M.bind fun τ => τ.1 ::ₘ labels τ.2

/-! ### Forests given by a parent map -/

section Forest

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The forest with parent map `p` has at most `n` levels: some rank below `n` increases from each constituent to those
resting on it.  Every finite acyclic parent map has such a rank (`levels_of_acyclic`). -/
def Levels (p : X → Option X) (n : ℕ) : Prop :=
  ∃ d : X → ℕ, (∀ x, d x < n) ∧ ∀ x y, p x = some y → d y < d x

/-- `y` is `x` or rests on it, directly or not. -/
def Rests (p : X → Option X) (y x : X) : Prop := Relation.ReflTransGen (fun a b => p a = some b) y x

open Classical in
/-- The types, to `n` levels, of the trees of the forest with labels `t` and parent map `p` whose roots have parent `o`.
At `o = none` this is the multiset of rooted dependency types of the forest. -/
noncomputable def types (p : X → Option X) (t : X → A) : ∀ n, Option X → Multiset (Rooted A n)
  | 0, _ => 0
  | n + 1, o => (Finset.univ.filter (p · = o)).val.map fun x => (t x, types p t n (some x))

private theorem types_succ (p : X → Option X) (t : X → A) (n : ℕ) (o : Option X) [DecidablePred (p · = o)] :
    types p t (n + 1) o =
      (Finset.univ.filter (p · = o)).val.map fun x => ((t x, types p t n (some x)) : Rooted A (n + 1)) := by
  rw [types]
  congr!

/-- `x` is a constituent with address `a`, among the trees whose roots have parent `o`. -/
def Names (p : X → Option X) (t : X → A) : ∀ n, Option X → Address A n → X → Prop
  | 0, _, _, _ => False
  | n + 1, o, (τ, none), x => p x = o ∧ (t x, types p t n (some x)) = τ
  | n + 1, o, (τ, some a), x => ∃ r, p r = o ∧ (t r, types p t n (some r)) = τ ∧ Names p t n (some r) a x

/-- The parent map left when `x` is withdrawn with all that rests on it. -/
def remove (p : X → Option X) (x : X) (y : {y // ¬ Rests p y x}) : Option {y // ¬ Rests p y x} :=
  (p y).pmap Subtype.mk fun _ hz h => y.2 (.head hz h)

theorem levels_of_acyclic (p : X → Option X) (h : ∀ x, ¬ Relation.TransGen (fun a b => p a = some b) x x) :
    Levels p (Fintype.card X) := by
  classical
  refine ⟨fun x => (Finset.univ.filter (Relation.TransGen (fun a b => p a = some b) x)).card, fun x => ?_,
    fun x y hxy => ?_⟩
  · exact Finset.card_lt_univ_of_notMem (x := x) (by simpa using h x)
  · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨y, by simpa using .single hxy, by simpa using h y⟩)
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact .head hxy hz

omit [Fintype X] in
private theorem Levels.acyclic {p : X → Option X} {n : ℕ} (h : Levels p n) {x y : X} (hxy : p x = some y)
    (hyx : Rests p y x) : False := by
  obtain ⟨d, -, hd⟩ := h
  have : d x ≤ d y := by
    clear hxy
    induction hyx with
    | refl => exact le_rfl
    | tail _ h ih => exact (hd _ _ h).le.trans ih
  exact absurd (hd _ _ hxy) this.not_gt

omit [Fintype X] in
private theorem Levels.sibling {p : X → Option X} {n : ℕ} (h : Levels p n) {x r y : X} (hr : Rests p x r)
    (hy : Rests p x y) (e : p r = p y) : r = y := by
  have key {r y : X} (hry : Rests p r y) (e : p r = p y) : r = y := by
    rcases Relation.ReflTransGen.cases_head hry with rfl | ⟨z, hz, hzy⟩
    · rfl
    · exact (h.acyclic (e ▸ hz) hzy).elim
  rcases Relation.ReflTransGen.total_of_right_unique (fun a b c hb hc => Option.some.inj (hb.symm.trans hc)) hr hy
    with h | h
  · exact key h e
  · exact (key h e.symm).symm

private theorem types_map {p : X → Option X} {t : X → A} {q : Y → Option Y} {u : Y → A} (e : Y ↪ X)
    (hp : ∀ y, p (e y) = (q y).map e) (ht : ∀ y, t (e y) = u y) (C : Option Y → Prop)
    (hC : ∀ o, C o → ∀ x, p x = o.map e → ∃ y, e y = x ∧ C (some y)) :
    ∀ n o, C o → types q u n o = types p t n (o.map e)
  | 0, _, _ => rfl
  | n + 1, o, ho => by
    classical
    have : Finset.univ.filter (p · = o.map e) = (Finset.univ.filter (q · = o)).map e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hx
        obtain ⟨y, rfl, -⟩ := hC o ho x hx
        exact ⟨y, Option.map_injective e.injective ((hp y).symm.trans hx), rfl⟩
      · rintro ⟨y, rfl, rfl⟩; exact hp y
    rw [types, types, this, Finset.map_val]
    refine (Multiset.map_congr rfl fun y hy => ?_).trans (Multiset.map_map _ _ _).symm
    obtain ⟨y', h, hy'⟩ := hC o ho (e y) ((hp y).trans (congrArg _ (by simpa using hy)))
    obtain rfl := e.injective h
    exact Prod.ext (ht _).symm (types_map e hp ht C hC n (some y') hy')

private theorem exists_match (p : X → Option X) (t : X → A) (q : Y → Option Y) (u : Y → A) (n : ℕ) (o : Option X)
    (o' : Option Y) (h : types p t (n + 1) o = types q u (n + 1) o') :
    ∃ g : {x // p x = o} ≃ {y // q y = o'}, ∀ x : {x // p x = o}, t x = u (g x) ∧
      types p t n (some x.1) = types q u n (some (g x).1) := by
  classical
  have sub {Z : Type} [Fintype Z] (r : Z → Option Z) (v : Z → A) (o : Option Z) : types r v (n + 1) o =
      (Finset.univ : Finset {x // r x = o}).val.map fun x : {x // r x = o} => (v x, types r v n (some x.1)) := by
    have : (Finset.univ.filter (r · = o)).val = (Finset.univ : Finset {x // r x = o}).val.map Subtype.val := by
      rw [← Finset.subtype_univ]
      exact congrArg Finset.val (Finset.subtype_map (r · = o)).symm
    rw [types, this]
    exact Multiset.map_map _ _ _
  rw [sub, sub] at h
  let f (x : {x // p x = o}) : Rooted A (n + 1) := (t x, types p t n (some x.1))
  let f' (y : {y // q y = o'}) : Rooted A (n + 1) := (u y, types q u n (some y.1))
  have fib (c : Rooted A (n + 1)) : Nonempty ({x // f x = c} ≃ {y // f' y = c}) := by
    refine Fintype.card_eq.1 ?_
    have : (Finset.univ.val.map f).count c = (Finset.univ.val.map f').count c := congrArg _ h
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := c)]
    exact this
  exact ⟨.ofFiberEquiv fun c => (fib c).some, fun x : {x // p x = o} =>
    Prod.ext_iff.1 (Equiv.ofFiberEquiv_map (fun c => (fib c).some) x).symm⟩

/-- Pairs matched from the roots down by given bijections, with the number of levels left from them on. -/
private inductive Match (p : X → Option X) (t : X → A) (q : Y → Option Y) (u : Y → A) (n : ℕ)
    (g : ∀ m o o', types p t (m + 1) o = types q u (m + 1) o' → ({x // p x = o} ≃ {y // q y = o'})) :
    ℕ → Option X → Option Y → Prop
  | root : Match p t q u n g n none none
  | step {m : ℕ} {o : Option X} {o' : Option Y} (h : types p t (m + 1) o = types q u (m + 1) o') (x : {x // p x = o}) :
      Match p t q u n g (m + 1) o o' → Match p t q u n g m (some x) (some (g m o o' h x))

theorem types_eq_iff {p : X → Option X} {q : Y → Option Y} {n : ℕ} (hp : Levels p n) (hq : Levels q n) (t : X → A)
    (u : Y → A) : types p t n none = types q u n none ↔
      ∃ e : X ≃ Y, (∀ x, u (e x) = t x) ∧ ∀ x, q (e x) = (p x).map e := by
  classical
  constructor
  · intro H
    choose g hg using exists_match p t q u
    have inv {m o o'} (h : Match p t q u n g m o o') : types p t m o = types q u m o' := by
      cases h with
      | root => exact H
      | step h x _ => exact (hg _ _ _ h x).2
    have fn {m o o'} (h : Match p t q u n g m o o') : ∀ {m₂ o₂}, Match p t q u n g m₂ o o₂ → m = m₂ ∧ o' = o₂ := by
      induction h with
      | root => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
      | @step m o o' h x _ ih =>
        intro m₂ o₂ h₂
        generalize hz : some x.1 = z at h₂
        cases h₂ with
        | root => cases hz
        | @step _ o₃ o₄ h' x' k =>
          obtain ⟨x, rfl⟩ := x
          obtain ⟨x', rfl⟩ := x'
          obtain rfl := Option.some.inj hz
          obtain ⟨hm, rfl⟩ := ih k
          obtain rfl := Nat.succ.inj hm
          exact ⟨rfl, rfl⟩
    have inj {m o o'} (h : Match p t q u n g m o o') : ∀ {m₂ o₂}, Match p t q u n g m₂ o₂ o' → m = m₂ ∧ o = o₂ := by
      induction h with
      | root => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
      | @step m o o' h x _ ih =>
        intro m₂ o₂ h₂
        generalize hz : some (g m o o' h x).1 = z at h₂
        cases h₂ with
        | root => cases hz
        | @step _ o₃ o₄ h' x' k =>
          have e := Option.some.inj hz
          obtain rfl : o' = o₄ := by rw [← (g m o o' h x).2, e, (g _ _ _ h' x').2]
          obtain ⟨hm, rfl⟩ := ih k
          obtain rfl := Nat.succ.inj hm
          exact ⟨rfl, congrArg (some ·.1) ((g _ _ _ h).injective (Subtype.ext e))⟩
    obtain ⟨d, hd, hdp⟩ := hp
    obtain ⟨d', hd', hdq⟩ := hq
    have total (k : ℕ) : ∀ x, d x = k → ∃ m y, Match p t q u n g m (some x) (some y) ∧ n ≤ m + d x + 1 := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rintro x rfl
        have : ∃ m o', Match p t q u n g (m + 1) (p x) o' ∧ n ≤ m + d x + 1 := by
          have hn := hd x
          cases hx : p x with
          | none => exact ⟨n - 1, none, by rw [Nat.sub_add_cancel (by omega)]; exact .root, by omega⟩
          | some z =>
            have hz := hdp x z hx
            obtain ⟨m, y, hm, hle⟩ := ih _ hz z rfl
            obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            exact ⟨m, _, hm, by omega⟩
        obtain ⟨m, o', hm, hle⟩ := this
        exact ⟨m, _, .step (inv hm) ⟨x, rfl⟩ hm, hle⟩
    have onto (k : ℕ) : ∀ y, d' y = k → ∃ m x, Match p t q u n g m (some x) (some y) ∧ n ≤ m + d' y + 1 := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rintro y rfl
        have : ∃ m o, Match p t q u n g (m + 1) o (q y) ∧ n ≤ m + d' y + 1 := by
          have hn := hd' y
          cases hy : q y with
          | none => exact ⟨n - 1, none, by rw [Nat.sub_add_cancel (by omega)]; exact .root, by omega⟩
          | some z =>
            have hz := hdq y z hy
            obtain ⟨m, x, hm, hle⟩ := ih _ hz z rfl
            obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            exact ⟨m, _, hm, by omega⟩
        obtain ⟨m, o, hm, hle⟩ := this
        refine ⟨m, ((g m o (q y) (inv hm)).symm ⟨y, rfl⟩).1, ?_, hle⟩
        simpa using Match.step (inv hm) ((g m o (q y) (inv hm)).symm ⟨y, rfl⟩) hm
    choose m e he _ using fun x => total _ x rfl
    have par {m} : ∀ {o o'}, Match p t q u n g m o o' → o' = o.map e
      | none, _, k => (fn k .root).2
      | some z, _, k => (fn k (he z)).2
    have key (x) : u (e x) = t x ∧ q (e x) = (p x).map e := by
      have hx := he x
      generalize h₁ : some x = z at hx
      generalize h₂ : some (e x) = z' at hx
      cases hx with
      | root => cases h₁
      | @step _ o o' h x' k =>
        obtain ⟨x', rfl⟩ := x'
        obtain rfl := Option.some.inj h₁
        have h₂ := Option.some.inj h₂
        exact ⟨(congrArg u h₂).trans (hg _ _ _ h _).1.symm, (congrArg q h₂).trans ((g _ _ _ h _).2.trans (par k))⟩
    refine ⟨.ofBijective e ⟨fun x x' h => ?_, fun y => ?_⟩, fun x => (key x).1, fun x => (key x).2⟩
    · have := he x'
      rw [← h] at this
      exact Option.some.inj (inj (he x) this).2
    · obtain ⟨_, x, h, -⟩ := onto _ y rfl
      exact ⟨x, Option.some.inj (fn (he x) h).2⟩
  · rintro ⟨e, ht, he⟩
    exact types_map e.symm.toEmbedding (o := none) (C := fun _ => True)
      (fun y => by
        obtain ⟨x, rfl⟩ := e.surjective y
        simp [he])
      (fun y => by simp [← ht]) (fun _ _ x _ => ⟨e x, by simp, trivial⟩) n trivial |>.symm

theorem exists_names {p : X → Option X} {n : ℕ} (hp : Levels p n) (t : X → A) (x : X) :
    ∃ a, Names p t n none a x := by
  obtain ⟨d, hd, hdp⟩ := hp
  have up {y : X} (hy : Rests p x y) : d y ≤ d x ∧ ∀ k, d x ≤ k + d y → ∃ a, Names p t (k + 1) (p y) a x := by
    induction hy with
    | refl => exact ⟨le_rfl, fun k _ => ⟨(_, none), rfl, rfl⟩⟩
    | @tail y z _ hz ih =>
      have := hdp y z hz
      refine ⟨by omega, fun k hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨a, ha⟩ := ih.2 k (by omega)
      exact ⟨(_, some a), z, rfl, rfl, hz ▸ ha⟩
  have root (k : ℕ) : ∀ y, d y = k → Rests p x y → ∃ r, Rests p x r ∧ p r = none := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro y rfl hy
      cases h : p y with
      | none => exact ⟨y, hy, h⟩
      | some z => exact ih _ (hdp y z h) z rfl (hy.tail h)
  obtain ⟨r, hr, h⟩ := root _ x rfl .refl
  have hx := hd x
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h ▸ (up hr).2 n (by omega)

private theorem Names.rests {p : X → Option X} {t : X → A} {x : X} :
    ∀ {n : ℕ} {o : Option X} {a : Address A n}, Names p t n o a x → ∃ r, p r = o ∧ Rests p x r
  | _ + 1, _, (_, none), h => ⟨x, h.1, .refl⟩
  | _ + 1, _, (_, some _), ⟨r, hr, _, h⟩ => by
    obtain ⟨s, hs, h⟩ := h.rests
    exact ⟨r, hr, h.tail hs⟩

theorem withdraw_of_not_names [DecidableEq A] (p : X → Option X) (t : X → A) :
    ∀ (n : ℕ) (o : Option X) (a : Address A n), (∀ x, ¬ Names p t n o a x) →
      withdraw (types p t n o) a = types p t n o
  | 0, _, _, _ => rfl
  | n + 1, o, (τ, none), h => Multiset.erase_of_notMem fun hτ => by
    obtain ⟨x, hx, hτ⟩ := Multiset.mem_map.1 hτ
    exact h x ⟨by simpa using hx, hτ⟩
  | n + 1, o, (τ, some a), h => by
    rw [withdraw]
    split
    · rename_i hτ
      obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 hτ
      have := withdraw_of_not_names p t n (some r) a fun x hx => h x ⟨r, by simpa using hr, e, hx⟩
      rw [← congrArg Prod.snd e, this, show (τ.1, types p t n (some r)) = τ from e ▸ rfl]
      exact Multiset.cons_erase hτ
    · rfl

theorem types_remove [DecidableEq A] {p : X → Option X} {n : ℕ} (hp : Levels p n) (t : X → A) {x : X}
    [Fintype {y // ¬ Rests p y x}] {a : Address A n} (h : Names p t n none a x) :
    types (remove p x) (fun y => t y) n none = withdraw (types p t n none) a := by
  classical
  let e : {y // ¬ Rests p y x} ↪ X := .subtype _
  have he (y) : p (e y) = (remove p x y).map e := by
    change p y.1 = _
    rw [remove, Option.map_pmap]
    simp [e]
  have intact (m : ℕ) (y : {y // ¬ Rests p y x}) (hy : ¬ Rests p x y) :
      types (remove p x) (fun y => t y) m (some y) = types p t m (some y.1) := by
    refine types_map e he (fun _ => rfl) (fun o => ∃ z : {y // ¬ Rests p y x}, o = some z ∧ ¬ Rests p x z) ?_ m _
      ⟨y, rfl, hy⟩
    rintro _ ⟨y, rfl, hy⟩ z hz
    refine ⟨⟨z, fun h => ?_⟩, rfl, _, rfl, fun h => hy (h.tail hz)⟩
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, hw, hwx⟩
    · exact hy (.single hz)
    · obtain rfl : y.1 = w := Option.some.inj (hz.symm.trans hw)
      exact y.2 hwx
  have kept {o : Option {y // ¬ Rests p y x}} {z : X} (hz : p z = o.map e) (hne : z ≠ x) : ¬ Rests p z x := fun h => by
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, hw, hwx⟩
    · exact hne rfl
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (hz.symm.trans hw)
      exact y.2 hwx
  have kids {o : Option {y // ¬ Rests p y x}} (y) : p (e y) = o.map e ↔ remove p x y = o := by
    rw [he, (Option.map_injective e.injective).eq_iff]
  have main (m : ℕ) : ∀ (o : Option {y // ¬ Rests p y x}) (a : Address A m), Names p t m (o.map e) a x →
      types (remove p x) (fun y => t y) m o = withdraw (types p t m (o.map e)) a := by
    induction m with
    | zero => exact fun _ _ h => h.elim
    | succ m ih =>
      rintro o ⟨τ, _ | a⟩ h
      · obtain ⟨hx, rfl⟩ := h
        have hK : (Finset.univ.filter (p · = o.map e)).erase x =
            (Finset.univ.filter (remove p x · = o)).map e := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun ⟨hne, hz⟩ => ⟨⟨z, kept hz hne⟩, (kids _).1 hz, rfl⟩, ?_⟩
          rintro ⟨y, hy, rfl⟩
          exact ⟨fun h => y.2 (by rw [show y.1 = x from h]; exact .refl), (kids y).2 hy⟩
        let F (z : X) : Rooted A (m + 1) := (t z, types p t m (some z))
        change _ = (types p t (m + 1) (o.map e)).erase (F x)
        rw [types_succ, types_succ]
        refine Eq.trans ?_ (Multiset.map_erase_of_mem F _ (by simpa using hx))
        rw [← Finset.erase_val, hK, Finset.map_val]
        refine (Multiset.map_congr (g := F ∘ e) rfl fun y hy => congrArg (Prod.mk (t y)) (intact m y fun h => ?_)).trans
          (Multiset.map_map F e _).symm
        have := hp.sibling .refl h (hx.trans ((kids y).2 (by simpa using hy)).symm)
        exact y.2 (this ▸ .refl)
      · obtain ⟨r, hr, rfl, h⟩ := h
        obtain ⟨s, hs, hxs⟩ := h.rests
        have hxr : Rests p x r := hxs.tail hs
        have hne {z : X} (hz : p z = o.map e) : z ≠ x := by
          rintro rfl
          obtain rfl := hp.sibling .refl hxr (hz.trans hr.symm)
          exact hp.acyclic hs hxs
        have hK : Finset.univ.filter (p · = o.map e) = (Finset.univ.filter (remove p x · = o)).map e := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hz => ⟨⟨z, kept hz (hne hz)⟩, (kids _).1 hz, rfl⟩, fun ⟨y, hy, hyz⟩ => hyz ▸ (kids y).2 hy⟩
        obtain ⟨r, rfl⟩ : ∃ r', e r' = r := ⟨⟨r, kept hr (hne hr)⟩, rfl⟩
        have hr' : r ∈ Finset.univ.filter (remove p x · = o) := by simpa using (kids r).1 hr
        have hv : (Finset.univ.filter (remove p x · = o)).val =
            r ::ₘ ((Finset.univ.filter (remove p x · = o)).erase r).val := by
          rw [Finset.erase_val, Multiset.cons_erase hr']
        let F (y : {y // ¬ Rests p y x}) : Rooted A (m + 1) := (t y, types p t m (some y.1))
        have hF : types p t (m + 1) (o.map e) =
            F r ::ₘ ((Finset.univ.filter (remove p x · = o)).erase r).val.map F := by
          rw [types_succ, hK, Finset.map_val, ← Multiset.map_cons, ← hv]
          exact Multiset.map_map _ _ _
        rw [hF]
        refine Eq.trans ?_ (if_pos (Multiset.mem_cons_self _ _)).symm
        rw [types_succ, hv, Multiset.map_cons]
        refine (congrArg₂ _ (congrArg (Prod.mk (t r)) (ih (some r) a h))
          (Multiset.map_congr (g := F) rfl fun y hy => ?_)).trans
          (congrArg (Multiset.cons (((F r).1, withdraw (F r).2 a) : Rooted A (m + 1)))
            (Multiset.erase_cons_head (F r) _).symm)
        obtain ⟨hyr, hy⟩ := Finset.mem_erase.1 hy
        refine Prod.ext rfl (intact m y fun h => hyr (e.injective ?_))
        exact hp.sibling h hxr (((kids y).2 (by simpa using hy)).trans hr.symm)
  exact main n none a h

end Forest

theorem fut_withdraw_iff [DecidableEq A] {O : Type} {n : ℕ} (obs : Multiset (Rooted A n) → O)
    (hobs : ∀ M, obs M = obs 0 → M = 0) (M N : Multiset (Rooted A n)) :
    Fut withdraw obs Set.univ M N ↔ M = N := by
  refine ⟨fun h => ?_, fun h _ _ => h ▸ rfl⟩
  match n with
  | 0 => exact Multiset.ext' fun τ => τ.elim
  | n + 1 =>
    have roots (w : List (Rooted A (n + 1))) (K : Multiset (Rooted A (n + 1))) :
        runOps withdraw K (w.map (·, none)) = K - w := by
      induction w generalizing K with
      | nil => exact (tsub_zero K).symm
      | cons τ w ih => rw [← Multiset.cons_coe, Multiset.sub_cons]; exact ih _
    have le (K L : Multiset (Rooted A (n + 1))) (h : Fut withdraw obs Set.univ K L) : L ≤ K := by
      have := h (K.toList.map (·, none)) fun _ _ => trivial
      rw [roots, roots, Multiset.coe_toList, tsub_self] at this
      exact tsub_eq_zero_iff_le.1 (hobs _ this.symm)
    exact le_antisymm (le N M fun w hw => (h w hw).symm) (le M N h)

theorem labels_not_enough [DecidableEq A] (T : A) :
    let leaf : Rooted A 1 := (T, 0)
    let source : Rooted A 2 := (T, {leaf})
    let single : Rooted A 2 := (T, 0)
    labels {source} = {T, T} ∧ labels {single, single} = {T, T} ∧
      labels (withdraw {source} (source, none)) = 0 ∧
      labels (withdraw {single, single} (single, none)) = {T} := by
  exact ⟨rfl, rfl, congrArg labels (Multiset.erase_cons_head _ _), congrArg labels (Multiset.erase_cons_head _ _)⟩

end Cascade.Language.PatternSummaries.DependentWithdrawal
