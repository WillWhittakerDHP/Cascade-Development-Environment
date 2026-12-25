import Cascade.FinHigraph
import Cascade.Language.Sandwich
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# One higraph for the certain and the possible routes of a resolved presentation

The certain routes of a structurally sound, resolved presentation are the routes of its least completion and the
possible ones those of its greatest (`Cascade.Language.Completions.sandwich`).  One higraph shows both.  Each referent
is a blob containing its leaves in the two completions, the edges are the connections of the completions, and one
further blob `known` contains the leaves of the least completion.  A route is possible iff a walk joins the interiors
of the two blobs, and certain iff such a walk starts inside `known` (`exists_higraph_routes`).

For one source and one target, in any structurally sound presentation with a completion, a higraph with a separate path
of the least certain length for each pair gives the certain routes (`exists_higraph_certain`).  For lists of several
targets, `Form.Pres.Open.Unresolved.no_single_reading` is an unresolved presentation whose certain routes are given by
no single reachability.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres FinHigraph

/-- A walk of `1 … ℓ` edges from a blob strictly inside `X` where `start` holds to a blob strictly inside `Y`. -/
def BlobRoute {n : ℕ} (H : FinHigraph n) (start : Fin n → Prop) (X Y : Fin n) (ℓ : ℕ) : Prop :=
  ∃ x y k, start x ∧ H.SubPlus X x ∧ H.SubPlus Y y ∧ 1 ≤ k ∧ k ≤ ℓ ∧ H.Walk k x y

theorem exists_higraph_ans {P : Pres} (hs : P.struct = true) {G : Bool → Comp} (hG : ∀ c, P.Completes (G c)) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n) (known : Fin n), H.Acyclic ∧ ∀ S T ℓ,
      (P.Ans (G false) S T ℓ ↔ ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (H.SubPlus known) (place s) (place t) ℓ) ∧
      ((∃ c, P.Ans (G c) S T ℓ) ↔ ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (fun _ => True) (place s) (place t) ℓ) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P.refs ++ (G false).leaves ++ (G true).leaves, a < m + 1 :=
    ⟨_, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  have hl : ∀ c, ∀ a ∈ (G c).leaves, a < m + 1 := by
    rintro (_ | _) a ha <;> exact hm a (by simp [ha])
  let B := Fin (m + 1) ⊕ (Bool × Fin (m + 1)) ⊕ Unit
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let Q : B → B → Prop := fun
    | .inl x, .inr (.inl (c, a)) => a.1 ∈ (G c).leaves ∧ P.den (G c) x a
    | .inr (.inr _), .inr (.inl (c, _)) => c = false
    | _, _ => False
  let R : B → B → Prop := fun
    | .inr (.inl (c, a)), .inr (.inl (d, b)) => c = d ∧ (a.1, b.1) ∈ (G c).E
    | _, _ => False
  let H : FinHigraph (Fintype.card B) :=
    ⟨fun i => (List.finRange _).filter fun j => Q (e i) (e j), fun _ _ => 0,
      (List.finRange _ ×ˢ List.finRange _).filter fun p => R (e p.1) (e p.2)⟩
  have hsub : ∀ i j, H.SubRel i j ↔ Q (e i) (e j) := fun i j => by simp [SubRel, H]
  have hedge : ∀ i j, (i, j) ∈ H.edge ↔ R (e i) (e j) := fun i j => by simp [H]
  have hplus : ∀ i j, H.SubPlus i j ↔ Q (e i) (e j) := fun i j => by
    refine ⟨fun h => ?_, fun h => .single ((hsub i j).2 h)⟩
    rcases Relation.TransGen.head'_iff.1 h with ⟨k, hk, hkj⟩
    rcases hkj.cases_head with rfl | ⟨l, hl, -⟩
    · exact (hsub _ _).1 hk
    · have h1 := (hsub _ _).1 hk
      have h2 := (hsub _ _).1 hl
      revert h1 h2
      rcases e i with _ | _ | _ <;> rcases e k with _ | _ | _ <;> rcases e l with _ | _ | _ <;> simp [Q]
  let leaf : Bool → Fin (m + 1) → Fin (Fintype.card B) := fun c a => e.symm (.inr (.inl (c, a)))
  let place : ℕ → Fin (Fintype.card B) := fun s =>
    if h : s < m + 1 then e.symm (.inl ⟨s, h⟩) else leaf true 0
  let known : Fin (Fintype.card B) := e.symm (.inr (.inr ()))
  have hplace : ∀ s i, H.SubPlus (place s) i ↔ ∃ c a, i = leaf c a ∧ a.1 ∈ (G c).leaves ∧ P.den (G c) s a := by
    intro s i
    obtain ⟨b, rfl⟩ := e.symm.surjective i
    rw [hplus]
    by_cases h : s < m + 1
    · simp only [place, leaf, h, dite_true, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
      rcases b with _ | ⟨c, a⟩ | _
      · exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
      · exact ⟨fun h => ⟨c, a, rfl, h⟩, by rintro ⟨_, _, ⟨⟩, h⟩; exact h⟩
      · exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
    · rcases b with _ | ⟨c, a⟩ | _ <;> simp only [place, leaf, h, Q, dite_false, Equiv.apply_symm_apply, false_iff] <;>
        rintro ⟨c', a', -, ha, o, ho, hx⟩ <;>
        exact h (hm s (by simp [(P.struct_up hs (P.mem_refs_of_isHolder ((hG c').own _ ha o ho).1) hx).1]))
  have hknown : ∀ c a, H.SubPlus known (leaf c a) ↔ c = false := fun c a => by simp [hplus, known, leaf, Q]
  have walk : ∀ {c k} {a b : ℕ} (w : _root_.Form.Walk (G c).E k a b) (ha : a < m + 1) (hb : b < m + 1),
      H.Walk k (leaf c ⟨a, ha⟩) (leaf c ⟨b, hb⟩) := by
    intro c k
    induction k with
    | zero => intro a b w ha hb; cases w; exact .nil _
    | succ k ih =>
      intro a b w ha hb
      obtain ⟨d, w', h⟩ := w.unsnoc
      exact .snoc (ih w' ha (hl c _ ((hG c).edges _ h).1)) ((hedge _ _).2 (by simp [leaf, R, h]))
  have unwalk : ∀ {k i j}, H.Walk k i j → ∀ c a, i = leaf c a → ∃ b, j = leaf c b ∧ _root_.Form.Walk (G c).E k a b := by
    intro k i j w
    induction w with
    | nil => exact fun c a h => ⟨a, h, .nil _⟩
    | @snoc _ _ y z _ h ih =>
      intro c a ha
      obtain ⟨b, rfl, w'⟩ := ih c a ha
      obtain ⟨z, rfl⟩ := e.symm.surjective z
      have h' := (hedge _ _).1 h
      rcases z with _ | ⟨d, b'⟩ | _ <;> simp only [leaf, R, Equiv.apply_symm_apply] at h'
      obtain ⟨rfl, h'⟩ := h'
      exact ⟨b', rfl, w'.snoc h'⟩
  have enter : ∀ {c S T ℓ}, P.Ans (G c) S T ℓ → ∃ s ∈ S, ∃ t ∈ T, ∃ a,
      BlobRoute H (· = leaf c a) (place s) (place t) ℓ := by
    intro c S T ℓ h
    obtain ⟨a, b, k, ⟨⟨s, hsS, hsa⟩, ha⟩, ⟨⟨t, htT, htb⟩, hb⟩, h1, h2, w⟩ := (P.RouteP_leaves (hG c)).1 h
    exact ⟨s, hsS, t, htT, ⟨a, hl c a ha⟩, _, _, k, rfl, (hplace _ _).2 ⟨c, _, rfl, ha, hsa⟩,
      (hplace _ _).2 ⟨c, ⟨b, hl c b hb⟩, rfl, hb, htb⟩, h1, h2, walk w _ _⟩
  have back : ∀ {start S T s t ℓ}, s ∈ S → t ∈ T → BlobRoute H start (place s) (place t) ℓ →
      ∃ c a, start (leaf c a) ∧ P.Ans (G c) S T ℓ := by
    rintro start S T s t ℓ hsS htT ⟨x, y, k, hx, hsx, hty, h1, h2, w⟩
    obtain ⟨c, a, rfl, -, hsa⟩ := (hplace _ _).1 hsx
    obtain ⟨b, rfl, w'⟩ := unwalk w c a rfl
    obtain ⟨d, b', hb, -, htb⟩ := (hplace _ _).1 hty
    simp only [leaf, EmbeddingLike.apply_eq_iff_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨c, a, hx, a, b, k, ⟨s, hsS, hsa⟩, ⟨t, htT, htb⟩, h1, h2, w'⟩
  refine ⟨_, H, place, known, fun x h => ?_, fun S T ℓ => ⟨⟨fun h => ?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · have := (hplus x x).1 h
    revert this
    rcases e x with _ | _ | _ <;> simp [Q]
  · obtain ⟨s, h1, t, h2, a, x, y, k, rfl, h⟩ := enter h
    exact ⟨s, h1, t, h2, _, y, k, (hknown _ _).2 rfl, h⟩
  · rintro ⟨s, h1, t, h2, h⟩
    obtain ⟨c, a, hc, h⟩ := back h1 h2 h
    exact (hknown c a).1 hc ▸ h
  · rintro ⟨c, h⟩
    obtain ⟨s, h1, t, h2, a, x, y, k, -, h⟩ := enter h
    exact ⟨s, h1, t, h2, x, y, k, trivial, h⟩
  · rintro ⟨s, h1, t, h2, h⟩
    obtain ⟨c, a, -, h⟩ := back h1 h2 h
    exact ⟨c, h⟩

theorem exists_higraph_routes {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n) (known : Fin n), H.Acyclic ∧ ∀ S T ℓ,
      ((∀ G, P.Completes G → P.Ans G S T ℓ) ↔
        ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (H.SubPlus known) (place s) (place t) ℓ) ∧
      ((∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔
        ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (fun _ => True) (place s) (place t) ℓ) := by
  have hb := P.bot_completes hr
  obtain ⟨h1, h2⟩ := P.nonempty_iff.1 ⟨_, hb⟩
  obtain ⟨n, H, place, known, ha, h⟩ := exists_higraph_ans hs (G := fun c => bif c then P.top else P.bot)
    (by rintro (_ | _); exacts [hb, P.top_completes h1 h2])
  refine ⟨n, H, place, known, ha, fun S T ℓ => ?_⟩
  obtain ⟨hall, hex⟩ := Language.Completions.sandwich hs hr S T ℓ
  refine ⟨hall.trans (h S T ℓ).1, hex.trans (Iff.trans ⟨fun h => ⟨true, h⟩, ?_⟩ (h S T ℓ).2)⟩
  rintro ⟨_ | _, h⟩
  exacts [P.ans_top hb h, h]

theorem exists_higraph_lengths {m : ℕ} (d : ℕ → ℕ → ℕ) (hd : ∀ s t, d s t ≠ 0 → s < m ∧ t < m) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n), H.Acyclic ∧ ∀ s t ℓ,
      BlobRoute H (fun _ => True) (place s) (place t) ℓ ↔ d s t ≠ 0 ∧ d s t ≤ ℓ := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, ∀ s t, d s t < L + 1 := by
    refine ⟨∑ s ∈ Finset.range m, ∑ t ∈ Finset.range m, d s t, fun s t => Nat.lt_succ_of_le ?_⟩
    by_cases h : d s t = 0
    · omega
    · obtain ⟨h1, h2⟩ := hd s t h
      exact (Finset.single_le_sum (f := fun t => d s t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h2)).trans
        (Finset.single_le_sum (f := fun s => ∑ t ∈ Finset.range m, d s t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 h1))
  let B := Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1) × Fin (L + 1))
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let Q : B → B → Prop := fun
    | .inl x, .inr (a, b, i) => (x = a ∧ i.1 = 0) ∨ (x = b ∧ i.1 = d a b)
    | _, _ => False
  let R : B → B → Prop := fun
    | .inr (a, b, i), .inr (a', b', j) => a = a' ∧ b = b' ∧ j.1 = i.1 + 1
    | _, _ => False
  let H : FinHigraph (Fintype.card B) :=
    ⟨fun i => (List.finRange _).filter fun j => Q (e i) (e j), fun _ _ => 0,
      (List.finRange _ ×ˢ List.finRange _).filter fun p => R (e p.1) (e p.2)⟩
  have hsub : ∀ i j, H.SubRel i j ↔ Q (e i) (e j) := fun i j => by simp [SubRel, H]
  have hedge : ∀ i j, (i, j) ∈ H.edge ↔ R (e i) (e j) := fun i j => by simp [H]
  have hplus : ∀ i j, H.SubPlus i j ↔ Q (e i) (e j) := fun i j => by
    refine ⟨fun h => ?_, fun h => .single ((hsub i j).2 h)⟩
    rcases Relation.TransGen.head'_iff.1 h with ⟨k, hk, hkj⟩
    rcases hkj.cases_head with rfl | ⟨l, hl, -⟩
    · exact (hsub _ _).1 hk
    · have h1 := (hsub _ _).1 hk
      have h2 := (hsub _ _).1 hl
      revert h1 h2
      rcases e i with _ | _ <;> rcases e k with _ | _ <;> rcases e l with _ | _ <;> simp [Q]
  let pt : Fin (m + 1) → Fin (m + 1) → Fin (L + 1) → Fin (Fintype.card B) := fun a b i => e.symm (.inr (a, b, i))
  let cap : ℕ → Fin (m + 1) := fun s => ⟨min s m, by omega⟩
  have hcap : ∀ s t, d (cap s).1 (cap t).1 ≠ 0 → (cap s).1 = s ∧ (cap t).1 = t := fun s t h => by
    have := hd _ _ h
    simp only [cap] at this ⊢
    omega
  have hcap' : ∀ s t, d s t ≠ 0 → (cap s).1 = s ∧ (cap t).1 = t := fun s t h => by
    have := hd _ _ h
    simp only [cap]
    omega
  have walk : ∀ a b k (hk : k < L + 1), H.Walk k (pt a b 0) (pt a b ⟨k, hk⟩) := by
    intro a b k
    induction k with
    | zero => exact fun _ => .nil _
    | succ k ih => exact fun hk => .snoc (ih (by omega)) ((hedge _ _).2 (by simp [pt, R]))
  have unwalk : ∀ {k x y}, H.Walk k x y → ∀ a b i, x = pt a b i → ∃ j, y = pt a b j ∧ j.1 = i.1 + k := by
    intro k x y w
    induction w with
    | nil => exact fun a b i h => ⟨i, h, rfl⟩
    | @snoc _ _ y z _ h ih =>
      intro a b i hx
      obtain ⟨j, rfl, hj⟩ := ih a b i hx
      obtain ⟨z, rfl⟩ := e.symm.surjective z
      have h' := (hedge _ _).1 h
      rcases z with _ | ⟨a', b', j'⟩ <;> simp only [pt, R, Equiv.apply_symm_apply] at h'
      obtain ⟨rfl, rfl, h'⟩ := h'
      exact ⟨j', rfl, by omega⟩
  refine ⟨_, H, fun s => e.symm (.inl (cap s)), fun x h => ?_, fun s t ℓ => ⟨?_, fun ⟨h0, hle⟩ => ?_⟩⟩
  · have := (hplus x x).1 h
    revert this
    rcases e x with _ | _ <;> simp [Q]
  · rintro ⟨x, y, k, -, hx, hy, h1, h2, w⟩
    obtain ⟨x, rfl⟩ := e.symm.surjective x
    rw [hplus] at hx hy
    rcases x with _ | ⟨a, b, i⟩
    · simp [Q] at hx
    obtain ⟨j, rfl, hj⟩ := unwalk w a b i rfl
    simp only [pt, Q, Equiv.apply_symm_apply] at hx hy
    have key : cap s = a ∧ cap t = b ∧ k = d a b := by
      rcases hx with ⟨ha, hi⟩ | ⟨-, hi⟩ <;> rcases hy with ⟨-, hj'⟩ | ⟨hb, hj'⟩ <;> omega
    obtain ⟨rfl, rfl, rfl⟩ := key
    obtain ⟨h3, h4⟩ := hcap s t (by omega)
    rw [h3, h4] at h1 h2
    exact ⟨by omega, h2⟩
  · obtain ⟨h3, h4⟩ := hcap' s t h0
    refine ⟨_, _, _, trivial, ?_, ?_, Nat.pos_of_ne_zero h0, hle, walk (cap s) (cap t) (d s t) (hL s t)⟩ <;>
      rw [hplus] <;> simp [pt, Q, h3, h4]

theorem exists_higraph_certain {P : Pres} (hs : P.struct = true) {G₀ : Comp} (h₀ : P.Completes G₀) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n), H.Acyclic ∧ ∀ s t ℓ,
      (∀ G, P.Completes G → P.Ans G [s] [t] ℓ) ↔ BlobRoute H (fun _ => True) (place s) (place t) ℓ := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P.refs ++ G₀.leaves, a < m := ⟨_, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  let C : ℕ → ℕ → ℕ → Prop := fun s t ℓ => ∀ G, P.Completes G → P.Ans G [s] [t] ℓ
  have ref : ∀ s a, a ∈ G₀.leaves → P.den G₀ s a → s < m := fun s a ha ⟨o, ho, hx⟩ =>
    hm s (by simp [(P.struct_up hs (P.mem_refs_of_isHolder (h₀.own _ ha o ho).1) hx).1])
  have pos : ∀ {s t ℓ}, C s t ℓ → s < m ∧ t < m ∧ ℓ ≠ 0 := by
    intro s t ℓ h
    obtain ⟨a, b, k, ⟨⟨s', hs', hsa⟩, ha⟩, ⟨⟨t', ht', htb⟩, hb⟩, h1, h2, -⟩ := (P.RouteP_leaves h₀).1 (h _ h₀)
    obtain rfl := List.mem_singleton.1 hs'
    obtain rfl := List.mem_singleton.1 ht'
    exact ⟨ref _ _ ha hsa, ref _ _ hb htb, by omega⟩
  have mono : ∀ {s t k ℓ}, k ≤ ℓ → C s t k → C s t ℓ := by
    intro s t k ℓ hk h G hG
    obtain ⟨a, b, j, ha, hb, h1, h2, w⟩ := h G hG
    exact ⟨a, b, j, ha, hb, h1, h2.trans hk, w⟩
  let d : ℕ → ℕ → ℕ := fun s t => if h : ∃ ℓ, C s t ℓ then Nat.find h else 0
  have hd : ∀ s t ℓ, C s t ℓ ↔ d s t ≠ 0 ∧ d s t ≤ ℓ := by
    intro s t ℓ
    by_cases h : ∃ ℓ, C s t ℓ
    · simp only [d, h, dite_true]
      exact ⟨fun h' => ⟨(pos (Nat.find_spec h)).2.2, Nat.find_min' h h'⟩, fun h' => mono h'.2 (Nat.find_spec h)⟩
    · simp only [d, h, dite_false]
      exact ⟨fun h' => (h ⟨_, h'⟩).elim, fun h' => (h'.1 rfl).elim⟩
  obtain ⟨n, H, place, ha, h⟩ := exists_higraph_lengths (m := m) d fun s t h0 => by
    have := pos ((hd s t _).2 ⟨h0, le_rfl⟩)
    exact ⟨this.1, this.2.1⟩
  exact ⟨n, H, place, ha, fun s t ℓ => (hd s t ℓ).trans (h s t ℓ).symm⟩

end Cascade.Form.Pres
