import CascadeMemory.Excursion.Pooling.PooledReach
import Organization.Correspondence

/-!
# Realizing a word of labels by one route of bearers

Bearers carry labels by `N`, and `transR N R` is the step relation between labels lifted from the steps `R` between
bearers.  A word of labels each of whose steps is lifted is realized when one route of bearers carries it entry by entry
(`Realized`); `LiftsWords N R` says that every such word of at least two entries is.

For a family of systems `(N c, R c)` with labels in common, `AnyLabel N` and `Excursion.Pooling.Keep R` are the labels
and the steps of their disjoint sum, where a step stays in its member.  A word is realized in the sum iff it is in one
member (`realized_sum_iff`).  If every member lifts its words, the sum does iff every word lifted step by step in the
family is lifted step by step in one member (`liftsWords_sum_iff`).  This holds when the lifted steps of the members
are directed (`liftsWords_sum_of_directed`).  When no two members share a label, the sum lifts its words iff every
member does (`liftsWords_sum_iff_of_separated`); the lifted steps need not be directed then (`directed_not_necessary`).
Directedness of the steps between bearers is not enough (`directed_steps_not_sufficient`).  If steps lead from one
member to another, separate labels are not enough either (`separated_not_sufficient`).

For labels in two stages, `liftsWords_comp` and `LiftsWords.second` treat the composite.  Enlarging the relation between
bearers and labels can both destroy and restore the lifting of words (`liftsWords_not_monotone`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.RealizedWords

open _root_.Organization.Correspondence Cascade.Excursion.Pooling

variable {X L K C : Type} {N : X → L → Prop} {R : X → X → Prop}

/-- One route of bearers carries the word, entry by entry. -/
def Realized (N : X → L → Prop) (R : X → X → Prop) (w : List L) : Prop :=
  ∃ p : List X, List.Forall₂ N p w ∧ p.IsChain R

/-- Every word of at least two entries whose steps are lifted one by one is realized. -/
def LiftsWords (N : X → L → Prop) (R : X → X → Prop) : Prop :=
  ∀ w : List L, 2 ≤ w.length → w.IsChain (transR N R) → Realized N R w

theorem Realized.isChain {w : List L} (h : Realized N R w) : w.IsChain (transR N R) := by
  obtain ⟨p, hp, hc⟩ := h
  induction hp with
  | nil => exact .nil
  | @cons x a p w hx hp ih =>
    cases hp with
    | nil => exact .singleton _
    | cons hy hp =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
      exact List.isChain_cons_cons.2 ⟨⟨_, _, hx, hy, h1⟩, ih h2⟩

/-! ## Labels in two stages -/

theorem realized_comp_iff {M : L → K → Prop} {w : List K} :
    Realized (Relation.Comp N M) R w ↔ ∃ v, List.Forall₂ M v w ∧ Realized N R v := by
  constructor
  · rintro ⟨p, hp, hc⟩
    suffices ∃ v, List.Forall₂ N p v ∧ List.Forall₂ M v w from
      let ⟨v, h1, h2⟩ := this; ⟨v, h2, p, h1, hc⟩
    clear hc
    induction hp with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons h _ ih => exact let ⟨a, h1, h2⟩ := h; let ⟨v, h3, h4⟩ := ih; ⟨a :: v, .cons h1 h3, .cons h2 h4⟩
  · rintro ⟨v, hv, p, hp, hc⟩
    refine ⟨p, ?_, hc⟩
    clear hc
    induction hp generalizing w with
    | nil => cases hv; exact .nil
    | cons h _ ih => cases hv with | cons h' hv => exact .cons ⟨_, h, h'⟩ (ih hv)

theorem transR_comp {M : L → K → Prop} : transR (Relation.Comp N M) R = transR M (transR N R) := by
  ext a b
  exact ⟨fun ⟨x, y, ⟨c, h1, h2⟩, ⟨d, h3, h4⟩, h⟩ => ⟨c, d, h2, h4, x, y, h1, h3, h⟩,
    fun ⟨c, d, h2, h4, x, y, h1, h3, h⟩ => ⟨x, y, ⟨c, h1, h2⟩, ⟨d, h3, h4⟩, h⟩⟩

theorem liftsWords_comp {M : L → K → Prop} (h1 : LiftsWords N R) (h2 : LiftsWords M (transR N R)) :
    LiftsWords (Relation.Comp N M) R := fun w hw hc =>
  let ⟨v, hv, hc'⟩ := h2 w hw (transR_comp (N := N) (R := R) ▸ hc)
  realized_comp_iff.2 ⟨v, hv, h1 v (hv.length_eq ▸ hw) hc'⟩

theorem LiftsWords.second {M : L → K → Prop} (h : LiftsWords (Relation.Comp N M) R) :
    LiftsWords M (transR N R) := fun w hw hc =>
  let ⟨v, hv, hr⟩ := realized_comp_iff.1 (h w hw (transR_comp (N := N) (R := R) ▸ hc))
  ⟨v, hv, hr.isChain⟩

/-! ## Disjoint sums -/

section Sum
variable {Y : C → Type}

/-- The labels of a bearer of the sum are its labels in its member. -/
def AnyLabel (N : ∀ c, Y c → L → Prop) (p : Σ c, Y c) (a : L) : Prop := N p.1 p.2 a

variable {N : ∀ c, Y c → L → Prop} {R : ∀ c, Y c → Y c → Prop}

theorem transR_sum : transR (AnyLabel N) (Keep R) = PooledStep fun c => transR (N c) (R c) := by
  ext a b
  constructor
  · rintro ⟨_, _, h1, h2, ⟨h⟩⟩
    exact ⟨_, _, _, h1, h2, h⟩
  · rintro ⟨c, x, y, h1, h2, h⟩
    exact ⟨⟨c, x⟩, ⟨c, y⟩, h1, h2, ⟨h⟩⟩

theorem realized_sum_iff {w : List L} (hw : w ≠ []) :
    Realized (AnyLabel N) (Keep R) w ↔ ∃ c, Realized (N c) (R c) w := by
  constructor
  · rintro ⟨p, hp, hc⟩
    cases hp with
    | nil => exact absurd rfl hw
    | @cons x _ _ _ hx hp =>
      obtain ⟨c, x⟩ := x
      obtain ⟨l, rfl, hl⟩ := isChain_keep hc
      have hp := List.forall₂_map_left_iff.1 hp
      exact ⟨c, x :: l, .cons hx hp, hl⟩
  · rintro ⟨c, p, hp, hc⟩
    refine ⟨p.map (Sigma.mk c), List.forall₂_map_left_iff.2 hp, (List.isChain_map _).2 (hc.imp fun _ _ h => ⟨h⟩)⟩

theorem liftsWords_sum_iff (h : ∀ c, LiftsWords (N c) (R c)) :
    LiftsWords (AnyLabel N) (Keep R) ↔ ∀ w : List L, 2 ≤ w.length →
      w.IsChain (PooledStep fun c => transR (N c) (R c)) → ∃ c, w.IsChain (transR (N c) (R c)) := by
  have ne {w : List L} (hw : 2 ≤ w.length) : w ≠ [] := by rintro rfl; simp at hw
  unfold LiftsWords
  rw [transR_sum]
  exact forall_congr' fun w => forall_congr' fun hw => imp_congr_right fun _ => (realized_sum_iff (ne hw)).trans
    ⟨fun ⟨c, hc⟩ => ⟨c, hc.isChain⟩, fun ⟨c, hc⟩ => ⟨c, h c w hw hc⟩⟩

theorem liftsWords_sum_of_directed (hd : Directed (· ≤ ·) fun c => transR (N c) (R c))
    (h : ∀ c, LiftsWords (N c) (R c)) : LiftsWords (AnyLabel N) (Keep R) :=
  (liftsWords_sum_iff h).2 fun w hw hc => by
    match w, hw, hc with
    | _ :: _ :: _, _, hc =>
      have : Nonempty C := let ⟨c, _⟩ := (List.isChain_cons_cons.1 hc).1; ⟨c⟩
      exact chain_in_one_of_directed hd _ hc

theorem liftsWords_sum_iff_of_separated (hs : ∀ c d x y a, N c x a → N d y a → c = d) :
    LiftsWords (AnyLabel N) (Keep R) ↔ ∀ c, LiftsWords (N c) (R c) := by
  constructor
  · intro h c w hw hc
    match w, hw, hc with
    | a :: b :: w, hw, hc =>
      obtain ⟨x, _, hx, -⟩ := (List.isChain_cons_cons.1 hc).1
      obtain ⟨d, p, hp, hr⟩ := (realized_sum_iff (List.cons_ne_nil _ _)).1
        (h _ hw (transR_sum (N := N) (R := R) ▸ hc.imp fun _ _ h => ⟨c, h⟩))
      cases hp with
      | cons hy hp =>
        obtain rfl := hs _ _ _ _ _ hx hy
        exact ⟨_, .cons hy hp, hr⟩
  · intro h
    refine (liftsWords_sum_iff h).2 fun w hw hc => ?_
    match w, hw, hc with
    | a :: b :: w, _, hc =>
      clear * - hs hc
      induction w generalizing a b with
      | nil => exact let ⟨c, h⟩ := (List.isChain_cons_cons.1 hc).1; ⟨c, List.isChain_pair.2 h⟩
      | cons d w ih =>
        obtain ⟨⟨c, h⟩, h2⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨c', h'⟩ := ih b d h2
        obtain ⟨_, y, _, hy, _⟩ := id h
        obtain ⟨z, _, hz, _⟩ := (List.isChain_cons_cons.1 h').1
        obtain rfl := hs _ _ _ _ _ hy hz
        exact ⟨c, List.isChain_cons_cons.2 ⟨h, h'⟩⟩

end Sum

/-! ## Limits -/

namespace Examples

theorem lifts_eq {X : Type} (R : X → X → Prop) : LiftsWords Eq R := fun w _ hc =>
  ⟨w, List.forall₂_same.2 fun _ _ => rfl, hc.imp fun _ _ ⟨_, _, h1, h2, h⟩ => h1 ▸ h2 ▸ h⟩

theorem directed_steps_not_sufficient :
    let N : Option Bool → Fin 3 → Fin 3 → Prop := fun c x a => c.isSome ∧ x = a
    let R : Option Bool → Fin 3 → Fin 3 → Prop := fun c x y => (c ≠ some true ∧ x = 0 ∧ y = 1) ∨
      (c ≠ some false ∧ x = 1 ∧ y = 2)
    (∀ c, LiftsWords (N c) (R c)) ∧ Directed (· ≤ ·) R ∧ ¬ LiftsWords (AnyLabel N) (Keep R) := by
  intro N R
  have hl : ∀ c, LiftsWords (N c) (R c) := by
    rintro (_ | b) w hw hc
    · match w, hw, hc with
      | _ :: _ :: _, _, hc =>
        obtain ⟨_, _, h, -⟩ := (List.isChain_cons_cons.1 hc).1
        simp [N] at h
    · have e : N (some b) = Eq := by ext x a; simp [N]
      rw [e] at hc ⊢
      exact lifts_eq _ w hw hc
  refine ⟨hl, fun c d => ⟨none, ?_, ?_⟩, fun h => ?_⟩
  · rintro x y (h | h)
    exacts [.inl ⟨by simp, h.2⟩, .inr ⟨by simp, h.2⟩]
  · rintro x y (h | h)
    exacts [.inl ⟨by simp, h.2⟩, .inr ⟨by simp, h.2⟩]
  · obtain ⟨c, hc⟩ := (liftsWords_sum_iff hl).1 h [0, 1, 2] (by simp) (List.isChain_cons_cons.2
      ⟨⟨some false, 0, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, .inl ⟨by simp, rfl, rfl⟩⟩, List.isChain_pair.2
        ⟨some true, 1, 2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, .inr ⟨by simp, rfl, rfl⟩⟩⟩)
    obtain ⟨⟨x, y, ⟨h0, rfl⟩, ⟨-, rfl⟩, h1⟩, h2⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨x, y, ⟨-, rfl⟩, ⟨-, rfl⟩, h2⟩ := List.isChain_pair.1 h2
    rcases c with _ | _ | _ <;> simp [R] at h0 h1 h2

theorem directed_not_necessary :
    let N : Bool → Bool → Bool × Bool → Prop := fun c x a => (c, x) = a
    let R : Bool → Bool → Bool → Prop := fun _ x y => x = false ∧ y = true
    LiftsWords (AnyLabel N) (Keep R) ∧ ¬ Directed (· ≤ ·) fun c => transR (N c) (R c) := by
  intro N R
  refine ⟨(liftsWords_sum_iff_of_separated fun c d x y a h h' => congrArg Prod.fst (h.trans h'.symm)).2
    fun c w hw hc => ⟨w.map Prod.snd, ?_, (List.isChain_map _).2 (hc.imp ?_)⟩, fun h => ?_⟩
  · refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun a ha => ?_)
    match w, hw, hc with
    | a₀ :: b₀ :: w, _, hc =>
      have key : ∀ (w : List (Bool × Bool)) a, a.1 = c → List.IsChain (transR (N c) (R c)) (a :: w) →
          ∀ b ∈ a :: w, b.1 = c := by
        intro w
        induction w with
        | nil => intro a ha _ b hb; simp at hb; exact hb ▸ ha
        | cons d w ih =>
          intro a ha hc b hb
          obtain ⟨⟨_, _, _, h, _⟩, h2⟩ := List.isChain_cons_cons.1 hc
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ha
          · exact ih d (congrArg Prod.fst h).symm h2 b hb
      obtain ⟨_, _, h, _⟩ := (List.isChain_cons_cons.1 hc).1
      exact Prod.ext (key _ _ (congrArg Prod.fst h).symm hc a ha).symm rfl
  · rintro a b ⟨x, y, rfl, rfl, h⟩
    exact h
  · obtain ⟨e, h1, h2⟩ := h false true
    obtain ⟨_, _, h1, _⟩ := h1 (false, false) (false, true) ⟨false, true, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, h2, _⟩ := h2 (true, false) (true, true) ⟨false, true, rfl, rfl, rfl, rfl⟩
    exact Bool.false_ne_true ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))

theorem separated_not_sufficient :
    let m : Fin 3 → Bool := fun x => x = 2
    let S : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    (∀ x y, m x = m y → ¬ S x y) ∧ ¬ LiftsWords (fun x a => m x = a) S := by
  intro m S
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨p, hp, hc⟩ := h [true, false, true] (by simp) (List.isChain_cons_cons.2
    ⟨⟨2, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩, List.isChain_pair.2 ⟨0, 2, by decide, by decide, .inl ⟨rfl, rfl⟩⟩⟩)
  match p, hp with
  | [x, y, z], .cons hx (.cons hy (.cons hz .nil)) =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    exact (by decide : ∀ x y z, m x = true → S x y → S y z → False) x y z hx h1 (List.isChain_pair.1 h2)

theorem liftsWords_not_monotone :
    let R : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 2)
    LiftsWords (fun x (_ : Unit) => x = 0) R ∧ ¬ LiftsWords (fun x (_ : Unit) => x = 0 ∨ x = 1) R ∧
      LiftsWords (fun _ (_ : Unit) => True) R := by
  intro R
  refine ⟨fun w hw hc => ?_, fun h => ?_, fun w _ _ => ?_⟩
  · match w, hw, hc with
    | _ :: _ :: _, _, hc =>
      obtain ⟨_, _, rfl, rfl, h⟩ := (List.isChain_cons_cons.1 hc).1
      simp [R] at h
  · have s : transR (fun x (_ : Unit) => x = 0 ∨ x = 1) R () () := ⟨0, 1, .inl rfl, .inr rfl, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨p, hp, hc⟩ := h [(), (), ()] (by simp) (List.isChain_cons_cons.2 ⟨s, List.isChain_pair.2 s⟩)
    match p, hp with
    | [x, y, z], .cons hx (.cons hy (.cons hz .nil)) =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
      exact (by decide : ∀ x y z, (x = 0 ∨ x = 1) → R x y → R y z → False) x y z hx h1 (List.isChain_pair.1 h2)
  · refine ⟨w.map fun _ => 2, List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => trivial), ?_⟩
    refine (List.isChain_map _).2 ?_
    exact List.Pairwise.isChain (List.pairwise_of_forall fun _ _ => .inr ⟨rfl, rfl⟩)

end Examples

end Cascade.Organization.Correspondence.RealizedWords
