import CascadeMemory.Organization.Supplier.ChangingConstitution
import CascadeMemory.Organization.Supplier.Modes

/-!
# States of an organization as seatings and as modes

Accounts of findings made in several states (`ChangingConstitution`) compared with two ways of having the states inside
one organization.

* **Seatings.**  If nothing but the form is kept, findings fit exactly when one well-formed organization gives them, each
  state seating the bearers at places of it, all different (`accountable_iff_seated`).  Any countable family of states of
  one form is given in this way at finitely many states, keys and bearers (`one_organization`), and conversely any seatings
  in a well-formed organization give states of one form (`seatings_account`).
* **Modes.**  If all constitution is kept, findings fit exactly when some organization with nested sets of edges in effect
  (`Modes.fitting`) gives them, the states being incomparable and below a state nobody reads (`kept_iff_flat_modes`).  Every
  organization in nested modes gives an account that keeps constitution (`account_of_modes`).  The converse fails once
  states are comparable, since modes can gain reach but not lose it (`modes_refuse`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ChangingConstitution

open Cascade Cascade.Reference Realization Readings
open Cascade.Organization.Supplier.Modes

variable {σ : Type}

/-! ## 1. Seatings -/

/-- The supplier that says of bearer `b` what `A` says of the place `seat b`. -/
def pull (A : Atoms) (seat : ℕ → ℕ) : Atoms := ofCells fun X b => cellOf A X (seat b)

theorem pull_holds (A : Atoms) (seat : ℕ → ℕ) (k : Key) (b : ℕ) : (pull A seat).holds k b ↔ A.holds k (seat b) := by
  cases k <;> rfl

theorem one_organization [Countable σ] {D : Set ℕ} {A : σ → Atoms} (h : ∀ s, Shaped D (A s)) (K : List Key)
    (B : List ℕ) (S : List σ) :
    ∃ O : Org, O.wellFormed = true ∧ ∃ seat : σ → ℕ → ℕ, Function.Injective2 seat ∧
      ∀ s ∈ S, ∀ k ∈ K, ∀ b ∈ B, (O.atoms.holds k (seat s b) ↔ (A s).holds k b) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat σ
  let seat : σ → ℕ → ℕ := fun s b => Nat.pair (e s) b
  have inj : Function.Injective2 seat := fun s s' b b' h => by
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    exact ⟨he h1, h2⟩
  let empty : Cell := ⟨False, False, fun _ => False, fun _ => False⟩
  let C : ℕ → ℕ → Cell := fun X p =>
    if h : ∃ s, e s = p.unpair.1 then cellOf (A h.choose) X p.unpair.2 else empty
  have hC : Shaped D (ofCells C) := by
    intro X p
    change (C X p).Lawful _
    simp only [C]
    split_ifs
    · exact h _ _ _
    · exact ⟨Iff.rfl, fun _ => False.elim, False.elim, fun _ => by simp [empty], fun _ _ h => h,
        fun _ _ _ h => h.elim⟩
  have val : ∀ s k b, (ofCells C).holds k (seat s b) ↔ (A s).holds k b := by
    intro s k b
    have ex : ∃ s', e s' = (seat s b).unpair.1 := ⟨s, by simp [seat]⟩
    have hs : ex.choose = s := he (ex.choose_spec.trans (by simp [seat]))
    have : C k.whole (seat s b) = cellOf (A s) k.whole b := by
      simp only [C, dite_eq_left ex, hs]; simp [seat]
    have h1 : (ofCells C).holds k (seat s b) ↔ (C k.whole (seat s b)).holds k := by cases k <;> rfl
    rw [h1, this]; cases k <;> rfl
  obtain ⟨O, hO, -, -, hag⟩ := exists_org_agree hC.organizational K (S.flatMap fun s => B.map (seat s)) 0
  exact ⟨O, hO, seat, inj, fun s hs k hk b hb =>
    (hag k hk _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨b, hb, rfl⟩⟩)).trans (val s k b)⟩

theorem seatings_account {O : Org} (hO : O.wellFormed = true) :
    ∃ D, ∀ seat : σ → ℕ → ℕ, Account (fun _ _ => False) D (fun s => pull O.atoms (seat s)) := by
  obtain ⟨D, h⟩ := (organizational_iff_shaped _).1 (organizational_atoms hO)
  exact ⟨D, fun seat => ⟨fun s X b => h X (seat s b), fun _ _ _ _ hF => hF.elim⟩⟩

theorem accountable_iff_seated [Countable σ] (r : List (Finding σ)) :
    Accountable (fun _ _ => False) r ↔
      ∃ O : Org, O.wellFormed = true ∧ ∃ seat : σ → ℕ → ℕ, Function.Injective2 seat ∧
        ∀ e ∈ r, (O.atoms.holds e.2.1.1 (seat e.1 e.2.1.2) ↔ e.2.2 = true) := by
  constructor
  · rintro ⟨D, A, hA, hm⟩
    obtain ⟨O, hO, seat, inj, h⟩ := one_organization hA.shaped (r.map fun e => e.2.1.1) (r.map fun e => e.2.1.2)
      (r.map Prod.fst)
    exact ⟨O, hO, seat, inj, fun e he => (h _ (List.mem_map.2 ⟨e, he, rfl⟩) _ (List.mem_map.2 ⟨e, he, rfl⟩) _
      (List.mem_map.2 ⟨e, he, rfl⟩)).trans (hm e he)⟩
  · rintro ⟨O, hO, seat, -, h⟩
    obtain ⟨D, hD⟩ := seatings_account (σ := σ) hO
    exact ⟨D, _, hD seat, fun e he => (pull_holds _ _ _ _).trans (h e he)⟩

/-! ## 2. Modes -/

theorem account_of_modes {I : Type} [Preorder I] [OrderTop I] {r : List (Finding I)} {N : ℕ}
    (h : (fitting r N).Nonempty) : Accountable (fun _ _ => True) r := by
  obtain ⟨⟨O, E⟩, w, -, -, -, hf⟩ := h
  refine ⟨{X | ∃ c b, O.atoms.inComponent X c b}, fun i => (inMode O (E i)).atoms,
    ⟨fun i => ?_, fun s t k b _ hk => ?_⟩, hf⟩
  · exact shaped_of (organizational_atoms (inMode_wellFormed w (E i)))
  · cases k with
    | reaches X ℓ =>
      obtain rfl : ℓ = 0 := hk
      exact ⟨holds_inMode w (.inl ⟨rfl, rfl⟩), holds_inMode w (.inl ⟨rfl, rfl⟩)⟩
    | _ => exact ⟨holds_inMode w (.inl rfl), holds_inMode w (.inl rfl)⟩

theorem modes_refuse :
    let r : List (Finding Bool) := [(false, ((.reaches 0 1, 0), true)), (true, ((.reaches 0 1, 0), false))]
    Accountable (fun _ _ => True) r ∧ ∀ N, ¬ (fitting r N).Nonempty := by
  intro r
  constructor
  · refine ⟨∅, fun s => ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ ℓ => s = false ∧ 0 < ℓ⟩,
      ⟨fun s X b => ⟨iff_of_false (fun h => lt_irrefl 0 h.2) id, fun ℓ h => ⟨h.1, Nat.succ_pos _⟩, id, fun h => h.elim,
          fun _ _ => id, fun _ _ _ h => h.elim⟩,
        fun s t k b _ hk => ?_⟩, ?_⟩
    · cases k with
      | reaches X ℓ => obtain rfl : ℓ = 0 := hk; simp [Atoms.holds]
      | _ => exact Iff.rfl
    · simp [Meets, Says, r, Atoms.holds]
  · intro N
    rw [nonempty_fitting_iff, not_not]
    exact .inl ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, ⟨rfl, rfl⟩, rfl,
      ⟨rfl, le_rfl⟩, .inr (by decide)⟩

/-- States no two of which are comparable. -/
def Flat (σ : Type) := σ

instance : Preorder (Flat σ) := { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans }

theorem kept_iff_flat_modes (r : List (Finding σ)) (N : ℕ) :
    Accountable (fun _ _ => True) r ↔
      (fitting (I := WithTop (Flat σ)) (r.map fun e => (((e.1 : Flat σ) : WithTop (Flat σ)), e.2)) N).Nonempty := by
  constructor
  · rintro ⟨D, A, hA, hm⟩
    rw [nonempty_fitting_iff]
    have org := fun s => (hA.shaped s).organizational
    rintro (⟨_, g₁, _, g₂, ⟨t₁, f₂⟩, hb, hE, hs⟩ | hc)
    · obtain ⟨⟨s, ⟨k, b⟩, v⟩, h₁, rfl⟩ := List.mem_map.1 g₁
      obtain ⟨⟨t, ⟨k', b'⟩, v'⟩, h₂, rfl⟩ := List.mem_map.1 g₂
      obtain rfl : v = true := t₁
      obtain rfl : v' = false := f₂
      obtain rfl : b = b' := hb
      have a : (A s).holds k b := (hm (s, ((k, b), true)) h₁).2 rfl
      have n : ¬ (A t).holds k' b := fun h => Bool.false_ne_true ((hm (t, ((k', b), false)) h₂).1 h)
      rcases hs with hs | hs
      · have a1 : (A s).holds (.constituent k.whole) b := holds_of_entails (org s) hs a
        have back : Constitutive k := by
          cases k with
          | reaches X ℓ => exact hs.2
          | _ => trivial
        exact n (holds_of_entails (org t) hE ((hA.fixed s t k b trivial back).1 a))
      · obtain rfl : s = t := WithTop.coe_le_coe.1 hs
        exact n (holds_of_entails (org s) hE a)
    · have yes : ∀ x ∈ (((r.map fun e => (((e.1 : Flat σ) : WithTop (Flat σ)), e.2)).map Prod.snd).filter Prod.snd),
          ∃ s, (s, x) ∈ r ∧ x.2 = true := fun x hx => by
        obtain ⟨h, t⟩ := List.mem_filter.1 hx
        obtain ⟨w, hw, ew⟩ := List.mem_map.1 h
        obtain ⟨e, he, ee⟩ := List.mem_map.1 hw
        subst ee; subst ew
        exact ⟨e.1, he, t⟩
      rcases r with _ | ⟨e₀, r₀⟩
      · simp [Conflict] at hc
      have s₀ := e₀.1
      have move : ∀ {x : (Key × ℕ) × Bool}, (∃ s, (s, x) ∈ e₀ :: r₀ ∧ x.2 = true) → Constitutive x.1.1 →
          (A s₀).holds x.1.1 x.1.2 := fun ⟨s, h, t⟩ hk => (hA.fixed s s₀ _ _ trivial hk).1 ((hm _ h).2 t)
      rcases hc with ⟨x, _, y, hy, ⟨_, f⟩, _⟩ | ⟨⟨⟨k, b⟩, v⟩, hx, ⟨⟨k', b'⟩, v'⟩, hy, _, hX⟩ |
        ⟨⟨⟨k, b⟩, v⟩, hx, ⟨⟨k', b'⟩, v'⟩, hy, ⟨⟨k'', b''⟩, v''⟩, hz, _, hb, hC⟩
      · have := (List.mem_filter.1 hy).2; rw [f] at this; cases this
      · refine not_conflict_of_fits (org s₀) (r := [((k, b), true), ((k', b'), true)]) ?_
          (.inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, ⟨rfl, rfl⟩, hX⟩))
        have ck : Constitutive k ∧ Constitutive k' := by
          cases k <;> cases k' <;> first | exact hX.elim | exact ⟨trivial, trivial⟩
        simp only [Fits, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, iff_true]
        exact ⟨move (yes _ hx) ck.1, move (yes _ hy) ck.2⟩
      · refine not_conflict_of_fits (org s₀) (r := [((k, b), true), ((k', b'), true), ((k'', b''), true)]) ?_
          (.inr (.inr ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ⟨rfl, rfl, rfl⟩, hb, hC⟩))
        have ck : Constitutive k ∧ Constitutive k' ∧ Constitutive k'' := by
          cases k <;> cases k' <;> cases k'' <;> first | exact hC.elim | exact ⟨trivial, trivial, trivial⟩
        simp only [Fits, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, iff_true]
        exact ⟨move (yes _ hx) ck.1, move (yes _ hy) ck.2.1, move (yes _ hz) ck.2.2⟩
  · intro h
    obtain ⟨D, A, hA, hm⟩ := account_of_modes h
    exact ⟨D, fun s => A (WithTop.some (show Flat σ from s)), ⟨fun s => hA.shaped _, fun s t => hA.fixed _ _⟩,
      fun e he => hm _ (List.mem_map_of_mem he)⟩

end Cascade.Organization.Supplier.ChangingConstitution
