import CascadeMemory.Matching.StarCharging
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases

/-!
# Capacitated covers have no bounded test on parts

A path with at least two points and a pendant edge at each of them, with capacity one at both ends of the path and two
between them, is a rectangle-free relation without a capacitated cover (`not_exists_cover`).  Without any one point it
has one (`exists_cover_of_missing`), and so has every pull-back along maps that together miss a point
(`exists_cover_comap`).

So there are relations of any size, with capacities one and two, that have no cover while all their proper parts do
(`exists_minimal`).  No class of capacitated relations of bounded size can therefore serve as a list of forbidden parts
for the existence of a cover, not even for finite relations with capacities at most two (`no_bounded_basis`); in
particular no finite list can (`no_finite_basis`).
-/

set_option autoImplicit false

namespace Cascade.Matching.MinimalObstructions

open CapacitatedCovers StarCharging
open Organization.Correspondence.Wholes (PairLaw)

/-- The points of the path are `0, …, n`, on the left where `p` holds and on the right elsewhere; the pendant of `i`
has the same number and is on the other side. -/
def Comb (p : ℕ → Prop) (n : ℕ) (a c : Fin (n + 1)) : Prop :=
  a = c ∨ (p a ∧ ¬ p c ∧ (c.val = a.val + 1 ∨ a.val = c.val + 1))

/-- One at the two ends of the path and at their pendants, two elsewhere. -/
def cap (n : ℕ) (i : Fin (n + 1)) : ℕ := if i.val = 0 ∨ i.val = n then 1 else 2

theorem cap_pos {n : ℕ} (i : Fin (n + 1)) : 0 < cap n i := by unfold cap; split <;> decide

theorem cap_le_two {n : ℕ} (i : Fin (n + 1)) : cap n i ≤ 2 := by unfold cap; split <;> decide

variable {p : ℕ → Prop} {n : ℕ}

theorem comb_swap (hp : ∀ i, p (i + 1) ↔ ¬ p i) :
    (fun c a => Comb p n a c) = Comb (fun i => ¬ p i) n := by
  funext c a
  have := hp a
  have := hp c
  simp only [Comb, not_not, eq_iff_iff]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    exacts [.inl h.symm, .inr ⟨h2, h1, h3.symm⟩]
  · rintro (h | ⟨h1, h2, h3⟩)
    exacts [.inl h.symm, .inr ⟨h2, h1, h3.symm⟩]

theorem rectangleFree : PairLaw (Comb p n) := by
  intro a a' c c' ha h1 h3 h2 h4
  by_contra hc
  simp only [Comb, Fin.ext_iff, ne_eq] at *
  rcases h1 with h1 | ⟨p1, q1, h1⟩ <;> rcases h2 with h2 | ⟨p2, q2, h2⟩ <;> rcases h3 with h3 | ⟨p3, q3, h3⟩ <;>
    rcases h4 with h4 | ⟨p4, q4, h4⟩ <;> first | omega | simp_all

/-! ## No cover -/

section Loads
variable {A C : Type*} {T χ : A → C → Prop} {a : A}

theorem not_both_charged_of_load_two {k : ℕ} (h : Nonempty (Load T χ a ↪ Fin k)) (hk : k = 2) {c c' c'' : C}
    (hc : T a c) (hc' : T a c') (hc'' : T a c'') (h1 : c ≠ c') (h2 : c ≠ c'') (h3 : c' ≠ c'')
    (hχ : χ a c) : ¬ χ a c' := by
  subst hk
  obtain ⟨e⟩ := h
  intro hχ'
  have third : ∃ z : Load T χ a, z ≠ .inl ⟨c, hc, hχ⟩ ∧ z ≠ .inl ⟨c', hc', hχ'⟩ := by
    by_cases hχ'' : χ a c''
    · exact ⟨.inl ⟨c'', hc'', hχ''⟩, fun e => h2 (congrArg Subtype.val (Sum.inl.inj e)).symm,
        fun e => h3 (congrArg Subtype.val (Sum.inl.inj e)).symm⟩
    · exact ⟨.inr ⟨c'', hc'', hχ''⟩, nofun, nofun⟩
  obtain ⟨z, z1, z2⟩ := third
  have n1 := e.injective.ne z1
  have n2 := e.injective.ne z2
  have n3 : e (.inl ⟨c, hc, hχ⟩) ≠ e (.inl ⟨c', hc', hχ'⟩) :=
    e.injective.ne fun e => h1 (congrArg Subtype.val (Sum.inl.inj e))
  omega

end Loads

theorem not_exists_cover (hp : ∀ i, p (i + 1) ↔ ¬ p i) (hn : 0 < n) :
    ¬ ∃ 𝓡, CapCover (Comb p n) (fun a => Fin (cap n a)) (fun c => Fin (cap n c)) 𝓡 := by
  rw [exists_iff_charging rectangleFree]
  rintro ⟨χ, hl, hr⟩
  -- the edge from `i` to `i + 1` is charged to `i + 1`
  have key : ∀ i (h : i < n), (p i → ¬ χ ⟨i, by omega⟩ ⟨i + 1, by omega⟩) ∧
      (¬ p i → χ ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
    intro i
    induction i with
    | zero =>
      intro h
      have c0 : cap n ⟨0, by omega⟩ = 1 := by simp [cap]
      have : Subsingleton (Fin (cap n ⟨0, by omega⟩)) := by rw [c0]; infer_instance
      refine ⟨fun h0 => ?_, fun h0 => not_not.1 ?_⟩
      · have h' := hl ⟨0, by omega⟩
        exact not_charged_of_subsingleton h' (c' := ⟨0, by omega⟩)
          (.inr ⟨h0, by simpa [hp] using h0, .inl rfl⟩) (.inl rfl) (by simp)
      · have h' := hr ⟨0, by omega⟩
        exact not_charged_of_subsingleton h' (c' := ⟨0, by omega⟩)
          (.inr ⟨by simpa [hp] using h0, h0, .inr rfl⟩) (.inl rfl) (by simp)
    | succ i ih =>
      intro h
      have c1 : cap n ⟨i + 1, by omega⟩ = 2 := by simp [cap]; omega
      have h1 := hp i
      have h2 := hp (i + 1)
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨fun h0 => ?_, fun h0 => not_not.1 ?_⟩
      · exact not_both_charged_of_load_two (hl ⟨i + 1, by omega⟩) c1 (c := ⟨i, by omega⟩) (c'' := ⟨i + 1, by omega⟩)
          (.inr ⟨h0, h1.1 h0, .inr rfl⟩) (.inr ⟨h0, fun h => h2.1 h h0, .inl rfl⟩) (.inl rfl) (by simp; omega)
          (by simp) (by simp) (i2 (h1.1 h0))
      · have h3 : p i := not_not.1 fun h => h0 (h1.2 h)
        exact not_both_charged_of_load_two (hr ⟨i + 1, by omega⟩) c1 (c := ⟨i, by omega⟩) (c'' := ⟨i + 1, by omega⟩)
          (.inr ⟨h3, h0, .inl rfl⟩) (.inr ⟨h2.2 h0, h0, .inr rfl⟩) (.inl rfl) (by simp; omega)
          (by simp) (by simp) (i1 h3)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k1, k2⟩ := key m (by omega)
  have c1 : cap (m + 1) ⟨m + 1, by omega⟩ = 1 := by simp [cap]
  have : Subsingleton (Fin (cap (m + 1) ⟨m + 1, by omega⟩)) := by rw [c1]; infer_instance
  have h1 := hp m
  by_cases h : p m
  · have h' := hr ⟨m + 1, by omega⟩
    exact not_charged_of_subsingleton h' (c := ⟨m, by omega⟩) (c' := ⟨m + 1, by omega⟩)
      (.inr ⟨h, fun h' => h1.1 h' h, .inl rfl⟩) (.inl rfl) (by simp) (k1 h)
  · have h' := hl ⟨m + 1, by omega⟩
    exact not_charged_of_subsingleton h' (c := ⟨m, by omega⟩) (c' := ⟨m + 1, by omega⟩)
      (.inr ⟨h1.2 h, h, .inr rfl⟩) (.inl rfl) (by simp) (k2 h)

/-! ## A cover when a point is missing -/

theorem load_embedding {A C : Type*} {T χ : A → C → Prop} {a : A} {k : ℕ} (g : C → ℕ) (m : ℕ)
    (h1 : ∀ c, T a c → χ a c → g c < k) (h2 : ∀ c c', T a c → χ a c → T a c' → χ a c' → g c = g c' → c = c')
    (h3 : ∀ c, T a c → ¬ χ a c → m < k ∧ ∀ c', T a c' → χ a c' → g c' ≠ m) : Nonempty (Load T χ a ↪ Fin k) := by
  classical
  refine load_embedding_of_injOn (fun c => if h : χ a c.1 then ⟨g c, h1 c c.2 h⟩ else ⟨m, (h3 c c.2 h).1⟩) ?_
  rintro ⟨c, h⟩ ⟨c', h'⟩ hχ e
  by_cases hχ' : χ a c' <;> simp only [hχ, hχ', dite_true, dite_false, Fin.mk.injEq] at e
  · exact Subtype.ext (h2 c c' h hχ h' hχ' e)
  · exact ((h3 c' h' hχ').2 c h hχ e).elim

theorem exists_cover_of_missing (i : Fin (n + 1)) :
    ∃ 𝓡, CapCover (fun a c => Comb p n a c ∧ a ≠ i) (fun a => Fin (cap n a)) (fun c => Fin (cap n c)) 𝓡 := by
  -- pendant edges go to the pendant, edges of the path towards `i`
  refine exists_of_charging (χ := fun a c => (a = c ∧ ¬ p a) ∨ (a.val = c.val + 1 ∧ c.val < i.val) ∨
    (c.val = a.val + 1 ∧ i.val ≤ a.val)) ⟨fun a => ?_, fun c => ?_⟩
  · have := a.2
    refine load_embedding (fun _ => 0) (cap n a - 1) (fun _ _ _ => cap_pos a) ?_ ?_
    · rintro c c' ⟨h, hi⟩ hχ ⟨h', -⟩ hχ' _
      simp only [Comb, Fin.ext_iff, ne_eq] at *
      by_cases ha : p a <;> simp only [ha, not_true, not_false_eq_true, true_and, false_and, and_true, and_false,
        or_false, false_or] at * <;> omega
    · rintro c ⟨h, hi⟩ hχ
      refine ⟨Nat.sub_lt (cap_pos a) one_pos, fun c' ⟨h', _⟩ hχ' => ?_⟩
      have := c'.2
      simp only [Comb, cap, Fin.ext_iff, ne_eq] at *
      by_cases ha : p a <;> simp only [ha, not_true, not_false_eq_true, true_and, false_and, and_true, and_false,
        or_false, false_or] at *
      · split <;> omega
      · omega
  · have := c.2
    -- what is charged to `c`, in numbers
    have key : ∀ a, Comb p n a c → ¬ ((a = c ∧ ¬ p a) ∨ (a.val = c.val + 1 ∧ c.val < i.val) ∨
        (c.val = a.val + 1 ∧ i.val ≤ a.val)) →
        (p c ∧ a.val = c.val) ∨ (¬ p c ∧ (a.val = c.val + 1 ∧ i.val ≤ c.val ∨ c.val = a.val + 1 ∧ a.val < i.val)) := by
      rintro a (rfl | ⟨-, h, h'⟩) hχ
      · exact .inl ⟨not_not.1 fun h => hχ (.inl ⟨rfl, h⟩), rfl⟩
      · exact .inr ⟨h, by omega⟩
    refine load_embedding (T := fun c a => Comb p n a c ∧ a ≠ i)
      (fun a => if c.val < a.val ∧ 0 < c.val ∧ c = i then 1 else 0) (cap n c - 1) ?_ ?_ ?_
    · rintro a ⟨h, hi⟩ hχ
      have := a.2
      have := key a h hχ
      simp only [cap, Fin.ext_iff]
      split <;> split <;> omega
    · rintro a a' ⟨h, hi⟩ hχ ⟨h', hi'⟩ hχ' e
      have h1 := key a h hχ
      have h2 := key a' h' hχ'
      rw [ne_eq, Fin.ext_iff] at hi hi'
      rw [Fin.ext_iff]
      simp only [Fin.ext_iff] at e
      by_cases hc : p c <;>
        simp only [hc, true_and, false_and, not_true, not_false_eq_true, or_false, false_or] at h1 h2
      · omega
      · split at e <;> split at e <;> omega
    · rintro a ⟨h, hi⟩ hχ
      rw [not_not] at hχ
      refine ⟨Nat.sub_lt (cap_pos c) one_pos, fun a' ⟨h', hi'⟩ hχ' => ?_⟩
      have h2 := key a' h' hχ'
      have := a'.2
      rw [ne_eq, Fin.ext_iff] at hi hi'
      simp only [cap, Fin.ext_iff]
      have h1 : ¬ p c ∧ (a.val = c.val ∨ (a.val = c.val + 1 ∧ c.val < i.val) ∨
          (c.val = a.val + 1 ∧ i.val ≤ a.val)) := by
        rcases h with rfl | ⟨-, h, h'⟩
        · exact ⟨fun h => by rcases hχ with ⟨-, h'⟩ | h' | h' <;> [exact h' h; omega; omega], .inl rfl⟩
        · exact ⟨h, hχ.imp_left fun h => congrArg Fin.val h.1⟩
      simp only [h1.1, false_and, not_false_eq_true, true_and, false_or] at h2
      split <;> split <;> omega

theorem exists_cover_comap (hp : ∀ i, p (i + 1) ↔ ¬ p i) {A C : Type*} (f : A → Fin (n + 1))
    (g : C → Fin (n + 1)) (h : ¬ (f.Surjective ∧ g.Surjective)) :
    ∃ 𝓡, CapCover (fun a c => Comb p n (f a) (g c)) (fun a => Fin (cap n (f a))) (fun c => Fin (cap n (g c))) 𝓡 := by
  by_cases hf : f.Surjective
  · obtain ⟨i, hi⟩ := not_forall.1 fun hg => h ⟨hf, hg⟩
    -- exchange the sides
    obtain ⟨𝓡, h'⟩ := exists_cover_of_missing (p := fun i => ¬ p i) i
    have h1 := (h'.comap g f).swap
    refine ⟨_, fun a c => Iff.trans ?_ (h1.iff a c), h1.left, h1.right⟩
    rw [← comb_swap hp]
    exact (and_iff_left fun e => hi ⟨c, e⟩).symm
  · obtain ⟨i, hi⟩ := not_forall.1 hf
    obtain ⟨𝓡, h'⟩ := exists_cover_of_missing (p := p) i
    have h1 := h'.comap f g
    exact ⟨_, fun a c => Iff.trans (and_iff_left fun e => hi ⟨a, e⟩).symm (h1.iff a c), h1.left, h1.right⟩

/-! ## No bounded list of forbidden parts -/

theorem exists_minimal (N : ℕ) :
    ∃ n > N, ∃ (T : Fin n → Fin n → Prop) (α β : Fin n → ℕ), PairLaw T ∧ (∀ i, 0 < α i ∧ α i ≤ 2) ∧
      (∀ i, 0 < β i ∧ β i ≤ 2) ∧ (¬ ∃ 𝓡, CapCover T (fun a => Fin (α a)) (fun c => Fin (β c)) 𝓡) ∧
      ∀ (A C : Type) (f : A → Fin n) (g : C → Fin n), ¬ (f.Surjective ∧ g.Surjective) →
        ∃ 𝓡, CapCover (fun a c => T (f a) (g c)) (fun a => Fin (α (f a))) (fun c => Fin (β (g c))) 𝓡 :=
  have hp : ∀ i, Even (i + 1) ↔ ¬ Even i := fun _ => Nat.even_add_one
  ⟨N + 1 + 1, by omega, Comb Even (N + 1), cap _, cap _, rectangleFree, fun i => ⟨cap_pos i, cap_le_two i⟩,
    fun i => ⟨cap_pos i, cap_le_two i⟩, not_exists_cover hp N.succ_pos,
    fun _ _ f g => exists_cover_comap hp f g⟩

/-- A relation with numbers as capacities at its points. -/
structure Capacitated where
  A : Type
  C : Type
  T : A → C → Prop
  α : A → ℕ
  β : C → ℕ

namespace Capacitated

def Coverable (G : Capacitated) : Prop := ∃ 𝓡, CapCover G.T (fun a => Fin (G.α a)) (fun c => Fin (G.β c)) 𝓡

/-- `G` is, up to names, the part of `H` on some of its points, with the same capacities. -/
def IsPart (G H : Capacitated) : Prop :=
  ∃ (f : G.A ↪ H.A) (g : G.C ↪ H.C), (∀ a c, G.T a c ↔ H.T (f a) (g c)) ∧ (∀ a, G.α a = H.α (f a)) ∧
    ∀ c, G.β c = H.β (g c)

theorem IsPart.coverable {G H : Capacitated} (h : G.IsPart H) (hH : H.Coverable) : G.Coverable := by
  obtain ⟨A, C, T, α, β⟩ := G
  obtain ⟨f, g, hT, hα, hβ⟩ : ∃ (f : A ↪ H.A) (g : C ↪ H.C), (∀ a c, T a c ↔ H.T (f a) (g c)) ∧
    (∀ a, α a = H.α (f a)) ∧ ∀ c, β c = H.β (g c) := h
  obtain ⟨_, h⟩ := hH
  obtain rfl : T = _ := funext₂ fun a c => propext (hT a c)
  obtain rfl : α = _ := funext hα
  obtain rfl : β = _ := funext hβ
  exact ⟨_, h.comap f g⟩

end Capacitated

open Capacitated

theorem no_bounded_basis (N : ℕ) (F : Set Capacitated) (hF : ∀ G ∈ F, Finite G.A → Nat.card G.A ≤ N) :
    ¬ ∀ H : Capacitated, Finite H.A → Finite H.C → PairLaw H.T → (∀ a, H.α a ≤ 2) → (∀ c, H.β c ≤ 2) →
      (H.Coverable ↔ ∀ G ∈ F, ¬ G.IsPart H) := by
  intro h
  obtain ⟨n, hn, T, α, β, hT, hα, hβ, h1, h2⟩ := exists_minimal N
  have := mt (h ⟨Fin n, Fin n, T, α, β⟩ inferInstance inferInstance hT (fun a => (hα a).2) fun c => (hβ c).2).2 h1
  push Not at this
  obtain ⟨⟨A, C, T', α', β'⟩, hG, h3⟩ := this
  obtain ⟨f, g, e1, e2, e3⟩ : ∃ (f : A ↪ Fin n) (g : C ↪ Fin n), (∀ a c, T' a c ↔ T (f a) (g c)) ∧
    (∀ a, α' a = α (f a)) ∧ ∀ c, β' c = β (g c) := h3
  obtain rfl : T' = _ := funext₂ fun a c => propext (e1 a c)
  obtain rfl : α' = _ := funext e2
  obtain rfl : β' = _ := funext e3
  have fA : Finite A := .of_injective f f.injective
  have fC : Finite C := .of_injective g g.injective
  by_cases hs : Function.Surjective f ∧ Function.Surjective g
  · have h3 := hF _ hG fA
    have h4 := Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hs.1⟩)
    simp only [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h3 h4
    omega
  · refine (h ⟨A, C, fun a c => T (f a) (g c), fun a => α (f a), fun c => β (g c)⟩ fA fC
      (fun a a' c c' k1 k2 k3 k4 k5 => ?_) (fun a => (hα _).2) fun c => (hβ _).2).1
      (h2 A C f g hs) _ hG ⟨.refl _, .refl _, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
    exact g.injective (hT _ _ _ _ (f.injective.ne k1) k2 k3 k4 k5)

theorem no_finite_basis (F : Set Capacitated) (hF : F.Finite) :
    ¬ ∀ H : Capacitated, Finite H.A → Finite H.C → PairLaw H.T → (∀ a, H.α a ≤ 2) → (∀ c, H.β c ≤ 2) →
      (H.Coverable ↔ ∀ G ∈ F, ¬ G.IsPart H) := by
  obtain ⟨N, hN⟩ := (hF.image fun G => Nat.card G.A).bddAbove
  exact no_bounded_basis N F fun G hG _ => hN ⟨G, hG, rfl⟩

end Cascade.Matching.MinimalObstructions
