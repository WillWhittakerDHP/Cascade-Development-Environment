import Cascade.Assembly

/-!
# Assembly order for pairs and for histories

For the image compatibility, assembling before or after redescribing both parts gives the same family iff the
redescription of pairs has middle exchange (`order_image_iff_middleExchange`).

For histories the redescription becomes a step relation, with retained data at each stage.

*Joint records and joint runs.*  The steps are joint, and `h` is what is retained of the joint state.  Each step of the
record of a joint history is that of some joint step (`recorded_steps`).  Every such record, of any positive number of
steps, comes from one joint history iff at every cut the states in which a joint history with the record so far can end
have middle exchange with the next step (`histories_exact_iff`).

*Assembling at each stage, and evolving the parts and then assembling.*  Each joint run gives a pair of part runs whose
records are coarsely compatible at each stage (`JointEndsAt.partsFit`).  Every such pair of records, of any length,
comes from a joint run iff the two orders agree at the first stage, for full families, and at every cut a back condition
holds: where the parts have pasts with a jointly realized record, and can each step so that the results are coarsely
compatible, some joint past with that record has a joint step to finely compatible states with the same retained values
(`partHistories_exact_iff`).  The orders can agree for full families at every stage and not for histories
(`static_exact_histories_not`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Order

open Relational

theorem order_image_iff_middleExchange {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'} {Γ₁ : Set X} {Γ₂ : Set Y}
    {K : X → Y → Prop} :
    thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆ assembleThen f g Γ₁ Γ₂ K ↔
      MiddleExchange (fun p (m : X × Y) => (m.1 ∈ Γ₁ ∧ m.2 ∈ Γ₂) ∧ Prod.map f g m = p) (Prod.map f g)
        (fun m (_ : Unit) => K m.1 m.2) := by
  rw [order_exact_iff_image]
  constructor
  · rintro H _ _ ⟨_, ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, rfl⟩, rfl⟩, ⟨x₀, y₀⟩, e, hK⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨x', hx', y', hy', h₁, h₂, hK'⟩ := H x hx y hy x₀ y₀ e₁ e₂ hK
    exact ⟨(x', y'), ⟨⟨hx', hy'⟩, Prod.ext h₁ h₂⟩, hK'⟩
  · intro H x hx y hy x₀ y₀ e₁ e₂ hK
    obtain ⟨⟨x', y'⟩, ⟨⟨hx', hy'⟩, e⟩, hK'⟩ :=
      H (f x, g y) () ⟨_, ⟨(x, y), ⟨⟨hx, hy⟩, rfl⟩, rfl⟩, (x₀, y₀), Prod.ext e₁ e₂, hK⟩
    exact ⟨x', hx', y', hy', (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2, hK'⟩

section Histories

variable {M N : Type} (S : ℕ → M → M → Prop) (h : M → N)

/-- Some joint history of `n` steps has the record `c` and ends in `m`.  The step `S i` at stage `i` may carry the
compatibility of the parts, and an input or label. -/
def EndsAt (n : ℕ) (c : ℕ → N) (m : M) : Prop :=
  ∃ r : ℕ → M, (∀ i < n, S i (r i) (r (i + 1))) ∧ (∀ i ≤ n, h (r i) = c i) ∧ r n = m

/-- Each step of the record `c` is that of some joint step; different steps need not share a joint state. -/
def StepsFit (n : ℕ) (c : ℕ → N) : Prop := ∀ i < n, ∃ m m', S i m m' ∧ h m = c i ∧ h m' = c (i + 1)

variable {S h}

theorem EndsAt.succ {n : ℕ} {c : ℕ → N} {m m' : M}
    (H : EndsAt S h n c m) (hs : S n m m') (e : h m' = c (n + 1)) : EndsAt S h (n + 1) c m' := by
  obtain ⟨r, hr, hr', rfl⟩ := H
  refine ⟨Function.update r (n + 1) m', fun i hi => ?_, fun i hi => ?_, by simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simpa [show i ≠ n + 1 by omega, show i ≠ n by omega] using hr i hi
    · simpa using hs
  · rcases Nat.le_succ_iff.1 hi with hi | rfl
    · simpa [show i ≠ n + 1 by omega] using hr' i hi
    · simpa using e

theorem EndsAt.pred {n : ℕ} {c : ℕ → N} {m' : M}
    (H : EndsAt S h (n + 1) c m') : ∃ m, EndsAt S h n c m ∧ S n m m' ∧ h m' = c (n + 1) := by
  obtain ⟨r, hr, hr', rfl⟩ := H
  exact ⟨r n, ⟨r, fun i hi => hr i (by omega), fun i hi => hr' i (by omega), rfl⟩, hr n (by omega), hr' _ le_rfl⟩

theorem EndsAt.congr {n : ℕ} {c c' : ℕ → N} {m : M}
    (H : EndsAt S h n c m) (e : ∀ i ≤ n, c i = c' i) : EndsAt S h n c' m := by
  obtain ⟨r, hr, hr', rfl⟩ := H
  exact ⟨r, hr, fun i hi => (hr' i hi).trans (e i hi), rfl⟩

theorem recorded_steps {n : ℕ} {c : ℕ → N} {m : M} (H : EndsAt S h n c m) : StepsFit S h n c := by
  obtain ⟨r, hs, hr, -⟩ := H
  exact fun i hi => ⟨r i, r (i + 1), hs i hi, hr i hi.le, hr (i + 1) hi⟩

theorem histories_exact_iff :
    (∀ n c, StepsFit S h (n + 1) c → ∃ m, EndsAt S h (n + 1) c m) ↔
      ∀ n, MiddleExchange (EndsAt S h n) h fun m v => ∃ m', S n m m' ∧ h m' = v := by
  constructor
  · rintro H n c v ⟨_, ⟨m, hm, rfl⟩, m₀, e, m₁, hs, rfl⟩
    have hn : h m = c n := by obtain ⟨r, -, hr, rfl⟩ := hm; exact hr n le_rfl
    have hc : ∀ i ≤ n, Function.update c (n + 1) (h m₁) i = c i := fun i hi => by simp [show i ≠ n + 1 by omega]
    obtain ⟨_, r, hr, hr', -⟩ := H n (Function.update c (n + 1) (h m₁)) fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hc i hi.le, hc (i + 1) hi]
        exact recorded_steps hm i hi
      · exact ⟨m₀, m₁, hs, by rw [hc i le_rfl, e, hn], by simp⟩
    exact ⟨r n, ⟨r, fun i hi => hr i (by omega), fun i hi => (hr' i (by omega)).trans (hc i hi), rfl⟩,
      r (n + 1), hr n (by omega), by simpa using hr' (n + 1) le_rfl⟩
  · intro H n c hc
    have step : ∀ k ≤ n, (∃ m, EndsAt S h k c m) → ∃ m, EndsAt S h (k + 1) c m := by
      rintro k hk ⟨m, hm⟩
      obtain ⟨m₀, m₁, hs, e₀, e₁⟩ := hc k (by omega)
      have hk : h m = c k := by obtain ⟨r, -, hr, rfl⟩ := hm; exact hr k le_rfl
      obtain ⟨_, hm', m', hs', e'⟩ := H k c (c (k + 1)) ⟨_, ⟨m, hm, rfl⟩, m₀, e₀.trans hk.symm, m₁, hs, e₁⟩
      exact ⟨m', hm'.succ hs' e'⟩
    have key : ∀ k ≤ n, ∃ m, EndsAt S h (k + 1) c m := fun k hk => by
      induction k with
      | zero =>
        obtain ⟨m₀, -, -, e₀, -⟩ := hc 0 (by omega)
        exact step 0 hk ⟨m₀, fun _ => m₀, by simp, by simp [e₀], rfl⟩
      | succ k ih => exact step _ hk (ih (by omega))
    exact key n le_rfl

/-! ## Evolving the parts, then assembling -/

variable {X Y X' Y' : Type} (S₁ : ℕ → X → X → Prop) (S₂ : ℕ → Y → Y → Prop) (K : ℕ → X → Y → Prop) (f : X → X')
  (g : Y → Y')

/-- Assembled at each stage: some runs of the two parts, compatible at every stage `0, …, n`, have the joint record `c`
and end in `m`. -/
def JointEndsAt (n : ℕ) (c : ℕ → X' × Y') (m : X × Y) : Prop :=
  EndsAt (fun i m m' => (S₁ i m.1 m'.1 ∧ S₂ i m.2 m'.2) ∧ K i m.1 m.2) (Prod.map f g) n c m ∧ K n m.1 m.2

/-- Evolved first: each part has a run with its side of the record `c`, and the two sides are coarsely compatible at
every stage. -/
def PartsFit (K' : ℕ → X' → Y' → Prop) (n : ℕ) (c : ℕ → X' × Y') : Prop :=
  ((∃ x, EndsAt S₁ f n (fun i => (c i).1) x) ∧ ∃ y, EndsAt S₂ g n (fun i => (c i).2) y) ∧
    ∀ i ≤ n, K' i (c i).1 (c i).2

variable {S₁ S₂ K f g} {K' : ℕ → X' → Y' → Prop}

theorem JointEndsAt.partsFit (hK : ∀ i x y, K i x y → K' i (f x) (g y)) {n : ℕ} {c : ℕ → X' × Y'} {m : X × Y}
    (H : JointEndsAt S₁ S₂ K f g n c m) : PartsFit S₁ S₂ f g K' n c := by
  obtain ⟨⟨r, hs, hr, rfl⟩, hn⟩ := H
  refine ⟨⟨⟨_, fun i => (r i).1, fun i hi => (hs i hi).1.1, fun i hi => congrArg Prod.fst (hr i hi), rfl⟩,
    ⟨_, fun i => (r i).2, fun i hi => (hs i hi).1.2, fun i hi => congrArg Prod.snd (hr i hi), rfl⟩⟩, fun i hi => ?_⟩
  rw [← hr i hi]
  rcases hi.lt_or_eq with h | rfl
  · exact hK _ _ _ (hs i h).2
  · exact hK _ _ _ hn

theorem partHistories_exact_iff (hK : ∀ i x y, K i x y → K' i (f x) (g y)) :
    (∀ n c, PartsFit S₁ S₂ f g K' n c → ∃ m, JointEndsAt S₁ S₂ K f g n c m) ↔
      thenAssemble f g .univ .univ (K' 0) ⊆ assembleThen f g .univ .univ (K 0) ∧
      ∀ n c x y x' y', (∃ m, JointEndsAt S₁ S₂ K f g n c m) →
        EndsAt S₁ f n (fun i => (c i).1) x → EndsAt S₂ g n (fun i => (c i).2) y → S₁ n x x' → S₂ n y y' →
        K' (n + 1) (f x') (g y') → ∃ m, ∃ m' : X × Y, JointEndsAt S₁ S₂ K f g n c m ∧ S₁ n m.1 m'.1 ∧ S₂ n m.2 m'.2 ∧
          K (n + 1) m'.1 m'.2 ∧ f m'.1 = f x' ∧ g m'.2 = g y' := by
  constructor
  · refine fun H => ⟨?_, fun n c x y x' y' ⟨m, hm⟩ hx hy hs₁ hs₂ hk => ?_⟩
    · rintro ⟨_, _⟩ ⟨⟨x, -, rfl⟩, ⟨y, -, rfl⟩, hk⟩
      obtain ⟨m, ⟨r, -, hr, rfl⟩, hm⟩ := H 0 (fun _ => (f x, g y))
        ⟨⟨⟨x, fun _ => x, by simp, by simp, rfl⟩, ⟨y, fun _ => y, by simp, by simp, rfl⟩⟩,
          fun i hi => by obtain rfl : i = 0 := by omega
                         exact hk⟩
      exact ⟨r 0, ⟨trivial, trivial, hm⟩, hr 0 le_rfl⟩
    · set c' := Function.update c (n + 1) (f x', g y') with hc'
      have e : ∀ i ≤ n, c i = c' i := fun i hi => by simp [hc', show i ≠ n + 1 by omega]
      have e' : c' (n + 1) = (f x', g y') := by simp [hc']
      obtain ⟨m', hm', hk'⟩ := H (n + 1) c'
        ⟨⟨⟨x', (hx.congr fun i hi => congrArg Prod.fst (e i hi)).succ hs₁ (by simp [e'])⟩,
        ⟨y', (hy.congr fun i hi => congrArg Prod.snd (e i hi)).succ hs₂ (by simp [e'])⟩⟩, fun i hi => by
          rcases Nat.le_succ_iff.1 hi with hi | rfl
          · exact e i hi ▸ (hm.partsFit hK).2 i hi
          · rw [e']; exact hk⟩
      obtain ⟨m₀, hm₀, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hm'.pred
      obtain ⟨h₅, h₆⟩ := Prod.ext_iff.1 (h₄.trans e')
      exact ⟨m₀, m', ⟨hm₀.congr fun i hi => (e i hi).symm, h₃⟩, h₁, h₂, hk', h₅, h₆⟩
  · rintro ⟨H₀, H⟩ n
    induction n with
    | zero =>
      rintro c ⟨⟨⟨_, r, -, hr, rfl⟩, ⟨_, r', -, hr', rfl⟩⟩, hk⟩
      obtain ⟨m, ⟨-, -, hm⟩, e⟩ :=
        H₀ (a := c 0) ⟨⟨r 0, trivial, hr 0 le_rfl⟩, ⟨r' 0, trivial, hr' 0 le_rfl⟩, hk 0 le_rfl⟩
      exact ⟨m, ⟨fun _ => m, by simp, fun i hi => by obtain rfl : i = 0 := by omega
                                                     exact e, rfl⟩, hm⟩
    | succ n ih =>
      rintro c ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hk⟩
      obtain ⟨x, hx, hs₁, e₁⟩ := hx'.pred
      obtain ⟨y, hy, hs₂, e₂⟩ := hy'.pred
      obtain ⟨m, m', hm, h₁, h₂, h₃, h₄, h₅⟩ := H n c x y x' y' (ih c ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, fun i hi => hk i (by omega)⟩)
        hx hy hs₁ hs₂ (by rw [e₁, e₂]; exact hk _ le_rfl)
      exact ⟨m', hm.1.succ ⟨⟨h₁, h₂⟩, hm.2⟩ (Prod.ext (h₄.trans e₁) (h₅.trans e₂)), h₃⟩

theorem static_exact_histories_not :
    let u : Bool → Unit := fun _ => ()
    let K : ℕ → Bool → Bool → Prop := fun _ => Eq
    let S₁ : ℕ → Bool → Bool → Prop := fun _ => Eq
    let S₂ : ℕ → Bool → Bool → Prop := fun _ => Ne
    (∀ i, assembleThen u u .univ .univ (K i) = thenAssemble u u .univ .univ fun _ _ => True) ∧
      PartsFit S₁ S₂ u u (fun _ _ _ => True) 1 (fun _ => ((), ())) ∧
      ¬ ∃ m, JointEndsAt S₁ S₂ K u u 1 (fun _ => ((), ())) m := by
  refine ⟨fun i => (assembleThen_le fun _ _ _ => trivial).antisymm
      (order_exact_iff.2 fun x _ _ _ _ => ⟨x, trivial, x, trivial, rfl, rfl, rfl⟩),
    ⟨⟨⟨true, fun _ => true, fun _ _ => rfl, fun _ _ => rfl, rfl⟩,
      ⟨true, fun i => i == 1, fun i hi => by obtain rfl : i = 0 := by omega
                                             decide, fun _ _ => rfl, rfl⟩⟩, fun _ _ => trivial⟩, ?_⟩
  rintro ⟨_, ⟨r, hr, -, rfl⟩, h⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hr 0 (by omega)
  exact h₂ (h₃.symm.trans (h₁.trans h))

end Histories

end Cascade.Assembly.Order
