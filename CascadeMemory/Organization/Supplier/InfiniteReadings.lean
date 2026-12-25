import CascadeMemory.Organization.Supplier.Readings

/-!
# Infinitely many readings of an organization

A set of readings may name infinitely many keys and bearers, for instance every component of a whole or a whole table.

* **Suppliers with the laws** (`exists_lawful_iff`).  One of them gives every reading of a set exactly when no finitely
  many of the readings are in conflict (`Clash`) and no bearer is `Unplaced`: read true of a key that makes it a
  constituent of a whole with a component, and read out of every component of that whole.
* **Compactness fails** (`not_compact`), since no finitely many readings leave a bearer unplaced.  At each finite set
  of keys and bearers a supplier is some well-formed organization exactly when it obeys the clauses of the laws other
  than "a constituent of a partitioned whole is in a component" (`agree_everywhere_iff`).
* **Organizations** (`exists_org_fits_set_iff`).  When the readings name finitely many wholes, a well-formed organization
  gives them all exactly when moreover the true ones name finitely many bearers.  With every whole read this fails, since
  the blobs of an organization are then read too: `lonely` obeys the laws, holds of one bearer, and is the supplier of no
  organization (`lonely_not_org`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.InfiniteReadings
open Cascade Cascade.Reference Realization Splicing Readings

abbrev Reading := (Key × ℕ) × Bool

/-- `Readings.Conflict` for a set of readings. -/
def Clash (r : Set Reading) : Prop := ∃ l : List Reading, (∀ e ∈ l, e ∈ r) ∧ Conflict l

/-- Some reading true of `b` makes it a constituent of `X`. -/
def SaidIn (r : Set Reading) (X b : ℕ) : Prop := ∃ k, ((k, b), true) ∈ r ∧ Entails k (.constituent X)

/-- The whole `X` is read to have a component and `b` to be in `X`, and `b` is read out of every component of `X`. -/
def Unplaced (r : Set Reading) (X b : ℕ) : Prop :=
  (∃ c b', ((.inComponent X c, b'), true) ∈ r) ∧ SaidIn r X b ∧ ∀ c, ((.inComponent X c, b), false) ∈ r

theorem exists_lawful {r : Set Reading} (h : ¬ Clash r) (hu : ∀ X b, ¬ Unplaced r X b) : ∃ A, Organizational A ∧
    (∀ e ∈ r, (A.holds e.1.1 e.1.2 ↔ e.2 = true)) ∧ ∀ k b, A.holds k b → ∃ k', ((k', b), true) ∈ r := by
  have h2 : ∀ {e e'}, e ∈ r → e' ∈ r → ¬ Conflict [e, e'] := fun he he' hc => h ⟨_, by simp [he, he'], hc⟩
  have h1 : ∀ {k k' b}, ((k, b), true) ∈ r → ((k', b), false) ∈ r → ¬ Entails k k' := fun hk hk' e =>
    h2 hk hk' (.inl ⟨_, .head _, _, .tail _ (.head _), ⟨rfl, rfl⟩, rfl, e⟩)
  let P : ℕ → Prop := fun X => ∃ c b, ((.inComponent X c, b), true) ∈ r
  have hf : ∀ X b, ∃ c, P X → SaidIn r X b → ((.inComponent X c, b), false) ∉ r := fun X b => by
    by_contra hn
    push Not at hn
    exact hu X b ⟨(hn 0).1, (hn 0).2.1, fun c => (hn c).2.2⟩
  choose f hf using hf
  let up : Key → ℕ → Prop := fun k b => ∃ k', ((k', b), true) ∈ r ∧ Entails k' k
  let t : Key → ℕ → Prop := fun k b => ((k, b), true) ∈ r
  let A : Atoms := ⟨fun X b => up (.constituent X) b, fun X b => t (.member X) b,
    fun X c b => t (.inComponent X c) b ∨
      (c = f X b ∧ P X ∧ up (.constituent X) b ∧ ¬ ∃ c', t (.inComponent X c') b),
    fun b X ℓ => up (.reaches X ℓ) b⟩
  refine ⟨A, ⟨fun X b => exists_congr fun k => and_congr_right fun _ => ?_,
    fun X b ℓ ⟨k, hk, e⟩ => ⟨k, hk, e.trans ⟨rfl, Nat.le_succ ℓ⟩⟩, fun X b hm => ⟨_, hm, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · cases k <;> simp [Entails]
  · rintro X ⟨c, b₀, hc⟩ b
    have hP : P X := hc.elim (fun hc => ⟨c, b₀, hc⟩) (·.2.1)
    refine ⟨fun hm => ?_, fun hb => ?_, ?_⟩
    · obtain ⟨c, b', hc⟩ := hP
      exact h2 hm hc (.inr (.inl ⟨_, .head _, _, .tail _ (.head _), ⟨rfl, rfl⟩, rfl⟩))
    · by_cases hc : ∃ c', t (.inComponent X c') b
      · obtain ⟨c', hc⟩ := hc; exact ⟨c', .inl hc⟩
      · exact ⟨f X b, .inr ⟨rfl, hP, hb, hc⟩⟩
    · rintro ⟨c', hc | hc⟩
      exacts [⟨_, hc, rfl⟩, hc.2.2.1]
  · rintro X b c₁ c₂ c₃ (h₁ | h₁) (h₂ | h₂) (h₃ | h₃)
    · by_contra hn
      push Not at hn
      exact h ⟨_, List.forall_mem_cons.2 ⟨h₁, List.forall_mem_cons.2 ⟨h₂, List.forall_mem_singleton.2 h₃⟩⟩,
        .inr (.inr ⟨_, .head _, _,
        .tail _ (.head _), _, .tail _ (.tail _ (.head _)), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hn⟩)⟩
    · exact absurd ⟨_, h₁⟩ h₃.2.2.2
    · exact absurd ⟨_, h₁⟩ h₂.2.2.2
    · exact absurd ⟨_, h₁⟩ h₂.2.2.2
    · exact absurd ⟨_, h₂⟩ h₁.2.2.2
    · exact absurd ⟨_, h₂⟩ h₁.2.2.2
    · exact absurd ⟨_, h₃⟩ h₁.2.2.2
    · exact .inl (h₁.1.trans h₂.1.symm)
  · rintro ⟨⟨k, b⟩, v⟩ he
    cases v with
    | true =>
      refine iff_of_true ?_ rfl
      cases k with
      | constituent X => exact ⟨_, he, Entails.refl _⟩
      | member X => exact he
      | inComponent X c => exact .inl he
      | reaches X ℓ => exact ⟨_, he, Entails.refl _⟩
    | false =>
      refine iff_of_false ?_ Bool.false_ne_true
      cases k with
      | constituent X => exact fun ⟨k, hk, e⟩ => h1 hk he e
      | member X => exact fun hk => h1 hk he (Entails.refl _)
      | inComponent X c =>
        rintro (hk | ⟨e, hP, hb, -⟩)
        · exact h1 hk he (Entails.refl _)
        · exact hf X b hP hb (e ▸ he)
      | reaches X ℓ => exact fun ⟨k, hk, e⟩ => h1 hk he e
  · rintro (X | X | ⟨X, c⟩ | ⟨X, ℓ⟩) b hb
    · exact hb.imp fun _ => And.left
    · exact ⟨_, hb⟩
    · exact hb.elim (fun h => ⟨_, h⟩) fun h => h.2.2.1.imp fun _ => And.left
    · exact hb.imp fun _ => And.left

theorem exists_lawful_iff (r : Set Reading) : (∃ A, Organizational A ∧ ∀ e ∈ r, (A.holds e.1.1 e.1.2 ↔ e.2 = true)) ↔
    ¬ Clash r ∧ ∀ X b, ¬ Unplaced r X b := by
  constructor
  · rintro ⟨A, hA, hf⟩
    refine ⟨fun ⟨l, hl, hc⟩ => not_conflict_of_fits hA (fun e he => hf e (hl e he)) hc, ?_⟩
    rintro X b ⟨⟨c, b', hc⟩, ⟨k, hk, e⟩, hall⟩
    obtain ⟨c', h'⟩ := (hA.components X ⟨c, b', (hf _ hc).2 rfl⟩ b).2.1 (holds_of_entails hA e ((hf _ hk).2 rfl))
    exact Bool.false_ne_true ((hf _ (hall c')).1 h')
  · rintro ⟨hc, hu⟩
    obtain ⟨A, hA, hf, -⟩ := exists_lawful hc hu
    exact ⟨A, hA, hf⟩

theorem exists_org_fits_set_iff {r : Set Reading} {N : ℕ} (hr : ∀ e ∈ r, e.1.1.whole < N) :
    (∃ O : Org, O.wellFormed = true ∧ ∀ e ∈ r, (O.atoms.holds e.1.1 e.1.2 ↔ e.2 = true)) ↔
      ¬ Clash r ∧ (∀ X b, ¬ Unplaced r X b) ∧ ∃ R, ∀ k b, ((k, b), true) ∈ r → b < R := by
  constructor
  · rintro ⟨O, hO, h⟩
    obtain ⟨h1, h2⟩ := (exists_lawful_iff r).1 ⟨_, organizational_atoms hO, h⟩
    obtain ⟨R, -, hR, -⟩ := exists_bounds hO
    exact ⟨h1, h2, R, fun k b he => hR k b ((h _ he).2 rfl)⟩
  · classical
    rintro ⟨h1, h2, R, hR⟩
    obtain ⟨A, hA, hf, hs⟩ := exists_lawful h1 h2
    let g : ℕ × ℕ → ℕ := fun p => if e : ∃ ℓ, A.reaches p.2 p.1 ℓ then Nat.find e else 0
    obtain ⟨O, hO, -, -, hag⟩ := exists_org_eq hA (N := N) (R := R) (L := (Finset.range N ×ˢ Finset.range R).sup g)
      (fun k b _ hk => (hs k b hk).elim fun k' => hR k' b) fun X b ℓ hX hk => by
        have e : ∃ ℓ, A.reaches (X, b).2 (X, b).1 ℓ := ⟨ℓ, hk⟩
        have hb : b < R := (hs (.reaches X ℓ) b hk).elim fun k' => hR k' b
        have := Finset.le_sup (f := g) (Finset.mk_mem_product (Finset.mem_range.2 hX) (Finset.mem_range.2 hb))
        exact reaches_mono hA this (by simpa only [g, dite_eq_left e] using Nat.find_spec e)
    exact ⟨O, hO, fun e he => (hag _ (hr e he) _).trans (hf e he)⟩

/-- One bearer inside whole `0` without being a member of it, and nothing in any other whole. -/
def lonely : Atoms := ⟨fun X b => X = 0 ∧ b = 0, fun _ _ => False, fun _ _ _ => False, fun b X _ => X = 0 ∧ b = 0⟩

theorem lonely_not_org : Organizational lonely ∧
    (∀ (keys : List Key) (bearers : List ℕ), ∃ O : Org, O.wellFormed = true ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ lonely.holds k b)) ∧
    ¬ ∃ O : Org, O.wellFormed = true ∧ ∀ k b, O.atoms.holds k b ↔ lonely.holds k b := by
  have h : Organizational lonely := ⟨fun _ _ => Iff.rfl, fun _ _ _ => id, fun _ _ h => h.elim,
    fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩
  refine ⟨h, fun K B => (exists_org_agree h K B 0).imp fun _ h => ⟨h.1, h.2.2.2⟩, ?_⟩
  rintro ⟨O, -, ha⟩
  obtain ⟨hX, y, hs, hy, hb⟩ := (ha (.constituent 0) 0).2 ⟨rfl, rfl⟩
  have hy0 : y.val = 0 := ((ha (.constituent y) 0).1 ⟨y.2, y, .refl, hy, hb⟩).1
  obtain rfl : y = ⟨0, hX⟩ := Fin.ext hy0
  exact (ha (.member 0) 0).1 ⟨hX, .atom hy hb⟩

theorem agree_everywhere_iff (A : Atoms) :
    (∀ (keys : List Key) (bearers : List ℕ) (N : ℕ), ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b)) ↔ ∀ i, i ≠ 5 → laws A i := by
  classical
  constructor
  · intro h
    have use (K : List Key) (B : List ℕ) : ∃ O : Org, Organizational O.atoms ∧
        ∀ k ∈ K, ∀ b ∈ B, (O.atoms.holds k b ↔ A.holds k b) :=
      (h K B 0).imp fun O h => ⟨organizational_atoms h.1, h.2.2⟩
    intro i hi
    fin_cases i
    · intro X b
      obtain ⟨O, hO, ha⟩ := use [.reaches X 0, .constituent X] [b]
      exact (ha (.reaches X 0) (by simp) b (by simp)).symm.trans
        ((hO.reaches_zero X b).trans (ha (.constituent X) (by simp) b (by simp)))
    · intro X b ℓ hr
      obtain ⟨O, hO, ha⟩ := use [.reaches X ℓ, .reaches X (ℓ + 1)] [b]
      exact (ha (.reaches X (ℓ + 1)) (by simp) b (by simp)).1
        (hO.reaches_succ X b ℓ ((ha (.reaches X ℓ) (by simp) b (by simp)).2 hr))
    · intro X b hm
      obtain ⟨O, hO, ha⟩ := use [.member X, .constituent X] [b]
      exact (ha (.constituent X) (by simp) b (by simp)).1
        (hO.constituent_of_member X b ((ha (.member X) (by simp) b (by simp)).2 hm))
    · intro X c b b' hc hm
      obtain ⟨O, hO, ha⟩ := use [.member X, .inComponent X c] [b, b']
      exact (hO.components X ⟨c, b, (ha (.inComponent X c) (by simp) b (by simp)).2 hc⟩ b').1
        ((ha (.member X) (by simp) b' (by simp)).2 hm)
    · intro X c b hc
      obtain ⟨O, hO, ha⟩ := use [.constituent X, .inComponent X c] [b]
      have hc := (ha (.inComponent X c) (by simp) b (by simp)).2 hc
      exact (ha (.constituent X) (by simp) b (by simp)).1 ((hO.components X ⟨c, b, hc⟩ b).2.2 ⟨c, hc⟩)
    · exact absurd rfl hi
    · intro X b c₁ c₂ c₃ h₁ h₂ h₃
      obtain ⟨O, hO, ha⟩ := use [.inComponent X c₁, .inComponent X c₂, .inComponent X c₃] [b]
      exact hO.overlap X b _ _ _ ((ha (.inComponent X c₁) (by simp) b (by simp)).2 h₁)
        ((ha (.inComponent X c₂) (by simp) b (by simp)).2 h₂) ((ha (.inComponent X c₃) (by simp) b (by simp)).2 h₃)
  · intro h K B N
    let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
    let f := (K.map lab).sum + 1
    -- put the constituents that are in no component into one that is not read
    let A' : Atoms := ⟨A.constituent, A.member, fun X c b => A.inComponent X c b ∨ (c = f ∧ A.constituent X b ∧
      (∃ c b, A.inComponent X c b) ∧ ¬ ∃ c, A.inComponent X c b), A.reaches⟩
    have hA : Organizational A' := by
      refine ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), ?_, ?_⟩
      · rintro X ⟨c, b₀, hc⟩ b
        have hP : ∃ c b, A.inComponent X c b := hc.elim (fun h => ⟨c, b₀, h⟩) (·.2.2.1)
        refine ⟨hP.elim fun c hP => hP.elim fun b' h' => h 3 (by decide) X c b' b h', fun hb => ?_, ?_⟩
        · by_cases he : ∃ c, A.inComponent X c b
          · exact he.imp fun _ => .inl
          · exact ⟨f, .inr ⟨rfl, hb, hP, he⟩⟩
        · rintro ⟨c, hc | hc⟩
          exacts [h 4 (by decide) X c b hc, hc.2.1]
      · rintro X b c₁ c₂ c₃ (h₁ | ⟨e₁, -, -, n₁⟩) (h₂ | ⟨e₂, -, -, n₂⟩) (h₃ | ⟨e₃, -, -, n₃⟩)
        · exact h 6 (by decide) X b _ _ _ h₁ h₂ h₃
        · exact absurd ⟨_, h₁⟩ n₃
        · exact absurd ⟨_, h₁⟩ n₂
        · exact absurd ⟨_, h₁⟩ n₂
        · exact absurd ⟨_, h₂⟩ n₁
        · exact absurd ⟨_, h₂⟩ n₁
        · exact absurd ⟨_, h₃⟩ n₁
        · exact .inl (e₁.trans e₂.symm)
    obtain ⟨O, hO, hN, -, ha⟩ := exists_org_agree hA K B N
    refine ⟨O, hO, hN, fun k hk b hb => (ha k hk b hb).trans ?_⟩
    cases k with
    | inComponent X c =>
      refine or_iff_left fun h => ?_
      have : c ≤ (K.map lab).sum := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := lab) hk)
      omega
    | _ => exact Iff.rfl

theorem not_compact : ∃ r : Set Reading,
    (∀ l : List Reading, (∀ e ∈ l, e ∈ r) → ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms l) ∧
    ¬ ∃ A, Organizational A ∧ ∀ e ∈ r, (A.holds e.1.1 e.1.2 ↔ e.2 = true) := by
  obtain ⟨A, hl⟩ := laws_independent 5
  have hA : ¬ Organizational A := fun hA => (hl 5).1 ((organizational_iff_laws A).1 hA 5) rfl
  have h := (agree_everywhere_iff A).2 fun i hi => (hl i).2 hi
  refine ⟨{e | A.holds e.1.1 e.1.2 ↔ e.2 = true}, fun l hl => ?_, ?_⟩
  · obtain ⟨O, hO, -, ha⟩ := h (l.map fun e => e.1.1) (l.map fun e => e.1.2) 0
    exact ⟨O, hO, fun e he => (ha _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem he)).trans (hl e he)⟩
  · classical
    rintro ⟨B, hB, hf⟩
    have e : ∀ k b, B.holds k b ↔ A.holds k b := fun k b => by
      simpa using hf ((k, b), decide (A.holds k b)) (by simp)
    exact hA (Atoms.ext_holds e ▸ hB)

end Cascade.Organization.Supplier.InfiniteReadings
