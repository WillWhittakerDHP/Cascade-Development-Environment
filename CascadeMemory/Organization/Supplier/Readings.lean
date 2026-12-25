import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance
import CascadeMemory.Organization.Supplier.Splicing

/-!
# What readings settle about an organization nobody has described

A reading is a key, a bearer and whether the key holds of it.  The organization is any well-formed one with at
least `N` blobs, so blobs that no reading names are free.

* **When readings fit.**  Some organization fits a list of readings exactly when the list has none of three
  conflicts (`exists_fits_iff_not_conflict`): a key read true and one it entails read false of one bearer; a
  member and a bearer in a component of one whole; one bearer in three components of a whole.  Equivalently, the
  readings at each whole and bearer fit some organization, and no whole has both a member and a bearer in a
  component (`exists_fits_iff`).
* **Where a change was.**  Such readings are also fitted by an organization that agrees with a given one at every
  key and bearer of each of its wholes that they do not name (`exists_org_change`).  This keeps the readings of
  the unnamed wholes, not which sets of links can be in effect.
* **Which findings bear on a question.**  A finding settles that a key holds of a bearer only by entailing it: it
  is a true reading of the same whole and the same bearer (`settles_true_iff`).  It settles that the key fails by
  what the key entails, by two other components of that bearer, or, the only way another bearer matters, by a
  member of the whole against a component of it or the reverse (`settles_false_iff`).  So findings about other
  wholes never bear on it.  Over arbitrary suppliers a finding settles only itself (`settles_supplier_iff`).
* **What an inquiry must ask** is stated for readings made in several states (`Modes.exists_asks`).  With one state:
  if the findings leave a question open, every adaptive plan that answers it for all organizations fitting them asks,
  on some of them, that very question or the one equivalent to it, where constituency is reaching in `0` steps.  The
  laws can settle a question by a lucky reading and never by a plan that avoids it.

The keys do not speak of containment between wholes, and every law is about one whole.
-/

namespace Cascade.Organization.Supplier.Readings
open Cascade Cascade.Reference Realization Splicing
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-- The supplier gives every listed reading: a key, a bearer and whether the key holds of it. -/
def Fits (A : Atoms) (r : List ((Key × ℕ) × Bool)) : Prop := ∀ e ∈ r, (A.holds e.1.1 e.1.2 ↔ e.2 = true)

/-- What holds of a bearer with the first key holds of it with the second. -/
def Entails : Key → Key → Prop
  | .member X, .member Y => X = Y
  | .inComponent X c, .inComponent Y d => X = Y ∧ c = d
  | .reaches X ℓ, .reaches Y m => X = Y ∧ ℓ ≤ m
  | .reaches X ℓ, .constituent Y => X = Y ∧ ℓ = 0
  | .reaches _ _, _ => False
  | k, .constituent Y => k.whole = Y
  | k, .reaches Y _ => k.whole = Y
  | _, _ => False

/-- One key says member, the other component, of the same whole. -/
def Excludes : Key → Key → Prop
  | .member X, .inComponent Y _ => X = Y
  | .inComponent X _, .member Y => X = Y
  | _, _ => False

/-- Three components of one whole. -/
def Crowds : Key → Key → Key → Prop
  | .inComponent X c, .inComponent Y d, .inComponent Z e => (X = Y ∧ X = Z) ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e
  | _, _, _ => False

instance : DecidableRel Entails := fun k k' => by cases k <;> cases k' <;> unfold Entails <;> infer_instance
instance : DecidableRel Excludes := fun k k' => by cases k <;> cases k' <;> unfold Excludes <;> infer_instance
instance (k k' k'' : Key) : Decidable (Crowds k k' k'') := by
  cases k <;> cases k' <;> cases k'' <;> unfold Crowds <;> infer_instance

/-- The three conflicts of readings. -/
def Conflict (r : List ((Key × ℕ) × Bool)) : Prop :=
  (∃ e ∈ r, ∃ e' ∈ r, (e.2 = true ∧ e'.2 = false) ∧ e.1.2 = e'.1.2 ∧ Entails e.1.1 e'.1.1) ∨
  (∃ e ∈ r, ∃ e' ∈ r, (e.2 = true ∧ e'.2 = true) ∧ Excludes e.1.1 e'.1.1) ∨
  ∃ e ∈ r, ∃ e' ∈ r, ∃ e'' ∈ r, (e.2 = true ∧ e'.2 = true ∧ e''.2 = true) ∧
    (e.1.2 = e'.1.2 ∧ e.1.2 = e''.1.2) ∧ Crowds e.1.1 e'.1.1 e''.1.1

instance (r : List ((Key × ℕ) × Bool)) : Decidable (Conflict r) := by unfold Conflict; infer_instance

theorem Entails.refl (k : Key) : Entails k k := by cases k <;> simp [Entails, Key.whole]

theorem Entails.trans {k k' k'' : Key} (h : Entails k k') (h' : Entails k' k'') : Entails k k'' := by
  cases k <;> cases k' <;> cases k'' <;> simp only [Entails, Key.whole] at h h' ⊢ <;> omega

theorem Entails.whole {k k' : Key} (h : Entails k k') : k.whole = k'.whole := by
  cases k <;> cases k' <;> simp_all [Entails, Key.whole]

theorem Excludes.whole {k k' : Key} (h : Excludes k k') : k.whole = k'.whole ∧ k ≠ k' := by
  cases k <;> cases k' <;> simp_all [Excludes, Key.whole]

theorem Excludes.symm {k k' : Key} (h : Excludes k k') : Excludes k' k := by
  cases k <;> cases k' <;> simp_all [Excludes]

theorem Excludes.eq_of_entails {k k' k₀ : Key} (h : Excludes k k') (h₀ : Entails k₀ k) : k₀ = k := by
  cases k <;> cases k' <;> cases k₀ <;> simp_all [Excludes, Entails]

theorem Crowds.whole {k k' k'' : Key} (h : Crowds k k' k'') : (k.whole = k'.whole ∧ k.whole = k''.whole) ∧
    k ≠ k' ∧ k ≠ k'' ∧ k' ≠ k'' := by
  cases k <;> cases k' <;> cases k'' <;> simp only [Crowds, Key.whole, ne_eq, Key.inComponent.injEq] at h ⊢
  omega

theorem Crowds.swap {k k' k'' : Key} (h : Crowds k k' k'') : Crowds k' k k'' := by
  cases k <;> cases k' <;> cases k'' <;> simp only [Crowds] at h ⊢
  omega

theorem Crowds.rotate {k k' k'' : Key} (h : Crowds k k' k'') : Crowds k'' k k' := by
  cases k <;> cases k' <;> cases k'' <;> simp only [Crowds] at h ⊢
  omega

theorem Crowds.eq_of_entails {k k' k'' k₀ : Key} (h : Crowds k k' k'') (h₀ : Entails k₀ k) : k₀ = k := by
  cases k <;> cases k' <;> cases k'' <;> cases k₀ <;> simp_all [Crowds, Entails]

theorem holds_of_entails {A : Atoms} (h : Organizational A) {k k' : Key} (e : Entails k k') {b : ℕ}
    (hk : A.holds k b) : A.holds k' b := by
  have rch : ∀ {X}, A.constituent X b → ∀ ℓ, A.reaches b X ℓ := fun hc ℓ =>
    reaches_mono h (Nat.zero_le ℓ) ((h.reaches_zero _ b).2 hc)
  have com : ∀ {X c}, A.inComponent X c b → A.constituent X b := fun {X c} hc =>
    (h.components X ⟨c, b, hc⟩ b).2.2 ⟨c, hc⟩
  cases k <;> cases k' <;> simp only [Entails, Key.whole] at e
  · subst e; exact hk
  · subst e; exact rch hk _
  · subst e; exact h.constituent_of_member _ b hk
  · subst e; exact hk
  · subst e; exact rch (h.constituent_of_member _ b hk) _
  · subst e; exact com hk
  · obtain ⟨rfl, rfl⟩ := e; exact hk
  · subst e; exact rch (com hk) _
  · obtain ⟨rfl, rfl⟩ := e; exact (h.reaches_zero _ b).1 hk
  · obtain ⟨rfl, e⟩ := e; exact reaches_mono h e hk

theorem not_conflict_of_fits {A : Atoms} (h : Organizational A) {r : List ((Key × ℕ) × Bool)}
    (hr : Fits A r) : ¬ Conflict r := by
  have yes : ∀ {e}, e ∈ r → e.2 = true → A.holds e.1.1 e.1.2 := fun he ht => (hr _ he).2 ht
  rintro (⟨e, he, e', he', ⟨ht, hf⟩, hb, hE⟩ | ⟨e, he, e', he', ⟨ht, ht'⟩, hX⟩ |
    ⟨e, he, e', he', e'', he'', ⟨ht, ht', ht''⟩, ⟨hb, hb'⟩, hC⟩)
  · have := (hr _ he').1 (hb ▸ holds_of_entails h hE (yes he ht))
    rw [hf] at this; cases this
  · have h1 := yes he ht
    have h2 := yes he' ht'
    obtain ⟨⟨k, b⟩, t⟩ := e
    obtain ⟨⟨k', b'⟩, t'⟩ := e'
    cases k <;> cases k' <;> simp only [Excludes] at hX <;> subst hX
    · exact (h.components _ ⟨_, _, h2⟩ _).1 h1
    · exact (h.components _ ⟨_, _, h1⟩ _).1 h2
  · have h1 := yes he ht
    have h2 := yes he' ht'
    have h3 := yes he'' ht''
    rw [← hb] at h2
    rw [← hb'] at h3
    obtain ⟨⟨k, b⟩, t⟩ := e
    obtain ⟨⟨k', b'⟩, t'⟩ := e'
    obtain ⟨⟨k'', b''⟩, t''⟩ := e''
    cases k <;> cases k' <;> cases k'' <;> simp only [Crowds] at hC
    obtain ⟨⟨rfl, rfl⟩, n1, n2, n3⟩ := hC
    rcases h.overlap _ _ _ _ _ h1 h2 h3 with e | e | e
    exacts [n1 e, n2 e, n3 e]

theorem exists_fits_iff_not_conflict (r : List ((Key × ℕ) × Bool)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ Fits O.atoms r) ↔ ¬ Conflict r := by
  refine ⟨fun ⟨O, hO, _, h⟩ => not_conflict_of_fits (organizational_atoms hO) h, fun h => ?_⟩
  have h1 : ∀ {k k' b}, ((k, b), true) ∈ r → ((k', b), false) ∈ r → ¬ Entails k k' := fun hk hk' e =>
    h (.inl ⟨_, hk, _, hk', ⟨rfl, rfl⟩, rfl, e⟩)
  -- a label no reading mentions, for constituents that need a component
  let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
  let f := (r.map fun e => lab e.1.1).sum + 1
  have hf : ∀ {X c b t}, ((.inComponent X c, b), t) ∈ r → c ≠ f := fun {X c b t} he => by
    have : c ≤ (r.map fun e => lab e.1.1).sum := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, he, rfl⟩)
    omega
  let t : Key → ℕ → Prop := fun k b => ((k, b), true) ∈ r
  let up : Key → ℕ → Prop := fun k b => ∃ k', t k' b ∧ Entails k' k
  let P : ℕ → Prop := fun X => ∃ c b, t (.inComponent X c) b
  let A : Atoms := ⟨fun X b => up (.constituent X) b, fun X b => t (.member X) b,
    fun X c b => t (.inComponent X c) b ∨
      (c = f ∧ P X ∧ up (.constituent X) b ∧ ¬ ∃ c', t (.inComponent X c') b),
    fun b X ℓ => up (.reaches X ℓ) b⟩
  have hA : Organizational A := by
    refine ⟨fun X b => exists_congr fun k => and_congr_right fun _ => ?_,
      fun X b ℓ ⟨k, hk, e⟩ => ⟨k, hk, e.trans ⟨rfl, Nat.le_succ ℓ⟩⟩, fun X b hm => ⟨_, hm, rfl⟩, ?_, ?_⟩
    · cases k <;> simp [Entails]
    · rintro X ⟨c, b₀, hc⟩ b
      have hP : P X := by
        rcases hc with hc | hc
        exacts [⟨c, b₀, hc⟩, hc.2.1]
      refine ⟨fun hm => ?_, fun hb => ?_, ?_⟩
      · obtain ⟨c, b', hc⟩ := hP
        exact h (.inr (.inl ⟨_, hm, _, hc, ⟨rfl, rfl⟩, rfl⟩))
      · by_cases hc : ∃ c', t (.inComponent X c') b
        · obtain ⟨c', hc⟩ := hc; exact ⟨c', .inl hc⟩
        · exact ⟨f, .inr ⟨rfl, hP, hb, hc⟩⟩
      · rintro ⟨c', hc | hc⟩
        exacts [⟨_, hc, rfl⟩, hc.2.2.1]
    · rintro X b c₁ c₂ c₃ (h₁ | h₁) (h₂ | h₂) (h₃ | h₃)
      · by_contra hn
        push Not at hn
        exact h (.inr (.inr ⟨_, h₁, _, h₂, _, h₃, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hn⟩))
      · exact absurd ⟨_, h₁⟩ h₃.2.2.2
      · exact absurd ⟨_, h₁⟩ h₂.2.2.2
      · exact absurd ⟨_, h₁⟩ h₂.2.2.2
      · exact absurd ⟨_, h₂⟩ h₁.2.2.2
      · exact absurd ⟨_, h₂⟩ h₁.2.2.2
      · exact absurd ⟨_, h₃⟩ h₁.2.2.2
      · exact .inl (h₁.1.trans h₂.1.symm)
  obtain ⟨O, hO, hN, -, hag⟩ := exists_org_agree hA (r.map fun e => e.1.1) (r.map fun e => e.1.2) N
  refine ⟨O, hO, hN, ?_⟩
  rintro ⟨⟨k, b⟩, v⟩ he
  refine (hag k (List.mem_map.2 ⟨_, he, rfl⟩) b (List.mem_map.2 ⟨_, he, rfl⟩)).trans ?_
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
      rintro (hk | hk)
      · exact h1 hk he (Entails.refl _)
      · exact hf he hk.1
    | reaches X ℓ => exact fun ⟨k, hk, e⟩ => h1 hk he e

theorem exists_fits_iff (r : List ((Key × ℕ) × Bool)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ Fits O.atoms r) ↔
      (∀ X b, ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms (r.filter fun e => e.1.1.whole = X ∧ e.1.2 = b)) ∧
        ¬ ∃ X c b b', ((.member X, b), true) ∈ r ∧ ((.inComponent X c, b'), true) ∈ r := by
  constructor
  · rintro ⟨O, hO, -, h⟩
    refine ⟨fun X b => ⟨O, hO, fun e he => h e (List.mem_of_mem_filter he)⟩, ?_⟩
    rintro ⟨X, c, b, b', hm, hc⟩
    exact not_conflict_of_fits (organizational_atoms hO) h (.inr (.inl ⟨_, hm, _, hc, ⟨rfl, rfl⟩, rfl⟩))
  · rintro ⟨hloc, hno⟩
    rw [exists_fits_iff_not_conflict]
    have loc : ∀ e : (Key × ℕ) × Bool,
        ¬ Conflict (r.filter fun e' => e'.1.1.whole = e.1.1.whole ∧ e'.1.2 = e.1.2) := fun e => by
      obtain ⟨O, hO, h⟩ := hloc e.1.1.whole e.1.2
      exact not_conflict_of_fits (organizational_atoms hO) h
    have mem : ∀ {e e' : (Key × ℕ) × Bool}, e' ∈ r → e'.1.1.whole = e.1.1.whole → e'.1.2 = e.1.2 →
        e' ∈ r.filter fun e' => e'.1.1.whole = e.1.1.whole ∧ e'.1.2 = e.1.2 := fun he h h' =>
      List.mem_filter.2 ⟨he, by simp [h, h']⟩
    rintro (⟨e, he, e', he', ht, hb, hE⟩ | ⟨⟨⟨k, b⟩, v⟩, he, ⟨⟨k', b'⟩, v'⟩, he', ⟨ht, ht'⟩, hX⟩ |
      ⟨e, he, e', he', e'', he'', ht, hb, hC⟩)
    · exact loc e (.inl ⟨e, mem he rfl rfl, e', mem he' hE.whole.symm hb.symm, ht, hb, hE⟩)
    · subst ht; subst ht'
      cases k <;> cases k' <;> simp only [Excludes] at hX <;> subst hX
      exacts [hno ⟨_, _, _, _, he, he'⟩, hno ⟨_, _, _, _, he', he⟩]
    · exact loc e (.inr (.inr ⟨e, mem he rfl rfl, e', mem he' hC.whole.1.1.symm hb.1.symm, e'',
        mem he'' hC.whole.1.2.symm hb.2.symm, ht, hb, hC⟩))

theorem exists_org_change {O O₁ : Org} (hO : O.wellFormed = true) (h₁ : O₁.wellFormed = true)
    {r : List ((Key × ℕ) × Bool)} (hr : Fits O₁.atoms r) :
    ∃ O' : Org, O'.wellFormed = true ∧ O.n ≤ O'.n ∧ Fits O'.atoms r ∧
      ∀ k, k.whole < O.n → (∀ e ∈ r, e.1.1.whole ≠ k.whole) → ∀ b, (O'.atoms.holds k b ↔ O.atoms.holds k b) := by
  classical
  obtain ⟨O', hO', hn, -, hag⟩ := exists_org_byWhole
    (F := fun X => if ∃ e ∈ r, e.1.1.whole = X then O₁ else O) (fun X => by split <;> assumption)
    (O.n + ((r.map fun e => e.1.1.whole).sum + 1))
  refine ⟨O', hO', by omega, fun e he => ?_, fun k hk hne b => ?_⟩
  · have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun e => e.1.1.whole) he)
    rw [hag _ (by omega), ite_eq_left ⟨e, he, rfl⟩]; exact hr e he
  · rw [hag k (by omega), ite_eq_right fun ⟨e, he, h⟩ => hne e he h]

/-! ## What findings settle -/

theorem settles_iff (r : List ((Key × ℕ) × Bool)) (k : Key) (b : ℕ) (v : Bool) :
    (∀ O : Org, O.wellFormed = true → Fits O.atoms r → (O.atoms.holds k b ↔ v = true)) ↔
      Conflict (((k, b), !v) :: r) := by
  rw [← not_iff_not, ← exists_fits_iff_not_conflict _ 0]
  push Not
  refine exists_congr fun O => and_congr_right fun _ => ?_
  simp only [Nat.zero_le, true_and, Fits, List.forall_mem_cons]
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  cases v <;> simp

theorem settles_true_iff {r : List ((Key × ℕ) × Bool)} (h : ¬ Conflict r) (k : Key) (b : ℕ) :
    (∀ O : Org, O.wellFormed = true → Fits O.atoms r → O.atoms.holds k b) ↔
      ∃ k', ((k', b), true) ∈ r ∧ Entails k' k := by
  have := settles_iff r k b true
  simp only [iff_true] at this
  rw [this]
  constructor
  · rintro (⟨e, he, e', he', ht, hb, hE⟩ | ⟨e, he, e', he', ht, hX⟩ | ⟨e, he, e', he', e'', he'', ht, hb, hC⟩)
    · rcases List.mem_cons.1 he with rfl | he₀
      · simp at ht
      rcases List.mem_cons.1 he' with rfl | he'
      · obtain ⟨⟨k', b'⟩, v⟩ := e
        obtain rfl : v = true := ht.1
        obtain rfl : b' = b := hb
        exact ⟨k', he₀, hE⟩
      · exact absurd (.inl ⟨e, he₀, e', he', ht, hb, hE⟩) h
    · rcases List.mem_cons.1 he with rfl | he
      · simp at ht
      rcases List.mem_cons.1 he' with rfl | he'
      · simp at ht
      exact absurd (.inr (.inl ⟨e, he, e', he', ht, hX⟩)) h
    · rcases List.mem_cons.1 he with rfl | he
      · simp at ht
      rcases List.mem_cons.1 he' with rfl | he'
      · simp at ht
      rcases List.mem_cons.1 he'' with rfl | he''
      · simp at ht
      exact absurd (.inr (.inr ⟨e, he, e', he', e'', he'', ht, hb, hC⟩)) h
  · rintro ⟨k', hk', e⟩
    exact .inl ⟨_, List.mem_cons_of_mem _ hk', _, List.mem_cons_self, ⟨rfl, rfl⟩, rfl, e⟩

theorem settles_false_iff {r : List ((Key × ℕ) × Bool)} (h : ¬ Conflict r) (k : Key) (b : ℕ) :
    (∀ O : Org, O.wellFormed = true → Fits O.atoms r → ¬ O.atoms.holds k b) ↔
      (∃ k', ((k', b), false) ∈ r ∧ Entails k k') ∨ (∃ k' b', ((k', b'), true) ∈ r ∧ Excludes k k') ∨
        ∃ k₁ k₂, ((k₁, b), true) ∈ r ∧ ((k₂, b), true) ∈ r ∧ Crowds k k₁ k₂ := by
  have := settles_iff r k b false
  simp only [Bool.false_eq_true, iff_false] at this
  rw [this]
  constructor
  · rintro (⟨⟨⟨k₁, b₁⟩, v₁⟩, he, ⟨⟨k₂, b₂⟩, v₂⟩, he', ⟨rfl, rfl⟩, hb, hE⟩ |
      ⟨⟨⟨k₁, b₁⟩, v₁⟩, he, ⟨⟨k₂, b₂⟩, v₂⟩, he', ⟨rfl, rfl⟩, hX⟩ |
      ⟨⟨⟨k₁, b₁⟩, v₁⟩, he, ⟨⟨k₂, b₂⟩, v₂⟩, he', ⟨⟨k₃, b₃⟩, v₃⟩, he'', ⟨rfl, rfl, rfl⟩, ⟨hb, hb'⟩, hC⟩)
    · obtain rfl : b₁ = b₂ := hb
      have he' := (List.mem_cons.1 he').resolve_left (by simp)
      rcases List.mem_cons.1 he with e | he
      · cases e; exact .inl ⟨_, he', hE⟩
      · exact absurd (.inl ⟨_, he, _, he', ⟨rfl, rfl⟩, rfl, hE⟩) h
    · rcases List.mem_cons.1 he with e | he <;> rcases List.mem_cons.1 he' with e' | he'
      · cases e; cases e'; exact absurd rfl hX.whole.2
      · cases e; exact .inr (.inl ⟨_, _, he', hX⟩)
      · cases e'; exact .inr (.inl ⟨_, _, he, hX.symm⟩)
      · exact absurd (.inr (.inl ⟨_, he, _, he', ⟨rfl, rfl⟩, hX⟩)) h
    · obtain rfl : b₁ = b₂ := hb
      obtain rfl : b₁ = b₃ := hb'
      have hne := hC.whole.2
      rcases List.mem_cons.1 he with e | he <;> rcases List.mem_cons.1 he' with e' | he' <;>
        rcases List.mem_cons.1 he'' with e'' | he''
      · cases e; cases e'; exact absurd rfl hne.1
      · cases e; cases e'; exact absurd rfl hne.1
      · cases e; cases e''; exact absurd rfl hne.2.1
      · cases e; exact .inr (.inr ⟨_, _, he', he'', hC⟩)
      · cases e'; cases e''; exact absurd rfl hne.2.2
      · cases e'; exact .inr (.inr ⟨_, _, he, he'', hC.swap⟩)
      · cases e''; exact .inr (.inr ⟨_, _, he, he', hC.rotate⟩)
      · exact absurd (.inr (.inr ⟨_, he, _, he', _, he'', ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hC⟩)) h
  · rintro (⟨k', hk', e⟩ | ⟨k', b', hk', e⟩ | ⟨k₁, k₂, h₁, h₂, e⟩)
    · exact .inl ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ hk', ⟨rfl, rfl⟩, rfl, e⟩
    · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ hk', ⟨rfl, rfl⟩, e⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ h₁, _, List.mem_cons_of_mem _ h₂,
        ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, e⟩)

theorem settles_supplier_iff {r : List ((Key × ℕ) × Bool)} (h : ∃ A, Fits A r) (k : Key) (b : ℕ) (v : Bool) :
    (∀ A, Fits A r → (A.holds k b ↔ v = true)) ↔ ((k, b), v) ∈ r := by
  refine ⟨fun hs => ?_, fun he A hA => hA _ he⟩
  obtain ⟨A, hA⟩ := h
  by_contra hn
  have := hs (Atoms.ofHolds fun k' b' => ((k', b') = (k, b) ∧ v = false) ∨ ((k', b') ≠ (k, b) ∧ A.holds k' b'))
    fun e he => by
      obtain ⟨⟨k', b'⟩, v'⟩ := e
      rw [Atoms.holds_ofHolds]
      by_cases e : (k', b') = (k, b)
      · have : v' ≠ v := fun hv => hn (by rw [← e, ← hv]; exact he)
        cases v <;> cases v' <;> simp_all
      · simpa [e] using hA _ he
  rw [Atoms.holds_ofHolds] at this
  cases v <;> simp at this

/-! ## The questions a plan can put -/

theorem exists_list_path {Θ D A : Type*} (g : Θ → D → Bool) :
    ∀ T : Tree D Bool A, ∃ S : List D, ∀ θ, ∀ d ∈ T.path g θ, d ∈ S
  | .done _ => ⟨[], fun _ _ h => h⟩
  | .ask d k => by
    obtain ⟨S, hS⟩ := exists_list_path g (k true)
    obtain ⟨S', hS'⟩ := exists_list_path g (k false)
    refine ⟨d :: (S ++ S'), fun θ e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
      cases hd : g θ d <;> rw [hd] at he
      exacts [.inr (hS' θ e he), .inl (hS θ e he)]

end Cascade.Organization.Supplier.Readings
