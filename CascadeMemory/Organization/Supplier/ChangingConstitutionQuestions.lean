import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance
import CascadeMemory.Organization.Supplier.ChangingConstitution
import CascadeMemory.State.Operations.FormationQualificationSuccession

/-!
# What must be asked about an organization whose constitution changes

The organization, its states and the findings are as in `ChangingConstitution`: the states share the form, and the
constitution is kept at the pairs of a whole and a bearer in `F`.

* **The question itself** (`must_ask`).  If findings leave open whether a key holds of a bearer in a state, every adaptive
  plan that answers it on all accounts asks, on some account, that question or an identical one (`Same`): the same whole
  and bearer, the same key up to constituent being reaching in no step, in the same state, or in any state if the key
  speaks of constitution and the pair is in `F`.  An identical question always has the same answer (`answer_same`).  For
  any finite list of questions two accounts differ on the open one and agree on all of the list that are not identical to
  it (`twins`).
* **Change** (`change_settled_iff`).  For a question that is not kept, findings settle whether its answer is the same in
  two states only by settling the answer in both.  A plan that decides it asks the question in each of the two states
  where it is open (`change_must_ask`).
* **Elsewhere** (`other_state_rect`).  Over the accounts of one form, a whole state and the cell of a pair outside `F` in
  another state are independent, so no observation of the one state distinguishes two cells in the other
  (`State.Observation.rect_not_distinguishes`).
* **Laws and evidence** (`carries_iff`).  Taking a contingent reading as a law of all later states agrees with taking it as
  evidence about the present one exactly when it speaks of constitution at a pair in `F`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ChangingConstitution

open Cascade Cascade.Reference Realization Readings
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.State.Operations Cascade.Assembly

variable {σ : Type}

/-! ## 1. What must be asked -/

theorem must_ask_of_twins {W Q : Type} (g : W → Q → Bool) (Γ : Set W) (target : W → Bool) (Same : Q → Prop)
    (T : Tree Q Bool Bool) (hT : ∀ w ∈ Γ, T.run g w = target w)
    (twin : ∀ S : List Q, ∃ w ∈ Γ, ∃ w' ∈ Γ, target w ≠ target w' ∧ ∀ q ∈ S, ¬ Same q → g w q = g w' q) :
    ∃ w ∈ Γ, ∃ q ∈ T.path g w, Same q := by
  obtain ⟨S, hS⟩ := exists_list_path g T
  obtain ⟨w, hw, w', hw', hne, hag⟩ := twin S
  refine ⟨w, hw, by_contra fun hn => hne ?_⟩
  rw [← hT w hw, ← hT w' hw']
  exact ((T.run_eq_of_agree g) fun q hq => (hag q (hS w q hq) fun hs => hn ⟨q, hq, hs⟩).symm).1.symm

def SameKey (k k' : Key) : Prop :=
  k' = k ∨ ∃ X, (k = .constituent X ∨ k = .reaches X 0) ∧ (k' = .constituent X ∨ k' = .reaches X 0)

/-- `q` is the question `t` itself: the same cell and key (up to constituent = reaching in no step), in the same state,
or in any state if the key is constitutive and the cell is kept. -/
def Same (F : ℕ → ℕ → Prop) (t q : σ × Key × ℕ) : Prop :=
  q.2.2 = t.2.2 ∧ SameKey t.2.1 q.2.1 ∧ (q.1 = t.1 ∨ F t.2.1.whole t.2.2 ∧ Constitutive t.2.1)

noncomputable def answer (A : σ → Atoms) (q : σ × Key × ℕ) : Bool := open Classical in decide ((A q.1).holds q.2.1 q.2.2)

theorem answer_eq_iff (A A' : σ → Atoms) (q q' : σ × Key × ℕ) :
    answer A q = answer A' q' ↔ ((A q.1).holds q.2.1 q.2.2 ↔ (A' q'.1).holds q'.2.1 q'.2.2) := by
  classical
  simp [answer, decide_eq_decide]

theorem answer_same {F : ℕ → ℕ → Prop} {D : Set ℕ} {A : σ → Atoms} (hA : Account F D A) {t q : σ × Key × ℕ}
    (h : Same F t q) : answer A q = answer A t := by
  obtain ⟨s, k, b⟩ := t
  obtain ⟨u, k', b'⟩ := q
  obtain ⟨hb, hk, hu⟩ := h
  simp only at hb hk hu
  subst hb
  rw [answer_eq_iff]
  have key : (A u).holds k' b' ↔ (A u).holds k b' := by
    rcases hk with rfl | ⟨X, rfl | rfl, rfl | rfl⟩
    exacts [Iff.rfl, Iff.rfl, (hA.shaped u X b').zero, (hA.shaped u X b').zero.symm, Iff.rfl]
  refine key.trans ?_
  rcases hu with rfl | ⟨hF, hc⟩
  exacts [Iff.rfl, hA.fixed u s k b' hF hc]

noncomputable def setCell (T : σ → Prop) (X b : ℕ) (c : Cell) (A : σ → Atoms) : σ → Atoms :=
  open Classical in fun t => if T t then upd X b c (A t) else A t

theorem holds_setCell (T : σ → Prop) (X b : ℕ) (c : Cell) (A : σ → Atoms) (t : σ) (k : Key) (d : ℕ) :
    (setCell T X b c A t).holds k d ↔
      (T t ∧ k.whole = X ∧ d = b ∧ c.holds k) ∨ (¬ (T t ∧ k.whole = X ∧ d = b) ∧ (A t).holds k d) := by
  classical
  by_cases h : T t
  · rw [setCell, ite_eq_left h, holds_upd]
    split_ifs with h' <;> simp_all
  · rw [setCell, ite_eq_right h]; simp [h]

theorem account_setCell {F : ℕ → ℕ → Prop} {D : Set ℕ} {A : σ → Atoms} (hA : Account F D A) {T : σ → Prop}
    {X b : ℕ} {c : Cell} (hc : c.Lawful (X ∈ D))
    (hT : F X b → (∀ t, T t) ∨ ∀ t, T t → ∀ k, k.whole = X → Constitutive k → (c.holds k ↔ (A t).holds k b)) :
    Account F D (setCell T X b c A) := by
  classical
  refine ⟨fun t => ?_, fun s t k d hF hk => ?_⟩
  · unfold setCell; split_ifs
    exacts [shaped_upd (hA.shaped t) hc, hA.shaped t]
  by_cases h : k.whole = X ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h
    rcases hT hF with hT | hT
    · simp [holds_setCell, hT]
    · have : ∀ u, (setCell T k.whole d c A u).holds k d ↔ (A u).holds k d := fun u => by
        by_cases hu : T u
        · simp [holds_setCell, hu, hT u hu k rfl hk]
        · simp [holds_setCell, hu]
      rw [this, this]; exact hA.fixed s t k d hF hk
  · have : ∀ u, (setCell T X b c A u).holds k d ↔ (A u).holds k d := fun u => by
      rw [holds_setCell]
      exact ⟨fun h' => h'.elim (fun h' => absurd ⟨h'.2.1, h'.2.2.1⟩ h) And.right, fun h' => .inr ⟨fun hh => h hh.2, h'⟩⟩
    rw [this, this]; exact hA.fixed s t k d hF hk

theorem meets_setCell {A : σ → Atoms} {r : List (Finding σ)} {T : σ → Prop} {X b : ℕ} {c : Cell}
    (hm : ∀ t k v, (t, (k, b), v) ∈ r → T t → k.whole = X → (c.holds k ↔ v = true))
    (ho : ∀ e ∈ r, ¬ (T e.1 ∧ e.2.1.1.whole = X ∧ e.2.1.2 = b) → Says (A e.1) e.2) :
    Meets (setCell T X b c A) r := by
  rintro ⟨t, ⟨k, d⟩, v⟩ he
  change (setCell T X b c A t).holds k d ↔ v = true
  rw [holds_setCell]
  by_cases h : T t ∧ k.whole = X ∧ d = b
  · obtain ⟨ht, hw, rfl⟩ := h
    simp [ht, hw, hm t k v he ht hw]
  · have := ho _ he h
    exact ⟨fun h' => h'.elim (fun h' => absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h) fun h' => this.1 h'.2,
      fun hv => .inr ⟨h, this.2 hv⟩⟩

theorem setCell_agree (T : σ → Prop) (X b : ℕ) (c c' : Cell) (A : σ → Atoms) (t : σ) (k : Key) (d : ℕ)
    (h : T t → k.whole = X → d = b → (c.holds k ↔ c'.holds k)) :
    (setCell T X b c A t).holds k d ↔ (setCell T X b c' A t).holds k d := by
  rw [holds_setCell, holds_setCell]
  exact or_congr (and_congr_right fun ht => and_congr_right fun hw => and_congr_right fun hd => h ht hw hd) Iff.rfl

theorem twins (F : ℕ → ℕ → Prop) (r : List (Finding σ)) (s : σ) (k : Key) (b : ℕ)
    (h₁ : ¬ Settles F r s k b false) (h₀ : ¬ Settles F r s k b true) (S : List (σ × Key × ℕ)) :
    ∃ (D : Set ℕ) (A A' : σ → Atoms), (Account F D A ∧ Meets A r) ∧ (∃ D', Account F D' A' ∧ Meets A' r) ∧
      ¬ ((A s).holds k b ↔ (A' s).holds k b) ∧
      ∀ q ∈ S, ¬ Same F (s, k, b) q → ((A q.1).holds q.2.1 q.2.2 ↔ (A' q.1).holds q.2.1 q.2.2) := by
  simp only [Settles, Bool.false_eq_true, iff_false, iff_true, not_forall, not_not] at h₁ h₀
  obtain ⟨D₁, u₁, a₁, m₁, t₁⟩ := h₁
  obtain ⟨D₀, u₀, a₀, m₀, t₀⟩ := h₀
  -- a component label used by no finding, no question and not by the target
  obtain ⟨g, gr, gS, gk⟩ : ∃ g, (∀ e ∈ r, ∀ X c, e.2.1.1 = .inComponent X c → c ≠ g) ∧
      (∀ q ∈ S, ∀ X c, q.2.1 = .inComponent X c → c ≠ g) ∧ ∀ X c, k = .inComponent X c → c ≠ g := by
    obtain ⟨g, β, h⟩ := exists_fresh (r ++ (S.map fun q => (q.1, (q.2.1, q.2.2), true)) ++ [(s, (k, b), true)])
    refine ⟨g, fun e he => (h e (by simp [he])).2, fun q hq => ?_, ?_⟩
    · exact (h (q.1, (q.2.1, q.2.2), true) (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)))).2
    · exact (h (s, (k, b), true) (by simp)).2
  -- constitution transports from `s` to the states the change reaches
  have tr : ∀ {D : Set ℕ} {u : σ → Atoms}, Account F D u → ∀ (k' : Key) (t : σ), (t = s ∨ F k'.whole b) →
      Constitutive k' → ((u t).holds k' b ↔ (u s).holds k' b) := by
    intro D u hu k' t ht hk'
    rcases ht with rfl | hF
    exacts [Iff.rfl, hu.fixed t s k' b hF hk']
  have o₁ := fun (t : σ) (k' : Key) (v : Bool) (he : (t, (k', b), v) ∈ r) => m₁ _ he
  have o₀ := fun (t : σ) (k' : Key) (v : Bool) (he : (t, (k', b), v) ∈ r) => m₀ _ he
  have con₀ : ∀ X t, (u₀ t).constituent X b → ∀ ℓ, (u₀ t).reaches b X ℓ := fun X t h ℓ =>
    reaches_mono (a₀.shaped t).organizational (Nat.zero_le ℓ) ((a₀.shaped t X b).zero.2 h)
  have con₁ : ∀ X t, (u₁ t).constituent X b → ∀ ℓ, (u₁ t).reaches b X ℓ := fun X t h ℓ =>
    reaches_mono (a₁.shaped t).organizational (Nat.zero_le ℓ) ((a₁.shaped t X b).zero.2 h)
  have cm : ∀ {D : Set ℕ} {u : σ → Atoms}, Account F D u → ∀ X c t, (u t).inComponent X c b →
      (u t).constituent X b := fun hu X c t h =>
    ((hu.shaped t).organizational.components X ⟨c, b, h⟩ b).2.2 ⟨c, h⟩
  have mc : ∀ {D : Set ℕ} {u : σ → Atoms}, Account F D u → ∀ X t, (u t).member X b → (u t).constituent X b :=
    fun hu X t h => (hu.shaped t X b).mem_con h
  have fin : ∀ (D : Set ℕ) (X : ℕ) (u : σ → Atoms) (T : σ → Prop) (c c' : Cell), Account F D (setCell T X b c u) →
      Meets (setCell T X b c u) r → Account F D (setCell T X b c' u) → Meets (setCell T X b c' u) r → T s →
      k.whole = X → ¬ (c.holds k ↔ c'.holds k) →
      (∀ q ∈ S, ¬ Same F (s, k, b) q → T q.1 → q.2.1.whole = X → q.2.2 = b → (c.holds q.2.1 ↔ c'.holds q.2.1)) →
      ∃ (D : Set ℕ) (A A' : σ → Atoms), (Account F D A ∧ Meets A r) ∧ (∃ D', Account F D' A' ∧ Meets A' r) ∧
        ¬ ((A s).holds k b ↔ (A' s).holds k b) ∧
        ∀ q ∈ S, ¬ Same F (s, k, b) q → ((A q.1).holds q.2.1 q.2.2 ↔ (A' q.1).holds q.2.1 q.2.2) := by
    intro D X u T c c' a m a' m' hs hw hne hag
    refine ⟨D, _, _, ⟨a, m⟩, ⟨D, a', m'⟩, ?_, fun q hq hn => setCell_agree _ _ _ _ _ _ _ _ _ (hag q hq hn)⟩
    simpa [holds_setCell, hs, hw] using hne
  cases k with
  | reaches X ℓ =>
    cases ℓ with
    | succ ℓ =>
      have nc : ¬ (u₀ s).constituent X b := fun h => t₀ (con₀ X s h _)
      have nm : ¬ (u₀ s).member X b := fun h => nc (mc a₀ X s h)
      have ni : ∀ i, ¬ (u₀ s).inComponent X i b := fun i h => nc (cm a₀ X i s h)
      let c : ℕ → Cell := fun n => ⟨False, False, fun _ => False, fun m => n + 1 ≤ m⟩
      have law : ∀ n, (c n).Lawful (X ∈ D₀) := fun n =>
        ⟨by simp [c], fun m h => Nat.le_succ_of_le h, False.elim, fun _ => by simp [c], fun _ _ h => h,
          fun _ _ _ h => h.elim⟩
      have acc : ∀ n, Account F D₀ (setCell (· = s) X b (c n) u₀) := fun n =>
        account_setCell a₀ (law n) fun _ => .inr fun t ht k' hw hk' => by
          subst ht
          cases k' with
          | reaches Y m =>
            obtain rfl : m = 0 := hk'
            simp only [Key.whole] at hw; subst hw
            exact iff_of_false (by simp [c, Cell.holds]) fun h => nc ((a₀.shaped t _ _).zero.1 h)
          | constituent Y => simp only [Key.whole] at hw; subst hw; exact iff_of_false id nc
          | member Y => simp only [Key.whole] at hw; subst hw; exact iff_of_false id nm
          | inComponent Y i => simp only [Key.whole] at hw; subst hw; exact iff_of_false id (ni i)
      have meet : ∀ n, ℓ ≤ n → n ≤ ℓ + 1 → Meets (setCell (· = s) X b (c n) u₀) r := by
        intro n hn hn'
        refine meets_setCell (fun t k' v he ht hw => ?_) fun e he _ => m₀ e he
        subst ht
        have h0 := o₀ _ _ _ he
        have h1 := o₁ _ _ _ he
        cases k' with
        | reaches Y m =>
          simp only [Key.whole] at hw; subst hw
          change n + 1 ≤ m ↔ v = true
          cases v
          · refine iff_of_false (fun h => ?_) Bool.false_ne_true
            exact Bool.false_ne_true (h1.1 (reaches_mono (a₁.shaped t).organizational (by omega) t₁))
          · refine iff_of_true (by_contra fun h => t₀ ?_) rfl
            exact reaches_mono (a₀.shaped t).organizational (by omega) (h0.2 rfl)
        | constituent Y =>
          simp only [Key.whole] at hw; subst hw; exact ⟨False.elim, fun hv => nc (h0.2 hv)⟩
        | member Y => simp only [Key.whole] at hw; subst hw; exact ⟨False.elim, fun hv => nm (h0.2 hv)⟩
        | inComponent Y i =>
          simp only [Key.whole] at hw; subst hw; exact ⟨False.elim, fun hv => ni i (h0.2 hv)⟩
      refine fin D₀ X u₀ (· = s) (c ℓ) (c (ℓ + 1)) (acc _) (meet _ le_rfl (Nat.le_succ _)) (acc _)
        (meet _ (Nat.le_succ _) le_rfl) rfl rfl (by simp [c, Cell.holds]) fun q hq hn ht hw hd => ?_
      obtain ⟨t, k', d⟩ := q
      simp only at ht hw hd
      cases k' with
      | reaches Y m =>
        simp only [Key.whole] at hw
        have : m ≠ ℓ + 1 := fun h => hn ⟨hd, .inl (by rw [hw, h]), .inl ht⟩
        change (ℓ + 1 ≤ m) ↔ (ℓ + 1 + 1 ≤ m)
        omega
      | _ => exact Iff.rfl
    | zero =>
      have nc : ¬ (u₀ s).constituent X b := fun h => t₀ (con₀ X s h _)
      have yc : (u₁ s).constituent X b := (a₁.shaped s X b).zero.1 t₁
      let T : σ → Prop := fun t => t = s ∨ F X b
      have c1t : ∀ t, T t → (u₁ t).constituent X b := fun t ht => (tr a₁ (.constituent X) t ht trivial).2 yc
      have c0t : ∀ t, T t → ¬ (u₀ t).constituent X b := fun t ht h => nc ((tr a₀ (.constituent X) t ht trivial).1 h)
      let cy : Cell := ⟨True, False, fun i => X ∈ D₁ ∧ i = g, fun _ => True⟩
      let cn : Cell := ⟨False, False, fun _ => False, fun m => 1 ≤ m⟩
      have ly : cy.Lawful (X ∈ D₁) :=
        ⟨Iff.rfl, fun _ _ => trivial, False.elim,
          fun hX => ⟨id, iff_of_true trivial ⟨g, hX, rfl⟩⟩, fun hn _ h => hn h.1,
          fun _ _ _ hi hj _ => .inl (hi.2.trans hj.2.symm)⟩
      have ln : cn.Lawful (X ∈ D₁) :=
        ⟨by simp [cn], fun m h => Nat.le_succ_of_le h, False.elim, fun _ => by simp [cn], fun _ _ h => h,
          fun _ _ _ h => h.elim⟩
      have meet : ∀ c : Cell, c = cy ∨ c = cn → Meets (setCell T X b c u₁) r := by
        intro c hc
        refine meets_setCell (fun t k' v he ht hw => ?_) fun e he _ => m₁ e he
        have h0 := o₀ _ _ _ he
        have h1 := o₁ _ _ _ he
        have y1 := c1t t ht
        have n0 := c0t t ht
        cases k' with
        | constituent Y =>
          simp only [Key.whole] at hw; subst hw
          cases v
          · exact absurd (h1.1 y1) Bool.false_ne_true
          · exact absurd (h0.2 rfl) n0
        | reaches Y m =>
          simp only [Key.whole] at hw; subst hw
          cases m with
          | zero =>
            cases v
            · exact absurd (h1.1 (con₁ _ t y1 0)) Bool.false_ne_true
            · exact absurd ((a₀.shaped t _ _).zero.1 (h0.2 rfl)) n0
          | succ m =>
            cases v
            · exact absurd (h1.1 (con₁ _ t y1 _)) Bool.false_ne_true
            · rcases hc with rfl | rfl <;> exact iff_of_true (by simp [cy, cn, Cell.holds]) rfl
        | member Y =>
          simp only [Key.whole] at hw; subst hw
          cases v
          · rcases hc with rfl | rfl <;> exact iff_of_false id Bool.false_ne_true
          · exact absurd (mc a₀ _ t (h0.2 rfl)) n0
        | inComponent Y i =>
          simp only [Key.whole] at hw; subst hw
          cases v
          · rcases hc with rfl | rfl
            · exact iff_of_false (fun h => gr _ he _ _ rfl h.2) Bool.false_ne_true
            · exact iff_of_false id Bool.false_ne_true
          · exact absurd (cm a₀ _ i t (h0.2 rfl)) n0
      have acc : ∀ c : Cell, c.Lawful (X ∈ D₁) → Account F D₁ (setCell T X b c u₁) := fun c hc =>
        account_setCell a₁ hc fun hF => .inl fun _ => .inr hF
      refine fin D₁ X u₁ T cy cn (acc _ ly) (meet _ (.inl rfl)) (acc _ ln) (meet _ (.inr rfl)) (.inl rfl) rfl
        (by simp [cy, cn, Cell.holds]) fun q hq hn ht hw hd => ?_
      obtain ⟨t, k', d⟩ := q
      simp only at ht hw hd
      have hsame : t = s ∨ F X b ∧ Constitutive (.reaches X 0) := ht.imp id fun h => ⟨h, rfl⟩
      cases k' with
      | constituent Y =>
        simp only [Key.whole] at hw; subst hw
        exact absurd ⟨hd, .inr ⟨_, .inr rfl, .inl rfl⟩, hsame⟩ hn
      | reaches Y m =>
        simp only [Key.whole] at hw; subst hw
        cases m with
        | zero => exact absurd ⟨hd, .inl rfl, hsame⟩ hn
        | succ m => simp [cy, cn, Cell.holds]
      | member Y => exact Iff.rfl
      | inComponent Y i => exact iff_of_false (fun h => gS _ hq _ _ rfl h.2) id
  | constituent X =>
    let T : σ → Prop := fun t => t = s ∨ F X b
    have c1t : ∀ t, T t → (u₁ t).constituent X b := fun t ht => (tr a₁ (.constituent X) t ht trivial).2 t₁
    have c0t : ∀ t, T t → ¬ (u₀ t).constituent X b := fun t ht h => t₀ ((tr a₀ (.constituent X) t ht trivial).1 h)
    let cy : Cell := ⟨True, False, fun i => X ∈ D₁ ∧ i = g, fun _ => True⟩
    let cn : Cell := ⟨False, False, fun _ => False, fun m => 1 ≤ m⟩
    have ly : cy.Lawful (X ∈ D₁) :=
      ⟨Iff.rfl, fun _ _ => trivial, False.elim,
        fun hX => ⟨id, iff_of_true trivial ⟨g, hX, rfl⟩⟩, fun hn _ h => hn h.1,
        fun _ _ _ hi hj _ => .inl (hi.2.trans hj.2.symm)⟩
    have ln : cn.Lawful (X ∈ D₁) :=
      ⟨by simp [cn], fun m h => Nat.le_succ_of_le h, False.elim, fun _ => by simp [cn], fun _ _ h => h,
        fun _ _ _ h => h.elim⟩
    have meet : ∀ c : Cell, c = cy ∨ c = cn → Meets (setCell T X b c u₁) r := by
      intro c hc
      refine meets_setCell (fun t k' v he ht hw => ?_) fun e he _ => m₁ e he
      have h0 := o₀ _ _ _ he
      have h1 := o₁ _ _ _ he
      have y1 := c1t t ht
      have n0 := c0t t ht
      cases k' with
      | constituent Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 y1) Bool.false_ne_true
        · exact absurd (h0.2 rfl) n0
      | reaches Y m =>
        simp only [Key.whole] at hw; subst hw
        cases m with
        | zero =>
          cases v
          · exact absurd (h1.1 (con₁ _ t y1 0)) Bool.false_ne_true
          · exact absurd ((a₀.shaped t _ _).zero.1 (h0.2 rfl)) n0
        | succ m =>
          cases v
          · exact absurd (h1.1 (con₁ _ t y1 _)) Bool.false_ne_true
          · rcases hc with rfl | rfl <;> exact iff_of_true (by simp [cy, cn, Cell.holds]) rfl
      | member Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · rcases hc with rfl | rfl <;> exact iff_of_false id Bool.false_ne_true
        · exact absurd (mc a₀ _ t (h0.2 rfl)) n0
      | inComponent Y i =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · rcases hc with rfl | rfl
          · exact iff_of_false (fun h => gr _ he _ _ rfl h.2) Bool.false_ne_true
          · exact iff_of_false id Bool.false_ne_true
        · exact absurd (cm a₀ _ i t (h0.2 rfl)) n0
    have acc : ∀ c : Cell, c.Lawful (X ∈ D₁) → Account F D₁ (setCell T X b c u₁) := fun c hc =>
      account_setCell a₁ hc fun hF => .inl fun _ => .inr hF
    refine fin D₁ X u₁ T cy cn (acc _ ly) (meet _ (.inl rfl)) (acc _ ln) (meet _ (.inr rfl)) (.inl rfl) rfl
      (by simp [cy, cn, Cell.holds]) fun q hq hn ht hw hd => ?_
    obtain ⟨t, k', d⟩ := q
    simp only at ht hw hd
    have hsame : t = s ∨ F X b ∧ Constitutive (.constituent X) := ht.imp id fun h => ⟨h, trivial⟩
    cases k' with
    | constituent Y =>
      simp only [Key.whole] at hw; subst hw
      exact absurd ⟨hd, .inl rfl, hsame⟩ hn
    | reaches Y m =>
      simp only [Key.whole] at hw; subst hw
      cases m with
      | zero => exact absurd ⟨hd, .inr ⟨_, .inl rfl, .inr rfl⟩, hsame⟩ hn
      | succ m => simp [cy, cn, Cell.holds]
    | member Y => exact Iff.rfl
    | inComponent Y i => exact iff_of_false (fun h => gS _ hq _ _ rfl h.2) id
  | member X =>
    let T : σ → Prop := fun t => t = s ∨ F X b
    have y1 : ∀ t, T t → (u₁ t).member X b := fun t ht => (tr a₁ (.member X) t ht trivial).2 t₁
    have n0 : ∀ t, T t → ¬ (u₀ t).member X b := fun t ht h => t₀ ((tr a₀ (.member X) t ht trivial).1 h)
    have nd : X ∉ D₁ := fun h => ((a₁.shaped s X b).divided h).1 t₁
    let cell : Prop → Cell := fun m => ⟨True, m, fun _ => False, fun _ => True⟩
    have law : ∀ m, (cell m).Lawful (X ∈ D₁) := fun m =>
      ⟨Iff.rfl, fun _ _ => trivial, fun _ => trivial, fun h => absurd h nd, fun _ _ h => h, fun _ _ _ h => h.elim⟩
    have acc : ∀ m, Account F D₁ (setCell T X b (cell m) u₁) := fun m =>
      account_setCell a₁ (law m) fun hF => .inl fun _ => .inr hF
    have meet : ∀ m, Meets (setCell T X b (cell m) u₁) r := by
      intro m
      refine meets_setCell (fun t k' v he ht hw => ?_) fun e he _ => m₁ e he
      have h0 := o₀ _ _ _ he
      have h1 := o₁ _ _ _ he
      have c1 := mc a₁ _ t (y1 t ht)
      cases k' with
      | constituent Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 c1) Bool.false_ne_true
        · exact iff_of_true trivial rfl
      | reaches Y n =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 (con₁ _ t c1 n)) Bool.false_ne_true
        · exact iff_of_true trivial rfl
      | member Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 (y1 t ht)) Bool.false_ne_true
        · exact absurd (h0.2 rfl) (n0 t ht)
      | inComponent Y i =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact iff_of_false id Bool.false_ne_true
        · exact absurd (by_contra fun h => (a₁.shaped t _ b).undivided h i (h1.2 rfl)) nd
    refine fin D₁ X u₁ T (cell True) (cell False) (acc _) (meet _) (acc _) (meet _) (.inl rfl) rfl
      (by simp [cell, Cell.holds]) fun q _ hn ht hw hd => ?_
    obtain ⟨t, k', d⟩ := q
    simp only at ht hw hd
    cases k' with
    | member Y =>
      simp only [Key.whole] at hw; subst hw
      exact absurd ⟨hd, .inl rfl, ht.imp id fun h => ⟨h, trivial⟩⟩ hn
    | _ => exact Iff.rfl
  | inComponent X i =>
    let T : σ → Prop := fun t => t = s ∨ F X b
    have y1 : ∀ t, T t → (u₁ t).inComponent X i b := fun t ht => (tr a₁ (.inComponent X i) t ht trivial).2 t₁
    have n0 : ∀ t, T t → ¬ (u₀ t).inComponent X i b := fun t ht h =>
      t₀ ((tr a₀ (.inComponent X i) t ht trivial).1 h)
    have hd : X ∈ D₁ := by_contra fun h => (a₁.shaped s X b).undivided h i t₁
    have gi : i ≠ g := gk _ _ rfl
    let P : ℕ → Prop := fun j => (u₁ s).inComponent X j b ∨ j = g ∧ ∀ d, (u₁ s).inComponent X d b → d = i
    let cy : Cell := ⟨True, False, P, fun _ => True⟩
    let cn : Cell := ⟨True, False, fun j => P j ∧ j ≠ i, fun _ => True⟩
    have two : ∀ j₁ j₂ j₃, P j₁ → P j₂ → P j₃ → j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃ := by
      intro j₁ j₂ j₃ h₁ h₂ h₃
      by_cases h : ∀ d, (u₁ s).inComponent X d b → d = i
      · have : ∀ j, P j → j = i ∨ j = g := fun j hj => hj.elim (fun hj => .inl (h j hj)) fun hj => .inr hj.1
        rcases this _ h₁ with rfl | rfl <;> rcases this _ h₂ with rfl | rfl <;> rcases this _ h₃ with rfl | rfl <;>
          simp
      · have : ∀ j, P j → (u₁ s).inComponent X j b := fun j hj => hj.elim id fun hj => absurd hj.2 h
        exact (a₁.shaped s X b).two _ _ _ (this _ h₁) (this _ h₂) (this _ h₃)
    have other : ∃ j, P j ∧ j ≠ i := by
      by_cases h : ∀ d, (u₁ s).inComponent X d b → d = i
      · exact ⟨g, .inr ⟨rfl, h⟩, gi.symm⟩
      · push Not at h
        obtain ⟨d, hd, hne⟩ := h
        exact ⟨d, .inl hd, hne⟩
    have ly : cy.Lawful (X ∈ D₁) :=
      ⟨Iff.rfl, fun _ _ => trivial, False.elim, fun _ => ⟨id, iff_of_true trivial ⟨i, .inl t₁⟩⟩,
        fun h => absurd hd h, two⟩
    have ln : cn.Lawful (X ∈ D₁) :=
      ⟨Iff.rfl, fun _ _ => trivial, False.elim, fun _ => ⟨id, iff_of_true trivial other⟩,
        fun h => absurd hd h, fun _ _ _ h₁ h₂ h₃ => two _ _ _ h₁.1 h₂.1 h₃.1⟩
    have acc : ∀ c : Cell, c.Lawful (X ∈ D₁) → Account F D₁ (setCell T X b c u₁) := fun c hc =>
      account_setCell a₁ hc fun hF => .inl fun _ => .inr hF
    have meet : ∀ c : Cell, c = cy ∨ c = cn → Meets (setCell T X b c u₁) r := by
      intro c hc
      refine meets_setCell (fun t k' v he ht hw => ?_) fun e he _ => m₁ e he
      have h0 := o₀ _ _ _ he
      have h1 := o₁ _ _ _ he
      have c1 := cm a₁ _ _ t (y1 t ht)
      cases k' with
      | constituent Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 c1) Bool.false_ne_true
        · rcases hc with rfl | rfl <;> exact iff_of_true trivial rfl
      | reaches Y n =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · exact absurd (h1.1 (con₁ _ t c1 n)) Bool.false_ne_true
        · rcases hc with rfl | rfl <;> exact iff_of_true trivial rfl
      | member Y =>
        simp only [Key.whole] at hw; subst hw
        cases v
        · rcases hc with rfl | rfl <;> exact iff_of_false id Bool.false_ne_true
        · exact absurd (h1.2 rfl) ((a₁.shaped t _ b).divided hd).1
      | inComponent Y j =>
        simp only [Key.whole] at hw; subst hw
        have e : (u₁ t).inComponent Y j b ↔ (u₁ s).inComponent Y j b := tr a₁ (.inComponent Y j) t ht trivial
        cases v
        · have nP : ¬ P j := fun h => h.elim (fun h => Bool.false_ne_true (h1.1 (e.2 h))) fun h => gr _ he _ _ rfl h.1
          rcases hc with rfl | rfl
          · exact iff_of_false nP Bool.false_ne_true
          · exact iff_of_false (fun h => nP h.1) Bool.false_ne_true
        · have pj : P j := .inl (e.1 (h1.2 rfl))
          have ne : j ≠ i := by rintro rfl; exact n0 t ht (h0.2 rfl)
          rcases hc with rfl | rfl
          · exact iff_of_true pj rfl
          · exact iff_of_true ⟨pj, ne⟩ rfl
    refine fin D₁ X u₁ T cy cn (acc _ ly) (meet _ (.inl rfl)) (acc _ ln) (meet _ (.inr rfl)) (.inl rfl) rfl
      (fun h => (h.1 (.inl t₁)).2 rfl) fun q _ hn ht hw hd' => ?_
    obtain ⟨t, k', d⟩ := q
    simp only at ht hw hd'
    cases k' with
    | inComponent Y j =>
      simp only [Key.whole] at hw; subst hw
      have : j ≠ i := fun h => hn ⟨hd', .inl (by rw [h]), ht.imp id fun h => ⟨h, trivial⟩⟩
      exact ⟨fun h => ⟨h, this⟩, And.left⟩
    | _ => exact Iff.rfl

theorem must_ask (F : ℕ → ℕ → Prop) (r : List (Finding σ)) (s : σ) (k : Key) (b : ℕ)
    (h₁ : ¬ Settles F r s k b false) (h₀ : ¬ Settles F r s k b true) (T : Tree (σ × Key × ℕ) Bool Bool)
    (hT : ∀ (D : Set ℕ) (A : σ → Atoms), Account F D A → Meets A r → T.run answer A = answer A (s, k, b)) :
    ∃ (D : Set ℕ) (A : σ → Atoms), Account F D A ∧ Meets A r ∧ ∃ q ∈ T.path answer A, Same F (s, k, b) q := by
  obtain ⟨A, ⟨D, hA, hm⟩, q, hq, hs⟩ := must_ask_of_twins answer {A : σ → Atoms | ∃ D, Account F D A ∧ Meets A r}
    (fun A => answer A (s, k, b)) (Same F (s, k, b)) T (fun A ⟨D, hA, hm⟩ => hT D A hA hm) fun S => by
      obtain ⟨D, A, A', ⟨a, m⟩, h', hne, hag⟩ := twins F r s k b h₁ h₀ S
      exact ⟨A, ⟨D, a, m⟩, A', h', fun h => hne ((answer_eq_iff _ _ _ _).1 h),
        fun q hq hn => (answer_eq_iff _ _ _ _).2 (hag q hq hn)⟩
  exact ⟨D, A, hA, hm, q, hq, hs⟩

/-! ## 2. Questions about change -/

/-- Whether the answer to `(k, b)` is the same in the states `s` and `t`. -/
noncomputable def unchanged (s t : σ) (k : Key) (b : ℕ) (A : σ → Atoms) : Bool :=
  open Classical in decide ((A s).holds k b ↔ (A t).holds k b)

theorem change_twins (F : ℕ → ℕ → Prop) (r : List (Finding σ)) {s t : σ} (hst : s ≠ t) (k : Key) (b : ℕ)
    (hk : ¬ (F k.whole b ∧ Constitutive k)) (h₁ : ¬ Settles F r s k b false) (h₀ : ¬ Settles F r s k b true)
    (S : List (σ × Key × ℕ)) :
    ∃ A ∈ {A : σ → Atoms | ∃ D, Account F D A ∧ Meets A r}, ∃ A' ∈ {A : σ → Atoms | ∃ D, Account F D A ∧ Meets A r},
      unchanged s t k b A ≠ unchanged s t k b A' ∧ ∀ q ∈ S, ¬ Same F (s, k, b) q → answer A q = answer A' q := by
  classical
  obtain ⟨D, A, A', ⟨a, m⟩, h', hne, hag⟩ := twins F r s k b h₁ h₀ ((t, k, b) :: S)
  have at_t : (A t).holds k b ↔ (A' t).holds k b :=
    hag (t, k, b) List.mem_cons_self fun h => h.2.2.elim (fun e => hst e.symm) hk
  refine ⟨A, ⟨D, a, m⟩, A', h', fun h => hne ?_,
    fun q hq hn => (answer_eq_iff _ _ _ _).2 (hag q (List.mem_cons_of_mem _ hq) hn)⟩
  simp only [unchanged, decide_eq_decide] at h
  by_cases x : (A t).holds k b
  · have y := at_t.1 x
    simpa [x, y] using h
  · have y : ¬ (A' t).holds k b := fun y => x (at_t.2 y)
    simpa [x, y, not_iff_not] using h

theorem change_settled_iff (F : ℕ → ℕ → Prop) (r : List (Finding σ)) {s t : σ} (hst : s ≠ t) (k : Key) (b : ℕ)
    (hk : ¬ (F k.whole b ∧ Constitutive k)) :
    (∃ v, ∀ (D : Set ℕ) (A : σ → Atoms), Account F D A → Meets A r → unchanged s t k b A = v) ↔
      (∃ v, Settles F r s k b v) ∧ ∃ w, Settles F r t k b w := by
  classical
  have side : ∀ {s t : σ}, s ≠ t →
      (∃ v, ∀ (D : Set ℕ) (A : σ → Atoms), Account F D A → Meets A r → unchanged s t k b A = v) →
      ∃ w, Settles F r s k b w := by
    rintro s t hst ⟨v, hv⟩
    by_contra hn
    obtain ⟨A, ⟨D, a, m⟩, A', ⟨D', a', m'⟩, hne, -⟩ := change_twins F r hst k b hk
      (fun h => hn ⟨_, h⟩) (fun h => hn ⟨_, h⟩) []
    exact hne ((hv D A a m).trans (hv D' A' a' m').symm)
  constructor
  · intro h
    refine ⟨side hst h, side hst.symm ?_⟩
    obtain ⟨v, hv⟩ := h
    refine ⟨v, fun D A a m => ?_⟩
    rw [← hv D A a m]
    simp only [unchanged, decide_eq_decide]
    exact Iff.comm
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨decide (v = true ↔ w = true), fun D A a m => ?_⟩
    simp only [unchanged, decide_eq_decide]
    rw [hv D A a m, hw D A a m]

theorem change_must_ask (F : ℕ → ℕ → Prop) (r : List (Finding σ)) {s t : σ} (hst : s ≠ t) (k : Key) (b : ℕ)
    (hk : ¬ (F k.whole b ∧ Constitutive k)) (h₁ : ¬ Settles F r s k b false) (h₀ : ¬ Settles F r s k b true)
    (T : Tree (σ × Key × ℕ) Bool Bool)
    (hT : ∀ (D : Set ℕ) (A : σ → Atoms), Account F D A → Meets A r → T.run answer A = unchanged s t k b A) :
    ∃ (D : Set ℕ) (A : σ → Atoms), Account F D A ∧ Meets A r ∧ ∃ q ∈ T.path answer A, Same F (s, k, b) q := by
  obtain ⟨A, ⟨D, a, m⟩, h⟩ := must_ask_of_twins answer {A : σ → Atoms | ∃ D, Account F D A ∧ Meets A r}
    (unchanged s t k b) (Same F (s, k, b)) T (fun A ⟨D, a, m⟩ => hT D A a m)
    (change_twins F r hst k b hk h₁ h₀)
  exact ⟨D, A, a, m, h⟩

/-! ## 3. What readings cannot tell, and which survive a change -/

theorem other_state_rect (F : ℕ → ℕ → Prop) (D : Set ℕ) {s t : σ} (hst : s ≠ t) {X b : ℕ} (hF : ¬ F X b) :
    Rect ((fun A : σ → Atoms => (A s, cellOf (A t) X b)) '' {A | Account F D A}) := by
  classical
  rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩
  refine ⟨setCell (· = t) X b (cellOf (A' t) X b) A,
    account_setCell hA ((hA'.shaped t) X b) fun h => absurd h hF, ?_⟩
  simp [setCell, hst, upd, cellOf, ofCells]

/-- The states that can follow `A`: the same form, the same constitution at kept cells. -/
def follows (F : ℕ → ℕ → Prop) (D : Set ℕ) (A : Atoms) : Set Atoms :=
  {A' | Account F D fun i : Bool => bif i then A' else A}

/-- The states of form `D` that give a reading. -/
def giving (D : Set ℕ) (k : Key) (b : ℕ) (v : Bool) : Set Atoms := {A | Shaped D A ∧ (A.holds k b ↔ v = true)}

theorem carries_iff (F : ℕ → ℕ → Prop) (D : Set ℕ) (k : Key) (b : ℕ) (v : Bool)
    (h₁ : (giving D k b v).Nonempty) (h₂ : ∃ A, Shaped D A ∧ ¬ (A.holds k b ↔ v = true)) :
    (∀ Γ, lawNext (follows F D) (giving D k b v) (Γ ∩ giving D k b v) =
        evidenceNext (follows F D) (giving D k b v) (Γ ∩ giving D k b v)) ↔ F k.whole b ∧ Constitutive k := by
  classical
  rw [readings_agree_iff]
  unfold giving at h₁ ⊢
  constructor
  · intro inv
    obtain ⟨x, hx, hxv⟩ := h₁
    have F' : F k.whole b := by
      by_contra hF
      obtain ⟨y, hy, hyv⟩ := h₂
      have acc : Account F D (fun i : Bool => bif i then upd k.whole b (cellOf y k.whole b) x else x) := by
        refine ⟨fun i => by cases i; exacts [hx, shaped_upd hx (hy _ _)], fun s t k' d hF' _ => ?_⟩
        have e : (upd k.whole b (cellOf y k.whole b) x).holds k' d ↔ x.holds k' d := by
          rw [holds_upd, ite_eq_right]
          rintro ⟨h, rfl⟩
          exact hF (h ▸ hF')
        cases s <;> cases t <;> simp [e]
      have := (inv x ⟨hx, hxv⟩ (show upd k.whole b (cellOf y k.whole b) x ∈ follows F D x from acc)).2
      rw [holds_upd, ite_eq_left ⟨rfl, rfl⟩] at this
      have e : (cellOf y k.whole b).holds k ↔ y.holds k b := by cases k <;> rfl
      exact hyv (e.symm.trans this)
    refine ⟨F', by_contra fun hk => ?_⟩
    cases k with
    | reaches X ℓ =>
      obtain ⟨ℓ, rfl⟩ : ∃ m, ℓ = m + 1 := Nat.exists_eq_succ_of_ne_zero hk
      let c : ℕ → Cell := fun n => ⟨False, False, fun _ => False, fun m => n + 1 ≤ m⟩
      have law : ∀ n, (c n).Lawful (X ∈ D) := fun n =>
        ⟨by simp [c], fun m h => Nat.le_succ_of_le h, False.elim, fun _ => by simp [c], fun _ _ h => h,
          fun _ _ _ h => h.elim⟩
      have step : ∀ n m, upd X b (c m) x ∈ follows F D (upd X b (c n) x) := by
        intro n m
        refine ⟨fun i => by cases i; exacts [shaped_upd hx (law n), shaped_upd hx (law m)],
          fun s t k' d _ hk' => ?_⟩
        have e : (upd X b (c m) x).holds k' d ↔ (upd X b (c n) x).holds k' d := by
          rw [holds_upd, holds_upd]
          split_ifs
          · cases k' with
            | reaches Y j => obtain rfl : j = 0 := hk'; simp [c, Cell.holds]
            | _ => exact Iff.rfl
          · exact Iff.rfl
        cases s <;> cases t <;> simp [e]
      have val : ∀ n, (upd X b (c n) x).holds (.reaches X (ℓ + 1)) b ↔ n ≤ ℓ := fun n => by
        rw [holds_upd, ite_eq_left ⟨rfl, rfl⟩]
        change n + 1 ≤ ℓ + 1 ↔ n ≤ ℓ
        omega
      cases v
      · have := (inv (upd X b (c (ℓ + 1)) x) ⟨shaped_upd hx (law _), by rw [val]; simp⟩ (step (ℓ + 1) ℓ)).2
        rw [val] at this
        exact Bool.false_ne_true (this.1 le_rfl)
      · have := (inv (upd X b (c ℓ) x) ⟨shaped_upd hx (law _), by rw [val]; simp⟩ (step ℓ (ℓ + 1))).2
        rw [val] at this
        have := this.2 rfl
        omega
    | _ => exact hk trivial
  · rintro ⟨hF, hk⟩ x ⟨hx, hxv⟩ y hy
    exact ⟨hy.shaped true, (hy.fixed true false k b hF hk).trans hxv⟩

end Cascade.Organization.Supplier.ChangingConstitution
