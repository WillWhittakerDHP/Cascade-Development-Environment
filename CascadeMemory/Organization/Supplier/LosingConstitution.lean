import CascadeMemory.Organization.Supplier.ChangingConstitutionQuestions
import CascadeMemory.Organization.Supplier.Splicing

/-!
# One unknown organization that only loses

The states are times in a linear order.  They share their form, as in `ChangingConstitution`, and no constitution
appears later that was not there before (`LossAccount`); what reaches a whole in one step or more is not constrained
between times.  Findings are readings, each made at a time.

* **When findings fit** (`lossAccountable_iff`).  Exactly when three things hold (`LossOK`).  No whole is seen both with a
  member and with a component.  At no time does the ledger, which has the readings of that time, the constitution seen
  later and what was seen to be absent before, have a conflict.  And no bearer is stranded: read in two components of a
  whole, seen gone from each, and seen in the whole at a time not before either loss (`Stranded`).
* **Five readings.**  Findings that do not fit contain five that do not (`five_suffice`), and five are needed
  (`five_needed`).  The five fit if what was lost can come back (`five_with_repair`), and also if a bearer may be in three
  components of a whole, all other laws being kept (`five_without_two`).
* **What findings settle.**  A bearer is settled to be in a component at a time only by a reading of that, then or later,
  or as the survivor: it was read in this component and another, was seen gone from the other, and was seen in the whole
  at a time not before that loss nor before the time in question (`settles_component_iff`).  A bearer read in two
  components and seen gone from both is out of the whole, though nobody read that (`ruin`).
* **Loss joins two questions.**  Once a bearer read in two components is gone from one, being in the other and being in the
  whole are the same (`same_question`).  So a plan can answer an open question without asking it
  (`decided_without_asking`), which it cannot do when nothing relates the constitution of different states
  (`ChangingConstitution.must_ask`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.LosingConstitution

open Cascade Cascade.Reference Realization Readings Splicing ChangingConstitution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-! ## 1. When findings fit -/

variable {τ : Type} [LinearOrder τ]

/-- States of one organization in time: a common form, and no constitution appears that was not there before. -/
structure LossAccount (D : Set ℕ) (A : τ → Atoms) : Prop where
  shaped : ∀ t, Shaped D (A t)
  lost : ∀ s t, s ≤ t → ∀ k b, Constitutive k → (A t).holds k b → (A s).holds k b

def LossAccountable (r : List (Finding τ)) : Prop := ∃ D A, LossAccount D A ∧ Meets A r

def Seen (r : List (Finding τ)) (X b : ℕ) (T : τ) : Prop :=
  ∃ e ∈ r, e.1 = T ∧ ∃ k : Key, k.whole = X ∧ carry (fun _ _ => True) e.2 = some ((k, b), true)

def ReadIn (r : List (Finding τ)) (X c b : ℕ) : Prop := ∃ t, (t, ((Key.inComponent X c, b), true)) ∈ r

/-- Two components were read, both were later seen gone, and the bearer was still seen in the whole after that. -/
def Stranded (r : List (Finding τ)) : Prop :=
  ∃ X b c₁ c₂ u₁ u₂ T, c₁ ≠ c₂ ∧ ReadIn r X c₁ b ∧ ReadIn r X c₂ b ∧ (u₁, ((Key.inComponent X c₁, b), false)) ∈ r ∧
    (u₂, ((Key.inComponent X c₂, b), false)) ∈ r ∧ u₁ ≤ T ∧ u₂ ≤ T ∧ Seen r X b T

/-- The ledger of the time `t`: its own readings, later presences and earlier absences. -/
noncomputable def now (r : List (Finding τ)) (t : τ) : List ((Key × ℕ) × Bool) :=
  (r.filterMap fun e => if e.1 = t then some e.2 else none) ++
    r.filterMap fun e => (carry (fun _ _ => True) e.2).bind fun y =>
      if (y.2 = true ∧ t ≤ e.1) ∨ (y.2 = false ∧ e.1 ≤ t) then some y else none

theorem mem_now {r : List (Finding τ)} {t : τ} {x : (Key × ℕ) × Bool} :
    x ∈ now r t ↔
      (t, x) ∈ r ∨ ∃ e ∈ r, carry (fun _ _ => True) e.2 = some x ∧ (x.2 = true ∧ t ≤ e.1 ∨ x.2 = false ∧ e.1 ≤ t) := by
  simp only [now, List.mem_append, List.mem_filterMap, Option.bind_eq_some_iff]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, y, hy, h⟩)
    · split_ifs at h with ht
      cases h
      exact .inl (by rw [← ht]; exact he)
    · split_ifs at h with ht
      cases h
      exact .inr ⟨e, he, hy, ht⟩
  · rintro (h | ⟨e, he, hy, ht⟩)
    · exact .inl ⟨_, h, by simp⟩
    · exact .inr ⟨e, he, x, hy, by rw [ite_eq_left ht]⟩

/-- What findings must satisfy: no whole is seen both with a member and with a component, no ledger has a conflict, and
nobody is stranded. -/
structure LossOK (r : List (Finding τ)) : Prop where
  form : ∀ X, SeenMember r X → ¬ SeenDivided r X
  times : ∀ t, ¬ Conflict (now r t)
  held : ¬ Stranded r

theorem shaped_con {D : Set ℕ} {A : Atoms} (hA : Shaped D A) {k : Key} {X b : ℕ} (hk : Constitutive k)
    (hw : k.whole = X) (h : A.holds k b) : A.constituent X b := by
  subst hw
  cases k with
  | constituent X => exact h
  | member X => exact (hA X b).mem_con h
  | inComponent X c =>
    have hd : X ∈ D := by_contra fun hd => (hA X b).undivided hd c h
    exact ((hA X b).divided hd).2.2 ⟨c, h⟩
  | reaches X ℓ =>
    obtain rfl : ℓ = 0 := hk
    exact (hA X b).zero.1 h

theorem crowd {r : List (Finding τ)} (h : ∀ t, ¬ Conflict (now r t)) (X b c₁ c₂ c₃ : ℕ) (h₁ : ReadIn r X c₁ b)
    (h₂ : ReadIn r X c₂ b) (h₃ : ReadIn r X c₃ b) : c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  obtain ⟨t₁, h₁⟩ := h₁; obtain ⟨t₂, h₂⟩ := h₂; obtain ⟨t₃, h₃⟩ := h₃
  obtain ⟨D, A, hA, hm⟩ := (exists_shaped_iff _).2 (h (min t₁ (min t₂ t₃)))
  have q : ∀ c u, (u, ((Key.inComponent X c, b), true)) ∈ r → min t₁ (min t₂ t₃) ≤ u → A.inComponent X c b :=
    fun c u hc hu =>
      (hm ((Key.inComponent X c, b), true) (mem_now.2 (.inr ⟨_, hc, by simp [carry], .inl ⟨rfl, hu⟩⟩))).2 rfl
  exact hA.organizational.overlap X b c₁ c₂ c₃ (q _ _ h₁ (min_le_left _ _))
    (q _ _ h₂ ((min_le_right _ _).trans (min_le_left _ _))) (q _ _ h₃ ((min_le_right _ _).trans (min_le_right _ _)))

/-! ### The construction -/

def LaterTrue (r : List (Finding τ)) (t : τ) (k : Key) (b : ℕ) : Prop :=
  ∃ e ∈ r, t ≤ e.1 ∧ carry (fun _ _ => True) e.2 = some ((k, b), true)

def LaterIn (r : List (Finding τ)) (t : τ) (X b : ℕ) : Prop := ∃ k : Key, k.whole = X ∧ LaterTrue r t k b

def Lasts (r : List (Finding τ)) (X c b : ℕ) : Prop :=
  ReadIn r X c b ∧ (∃ c', c' ≠ c ∧ ReadIn r X c' b) ∧
    ∀ u T, (u, ((Key.inComponent X c, b), false)) ∈ r → u ≤ T → ¬ Seen r X b T

open Classical in
/-- The component that carries presences read without a component. -/
noncomputable def survivor (r : List (Finding τ)) (f X b : ℕ) : ℕ := if h : ∃ c, Lasts r X c b then h.choose else f

noncomputable def lossState (r : List (Finding τ)) (f : ℕ) (t : τ) : Atoms := ofCells fun X b =>
  ⟨LaterIn r t X b, LaterTrue r t (.member X) b,
    fun c => SeenDivided r X ∧ (LaterTrue r t (.inComponent X c) b ∨ c = survivor r f X b ∧ LaterIn r t X b),
    fun ℓ => LaterIn r t X b ∨ 0 < ℓ ∧ ∃ ℓ' ≤ ℓ, (t, ((Key.reaches X ℓ', b), true)) ∈ r⟩

theorem account_of_ok {r : List (Finding τ)} (h : LossOK r) : LossAccountable r := by
  obtain ⟨f, β, hfr⟩ := exists_fresh r
  have trm : ∀ s t k b, s ≤ t → LaterTrue r t k b → LaterTrue r s k b := fun s t k b hst ⟨e, he, hle, hy⟩ =>
    ⟨e, he, hst.trans hle, hy⟩
  have alm : ∀ s t X b, s ≤ t → LaterIn r t X b → LaterIn r s X b := fun s t X b hst ⟨k, hw, ht⟩ => ⟨k, hw, trm _ _ _ _ hst ht⟩
  refine ⟨{X | SeenDivided r X}, lossState r f, ⟨fun t X b => ?_, fun s t hst k b hk hh => ?_⟩, fun e he => ?_⟩
  · have two : ∃ p q, ∀ c, ReadIn r X c b ∨ c = survivor r f X b → c = p ∨ c = q := by
      by_cases h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ ReadIn r X c₁ b ∧ ReadIn r X c₂ b
      · obtain ⟨c₁, c₂, hne, h₁, h₂⟩ := h2
        have hl : ∃ c, Lasts r X c b := by
          by_contra hn
          have bad : ∀ c, ReadIn r X c b → (∃ c', c' ≠ c ∧ ReadIn r X c' b) →
              ∃ u T, (u, ((Key.inComponent X c, b), false)) ∈ r ∧ u ≤ T ∧ Seen r X b T := by
            intro c hc ho; by_contra hb
            exact hn ⟨c, hc, ho, fun u T hu huT hs => hb ⟨u, T, hu, huT, hs⟩⟩
          obtain ⟨u₁, T₁, hu₁, l₁, s₁⟩ := bad c₁ h₁ ⟨c₂, hne.symm, h₂⟩
          obtain ⟨u₂, T₂, hu₂, l₂, s₂⟩ := bad c₂ h₂ ⟨c₁, hne, h₁⟩
          rcases le_total T₁ T₂ with hT | hT
          · exact h.held ⟨X, b, c₁, c₂, u₁, u₂, T₂, hne, h₁, h₂, hu₁, hu₂, l₁.trans hT, l₂, s₂⟩
          · exact h.held ⟨X, b, c₁, c₂, u₁, u₂, T₁, hne, h₁, h₂, hu₁, hu₂, l₁, l₂.trans hT, s₁⟩
        have hs : ReadIn r X (survivor r f X b) b := by simp only [survivor, dite_eq_left hl]; exact hl.choose_spec.1
        refine ⟨c₁, c₂, fun c hc => ?_⟩
        have hc' : ReadIn r X c b := by
          rcases hc with hc | hc
          exacts [hc, hc ▸ hs]
        rcases crowd h.times X b c c₁ c₂ hc' h₁ h₂ with e | e | e
        exacts [.inl e, .inr e, absurd e hne]
      · have hs : survivor r f X b = f :=
          dite_eq_right fun ⟨c, hc, ⟨c', hne, hc'⟩, _⟩ => h2 ⟨c', c, hne, hc', hc⟩
        by_cases h1 : ∃ c, ReadIn r X c b
        · obtain ⟨p, hp⟩ := h1
          refine ⟨p, f, fun c hc => ?_⟩
          rcases hc with hc | hc
          · exact .inl (by_contra fun ne => h2 ⟨c, p, ne, hc, hp⟩)
          · exact .inr (hc.trans hs)
        · refine ⟨f, f, fun c hc => ?_⟩
          rcases hc with hc | hc
          exacts [absurd ⟨c, hc⟩ h1, .inl (hc.trans hs)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun a => a.resolve_right fun a => Nat.lt_irrefl 0 a.1, Or.inl⟩
    · exact fun ℓ => Or.imp id fun ⟨_, ℓ', hl, a⟩ => ⟨Nat.succ_pos _, ℓ', hl.trans ℓ.le_succ, a⟩
    · exact fun hm => ⟨.member X, rfl, hm⟩
    · intro hd
      refine ⟨fun ⟨e, he, _, hc⟩ => ?_, fun a => ⟨survivor r f X b, hd, .inr ⟨rfl, a⟩⟩,
        fun ⟨c, _, a⟩ => a.elim (fun t => ⟨_, rfl, t⟩) And.right⟩
      have ee := (carry_spec hc).2.2.2.2.2 X rfl
      exact h.form X ⟨e, he, by rw [ee], by rw [ee]⟩ hd
    · exact fun hd c hc => hd hc.1
    · intro i j k hi hj hk
      obtain ⟨p, q, hpq⟩ := two
      have m : ∀ c, ((cellOf (lossState r f t) X b).comp c) → c = p ∨ c = q := fun c hc =>
        hpq c (hc.2.elim (fun ⟨e, he, _, hy⟩ => .inl ⟨e.1, by
          have ee := (carry_spec hy).2.2.2.2.1 X c rfl
          rw [← ee]; exact he⟩) fun a => .inr a.1)
      have := m i hi; have := m j hj; have := m k hk
      omega
  · cases k with
    | constituent X => exact alm _ _ _ _ hst hh
    | member X => exact trm _ _ _ _ hst hh
    | inComponent X c => exact And.imp id (Or.imp (trm _ _ _ _ hst) (And.imp id (alm _ _ _ _ hst))) hh
    | reaches X ℓ =>
      obtain rfl : ℓ = 0 := hk
      exact .inl (alm _ _ _ _ hst (hh.resolve_right fun a => Nat.lt_irrefl 0 a.1))
  · obtain ⟨t, ⟨k, b⟩, v⟩ := e
    obtain ⟨D, W, hW, hm⟩ := (exists_shaped_iff _).2 (h.times t)
    show (lossState r f t).holds k b ↔ v = true
    cases v
    · refine iff_of_false (fun hh => ?_) Bool.false_ne_true
      have no : ¬ W.holds k b := fun h' => Bool.false_ne_true ((hm _ (mem_now.2 (.inl he))).1 h')
      have tr : ∀ k', LaterTrue r t k' b → W.holds k' b := fun k' ⟨e', he', hle, hy⟩ =>
        (hm ((k', b), true) (mem_now.2 (.inr ⟨e', he', hy, .inl ⟨rfl, hle⟩⟩))).2 rfl
      have al : ∀ X, LaterIn r t X b → W.constituent X b := fun X ⟨k', hw, h'⟩ =>
        shaped_con hW (carry_spec h'.choose_spec.2.2).2.2.1 hw (tr _ h')
      cases k with
      | constituent X => exact no (al _ hh)
      | member X => exact no (tr _ hh)
      | inComponent X c =>
        obtain ⟨_, a | ⟨hc, a⟩⟩ := hh
        · exact no (tr _ a)
        by_cases hl : ∃ c, Lasts r X c b
        · rw [survivor, dite_eq_left hl] at hc
          obtain ⟨k', hw, e', he', hle, hy⟩ := a
          exact hl.choose_spec.2.2 t e'.1 (hc ▸ he) hle ⟨e', he', rfl, k', hw, hy⟩
        · rw [survivor, dite_eq_right hl] at hc
          exact (hfr _ he).2 X c rfl hc
      | reaches X ℓ =>
        have up : ∀ ℓ' m, ℓ' ≤ m → W.reaches b X ℓ' → W.reaches b X m := fun ℓ' m hle a => by
          induction hle with
          | refl => exact a
          | step _ ih => exact hW.organizational.reaches_succ X b _ ih
        rcases hh with a | ⟨_, ℓ', hl, hr⟩
        · exact no (up 0 ℓ (Nat.zero_le _) ((hW.organizational.reaches_zero X b).2 (al _ a)))
        · exact no (up ℓ' ℓ hl ((hm _ (mem_now.2 (.inl hr))).2 rfl))
    · refine iff_of_true ?_ rfl
      cases k with
      | constituent X => exact ⟨.constituent X, rfl, _, he, le_rfl, by simp [carry]⟩
      | member X => exact ⟨_, he, le_rfl, by simp [carry]⟩
      | inComponent X c => exact ⟨⟨_, he, rfl, c, rfl⟩, .inl ⟨_, he, le_rfl, by simp [carry]⟩⟩
      | reaches X ℓ =>
        cases ℓ with
        | zero => exact .inl ⟨.constituent X, rfl, _, he, le_rfl, by simp [carry]⟩
        | succ ℓ => exact .inr ⟨Nat.succ_pos _, ℓ + 1, le_rfl, he⟩

theorem survivor_comp {D : Set ℕ} {A : τ → Atoms} {r : List (Finding τ)} (hA : LossAccount D A) (hm : Meets A r)
    {X b c c' : ℕ} {u s : τ} (hc : ReadIn r X c b) (hc' : ReadIn r X c' b) (hne : c' ≠ c)
    (hf : (u, ((Key.inComponent X c', b), false)) ∈ r) (hu : u ≤ s) (hcon : (A s).constituent X b) :
    (A s).inComponent X c b := by
  obtain ⟨t₁, h₁⟩ := hc; obtain ⟨t₂, h₂⟩ := hc'
  have c1 : (A t₁).inComponent X c b := (hm _ h₁).2 rfl
  have c2 : (A t₂).inComponent X c' b := (hm _ h₂).2 rfl
  have hd : X ∈ D := by_contra fun hd => (hA.shaped t₁ X b).undivided hd c c1
  obtain ⟨d, hdc⟩ := ((hA.shaped s X b).divided hd).2.1 hcon
  have low : ∀ i t, min s (min t₁ t₂) ≤ t → (A t).inComponent X i b → (A (min s (min t₁ t₂))).inComponent X i b :=
    fun i t h hi => hA.lost _ t h (.inComponent X i) b trivial hi
  rcases (hA.shaped (min s (min t₁ t₂))).organizational.overlap X b c c' d
    (low _ _ ((min_le_right _ _).trans (min_le_left _ _)) c1)
    (low _ _ ((min_le_right _ _).trans (min_le_right _ _)) c2) (low _ _ (min_le_left _ _) hdc) with h | h | h
  · exact absurd h.symm hne
  · exact h ▸ hdc
  · subst h
    exact (Bool.false_ne_true ((hm _ hf).1 (hA.lost u s hu (.inComponent X c') b trivial hdc))).elim

theorem holds_now {D : Set ℕ} {A : τ → Atoms} {r : List (Finding τ)} (hA : LossAccount D A) (hm : Meets A r) {s : τ}
    {y : (Key × ℕ) × Bool} (h : y ∈ now r s) : Says (A s) y := by
  rcases mem_now.1 h with h | ⟨e, he, hy, hc⟩
  · exact hm _ h
  obtain ⟨_, _, hk, hsay, _⟩ := carry_spec hy
  have say := hsay _ (hA.shaped e.1).organizational (hm e he)
  obtain ⟨⟨k, b⟩, v⟩ := y
  rcases hc with ⟨hv, hle⟩ | ⟨hv, hle⟩
  · dsimp at hv; subst hv
    exact iff_of_true (hA.lost s e.1 hle k b hk (say.2 rfl)) rfl
  · dsimp at hv; subst hv
    exact iff_of_false (fun h' => Bool.false_ne_true (say.1 (hA.lost e.1 s hle k b hk h'))) Bool.false_ne_true

theorem ok_of_account {D : Set ℕ} {A : τ → Atoms} {r : List (Finding τ)} (hA : LossAccount D A) (hm : Meets A r) :
    LossOK r := by
  refine ⟨?_, fun t => ?_, ?_⟩
  · intro X ⟨e₁, h₁, v₁, k₁⟩ ⟨e₂, h₂, v₂, c, k₂⟩
    have a : (A e₁.1).member X e₁.2.1.2 := by
      have := (hm e₁ h₁).2 v₁; rw [k₁] at this; exact this
    have b : (A e₂.1).inComponent X c e₂.2.1.2 := by
      have := (hm e₂ h₂).2 v₂; rw [k₂] at this; exact this
    by_cases hd : X ∈ D
    exacts [((hA.shaped e₁.1 X _).divided hd).1 a, (hA.shaped e₂.1 X _).undivided hd c b]
  · exact (exists_shaped_iff _).1 ⟨D, A t, hA.shaped t, fun q hq => holds_now hA hm hq⟩
  · rintro ⟨X, b, c₁, c₂, u₁, u₂, T, hne, h₁, h₂, f₁, f₂, hu₁, hu₂, e, he, rfl, k, hw, hy⟩
    obtain ⟨_, _, hk, hs, _⟩ := carry_spec hy
    have con := shaped_con (hA.shaped e.1) hk hw ((hs _ (hA.shaped e.1).organizational (hm e he)).2 rfl)
    have h := survivor_comp hA hm h₂ h₁ hne f₁ hu₁ con
    exact Bool.false_ne_true ((hm _ f₂).1 (hA.lost u₂ e.1 hu₂ (.inComponent X c₂) b trivial h))

theorem lossAccountable_iff (r : List (Finding τ)) : LossAccountable r ↔ LossOK r :=
  ⟨fun ⟨_, _, hA, hm⟩ => ok_of_account hA hm, account_of_ok⟩

theorem now_sources (r : List (Finding τ)) (t : τ) (l : List ((Key × ℕ) × Bool)) (hl : l ⊆ now r t) :
    ∃ rs, rs ⊆ r ∧ rs.length ≤ l.length ∧ l ⊆ now rs t := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨hq, hl⟩ := List.cons_subset.1 hl
    obtain ⟨rs, hs, hn, hsub⟩ := ih hl
    have mono : ∀ e, now rs t ⊆ now (e :: rs) t := fun e y hq => by
      rcases mem_now.1 hq with h | ⟨e', he', hy⟩
      exacts [mem_now.2 (.inl (List.mem_cons_of_mem _ h)), mem_now.2 (.inr ⟨e', List.mem_cons_of_mem _ he', hy⟩)]
    have key : ∃ e ∈ r, x ∈ now (e :: rs) t := by
      rcases mem_now.1 hq with h | ⟨e, he, hy⟩
      exacts [⟨_, h, mem_now.2 (.inl List.mem_cons_self)⟩, ⟨e, he, mem_now.2 (.inr ⟨e, List.mem_cons_self, hy⟩)⟩]
    obtain ⟨e, he, hx⟩ := key
    exact ⟨e :: rs, List.cons_subset.2 ⟨he, hs⟩, Nat.succ_le_succ hn,
      List.cons_subset.2 ⟨hx, List.Subset.trans hsub (mono e)⟩⟩

theorem exists_conflict_three {l : List ((Key × ℕ) × Bool)} (h : Conflict l) :
    ∃ l', l' ⊆ l ∧ l'.length ≤ 3 ∧ Conflict l' := by
  rcases h with ⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, z, hz, h⟩
  · exact ⟨[x, y], by simp [hx, hy], by simp, .inl ⟨x, by simp, y, by simp, h⟩⟩
  · exact ⟨[x, y], by simp [hx, hy], by simp, .inr (.inl ⟨x, by simp, y, by simp, h⟩)⟩
  · exact ⟨[x, y, z], by simp [hx, hy, hz], by simp, .inr (.inr ⟨x, by simp, y, by simp, z, by simp, h⟩)⟩

theorem five_suffice (r : List (Finding τ)) :
    LossAccountable r ↔ ∀ r', r' ⊆ r → r'.length ≤ 5 → LossAccountable r' := by
  refine ⟨fun ⟨D, A, hA, hm⟩ r' h _ => ⟨D, A, hA, fun e he => hm e (h he)⟩, fun h => ?_⟩
  rw [lossAccountable_iff]
  refine ⟨?_, fun t => ?_, ?_⟩
  · intro X ⟨e₁, h₁, v₁, k₁⟩ ⟨e₂, h₂, v₂, c, k₂⟩
    have := h [e₁, e₂] (by simp [h₁, h₂]) (by simp)
    exact ((lossAccountable_iff _).1 this).form X ⟨e₁, by simp, v₁, k₁⟩ ⟨e₂, by simp, v₂, c, k₂⟩
  · intro hc
    obtain ⟨l, hl, hlen, hc⟩ := exists_conflict_three hc
    obtain ⟨rs, hs, hn, hsub⟩ := now_sources r t l hl
    obtain ⟨D, A, hA, hm⟩ := (exists_shaped_iff _).2 (((lossAccountable_iff rs).1 (h rs hs (by omega))).times t)
    exact (exists_shaped_iff l).1 ⟨D, A, hA, fun q hq => hm q (hsub hq)⟩ hc
  · rintro ⟨X, b, c₁, c₂, u₁, u₂, T, hne, ⟨t₁, h₁⟩, ⟨t₂, h₂⟩, f₁, f₂, hu₁, hu₂, e, he, hT, k, hw, hy⟩
    have := h [(t₁, ((Key.inComponent X c₁, b), true)), (t₂, ((Key.inComponent X c₂, b), true)),
      (u₁, ((Key.inComponent X c₁, b), false)), (u₂, ((Key.inComponent X c₂, b), false)), e]
      (by simp [h₁, h₂, f₁, f₂, he]) (by simp)
    exact ((lossAccountable_iff _).1 this).held ⟨X, b, c₁, c₂, u₁, u₂, T, hne, ⟨t₁, by simp⟩, ⟨t₂, by simp⟩,
      by simp, by simp, hu₁, hu₂, e, by simp, hT, k, hw, hy⟩

/-! ## 2. What findings settle -/

def Settles (r : List (Finding τ)) (t : τ) (k : Key) (b : ℕ) (v : Bool) : Prop :=
  ∀ (D : Set ℕ) (A : τ → Atoms), LossAccount D A → Meets A r → ((A t).holds k b ↔ v = true)

theorem settles_iff (r : List (Finding τ)) (t : τ) (k : Key) (b : ℕ) (v : Bool) :
    Settles r t k b v ↔ ¬ LossAccountable ((t, ((k, b), !v)) :: r) := by
  constructor
  · rintro h ⟨D, A, hA, hm⟩
    have a := h D A hA fun e he => hm e (List.mem_cons_of_mem _ he)
    have x : (A t).holds k b ↔ (!v) = true := hm _ List.mem_cons_self
    cases v <;> simp_all
  · intro h D A hA hm
    by_contra c
    refine h ⟨D, A, hA, List.forall_mem_cons.2 ⟨?_, hm⟩⟩
    show (A t).holds k b ↔ (!v) = true
    cases v <;> simp_all

/-- `c` is settled at `t` although never read at or after `t`. -/
def Survivor (r : List (Finding τ)) (t : τ) (X c b : ℕ) : Prop :=
  ReadIn r X c b ∧ ∃ c', c' ≠ c ∧ ReadIn r X c' b ∧
    ∃ u T, (u, ((Key.inComponent X c', b), false)) ∈ r ∧ u ≤ T ∧ t ≤ T ∧ Seen r X b T

theorem settles_component_iff {r : List (Finding τ)} (hr : LossAccountable r) (t : τ) (X c b : ℕ) :
    Settles r t (.inComponent X c) b true ↔
      (∃ T, t ≤ T ∧ (T, ((Key.inComponent X c, b), true)) ∈ r) ∨ Survivor r t X c b := by
  constructor
  swap
  · intro h D A hA hm
    refine iff_of_true ?_ rfl
    rcases h with ⟨T, hT, hr⟩ | ⟨hc, c', hne, hc', u, T, hf, huT, htT, e, he, rfl, k, hw, hy⟩
    · exact hA.lost t T hT _ _ trivial ((hm _ hr).2 rfl)
    obtain ⟨_, _, hk, hs, _⟩ := carry_spec hy
    have con := shaped_con (hA.shaped e.1) hk hw ((hs _ (hA.shaped e.1).organizational (hm e he)).2 rfl)
    exact hA.lost t e.1 htT (.inComponent X c) b trivial (survivor_comp hA hm hc hc' hne hf huT con)
  · intro hs
    by_contra hn
    rw [not_or] at hn
    obtain ⟨n₁, n₂⟩ := hn
    refine (settles_iff _ _ _ _ _).1 hs ?_
    set x : Finding τ := (t, ((Key.inComponent X c, b), !true)) with hx
    have xc : carry (fun _ _ => True) x.2 = some x.2 := by simp [hx, carry]
    obtain ⟨D, A, hA, hm⟩ := hr
    have ok := ok_of_account hA hm
    rw [lossAccountable_iff]
    have old : ∀ {u y}, (u, (y, true)) ∈ x :: r → (u, (y, true)) ∈ r := fun {u y} h =>
      (List.mem_cons.1 h).resolve_left fun e => by simp [hx] at e
    have seen : ∀ X' b' T, Seen (x :: r) X' b' T → Seen r X' b' T := by
      rintro X' b' T ⟨e, he, hT, k, hw, hy⟩
      rcases List.mem_cons.1 he with rfl | he
      · rw [xc] at hy; simp [hx] at hy
      · exact ⟨e, he, hT, k, hw, hy⟩
    refine ⟨?_, fun s => ?_, ?_⟩
    · intro X' ⟨e, he, v, k⟩ ⟨e', he', v', k'⟩
      have o : ∀ f : Finding τ, f ∈ x :: r → f.2.2 = true → f ∈ r := fun f hf hv =>
        (List.mem_cons.1 hf).resolve_left fun e => by subst e; simp [hx] at hv
      exact ok.form X' ⟨e, o e he v, v, k⟩ ⟨e', o e' he' v', v', k'⟩
    · rcases lt_or_ge s t with hst | hst
      · obtain ⟨D', A', hA', hm'⟩ := (exists_shaped_iff _).2 (ok.times s)
        refine (exists_shaped_iff _).1 ⟨D', A', hA', fun y hq => hm' y ?_⟩
        rcases mem_now.1 hq with h | ⟨e, he, hy, hc⟩
        · rcases List.mem_cons.1 h with e | h
          · exact absurd (congrArg Prod.fst e) (by simpa [hx] using hst.ne)
          · exact mem_now.2 (.inl h)
        · rcases List.mem_cons.1 he with rfl | he
          · rw [xc] at hy
            obtain rfl := Option.some.inj hy
            rcases hc with ⟨hv, _⟩ | ⟨_, h⟩
            · simp [hx] at hv
            · exact absurd h (not_le.2 hst)
          · exact mem_now.2 (.inr ⟨e, he, hy, hc⟩)
      · obtain ⟨g, β, hfr⟩ := exists_fresh (x :: r)
        have gc : c ≠ g := (hfr x List.mem_cons_self).2 X c rfl
        let C := cellOf (A s) X b
        let C' : Cell := ⟨C.con, C.mem, fun i => i ≠ c ∧ (C.comp i ∨ i = g ∧ C.comp c), C.reach⟩
        have law := hA.shaped s X b
        have pre : ∀ i, C'.comp i → ∃ m, C.comp m ∧ (m = i ∨ m = c ∧ i = g ∧ ¬ C.comp g) := by
          rintro i ⟨_, hi⟩
          by_cases h : C.comp i
          · exact ⟨i, h, .inl rfl⟩
          rcases hi with hi | ⟨rfl, hc⟩
          exacts [absurd hi h, ⟨c, hc, .inr ⟨rfl, rfl, h⟩⟩]
        have law' : C'.Lawful (X ∈ D) := by
          refine ⟨law.zero, law.succ, law.mem_con, fun hd => ⟨(law.divided hd).1, fun a => ?_, fun ⟨i, hi⟩ => ?_⟩,
            fun hd i hi => ?_, fun i j k hi hj hk => ?_⟩
          · obtain ⟨m, hm'⟩ := (law.divided hd).2.1 a
            by_cases h : m = c
            · exact ⟨g, gc.symm, .inr ⟨rfl, h ▸ hm'⟩⟩
            · exact ⟨m, h, .inl hm'⟩
          · obtain ⟨m, hm', _⟩ := pre i hi
            exact (law.divided hd).2.2 ⟨m, hm'⟩
          · obtain ⟨m, hm', _⟩ := pre i hi
            exact law.undivided hd m hm'
          · have ne : ∀ i, C'.comp i → i ≠ c := fun i h => h.1
            have inj : ∀ i j m, C'.comp i → C'.comp j → (m = i ∨ m = c ∧ i = g ∧ ¬ C.comp g) →
                (m = j ∨ m = c ∧ j = g ∧ ¬ C.comp g) → i = j := by
              intro i j m hi hj a a'
              have := ne i hi; have := ne j hj
              rcases a with a | ⟨a, b, _⟩ <;> rcases a' with a' | ⟨a', b', _⟩ <;> omega
            obtain ⟨m₁, h₁, p₁⟩ := pre i hi
            obtain ⟨m₂, h₂, p₂⟩ := pre j hj
            obtain ⟨m₃, h₃, p₃⟩ := pre k hk
            rcases law.two m₁ m₂ m₃ h₁ h₂ h₃ with e | e | e
            exacts [.inl (inj _ _ _ hi hj p₁ (e ▸ p₂)), .inr (.inl (inj _ _ _ hi hk p₁ (e ▸ p₃))),
              .inr (.inr (inj _ _ _ hj hk p₂ (e ▸ p₃)))]
        refine (exists_shaped_iff _).1 ⟨D, upd X b C' (A s), shaped_upd (hA.shaped s) law', fun y hq => ?_⟩
        have src : y ∈ now r s ∨ y = x.2 := by
          rcases mem_now.1 hq with h | ⟨e, he, hy, hc⟩
          · rcases List.mem_cons.1 h with e | h
            exacts [.inr (congrArg Prod.snd e), .inl (mem_now.2 (.inl h))]
          · rcases List.mem_cons.1 he with rfl | he
            · rw [xc] at hy; exact .inr (Option.some.inj hy).symm
            · exact .inl (mem_now.2 (.inr ⟨e, he, hy, hc⟩))
        have notg : ∀ X' i, y.1.1 = .inComponent X' i → i ≠ g := by
          intro X' i hk
          rcases mem_now.1 hq with h | ⟨e, he, hy, _⟩
          · exact (hfr _ h).2 X' i hk
          · have ee := (carry_spec hy).2.2.2.2.1 X' i hk
            exact (hfr e he).2 X' i (ee ▸ hk)
        show (upd X b C' (A s)).holds y.1.1 y.1.2 ↔ y.2 = true
        rw [holds_upd]
        split_ifs with hc
        swap
        · rcases src with h | h
          · exact holds_now hA hm h
          · subst h; exact absurd ⟨rfl, rfl⟩ hc
        · have holdsA : (A s).holds y.1.1 y.1.2 ↔ y.2 = true ∨ y = x.2 ∧ (A s).holds y.1.1 y.1.2 := by
            rcases src with h | h
            · have : (A s).holds y.1.1 y.1.2 ↔ y.2 = true := holds_now hA hm h
              exact ⟨fun a => .inl (this.1 a), fun a => a.elim this.2 And.right⟩
            · exact ⟨fun a => .inr ⟨h, a⟩, fun a => a.elim (fun a => by simp [h, hx] at a) And.right⟩
          obtain ⟨⟨k, d⟩, v⟩ := y
          obtain ⟨hw, rfl⟩ : k.whole = X ∧ d = b := hc
          have other : k ≠ .inComponent X c → ((A s).holds k d ↔ v = true) := fun hne => by
            refine holdsA.trans ⟨fun a => a.elim id fun a => ?_, .inl⟩
            exact absurd (congrArg (fun z => z.1.1) a.1) hne
          cases k with
          | constituent Y => obtain rfl : Y = X := hw; exact other (by simp)
          | member Y => obtain rfl : Y = X := hw; exact other (by simp)
          | reaches Y ℓ => obtain rfl : Y = X := hw; exact other (by simp)
          | inComponent Y i =>
            obtain rfl : Y = X := hw
            have ig : i ≠ g := notg _ _ rfl
            show (i ≠ c ∧ (C.comp i ∨ i = g ∧ C.comp c)) ↔ v = true
            by_cases hic : i = c
            · subst hic
              refine iff_of_false (fun a => a.1 rfl) fun hv => ?_
              subst hv
              rcases src with h | h
              · rcases mem_now.1 h with h | ⟨e, he, hy, hc'⟩
                · exact n₁ ⟨s, hst, h⟩
                · have ee := (carry_spec hy).2.2.2.2.1 Y i rfl
                  rcases hc' with ⟨_, h⟩ | ⟨hv, _⟩
                  · exact n₁ ⟨e.1, hst.trans h, by rw [← ee]; exact he⟩
                  · exact Bool.noConfusion hv
              · simp [hx] at h
            · refine Iff.trans ?_ (other (by simp [hic]))
              exact ⟨fun a => a.2.resolve_right fun a => ig a.1, fun a => ⟨hic, .inl a⟩⟩
    · rintro ⟨X', b', c₁, c₂, u₁, u₂, T, hne, ⟨t₁, h₁⟩, ⟨t₂, h₂⟩, f₁, f₂, hu₁, hu₂, hseen⟩
      replace h₁ : (t₁, ((Key.inComponent X' c₁, b'), true)) ∈ r := old h₁
      replace h₂ : (t₂, ((Key.inComponent X' c₂, b'), true)) ∈ r := old h₂
      replace hseen : Seen r X' b' T := seen _ _ _ hseen
      rcases List.mem_cons.1 f₁ with e₁ | g₁ <;> rcases List.mem_cons.1 f₂ with e₂ | g₂
      · simp only [hx, Prod.mk.injEq, Key.inComponent.injEq] at e₁ e₂
        exact hne (e₁.2.1.1.2.trans e₂.2.1.1.2.symm)
      · simp only [hx, Prod.mk.injEq, Key.inComponent.injEq] at e₁
        obtain ⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := e₁
        exact n₂ ⟨⟨t₁, h₁⟩, c₂, hne.symm, ⟨t₂, h₂⟩, u₂, T, g₂, hu₂, hu₁, hseen⟩
      · simp only [hx, Prod.mk.injEq, Key.inComponent.injEq] at e₂
        obtain ⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := e₂
        exact n₂ ⟨⟨t₂, h₂⟩, c₁, hne, ⟨t₁, h₁⟩, u₁, T, g₁, hu₁, hu₂, hseen⟩
      · exact ok.held ⟨X', b', c₁, c₂, u₁, u₂, T, hne, ⟨t₁, h₁⟩, ⟨t₂, h₂⟩, g₁, g₂, hu₁, hu₂, hseen⟩

theorem ruin {r : List (Finding τ)} {X b c₁ c₂ : ℕ} {u₁ u₂ t : τ} (hne : c₁ ≠ c₂) (h₁ : ReadIn r X c₁ b)
    (h₂ : ReadIn r X c₂ b) (f₁ : (u₁, ((Key.inComponent X c₁, b), false)) ∈ r)
    (f₂ : (u₂, ((Key.inComponent X c₂, b), false)) ∈ r) (l₁ : u₁ ≤ t) (l₂ : u₂ ≤ t) :
    Settles r t (.constituent X) b false := by
  intro D A hA hm
  refine iff_of_false (fun con => ?_) Bool.false_ne_true
  have h := survivor_comp hA hm h₂ h₁ hne f₁ l₁ con
  exact Bool.false_ne_true ((hm _ f₂).1 (hA.lost u₂ t l₂ (.inComponent X c₂) b trivial h))

theorem same_question {D : Set ℕ} {A : τ → Atoms} {r : List (Finding τ)} (hA : LossAccount D A) (hm : Meets A r)
    {X b c c' : ℕ} {u t : τ} (hc : ReadIn r X c b) (hc' : ReadIn r X c' b) (hne : c' ≠ c)
    (hf : (u, ((Key.inComponent X c', b), false)) ∈ r) (hu : u ≤ t) :
    (A t).inComponent X c b ↔ (A t).constituent X b :=
  ⟨shaped_con (hA.shaped t) (k := .inComponent X c) trivial rfl, survivor_comp hA hm hc hc' hne hf hu⟩

/-! ## 3. Examples -/

/-- One bearer in one divided whole, with the components `K t` at time `t`. -/
def comps (K : ℕ → Set ℕ) (t : ℕ) : Atoms := ofCells fun X b =>
  ⟨X = 0 ∧ b = 0 ∧ (K t).Nonempty, False, fun c => X = 0 ∧ b = 0 ∧ c ∈ K t, fun _ => X = 0 ∧ b = 0 ∧ (K t).Nonempty⟩

theorem shaped_comps (K : ℕ → Set ℕ) (t p q : ℕ) (h : K t ⊆ {p, q}) : Shaped {0} (comps K t) := by
  intro X b
  refine ⟨Iff.rfl, fun _ a => a, False.elim, fun hd => ⟨id, ?_⟩, fun hd c hc => hd hc.1, fun i j k hi hj hk => ?_⟩
  · have hd : X = 0 := hd
    exact ⟨fun ⟨a, b, c, hc⟩ => ⟨c, a, b, hc⟩, fun ⟨c, a, b, hc⟩ => ⟨a, b, c, hc⟩⟩
  · have a : i = p ∨ i = q := h hi.2.2
    have b : j = p ∨ j = q := h hj.2.2
    have c : k = p ∨ k = q := h hk.2.2
    omega

theorem loss_comps (K : ℕ → Set ℕ) (anti : ∀ s t, s ≤ t → K t ⊆ K s) (p q : ℕ) (h₀ : K 0 ⊆ {p, q}) :
    LossAccount {0} (comps K) := by
  refine ⟨fun t => shaped_comps _ _ p q ((anti 0 t (Nat.zero_le _)).trans h₀), fun s t hst k b _ ht => ?_⟩
  cases k with
  | constituent X => exact ⟨ht.1, ht.2.1, ht.2.2.mono (anti s t hst)⟩
  | member X => exact ht
  | inComponent X c => exact ⟨ht.1, ht.2.1, anti s t hst ht.2.2⟩
  | reaches X ℓ => exact ⟨ht.1, ht.2.1, ht.2.2.mono (anti s t hst)⟩

theorem loss_steps (K₀ K₁ : Set ℕ) (h : K₁ ⊆ K₀) (p q : ℕ) (h₀ : K₀ ⊆ {p, q}) :
    LossAccount {0} (comps fun t => if t = 0 then K₀ else K₁) := by
  refine loss_comps _ (fun s t hst => ?_) p q (by simpa using h₀)
  by_cases hs : s = 0
  · simp only [ite_eq_left hs]; split_ifs; exacts [subset_rfl, h]
  · simp only [ite_eq_right hs, ite_eq_right (show t ≠ 0 by omega)]; exact subset_rfl

def five : List (Finding ℕ) :=
  [(0, ((.inComponent 0 1, 0), true)), (0, ((.inComponent 0 2, 0), true)), (1, ((.inComponent 0 1, 0), false)),
    (1, ((.inComponent 0 2, 0), false)), (2, ((.constituent 0, 0), true))]

theorem five_needed : ¬ LossAccountable five ∧ ∀ i < 5, LossAccountable (five.eraseIdx i) := by
  constructor
  · rw [lossAccountable_iff]
    exact fun h => h.held ⟨0, 0, 1, 2, 1, 1, 2, by decide, ⟨0, by simp [five]⟩, ⟨0, by simp [five]⟩, by simp [five],
      by simp [five], by decide, by decide, (2, ((.constituent 0, 0), true)), by simp [five], rfl, .constituent 0, rfl,
      by simp [carry]⟩
  · have w : ∀ (r : List (Finding ℕ)) (K₀ K₁ : Set ℕ) (p q : ℕ), K₁ ⊆ K₀ → K₀ ⊆ {p, q} →
        Meets (comps fun t => if t = 0 then K₀ else K₁) r → LossAccountable r :=
      fun r K₀ K₁ p q a b c => ⟨_, _, loss_steps K₀ K₁ a p q b, c⟩
    intro i hi
    interval_cases i
    · exact w _ {2, 3} {3} 2 3 (by simp) subset_rfl (by
        simp [Meets, five, Says, comps, ofCells, Atoms.holds])
    · exact w _ {1, 3} {3} 1 3 (by simp) subset_rfl (by
        simp [Meets, five, Says, comps, ofCells, Atoms.holds])
    · exact w _ {1, 2} {1} 1 2 (by simp) subset_rfl (by
        simp [Meets, five, Says, comps, ofCells, Atoms.holds])
    · exact w _ {1, 2} {2} 1 2 (by simp) subset_rfl (by
        simp [Meets, five, Says, comps, ofCells, Atoms.holds])
    · exact w _ {1, 2} ∅ 1 2 (by simp) subset_rfl (by
        simp [Meets, five, Says, comps, ofCells, Atoms.holds])

theorem five_with_repair : Accountable (fun _ _ => False) five := by
  refine ⟨{0}, comps (fun t => if t = 0 then {1, 2} else if t = 2 then {1} else ∅),
    ⟨fun t => shaped_comps _ t 1 2 ?_, fun _ _ _ _ f => f.elim⟩, ?_⟩
  · split_ifs <;> simp
  · simp [Meets, five, Says, comps, ofCells, Atoms.holds]

theorem five_without_two : ∃ A : ℕ → Atoms, (∀ t i, i ≠ 6 → laws (A t) i) ∧
    (∀ s t, s ≤ t → ∀ k b, (A t).holds k b → (A s).holds k b) ∧ Meets A five := by
  refine ⟨comps (fun t => if t = 0 then {1, 2, 3} else {3}), fun t i hi => ?_, fun s t hst k b ht => ?_, ?_⟩
  · fin_cases i
    · exact fun _ _ => Iff.rfl
    · exact fun _ _ _ h => h
    · exact fun _ _ h => h.elim
    · exact fun _ _ _ _ _ h => h
    · exact fun X c b h => ⟨h.1, h.2.1, c, h.2.2⟩
    · exact fun X c b b' _ ⟨h1, h2, c', h3⟩ => ⟨c', h1, h2, h3⟩
    · exact absurd rfl hi
  · have anti : (if t = 0 then ({1, 2, 3} : Set ℕ) else {3}) ⊆ (if s = 0 then {1, 2, 3} else {3}) := by
      by_cases hs : s = 0
      · rw [ite_eq_left hs]; split_ifs <;> simp
      · rw [ite_eq_right hs, ite_eq_right (show t ≠ 0 by omega)]
    cases k with
    | constituent X => exact ⟨ht.1, ht.2.1, ht.2.2.mono anti⟩
    | member X => exact ht
    | inComponent X c => exact ⟨ht.1, ht.2.1, anti ht.2.2⟩
    | reaches X ℓ => exact ⟨ht.1, ht.2.1, ht.2.2.mono anti⟩
  · simp [Meets, five, Says, comps, ofCells, Atoms.holds]

def lostOne : List (Finding ℕ) :=
  [(0, ((.inComponent 0 1, 0), true)), (0, ((.inComponent 0 2, 0), true)), (1, ((.inComponent 0 1, 0), false))]

def otherQuestion : Tree (ℕ × Key × ℕ) Bool Bool := .ask (1, .constituent 0, 0) .done

theorem decided_without_asking :
    ¬ Settles lostOne 1 (.inComponent 0 2) 0 false ∧ ¬ Settles lostOne 1 (.inComponent 0 2) 0 true ∧
    (∀ (D : Set ℕ) (A : ℕ → Atoms), LossAccount D A → Meets A lostOne →
      otherQuestion.run answer A = answer A (1, .inComponent 0 2, 0)) ∧
    ∀ A : ℕ → Atoms, ∀ q ∈ otherQuestion.path answer A, ¬ Same (fun _ _ => False) (1, .inComponent 0 2, 0) q := by
  have w : ∀ K₁ : Set ℕ, K₁ ⊆ {2} → LossAccount {0} (comps fun t => if t = 0 then {1, 2} else K₁) := fun K₁ h =>
    loss_steps _ _ (h.trans (by simp)) 1 2 subset_rfl
  refine ⟨fun h => ?_, fun h => ?_, fun D A hA hm => ?_, fun A q hq => ?_⟩
  · have := (h _ _ (w {2} subset_rfl) (by simp [Meets, lostOne, Says, comps, ofCells, Atoms.holds])).1
      (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ 2 ∈ ({2} : Set ℕ) by simp)
    exact Bool.false_ne_true this
  · have := (h _ _ (w ∅ (by simp)) (by simp [Meets, lostOne, Says, comps, ofCells, Atoms.holds])).2 rfl
    exact this.2.2
  · have e := same_question (b := 0) (X := 0) (c := 2) (c' := 1) (u := 1) (t := 1) hA hm
      ⟨0, by simp [lostOne]⟩ ⟨0, by simp [lostOne]⟩ (by decide) (by simp [lostOne]) le_rfl
    show answer A (1, .constituent 0, 0) = answer A (1, .inComponent 0 2, 0)
    exact (answer_eq_iff _ _ _ _).2 e.symm
  · have : q = (1, .constituent 0, 0) := by simpa [otherQuestion, Tree.path] using hq
    subst this
    rintro ⟨_, h, _⟩
    rcases h with h | ⟨X, h | h, _⟩ <;> cases h

end Cascade.Organization.Supplier.LosingConstitution
