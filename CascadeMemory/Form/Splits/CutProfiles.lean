import CascadeMemory.Form.Splits.GateProfiles

/-!
# When a cut has a gate, and which completions give it

A part whose states have three different response profiles must tell more than one bit, so no binary
operation combines a condition on it with the rest (`not_one_bit`).  Two profiles always stand in a
gate relation when the other side has at most two states (`gate_of_card_le_two`).  With three states they need not
(`three_states_no_gate`), and the selector `if u then a else b` has no gate across `{u} | {a, b}` (`sel_no_gate`).
A verdict given on admitted pairs only has a gate iff some completion of it does (`relative_gate_iff`), and it can
have one though every state of a part has its own marked profile (`relative_gate_of_many_reports`).

"At least two of three" (`twoOfThree_not_one_bit`) and a level computed from two readings, for positive `k` and `c`,
(`withinLimit_not_one_bit`) pass more than one bit.  In the flags "at least one" and "both" of the first two bits,
"at least two of three" fixes a combining rule except at the message that does not occur (`twoOfThree_flags_iff`); the
conjunction, the majority, the disjunction and the selector are the four rules (`flag_completions`).
`overlap_injective` gives an AND/OR expression with a different profile for every state of a side.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.GateProfiles

variable {U V : Type*}

theorem not_one_bit {Q : U → V → Bool} {u₁ u₂ u₃ : U} (h₁₂ : Q u₁ ≠ Q u₂) (h₁₃ : Q u₁ ≠ Q u₃)
    (h₂₃ : Q u₂ ≠ Q u₃) : ¬ ∃ f : U → Bool, ∃ φ : Bool → V → Bool, ∀ u v, Q u v = φ (f u) v := by
  rw [one_bit_iff]
  rintro ⟨g₀, g₁, h⟩
  rcases h u₁ with h₁ | h₁ <;> rcases h u₂ with h₂ | h₂ <;> rcases h u₃ with h₃ | h₃ <;> simp_all

theorem gate_of_card_le_two [Fintype V] (hV : Fintype.card V ≤ 2) (Q : U → V → Bool)
    (h : ∃ f : U → Bool, ∃ φ : Bool → V → Bool, ∀ u v, Q u v = φ (f u) v) :
    ∃ op ∈ [and, or, xor], ∃ (f : U → Bool) (g : V → Bool), ∀ u v, Q u v = op (f u) (g v) := by
  suffices (∃ g, ∀ u, Q u = (fun _ => false) ∨ Q u = g) ∨ (∃ g, ∀ u, Q u = (fun _ => true) ∨ Q u = g) ∨
      ∃ g, ∀ u, Q u = g ∨ Q u = fun v => !g v by
    rw [← and_split_iff, ← or_split_iff, ← xor_split_iff] at this
    simpa using this
  obtain ⟨g₀, g₁, h⟩ := (one_bit_iff Q).1 h
  have key : ∀ (n : ℕ) (_ : n ≤ 2) (a b : Fin n → Bool), a = (fun _ => false) ∨ b = (fun _ => false) ∨
      a = (fun _ => true) ∨ b = (fun _ => true) ∨ a = b ∨ b = fun v => !a v := by
    intro n hn; interval_cases n <;> decide
  let e := Fintype.equivFin V
  have lift {a b : V → Bool} (h : a ∘ e.symm = b ∘ e.symm) : a = b := e.symm.surjective.injective_comp_right h
  rcases key _ hV (g₀ ∘ e.symm) (g₁ ∘ e.symm) with k | k | k | k | k | k
  · exact .inl ⟨g₁, lift (b := fun _ => false) k ▸ h⟩
  · exact .inl ⟨g₀, fun u => lift (b := fun _ => false) k ▸ (h u).symm⟩
  · exact .inr (.inl ⟨g₁, lift (b := fun _ => true) k ▸ h⟩)
  · exact .inr (.inl ⟨g₀, fun u => lift (b := fun _ => true) k ▸ (h u).symm⟩)
  · exact .inr (.inr ⟨g₀, fun u => .inl ((h u).elim id fun h => h.trans (lift k).symm)⟩)
  · exact .inr (.inr ⟨g₀, lift (b := fun v => !g₀ v) k ▸ h⟩)

theorem three_states_no_gate : let Q : Bool → Fin 3 → Bool := fun u v => v = if u then 1 else 2
    ∀ op ∈ [and, or, xor], ¬ ∃ (f : Bool → Bool) (g : Fin 3 → Bool), ∀ u v, Q u v = op (f u) (g v) := by
  decide

/-- The selector across the cut `{u} | {a, b}`: `a` if `u`, else `b`. -/
def sel (u : Bool) (p : Bool × Bool) : Bool := if u then p.1 else p.2

theorem sel_no_gate : ∀ op ∈ [and, or, xor], ¬ ∃ (f : Bool → Bool) (g : Bool × Bool → Bool), ∀ u p,
    sel u p = op (f u) (g p) := fun op hop ⟨f, g, h⟩ => three_states_no_gate op hop
  ⟨f, fun v => g (decide (v = 1), decide (v = 2)), fun u v => (by cases u <;> rfl : _ = sel u _).trans (h _ _)⟩

theorem relative_gate_iff (op : Bool → Bool → Bool) (Γ : Set (U × V)) (Q : U × V → Bool) :
    (∃ (f : U → Bool) (g : V → Bool), ∀ x ∈ Γ, Q x = op (f x.1) (g x.2)) ↔
      ∃ Q' : U → V → Bool, (∀ x ∈ Γ, Q x = Q' x.1 x.2) ∧
        ∃ (f : U → Bool) (g : V → Bool), ∀ u v, Q' u v = op (f u) (g v) :=
  ⟨fun ⟨f, g, h⟩ => ⟨fun u v => op (f u) (g v), h, f, g, fun _ _ => rfl⟩,
    fun ⟨_, h, f, g, h'⟩ => ⟨f, g, fun x hx => (h x hx).trans (h' _ _)⟩⟩

theorem relative_gate_of_many_reports :
    (Function.Injective fun u v : Fin 3 => if u = v then some (decide (u = 0)) else none) ∧
      ∃ f g : Fin 3 → Bool, ∀ u v, u = v → decide (u = 0) = (f u && g v) :=
  ⟨by decide, (decide <| · = 0), fun _ => true, by decide⟩

/-! ### At least two of three -/

/-- At least two of three bits hold, seen across `{x, y} | {z}`. -/
def twoOfThree (p : Bool × Bool) (z : Bool) : Bool := decide (2 ≤ p.1.toNat + p.2.toNat + z.toNat)

theorem twoOfThree_profile : ∀ p, twoOfThree p =
    if p.1.toNat + p.2.toNat = 0 then fun _ => false
    else if p.1.toNat + p.2.toNat = 1 then id else fun _ => true := by decide

theorem twoOfThree_message_iff {M : Type*} (m : Bool × Bool → M) :
    (∃ φ : M → Bool → Bool, ∀ p z, twoOfThree p z = φ (m p) z) ↔
      ∀ p p', m p = m p' → p.1.toNat + p.2.toNat = p'.1.toNat + p'.2.toNat := by
  have key : ∀ p p', twoOfThree p = twoOfThree p' ↔
    p.1.toNat + p.2.toNat = p'.1.toNat + p'.2.toNat := by decide
  simp only [← key]
  exact ⟨fun ⟨φ, h⟩ p p' e => funext fun z => by rw [h, h, e],
    fun h => ⟨Function.extend m twoOfThree fun _ _ => false, fun p z => by
      rw [Function.FactorsThrough.extend_apply (fun p p' e => h p p' e)]⟩⟩

theorem twoOfThree_not_one_bit :
    ¬ ∃ f : Bool × Bool → Bool, ∃ φ : Bool → Bool → Bool, ∀ p z, twoOfThree p z = φ (f p) z :=
  not_one_bit (u₁ := (false, false)) (u₂ := (true, false)) (u₃ := (true, true))
    (by decide) (by decide) (by decide)

theorem twoOfThree_flags_iff (φ : Bool → Bool → Bool → Bool) :
    (∀ p z, twoOfThree p z = φ (p.1 || p.2) (p.1 && p.2) z) ↔
      ∀ l h, (h = true → l = true) → ∀ z, φ l h z = (l && (h || z)) := by
  constructor
  · intro h l h' hl z
    have := h (l, h') z
    cases l <;> cases h' <;> cases z <;> simp_all [twoOfThree]
  · rintro h ⟨x, y⟩ z
    rw [h _ _ (by cases x <;> simp)]
    revert x y z
    decide

theorem flag_completions : ∀ z : Bool,
    (∀ l h, (h = true → l = true) → ∀ r ∈ [(l && h) || (l && z) || (h && z), h || (l && z), sel z (l, h)],
      r = (l && (h || z))) ∧
    (false && (true || z)) = false ∧ ((false && true) || (false && z) || (true && z)) = z ∧
    (true || (false && z)) = true ∧ sel z (false, true) = !z := by decide

/-! ### Two families with many profiles -/

theorem overlap_injective {ι : Type*} [Fintype ι] :
    Function.Injective fun x y : ι → Bool => decide (∃ i, x i = true ∧ y i = true) := by
  classical
  intro x x' h
  funext i
  exact Bool.eq_iff_iff.2 (by simpa using congrFun h fun j => decide (j = i))

/-- The level `a * k / (k - o)`, a reading `a` corrected by a second reading `o < k`, is at most `c`. -/
def withinLimit (k c : ℝ) (a : Set.Icc 0 c) (o : Set.Ico 0 k) : Prop := a.1 * k / (k - o.1) ≤ c

theorem withinLimit_injective {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Function.Injective (withinLimit k c) := by
  have key (a b : Set.Icc 0 c) (hab : a.1 < b.1) : withinLimit k c a ≠ withinLimit k c b := fun h => by
    have ha := a.2.1
    have hb := b.2.2
    set t := (a.1 + b.1) / 2 with ht
    have h0 : 0 < t := by linarith
    have hm : k - k * t / c ∈ Set.Ico 0 k := by
      have : 0 < k * t / c := by positivity
      refine ⟨sub_nonneg.2 ((div_le_iff₀ hc).2 ?_), by linarith⟩
      exact mul_le_mul_of_nonneg_left (by linarith) hk.le
    have e (x : ℝ) : x * k / (k - (k - k * t / c)) ≤ c ↔ x ≤ t := by
      rw [sub_sub_cancel, div_le_iff₀ (by positivity), mul_div_cancel₀ _ hc.ne', mul_comm k,
        mul_le_mul_iff_left₀ hk]
    have := ((e a).symm.trans (iff_of_eq (congrFun h ⟨_, hm⟩))).trans (e b)
    linarith [this.1 (by linarith)]
  intro a b h
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  exacts [(key a b hab h).elim, Subtype.ext hab, (key b a hab h.symm).elim]

open Classical in
theorem withinLimit_not_one_bit {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ¬ ∃ f : Set.Icc 0 c → Bool, ∃ φ : Bool → Set.Ico 0 k → Bool,
      ∀ a o, decide (withinLimit k c a o) = φ (f a) o := by
  have inj {a b : Set.Icc 0 c} (h : a.1 ≠ b.1) :
      (fun o => decide (withinLimit k c a o)) ≠ fun o => decide (withinLimit k c b o) := fun e =>
    h (congrArg Subtype.val (withinLimit_injective hk hc
      (funext fun o => propext (decide_eq_decide.1 (congrFun e o)))))
  exact not_one_bit (u₁ := ⟨0, le_rfl, hc.le⟩) (u₂ := ⟨c / 2, by linarith, by linarith⟩)
    (u₃ := ⟨c, hc.le, le_rfl⟩) (inj (by simp; linarith)) (inj hc.ne)
    (inj (by simp; linarith))

end Cascade.Form.Splits.GateProfiles
