import CascadeMemory.Assembly.Ports.MonotoneRelations

/-!
# Loads of constant power

A load of constant power draws a positive flow `i` at the value `v` with `v * i = P`.  For `P > 0` this law is not
nondecreasing (`constantPower_not_nondecreasing`).  A supply `v = E - R * i` with `R > 0` meets it in no state when
`E ≤ 0` or `E ^ 2 < 4 * R * P`, and otherwise in the two states given by the roots of a quadratic equation, which
coincide when `E ^ 2 = 4 * R * P` (`constantPower_states`, `constantPower_states_nonempty_iff`).

A supply that gives the value `f i` at the flow `i` admits the demand `P` if it has an operating state with a load of
constant power `P` (`Admits`).  A nonincreasing supply, continuous or not, admits `P > 0` iff it delivers at least `P`
at some positive flow (`admits_iff_exists_le`), and then it admits every smaller positive demand (`Admits.of_le`).  Two
supplies `v = E - R * i` with `E, R > 0` admit the same positive demands iff they agree in `E ^ 2 / R`, four times the
greatest power (`affine_same_demands_iff`).

With such a load connected, a further member that is nondecreasing and admits value and flow zero can raise the value
(`connected_value_raised`): in `connected_value_le` the members connected before must be nondecreasing.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

/-- Positive flows `i` at the value `v` with `v * i = P`. -/
def constantPower (P : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 * p.2 = P}

/-- The supply `v = f i` has an operating state with a load of constant power `P`. -/
def Admits (f : ℝ → ℝ) (P : ℝ) : Prop := ({p | p.1 = f p.2} ∩ constantPower P).Nonempty

variable {E R P : ℝ}

theorem constantPower_not_nondecreasing (hP : 0 < P) : ¬ Nondecreasing (constantPower P) := fun h => by
  have := h (P / 2, 2) ⟨two_pos, by simp⟩ (P, 1) ⟨one_pos, by simp⟩ (by simpa using hP)
  norm_num at this

theorem constantPower_states_nonempty_iff (hR : 0 < R) (hP : 0 < P) :
    ({p | p.1 = E - R * p.2} ∩ constantPower P).Nonempty ↔ 0 < E ∧ 4 * R * P ≤ E ^ 2 := by
  constructor
  · rintro ⟨⟨v, i⟩, hv, hi, h⟩
    simp only [Set.mem_setOf_eq] at hv hi h
    subst hv
    have hv : 0 < E - R * i := pos_of_mul_pos_left (h ▸ hP) hi.le
    exact ⟨by linarith [mul_pos hR hi], by nlinarith [sq_nonneg (E - 2 * R * i)]⟩
  · rintro ⟨hE, h⟩
    have hs := Real.sq_sqrt (sub_nonneg.2 h)
    refine ⟨((E - √(E ^ 2 - 4 * R * P)) / 2, (E + √(E ^ 2 - 4 * R * P)) / (2 * R)), ?_, by positivity, ?_⟩
    · simp only [Set.mem_setOf_eq]
      field_simp
      ring
    · field_simp
      linear_combination -hs

theorem constantPower_states (hR : 0 < R) (hP : 0 < P) (hE : 0 < E) (h : 4 * R * P ≤ E ^ 2) :
    let s := √(E ^ 2 - 4 * R * P)
    {p | p.1 = E - R * p.2} ∩ constantPower P =
      {((E - s) / 2, (E + s) / (2 * R)), ((E + s) / 2, (E - s) / (2 * R))} := by
  intro s
  have hs : s ^ 2 = E ^ 2 - 4 * R * P := Real.sq_sqrt (sub_nonneg.2 h)
  have hsE : s < E := lt_of_pow_lt_pow_left₀ 2 hE.le (by nlinarith [mul_pos hR hP])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  ext ⟨v, i⟩
  simp only [constantPower, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, -, h⟩
    have : (2 * R * i - E - s) * (2 * R * i - E + s) = 0 := by linear_combination -4 * R * h - hs
    rcases mul_eq_zero.1 this with h | h
    · exact .inl ⟨by linear_combination -h / 2, by field_simp; linear_combination h⟩
    · exact .inr ⟨by linear_combination -h / 2, by field_simp; linear_combination h⟩
  · have hm : 0 < E - s := sub_pos.2 hsE
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by field_simp; ring, by positivity, ?_⟩ <;> field_simp <;>
      linear_combination -hs

section Admits

variable {f : ℝ → ℝ} {i : ℝ}

theorem admits_iff : Admits f P ↔ ∃ i, 0 < i ∧ f i * i = P :=
  ⟨fun ⟨⟨_, i⟩, hv, hi, h⟩ => ⟨i, hi, by rw [← h]; exact congrArg (· * i) (Eq.symm hv)⟩,
    fun ⟨i, hi, h⟩ => ⟨(f i, i), rfl, hi, h⟩⟩

theorem admits_of_le (hf : Antitone f) (hP : 0 < P) (hi : 0 < i) (h : P ≤ f i * i) : Admits f P := by
  -- the least flow from which `P` is delivered
  let A : Set ℝ := {x | 0 < x ∧ P ≤ f x * x}
  have hiA : i ∈ A := ⟨hi, h⟩
  have hfi : 0 < f i := pos_of_mul_pos_left (hP.trans_le h) hi.le
  have h0 : 0 < f 0 := hfi.trans_le (hf hi.le)
  have hlb : ∀ x ∈ A, P / f 0 ≤ x := fun x hx => by
    rw [div_le_iff₀ h0]
    nlinarith [hx.2, mul_le_mul_of_nonneg_right (hf hx.1.le) hx.1.le]
  have hsA : ∀ x ∈ A, sInf A ≤ x := fun x hx => csInf_le ⟨_, hlb⟩ hx
  have hs : 0 < sInf A := (div_pos hP h0).trans_le (le_csInf ⟨i, hiA⟩ hlb)
  have hfs : 0 < f (sInf A) := hfi.trans_le (hf (hsA i hiA))
  have h1 : P / f (sInf A) ≤ sInf A := le_csInf ⟨i, hiA⟩ fun x hx => by
    rw [div_le_iff₀ hfs]
    nlinarith [hx.2, mul_le_mul_of_nonneg_right (hf (hsA x hx)) hx.1.le]
  refine admits_iff.2 ⟨sInf A, hs, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    have hx : P / f (sInf A) < sInf A := (div_lt_iff₀ hfs).2 (by linarith [mul_comm (f (sInf A)) (sInf A)])
    have hpos := div_pos hP hfs
    refine hx.not_ge (hsA _ ⟨hpos, ?_⟩)
    calc P = f (sInf A) * (P / f (sInf A)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf hx.le) hpos.le
  · linarith [(div_le_iff₀ hfs).1 h1, mul_comm (f (sInf A)) (sInf A)]

theorem admits_iff_exists_le (hf : Antitone f) (hP : 0 < P) : Admits f P ↔ ∃ i, 0 < i ∧ P ≤ f i * i :=
  ⟨fun h => (admits_iff.1 h).imp fun _ h => ⟨h.1, h.2.ge⟩, fun ⟨_, hi, h⟩ => admits_of_le hf hP hi h⟩

theorem Admits.of_le {P' : ℝ} (h : Admits f P) (hf : Antitone f) (hP' : 0 < P') (hle : P' ≤ P) : Admits f P' := by
  obtain ⟨i, hi, he⟩ := admits_iff.1 h
  exact admits_of_le hf hP' hi (hle.trans he.ge)

theorem affine_admits_iff (hR : 0 < R) (hP : 0 < P) (hE : 0 < E) :
    Admits (fun i => E - R * i) P ↔ 4 * R * P ≤ E ^ 2 :=
  (constantPower_states_nonempty_iff hR hP).trans (and_iff_right hE)

theorem affine_same_demands_iff {E' R' : ℝ} (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') :
    (∀ P, 0 < P → (Admits (fun i => E - R * i) P ↔ Admits (fun i => E' - R' * i) P)) ↔
      E ^ 2 / R = E' ^ 2 / R' := by
  have key {E R : ℝ} (hE : 0 < E) (hR : 0 < R) (P : ℝ) (hP : 0 < P) :
      Admits (fun i => E - R * i) P ↔ 4 * P ≤ E ^ 2 / R := by
    rw [affine_admits_iff hR hP hE, le_div_iff₀ hR, mul_right_comm]
  constructor
  · intro h
    have h1 : 0 < E ^ 2 / R / 4 := by positivity
    have h2 : 0 < E' ^ 2 / R' / 4 := by positivity
    have a1 := (key hE' hR' _ h1).1 ((h _ h1).1 ((key hE hR _ h1).2 (by linarith)))
    have a2 := (key hE hR _ h2).1 ((h _ h2).2 ((key hE' hR' _ h2).2 (by linarith)))
    linarith
  · intro h P hP
    rw [key hE hR P hP, key hE' hR' P hP, h]

end Admits

theorem connected_value_raised :
    let W : Set (ℝ × ℝ) := {p | p.1 = 8 - p.2}
    let S : Bool → Set (ℝ × ℝ) := fun b => if b then constantPower 12 ∪ {(0, 0)} else {p | p.2 = p.1 / 3}
    Nonincreasing W ∧ W.InjOn Prod.snd ∧ Nondecreasing (S false) ∧ (∀ k, (0, 0) ∈ S k) ∧
      (2, fun b => if b then 6 else 0) ∈ Junction W (connected S {true}) ∧
      (3, fun b => if b then 4 else 1) ∈ Junction W (connected S Set.univ) := by
  refine ⟨fun p hp q hq h => ?_, fun p hp q hq h => ?_, fun p hp q hq h => ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq] at hp hq
    linarith
  · exact Prod.ext (by rw [show p.1 = _ from hp, show q.1 = _ from hq, h]) h
  · simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq] at hp hq
    linarith
  · simp
  · norm_num
  · simp [connected, constantPower]; norm_num
  · norm_num
  · simp [connected, constantPower]; norm_num

end Cascade.Assembly.Ports
