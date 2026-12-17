import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Substitution
import Cascade.Bracket

/-!
# B1-A03 critic-1 — checks on the lead's C1, C3, C4

Research Lean, not adopted.  Cascade 1.0.1.
-/

namespace B1A03C1
open Cascade.Answer Cascade.Family Cascade.Observation Cascade.Sufficiency

/-! ## C1. §9.6 replaceability is *pointwise* fibre constancy on the saturated domain -/

/-- With the full grammar and `Γ` determined, replaceability is pointwise resolving of `q` by `v`
on the members of `Rest` whose view is realized in `Γ`.  No family level is needed. -/
theorem replaceable_univ_iff_resolves_sat {M V A : Type} {Γ Rest : Set M} {v : M → V} {q : M → A}
    {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Cascade.Substitution.Replaceable Set.univ Γ Rest v q ↔
      Resolves (Rest ∩ v ⁻¹' (v '' Γ)) v q := by
  rw [Cascade.Substitution.replaceable_univ_iff hΓ hd]
  constructor
  · rintro h s ⟨hs, t, ht, et⟩ s' ⟨hs', t', ht', et'⟩ _
    rw [h s hs ⟨t, ht, et⟩, h s' hs' ⟨t', ht', et'⟩]
  · intro h s hs ⟨t, ht, et⟩
    rw [h s ⟨hs, t, ht, et⟩ t ⟨hΓ ht, t, ht, rfl⟩ et.symm]
    exact hd.2 t ht

def v4 : Fin 4 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
def q4 : Fin 4 → Bool
  | 0 => false | 1 => true | 2 => false | 3 => true

/-- Without determinedness, constancy of the field on the one family-fibre through `Γ` is strictly
weaker than pointwise resolving on the saturated domain: every `Γ'` with the full view image has
field `{false, true}`, but `q4` separates the two members of the fibre of `0`. -/
theorem family_fibre_const_not_pointwise :
    (∀ Γ' : Set (Fin 4), v4 '' Γ' = v4 '' Set.univ → Field Γ' q4 = Field Set.univ q4) ∧
      ¬ Resolves (Set.univ ∩ v4 ⁻¹' (v4 '' Set.univ)) v4 q4 := by
  constructor
  · intro Γ' h
    have h2 : (2 : Fin 4) ∈ Γ' := by
      have : (1 : Fin 3) ∈ v4 '' Γ' := h ▸ ⟨2, trivial, rfl⟩
      obtain ⟨m, hm, e⟩ := this
      fin_cases m <;> simp_all [v4]
    have h3 : (3 : Fin 4) ∈ Γ' := by
      have : (2 : Fin 3) ∈ v4 '' Γ' := h ▸ ⟨3, trivial, rfl⟩
      obtain ⟨m, hm, e⟩ := this
      fin_cases m <;> simp_all [v4]
    ext b
    constructor
    · rintro ⟨m, -, rfl⟩; exact ⟨m, trivial, rfl⟩
    · rintro -
      cases b
      · exact ⟨2, h2, rfl⟩
      · exact ⟨3, h3, rfl⟩
  · intro h
    have := h 0 ⟨trivial, 0, trivial, rfl⟩ 1 ⟨trivial, 1, trivial, rfl⟩ rfl
    simp [q4] at this

/-! ## C3. Without `SuffOn` the updated fields need not form an interval -/

/-- Two situations with one view, both passing the evidence, with different answers: the possible
updated fields given the retained image are `{false}`, `{true}` and `{false, true}` — no least
element, so not an interval `Icc L U` for any `L`, `U`. -/
theorem updated_fields_not_interval :
    ∃ (D : Set Bool) (α : Bool → Unit) (e : Bool → Prop) (q : Bool → Bool) (S : Set Unit),
      S ⊆ α '' D ∧
      ∀ L U : Set Bool,
        {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F} ≠ Set.Icc L U := by
  refine ⟨Set.univ, fun _ => (), fun _ => True, id, Set.univ, fun u _ => ⟨true, trivial, rfl⟩, ?_⟩
  intro L U hEq
  have mem : ∀ b : Bool, ({b} : Set Bool) ∈
      {F | ∃ Γ ⊆ (Set.univ : Set Bool), (fun _ => ()) '' Γ = (Set.univ : Set Unit) ∧
        Field (restrict Γ (fun _ => True)) id = F} := by
    intro b
    refine ⟨{b}, Set.subset_univ _, ?_, ?_⟩
    · ext u; simp
    · ext c; constructor
      · rintro ⟨m, ⟨hm, -⟩, rfl⟩; exact hm
      · intro hc; exact ⟨b, ⟨rfl, trivial⟩, hc.symm ▸ rfl⟩
  rw [hEq] at mem
  have h0 := (mem false).1
  have h1 := (mem true).1
  have hL : L = ∅ := by
    ext c; constructor
    · intro hc
      have a := h0 hc; have b := h1 hc
      simp at a b; rw [a] at b; exact Bool.noConfusion b
    · intro hc; exact hc.elim
  have hempty : (∅ : Set Bool) ∈ Set.Icc L U := ⟨hL ▸ le_rfl, Set.empty_subset _⟩
  rw [← hEq] at hempty
  obtain ⟨Γ, -, himg, hF⟩ := hempty
  have : () ∈ (fun _ => ()) '' Γ := himg ▸ trivial
  obtain ⟨m, hm, -⟩ := this
  have : m ∈ Field (restrict Γ (fun _ => True)) id := ⟨m, ⟨hm, trivial⟩, rfl⟩
  rw [hF] at this
  exact this

/-- **The general set without `SuffOn`.**  For `S ⊆ α '' D`, a set of answers is the updated field of
some `Γ ⊆ D` with retained image `S` iff it lies in the answers of the passing situations over `S`
and meets the answers of every fibre over the lower bound (a hitting condition, not an interval). -/
theorem updated_fields_general {M V A : Type} {D : Set M} {α : M → V} {e : M → Prop} {q : M → A}
    {S : Set V} (hS : S ⊆ α '' D) (F : Set A) :
    (∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F) ↔
      F ⊆ q '' {m | m ∈ D ∧ α m ∈ S ∧ e m} ∧
      ∀ w ∈ lowerS D α e S, ∃ m ∈ D, α m = w ∧ q m ∈ F := by
  classical
  constructor
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, ⟨hm, he⟩, rfl⟩; exact ⟨m, ⟨hΓ hm, ⟨m, hm, rfl⟩, he⟩, rfl⟩
    · rintro w ⟨⟨m, hm, rfl⟩, hall⟩
      exact ⟨m, hΓ hm, rfl, m, ⟨hm, hall m (hΓ hm) rfl⟩, rfl⟩
  · rintro ⟨hF, hhit⟩
    refine ⟨{m | m ∈ D ∧ α m ∈ S ∧ ((e m ∧ q m ∈ F) ∨ ¬ e m)}, fun m hm => hm.1, ?_, ?_⟩
    · ext w; constructor
      · rintro ⟨m, ⟨-, hw, -⟩, rfl⟩; exact hw
      · intro hw
        by_cases hlow : w ∈ lowerS D α e S
        · obtain ⟨m, hm, rfl, hq⟩ := hhit w hlow
          exact ⟨m, ⟨hm, hw, Or.inl ⟨hlow.2 m hm rfl, hq⟩⟩, rfl⟩
        · have : ∃ m ∈ D, α m = w ∧ ¬ e m := by
            by_contra hno
            exact hlow ⟨hw, fun m hm hα => Classical.byContradiction fun hne => hno ⟨m, hm, hα, hne⟩⟩
          obtain ⟨m, hm, rfl, hne⟩ := this
          exact ⟨m, ⟨hm, hw, Or.inr hne⟩, rfl⟩
    · ext b; constructor
      · rintro ⟨m, ⟨⟨-, -, ⟨-, hq⟩ | hne⟩, he⟩, rfl⟩
        · exact hq
        · exact absurd he hne
      · intro hb
        obtain ⟨m, ⟨hm, hw, he⟩, rfl⟩ := hF hb
        exact ⟨m, ⟨⟨hm, hw, Or.inl ⟨he, hb⟩⟩, he⟩, rfl⟩

/-! ## C4. The class-relative converse -/
section Bracket
open Cascade.Bracket
variable {M : Type*}

def spec (Q : Set (M → Prop)) (x y : M) : Prop := ∀ q ∈ Q, q x → q y

/-- For any class, `Tops (spec Q)` gives exactness for every member of the class. -/
theorem exact_of_tops_spec {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (h : Tops (spec Q) Γ t) : ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t :=
  fun q hq => ⟨fun ⟨m, hm, hqm⟩ => h.1 m hm q hq hqm,
    fun hqt => let ⟨m, hm, htm⟩ := h.2; ⟨m, hm, htm q hq hqt⟩⟩

/-- The upper half of `Tops (spec Q)` is free: exactness alone gives it. -/
theorem below_of_exact {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (h : ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) : ∀ m ∈ Γ, spec Q m t :=
  fun m hm q hq hqm => (h q hq).1 ⟨m, hm, hqm⟩

/-- **The class-relative converse holds when the principal up-set of `t` in the class's
specialization relation is itself in the class** (e.g. `Q` closed under arbitrary meets). -/
theorem tops_spec_iff_of_principal {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (hP : spec Q t ∈ Q) :
    (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ↔ Tops (spec Q) Γ t := by
  refine ⟨fun h => ⟨below_of_exact h, ?_⟩, exact_of_tops_spec⟩
  exact (h _ hP).2 (fun _ _ hx => hx)

/-- **Finite variant**: for a finite family, closure of `Q` under binary meets and the true question
suffices. -/
theorem tops_spec_iff_of_finite {Q : Set (M → Prop)} {Γ : Set M} {t : M} (hΓ : Γ.Finite)
    (htrue : (fun _ => True) ∈ Q) (hmeet : ∀ p ∈ Q, ∀ r ∈ Q, (fun x => p x ∧ r x) ∈ Q) :
    (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ↔ Tops (spec Q) Γ t := by
  refine ⟨fun h => ⟨below_of_exact h, ?_⟩, exact_of_tops_spec⟩
  by_contra hno
  push Not at hno
  have key : ∀ s : Set M, s.Finite → s ⊆ Γ →
      ∃ p ∈ Q, p t ∧ ∀ m ∈ s, ¬ p m := by
    intro s hs
    refine Set.Finite.induction_on _ hs (fun _ => ⟨_, htrue, trivial, fun _ h => h.elim⟩) ?_
    intro a s _ _ ih hsub
    obtain ⟨p, hp, hpt, hps⟩ := ih (fun x hx => hsub (Set.mem_insert_of_mem _ hx))
    have := hno a (hsub (Set.mem_insert _ _))
    simp only [spec, not_forall] at this
    obtain ⟨r, hr, hrt, hra⟩ := this
    refine ⟨fun x => p x ∧ r x, hmeet p hp r hr, ⟨hpt, hrt⟩, ?_⟩
    rintro m (rfl | hm) ⟨hpm, hrm⟩
    · exact hra hrm
    · exact hps m hm hpm
  obtain ⟨p, hp, hpt, hpΓ⟩ := key Γ hΓ subset_rfl
  obtain ⟨m, hm, hpm⟩ := (h p hp).2 hpt
  exact hpΓ m hm hpm

end Bracket
end B1A03C1
