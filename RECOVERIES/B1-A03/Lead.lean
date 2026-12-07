import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Substitution
import Cascade.Assembly
import Cascade.Relational
import Cascade.Approximation
import Cascade.Bracket

/-!
# B1-A03 (lead) — fibre constancy, the update interval, and the bracket as closure equality

Research Lean, not adopted.  Built on Cascade 1.0.1.

A. **Fibre constancy.**  `Cascade.Observation.Resolves D α f` (f constant on the fibres of α
   within D) is the one predicate behind §6 resolving, §6.4 recognizing, sufficiency, cache
   soundness and §10 right saturation; the payload `f` sets the strength, and a payload is
   fibre-constant iff every yes/no predicate of it is recognized.  One level up (families, with the
   image map Γ ↦ α '' Γ as view): field factorization on every fibre is pointwise resolving, and
   §9.6 replaceability is constancy of the field on the single family-fibre through Γ.
   Amalgamation (§10) is fibre constancy of the *section* map on occurring inside parts, so middle
   exchange (`amalg_iff_exchange`) is section constancy; the FD on the interface value implies it,
   not conversely.
B. **§6.4 update as §7.3 bounds.**  Given the retained image S, the possible survivors' images are
   exactly the interval [lowerS, upperS] (every intermediate set attained, not only the ends), and
   for a sufficient view the possible updated fields are exactly the interval of fields between
   the bounds (`Cascade.Approximation.field_attained` in the view space).
C. **The bracket as closure equality.**  `t` tops Γ in the reflexive–transitive closure iff Γ and
   {t} have the same down-closure; the specialization relation of all monotone questions is the
   closure itself; for a mere class of questions, exactness need not give a top in its own
   specialization relation; along equality only singletons have tops.
-/

namespace B1A03
open Cascade.Answer Cascade.Family Cascade.Observation Cascade.Sufficiency

/-! ## A. Fibre constancy -/
section Fibre
variable {M V W A : Type}

/-- Recognizing evidence is resolving it, read as a Prop-valued payload. -/
theorem recognizes_iff_resolves {D : Set M} {α : M → V} {e : M → Prop} :
    Recognizes D α e ↔ Resolves D α e :=
  ⟨fun h m hm m' hm' hα => propext (h m hm m' hm' hα),
    fun h m hm m' hm' hα => by rw [h m hm m' hm' hα]⟩

/-- Sufficiency (some decoder) is resolving, for an inhabited answer type. -/
theorem exists_suffOn_iff_resolves [Nonempty A] {D : Set M} {α : M → V} {q : M → A} :
    (∃ q', SuffOn D q α q') ↔ Resolves D α q :=
  resolves_iff_factor.symm

/-- Cache soundness is resolving on the whole carrier. -/
theorem cache_iff_resolves {K X : Type} (κ : X → K) (val : X → W) :
    (∀ x y, κ x = κ y → val x = val y) ↔ Resolves Set.univ κ val :=
  ⟨fun h x _ y _ e => h x y e, fun h x y e => h x trivial y trivial e⟩

/-- Right saturation (§10.1) is resolving the row map `m ↦ {c | S m c}` on the whole carrier. -/
theorem rightSat_iff_resolves {γ : Type} (h : M → V) (S : M → γ → Prop) :
    Cascade.Relational.RightSat h S ↔ Resolves Set.univ h (fun m => {c | S m c}) := by
  constructor
  · intro hs m _ m' _ e
    ext c
    exact ⟨fun hc => hs m' m c e.symm hc, fun hc => hs m m' c e hc⟩
  · intro hr m m' c e hc
    have hrow : {c | S m c} = {c | S m' c} := hr m trivial m' trivial e
    have h2 : c ∈ {c | S m' c} := hc
    rw [← hrow] at h2
    exact h2

/-- **Strength is payload.**  A payload is constant on the fibres iff every yes/no predicate of it
is recognized. -/
theorem resolves_iff_all_recognized {D : Set M} {α : M → V} {f : M → W} :
    Resolves D α f ↔ ∀ p : W → Prop, Recognizes D α (p ∘ f) := by
  constructor
  · intro h p m hm m' hm' hα
    show p (f m) ↔ p (f m')
    rw [h m hm m' hm' hα]
  · intro h m hm m' hm' hα
    exact ((h (fun w => w = f m) m hm m' hm' hα).1 rfl).symm

/-- **One level up, on every fibre.**  The field map factors through the image map on all
subfamilies of `D` iff the question is resolved pointwise on `D`. -/
theorem field_factors_iff {D : Set M} {α : M → V} {q : M → A} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → Field Γ₁ q = Field Γ₂ q) ↔ Resolves D α q := by
  constructor
  · intro h m hm m' hm' hα
    have := h {m} (Set.singleton_subset_iff.2 hm) {m'} (Set.singleton_subset_iff.2 hm')
      (by rw [Set.image_singleton, Set.image_singleton, hα])
    have hmem : q m ∈ Field {m'} q := this ▸ ⟨m, rfl, rfl⟩
    obtain ⟨x, hx, hqx⟩ := hmem
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hqx.symm
  · intro h Γ₁ h₁ Γ₂ h₂ e
    have side : ∀ Γ Γ' : Set M, Γ ⊆ D → Γ' ⊆ D → α '' Γ = α '' Γ' → Field Γ q ⊆ Field Γ' q := by
      rintro Γ Γ' hΓ hΓ' e' _ ⟨m, hm, rfl⟩
      have : α m ∈ α '' Γ' := e' ▸ ⟨m, hm, rfl⟩
      obtain ⟨m', hm', hα⟩ := this
      exact ⟨m', hm', h m' (hΓ' hm') m (hΓ hm) hα⟩
    exact le_antisymm (side _ _ h₁ h₂ e) (side _ _ h₂ h₁ e.symm)

theorem field_eq_singleton {Γ : Set M} {q : M → A} {a : A} (hd : Field.Determined Γ q a) :
    Field Γ q = {a} := by
  ext b
  constructor
  · rintro ⟨m, hm, rfl⟩; exact hd.2 m hm
  · rintro rfl
    obtain ⟨m, hm⟩ := hd.1
    exact ⟨m, hm, hd.2 m hm⟩

/-- **§9.6 replaceability is fibre constancy one level up, on one fibre.**  With the full grammar,
deleted information is replaceable by a fact about the view iff every subfamily of `Rest` with the
same view image as `Γ` has `Γ`'s field. -/
theorem replaceable_univ_iff_fibre {Γ Rest : Set M} {v : M → V} {q : M → A} {a : A}
    (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Cascade.Substitution.Replaceable Set.univ Γ Rest v q ↔
      ∀ Γ' ⊆ Rest, v '' Γ' = v '' Γ → Field Γ' q = Field Γ q := by
  rw [Cascade.Substitution.replaceable_univ_iff hΓ hd, field_eq_singleton hd]
  constructor
  · intro h Γ' hΓ' e
    ext b
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : v s ∈ v '' Γ := e ▸ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, et⟩ := this
      exact h s (hΓ' hs) ⟨t, ht, et⟩
    · rintro rfl
      obtain ⟨m, hm⟩ := hd.1
      have : v m ∈ v '' Γ' := e.symm ▸ ⟨m, hm, rfl⟩
      obtain ⟨s, hs, es⟩ := this
      exact ⟨s, hs, h s (hΓ' hs) ⟨m, hm, es.symm⟩⟩
  · intro h s hs ⟨t, ht, et⟩
    have himg : v '' (Γ ∪ {s}) = v '' Γ := by
      rw [Set.image_union, Set.image_singleton]
      exact Set.union_eq_left.2 (Set.singleton_subset_iff.2 ⟨t, ht, et⟩)
    have hsub : Γ ∪ {s} ⊆ Rest := Set.union_subset hΓ (Set.singleton_subset_iff.2 hs)
    have := h _ hsub himg
    have hq : q s ∈ Field (Γ ∪ {s}) q := ⟨s, Or.inr rfl, rfl⟩
    rw [this] at hq
    exact hq

end Fibre

/-! ### Amalgamation as fibre constancy of sections -/
section Amalg
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

/-- The outside parts that co-occur in the family with inside part `x`. -/
def sect (S : PreSurgery Γ X Y I) (x : X) : Set Y := {y | ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y}

/-- **Amalgamation is fibre constancy of the section map** on the inside parts that occur:
inside parts with one interface value co-occur with the same outside parts (a multivalued
dependency on the interface value). -/
theorem amalg_iff_section_const (S : PreSurgery Γ X Y I) :
    Amalg S ↔ Resolves (S.ins '' Γ) S.ι (sect S) := by
  constructor
  · intro hA x ⟨m, hm, hx⟩ x' ⟨m', hm', hx'⟩ e
    subst hx; subst hx'
    have side : ∀ a ∈ Γ, ∀ b ∈ Γ, S.ι (S.ins a) = S.ι (S.ins b) →
        sect S (S.ins a) ⊆ sect S (S.ins b) := by
      rintro a ha b hb eab y ⟨n, hn, hna, rfl⟩
      have : S.ι (S.ins b) = S.κ (S.out n) := by rw [← eab, ← hna]; exact S.compat n hn
      obtain ⟨m'', hm'', e1, e2⟩ := hA b hb n hn this
      exact ⟨m'', hm'', e1, e2⟩
    exact le_antisymm (side m hm m' hm' e) (side m' hm' m hm e.symm)
  · intro hR m hm m' hm' e
    have e' : S.ι (S.ins m) = S.ι (S.ins m') := by rw [e, S.compat m' hm']
    have hs := hR (S.ins m) ⟨m, hm, rfl⟩ (S.ins m') ⟨m', hm', rfl⟩ e'
    have hy : S.out m' ∈ sect S (S.ins m') := ⟨m', hm', rfl, rfl⟩
    rw [← hs] at hy
    obtain ⟨m'', hm'', e1, e2⟩ := hy
    exact ⟨m'', hm'', e1, e2⟩

/-- **Middle exchange of the interface value is section constancy** (a use of
`Cascade.Assembly.amalg_iff_exchange`). -/
theorem exchange_iff_section_const (S : PreSurgery Γ X Y I) :
    Cascade.Relational.MiddleExchange (insRel S) (val S) (outRel S) ↔
      Resolves (S.ins '' Γ) S.ι (sect S) :=
  (amalg_iff_exchange S).symm.trans (amalg_iff_section_const S)

/-- **The functional dependency implies amalgamation**: if the outside part is constant on the
fibres of the interface value within the family, the family amalgamates. -/
theorem amalg_of_fd (S : PreSurgery Γ X Y I) (h : Resolves Γ (val S) S.out) : Amalg S := by
  intro m hm m' hm' e
  have hv : val S m = val S m' := by
    unfold val; rw [e, S.compat m' hm']
  exact ⟨m, hm, rfl, h m hm m' hm' hv⟩

/-- The full product of `Bool × Bool` through the trivial interface. -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- **Not conversely**: the product amalgamates, but its outside part is not a function of the
interface value. -/
theorem amalg_without_fd : Amalg prodS ∧ ¬ Resolves Set.univ (val prodS) prodS.out := by
  refine ⟨fun m _ m' _ _ => ⟨(m.1, m'.2), trivial, rfl, rfl⟩, fun h => ?_⟩
  have := h (true, true) trivial (true, false) trivial rfl
  exact Bool.noConfusion this

end Amalg

/-! ## B. §6.4's update is §7.3's bounds in the view space -/
section Update
variable {M V A : Type}

/-- **Every survivors' image between the bounds is attained**, not only the two ends. -/
theorem survivors_attained {D : Set M} {α : M → V} {e : M → Prop} {S T : Set V}
    (hS : S ⊆ α '' D) (hl : lowerS D α e S ⊆ T) (hu : T ⊆ upperS D α e S) :
    ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = T := by
  classical
  refine ⟨{m | m ∈ D ∧ α m ∈ S ∧ (α m ∈ T ∨ ¬ e m)}, fun m hm => hm.1, ?_, ?_⟩
  · ext v; constructor
    · rintro ⟨m, ⟨-, hv, -⟩, rfl⟩; exact hv
    · intro hv
      by_cases hvT : v ∈ T
      · obtain ⟨m, hm, rfl⟩ := hS hv
        exact ⟨m, ⟨hm, hv, Or.inl hvT⟩, rfl⟩
      · have hnl : v ∉ lowerS D α e S := fun h => hvT (hl h)
        have hex : ∃ m ∈ D, α m = v ∧ ¬ e m := by
          by_contra hno
          exact hnl ⟨hv, fun m hm hα => Classical.byContradiction fun hne => hno ⟨m, hm, hα, hne⟩⟩
        obtain ⟨m, hm, rfl, hne⟩ := hex
        exact ⟨m, ⟨hm, hv, Or.inr hne⟩, rfl⟩
  · ext v; constructor
    · rintro ⟨m, ⟨⟨-, -, hT | hne⟩, he⟩, rfl⟩
      · exact hT
      · exact absurd he hne
    · intro hvT
      have hup : v ∈ upperS D α e S := hu hvT
      obtain ⟨hvS, m, hm, hmv, he⟩ := hup
      subst hmv
      exact ⟨m, ⟨⟨hm, hvS, Or.inl hvT⟩, he⟩, rfl⟩

/-- **The possible survivors' images, given the retained image, are exactly the interval between
the two bounds.** -/
theorem survivor_images_eq {D : Set M} {α : M → V} {e : M → Prop} {S : Set V} (hS : S ⊆ α '' D) :
    {T | ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = T} =
      Set.Icc (lowerS D α e S) (upperS D α e S) := by
  ext T
  constructor
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    exact survivors_between hΓ
  · rintro ⟨hl, hu⟩
    exact survivors_attained hS hl hu

/-- **The possible updated fields, given the retained image, are exactly the interval of fields
between the bounds** (for a view sufficient on `D`).  `updated_field_recoverable_iff` is the case in
which this interval is a single point; this is `Cascade.Approximation.field_attained` in the view
space. -/
theorem updated_fields_eq_Icc {D : Set M} {α : M → V} {e : M → Prop} {q : M → A} {q' : V → A}
    (hq : SuffOn D q α q') {S : Set V} (hS : S ⊆ α '' D) :
    {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F} =
      Set.Icc (q' '' lowerS D α e S) (q' '' upperS D α e S) := by
  ext F
  constructor
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    rw [updated_field_view hq hΓ]
    have hb := survivors_between (e := e) (α := α) hΓ
    exact ⟨Set.image_mono hb.1, Set.image_mono hb.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨T, ⟨hl, hu⟩, rfl⟩ :=
      (Cascade.Approximation.field_attained (lower_sub_upper hS) q' F).2 ⟨h1, h2⟩
    obtain ⟨Γ, hΓ, hi, hs⟩ := survivors_attained hS hl hu
    refine ⟨Γ, hΓ, hi, ?_⟩
    rw [updated_field_view hq hΓ, hs]
    rfl

end Update

/-! ## C. The bracket as closure equality -/
section Bracket
open Relation Cascade.Bracket
variable {M : Type*}

/-- **`t` tops `Γ` (in the closure) iff `Γ` and `{t}` have the same down-closure.** -/
theorem tops_iff_down_eq {le : M → M → Prop} {Γ : Set M} {t : M} :
    Tops (ReflTransGen le) Γ t ↔ ∀ x, (∃ m ∈ Γ, ReflTransGen le x m) ↔ ReflTransGen le x t := by
  constructor
  · rintro ⟨hup, m0, hm0, htm0⟩ x
    exact ⟨fun ⟨m, hm, hxm⟩ => hxm.trans (hup m hm), fun hxt => ⟨m0, hm0, hxt.trans htm0⟩⟩
  · intro h
    exact ⟨fun m hm => (h m).1 ⟨m, hm, ReflTransGen.refl⟩, (h t).2 ReflTransGen.refl⟩

/-- **`b` bottoms `Γ` (in the closure) iff `Γ` and `{b}` have the same up-closure.** -/
theorem bottoms_iff_up_eq {le : M → M → Prop} {Γ : Set M} {b : M} :
    Bottoms (ReflTransGen le) Γ b ↔ ∀ x, (∃ m ∈ Γ, ReflTransGen le m x) ↔ ReflTransGen le b x := by
  constructor
  · rintro ⟨hlow, m0, hm0, hm0b⟩ x
    exact ⟨fun ⟨m, hm, hmx⟩ => (hlow m hm).trans hmx, fun hbx => ⟨m0, hm0, hm0b.trans hbx⟩⟩
  · intro h
    exact ⟨fun m hm => (h m).1 ⟨m, hm, ReflTransGen.refl⟩, (h b).2 ReflTransGen.refl⟩

/-- **Two-point search is exact for every monotone question iff `Γ` has the down-closure of `{t}`
and the up-closure of `{b}`.** -/
theorem twoSearch_iff_closures {le : M → M → Prop} {Γ : Set M} {b t : M} :
    (∀ q, Mono le q → ((∃ m ∈ Γ, q m) ↔ q t) ∧ ((∃ m ∈ Γ, ¬ q m) ↔ ¬ q b)) ↔
      (∀ x, (∃ m ∈ Γ, ReflTransGen le m x) ↔ ReflTransGen le b x) ∧
        (∀ x, (∃ m ∈ Γ, ReflTransGen le x m) ↔ ReflTransGen le x t) := by
  rw [twoSearch_iff, bottoms_iff_up_eq, tops_iff_down_eq]

/-- **The polarity closes at the reflexive–transitive closure**: the relation "every monotone
question carried from `x` holds at `y`" is exactly `ReflTransGen le`. -/
theorem spec_mono_eq (le : M → M → Prop) (x y : M) :
    (∀ q, Mono le q → q x → q y) ↔ ReflTransGen le x y := by
  constructor
  · intro h
    exact h (fun z => ReflTransGen le x z) (fun _ _ hab hxa => hxa.tail hab) ReflTransGen.refl
  · intro h q hq hx
    exact mono_iff_closure.1 hq x y h hx

/-- The specialization relation of a class of questions. -/
def spec (Q : Set (M → Prop)) (x y : M) : Prop := ∀ q ∈ Q, q x → q y

theorem mono_spec (Q : Set (M → Prop)) : ∀ q ∈ Q, Mono (spec Q) q :=
  fun q hq _ _ h hx => h q hq hx

/-- **For a mere class of questions, exactness of the top search does not give a top in the
class's own specialization relation**: two questions, each exact at `2` over `{0, 1}`, but no member
lies above `2` for both (the converse needs the class closed under the meets that `tops_iff` uses). -/
theorem class_exact_not_tops :
    ∃ (Q : Set (Fin 3 → Prop)) (Γ : Set (Fin 3)) (t : Fin 3),
      (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ∧ ¬ Tops (spec Q) Γ t := by
  refine ⟨{fun z => z ≠ 1, fun z => z ≠ 0}, {0, 1}, 2, ?_, ?_⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨fun _ => show (2 : Fin 3) ≠ 1 by decide,
        fun _ => ⟨0, Set.mem_insert _ _, show (0 : Fin 3) ≠ 1 by decide⟩⟩
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨fun _ => show (2 : Fin 3) ≠ 0 by decide,
        fun _ => ⟨1, Set.mem_insert_of_mem _ rfl, show (1 : Fin 3) ≠ 0 by decide⟩⟩
  · rintro ⟨-, m, hm, h⟩
    rcases hm with rfl | hm
    · exact (h (fun z => z ≠ 0) (Set.mem_insert_of_mem _ rfl) (show (2 : Fin 3) ≠ 0 by decide)) rfl
    · rw [Set.mem_singleton_iff] at hm
      subst hm
      exact (h (fun z => z ≠ 1) (Set.mem_insert _ _) (show (2 : Fin 3) ≠ 1 by decide)) rfl

/-- **Along equality (every question monotone) only a singleton family has a top.** -/
theorem tops_eq_iff {Γ : Set M} {t : M} : Tops (· = ·) Γ t ↔ Γ = {t} := by
  constructor
  · rintro ⟨hup, m0, hm0, rfl⟩
    ext m
    exact ⟨fun hm => hup m hm, fun hm => by rw [Set.mem_singleton_iff] at hm; rw [hm]; exact hm0⟩
  · rintro rfl
    exact ⟨fun m hm => hm, t, rfl, rfl⟩

end Bracket
end B1A03
