import Cascade.Support
import Mathlib

/-!
# Realizing antitone supplier-indexed fields

`Cascade.Support.field_anti`: the answer field of `fam base prem S` is antitone in `S`.  Conversely, every antitone
`F : Set P → Set A` is the field family of some base, premises and readout (`field_anti_converse`), for instance of the
carrier of all pairs `(a, T)` with `a ∈ F T` (`realize`).

* When the witnesses have to come from a class `L` with fixed premises and a fixed reading, and only the supplier sets
  in `D` matter, `F` is realized on `D` iff each answer in `F S`, `S ∈ D`, is read at a member of `L` that satisfies `S`
  and whose answer lies in `F T` for every `T ∈ D` that it satisfies (`exists_base_on_iff`).  For all supplier sets this
  says that `F` is antitone and each answer in `F S` is read at a member of `L` that satisfies `S` and whose answer
  stays in `F` at all the premises the member satisfies (`exists_base_subset_iff`).
* With witnesses of any kind, a field defined on `D` is that of a restriction of one family exactly when it is antitone
  on `D`, for any `D` (`exists_fam_on_iff`); `D` can be the class of supplier sets at which a question can be formed.
  If withdrawing a supplier also withdraws what depends on it, the field becomes a function of the suppliers that keep
  their grounds, on the class where those lie in `D`, and it is again a restriction there (`exists_fam_standing`).  If
  the question is formed when some member of `U` stands, it is still formed after `a` is withdrawn exactly when some
  standing member of `U` does not rest on `a` (`formed_after_withdrawal_iff`).
* In any realization an inclusion-maximal `T` with `a ∈ F T` is exactly the set of suppliers satisfied by some witness
  reading out `a` (`maximal_is_witnessed`), so distinct maximal sets need distinct witnesses.  With finitely many
  suppliers one witness for each maximal set is enough (`realize_max`).  With infinitely many suppliers an antitone
  family can allow an answer at no maximal set (`finField_no_maximal`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Realization

open Cascade

variable {A P : Type}

/-- The canonical carrier: pairs `(a, T)` with `a ∈ F T`; supplier `s` holds at `(a, T)` iff `s ∈ T`. -/
def carrier (F : Set P → Set A) : Set (A × Set P) := {x | x.1 ∈ F x.2}

theorem realize (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S) (S : Set P) :
    Prod.fst '' {x ∈ carrier F | ∀ s ∈ S, s ∈ x.2} = F S := by
  ext a
  constructor
  · rintro ⟨⟨b, T⟩, ⟨hb, hST⟩, rfl⟩
    exact hF (fun s hs => hST s hs) hb
  · intro ha
    exact ⟨⟨a, S⟩, ⟨ha, fun s hs => hs⟩, rfl⟩

theorem field_anti_converse (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S) :
    ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
      ∀ S, Answer.Field (Support.fam base prem S) q = F S :=
  ⟨A × Set P, carrier F, fun s x => s ∈ x.2, Prod.fst, fun S => realize F hF S⟩

/-! ## Witnesses from a given class, on a given class of supplier sets -/

theorem exists_base_on_iff {M : Type} (D : Set (Set P)) (L : Set M) (prem : P → M → Prop) (q : M → A)
    (F : Set P → Set A) :
    (∃ base ⊆ L, ∀ S ∈ D, Answer.Field (Support.fam base prem S) q = F S) ↔
      ∀ S ∈ D, ∀ a ∈ F S, ∃ m ∈ L, q m = a ∧ S ⊆ {s | prem s m} ∧ ∀ T ∈ D, T ⊆ {s | prem s m} → a ∈ F T := by
  constructor
  · rintro ⟨base, hL, h⟩ S hS a ha
    rw [← h S hS] at ha
    obtain ⟨m, ⟨hm, hs⟩, rfl⟩ := ha
    exact ⟨m, hL hm, rfl, hs, fun T hT hs => h T hT ▸ ⟨m, ⟨hm, hs⟩, rfl⟩⟩
  · intro h
    refine ⟨{m ∈ L | ∀ T ∈ D, T ⊆ {s | prem s m} → q m ∈ F T}, fun _ hm => hm.1, fun S hS => Set.ext fun a => ⟨?_, ?_⟩⟩
    · rintro ⟨m, ⟨hm, hs⟩, rfl⟩
      exact hm.2 S hS hs
    · intro ha
      obtain ⟨m, hm, rfl, hs, hF⟩ := h S hS a ha
      exact ⟨m, ⟨⟨hm, hF⟩, hs⟩, rfl⟩

theorem exists_base_subset_iff {M : Type} (L : Set M) (prem : P → M → Prop) (q : M → A) (F : Set P → Set A) :
    (∃ base ⊆ L, ∀ S, Answer.Field (Support.fam base prem S) q = F S) ↔
      Antitone F ∧ ∀ S, ∀ a ∈ F S, ∃ m ∈ L, q m = a ∧ S ⊆ {s | prem s m} ∧ a ∈ F {s | prem s m} := by
  have := exists_base_on_iff Set.univ L prem q F
  simp only [Set.mem_univ, true_implies] at this
  rw [this]
  refine ⟨fun h => ⟨fun S T hST a ha => ?_, fun S a ha => ?_⟩, fun ⟨hF, h⟩ S a ha => ?_⟩
  · obtain ⟨m, -, -, hs, hT⟩ := h T a ha
    exact hT S (Set.Subset.trans hST hs)
  · obtain ⟨m, hm, e, hs, hT⟩ := h S a ha
    exact ⟨m, hm, e, hs, hT _ subset_rfl⟩
  · obtain ⟨m, hm, e, hs, hT⟩ := h S a ha
    exact ⟨m, hm, e, hs, fun T hTs => hF hTs hT⟩

theorem exists_fam_on_iff (D : Set (Set P)) (F : Set P → Set A) :
    (∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
        ∀ S ∈ D, Answer.Field (Support.fam base prem S) q = F S) ↔ AntitoneOn F D := by
  constructor
  · rintro ⟨M, base, prem, q, h⟩ S hS T hT hST
    rw [← h S hS, ← h T hT]
    exact Support.field_anti hST
  · intro h
    obtain ⟨base, -, hb⟩ := (exists_base_on_iff D Set.univ (fun s (x : A × Set P) => s ∈ x.2) Prod.fst F).2
      fun S hS a ha => ⟨(a, S), trivial, rfl, subset_rfl, fun T hT hTS => h hT hS hTS ha⟩
    exact ⟨_, base, _, _, hb⟩

/-- The members of `S` all of whose grounds, direct or not, are in `S`; `dep p r` says that `p` rests on `r`. -/
def standing (dep : P → P → Prop) (S : Set P) : Set P := {p | ∀ r, Relation.ReflTransGen dep p r → r ∈ S}

theorem standing_mono (dep : P → P → Prop) : Monotone (standing dep) := fun _ _ h _ hp r hr => h (hp r hr)

theorem exists_fam_standing (dep : P → P → Prop) {D : Set (Set P)} {F : Set P → Set A} (hF : AntitoneOn F D) :
    ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
      ∀ S, standing dep S ∈ D → Answer.Field (Support.fam base prem S) q = F (standing dep S) :=
  (exists_fam_on_iff (standing dep ⁻¹' D) (F ∘ standing dep)).2
    fun _ hS _ hT h => hF hS hT (standing_mono dep h)

theorem formed_after_withdrawal_iff (dep : P → P → Prop) (U S : Set P) (a : P) :
    (∃ s ∈ U, s ∈ standing dep (S \ {a})) ↔ ∃ s ∈ U, s ∈ standing dep S ∧ ¬ Relation.ReflTransGen dep s a := by
  refine exists_congr fun s => and_congr_right fun _ =>
    ⟨fun h => ⟨fun r hr => (h r hr).1, fun ha => (h a ha).2 rfl⟩, ?_⟩
  exact fun h r hr => ⟨h.1 r hr, by rintro rfl; exact h.2 hr⟩

/-! ## Maximal supplier sets -/

theorem maximal_is_witnessed {E : Type} (base : Set E) (q : E → A) (p : P → E → Prop)
    (F : Set P → Set A) (hR : ∀ S, F S = q '' {e ∈ base | ∀ s ∈ S, p s e})
    {a : A} {T : Set P} (haT : a ∈ F T) (hmax : ∀ U, T ⊆ U → a ∈ F U → U = T) :
    ∃ e ∈ base, q e = a ∧ {s | p s e} = T := by
  rw [hR] at haT
  obtain ⟨e, ⟨he, hT⟩, rfl⟩ := haT
  refine ⟨e, he, rfl, ?_⟩
  apply hmax
  · intro s hs; exact hT s hs
  · rw [hR]; exact ⟨e, ⟨he, fun s hs => hs⟩, rfl⟩

/-- One witness `(a, T)` per inclusion-maximal `T` allowing `a`. -/
def maxCarrier (F : Set P → Set A) : Set (A × Set P) :=
  {x | Maximal (fun U => x.1 ∈ F U) x.2}

theorem realize_max [Finite P] (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S)
    (S : Set P) :
    Prod.fst '' {x ∈ maxCarrier F | ∀ s ∈ S, s ∈ x.2} = F S := by
  ext a
  constructor
  · rintro ⟨⟨b, T⟩, ⟨hb, hST⟩, rfl⟩
    have hb' : Maximal (fun U => b ∈ F U) T := hb
    exact hF (fun s hs => hST s hs) hb'.prop
  · intro ha
    have hfin : Set.Finite {U : Set P | a ∈ F U} := Set.toFinite _
    obtain ⟨T, hST, hT⟩ := Set.Finite.exists_le_maximal hfin ha
    exact ⟨⟨a, T⟩, ⟨hT, fun s hs => hST hs⟩, rfl⟩

/-- With suppliers `ℕ`, the one answer is allowed exactly at the finite sets of suppliers. -/
def finField (S : Set ℕ) : Set Unit := {_u | Set.Finite S}

theorem finField_anti : ∀ ⦃S T : Set ℕ⦄, S ⊆ T → finField T ⊆ finField S :=
  fun _ _ h _ hT => Set.Finite.subset hT h

theorem finField_no_maximal (T : Set ℕ) : ¬ Maximal (fun U => () ∈ finField U) T := by
  intro hT
  have hfin : Set.Finite T := hT.prop
  obtain ⟨n, -, hn⟩ := Set.Infinite.nonempty (Set.Infinite.sdiff Set.infinite_univ hfin)
  have hins : () ∈ finField (insert n T) := Set.Finite.insert n hfin
  have hle := hT.2 hins (Set.subset_insert n T)
  exact hn (hle (Set.mem_insert n T))

end Cascade.Answer.Field.Realization
