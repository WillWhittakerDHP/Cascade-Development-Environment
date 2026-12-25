import CascadeMemory.Assembly.Compatibility.BeckChevalley
import CascadeMemory.Assembly.FieldLocality.InterfaceSummary
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# Base change, common witnesses and single outside values

Restricting by outside evidence and then hiding gives the same inside parts as passing the evidence along a relation
`K`, for every evidence, iff `K x y` says that `x` and `y` have a common admitted witness (`image_restrict_iff`).  The
admitted family and `K` are arbitrary here.  Base change relative to a family is base change of the square on its
attained values (`amalg_iff_bc_attained`).  For a plain square it is commutation, middle exchange, and attainment of
both members of every matching pair (`bc_iff_exchange`); the first two do not suffice (`exchange_without_bc`).  Where
base change fails for some evidence, it fails at a single outside value in that evidence (`exists_col_ssubset`), and
that value need not determine the inside part (`narrows_without_determining`). Conversely the outside part can
determine the inside part where base change holds, and then the interface value already does
(`interface_determines_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Compatibility.BeckChevalley

open Cascade.Assembly Cascade.Relational Cascade.Observation Cascade.Sufficiency.PointDetermination

variable {A M X Y I : Type} {Γ : Set M}

theorem image_restrict_iff (f : M → X) (g : M → Y) (K : X → Y → Prop) :
    (∀ O : Set Y, f '' (Γ ∩ g ⁻¹' O) = {x | ∃ y ∈ O, K x y}) ↔ ∀ x y, K x y ↔ ∃ m ∈ Γ, f m = x ∧ g m = y := by
  constructor
  · intro h x y
    simpa [and_assoc, and_comm, and_left_comm, eq_comm] using (Set.ext_iff.1 (h {y}) x).symm
  · intro h O
    ext x
    simp only [h, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, ⟨hm, ho⟩, e⟩ => ⟨g m, ho, m, hm, e, rfl⟩, by
      rintro ⟨_, ho, m, hm, e, rfl⟩; exact ⟨m, ⟨hm, ho⟩, e⟩⟩

theorem amalg_iff_bc_attained (S : PreSurgery Γ X Y I) :
    Amalg S ↔ BeckChevalley (fun m : Γ => (⟨S.ins m, m, m.2, rfl⟩ : S.ins '' Γ))
      (fun m : Γ => (⟨S.out m, m, m.2, rfl⟩ : S.out '' Γ)) (fun x => S.ι x) (fun y => S.κ y) := by
  rw [bc_iff_weakPullback]
  constructor
  · rintro h
    refine ⟨fun m => S.compat m m.2, ?_⟩
    rintro ⟨_, m, hm, rfl⟩ ⟨_, m', hm', rfl⟩ e
    obtain ⟨n, hn, e₁, e₂⟩ := h m hm m' hm' e
    exact ⟨⟨n, hn⟩, Subtype.ext e₁, Subtype.ext e₂⟩
  · rintro ⟨-, h⟩ m hm m' hm' e
    obtain ⟨n, e₁, e₂⟩ := h ⟨_, m, hm, rfl⟩ ⟨_, m', hm', rfl⟩ e
    exact ⟨n, n.2, congrArg Subtype.val e₁, congrArg Subtype.val e₂⟩

theorem bc_iff_exchange (f : A → X) (g : A → Y) (h : X → I) (k : Y → I) :
    BeckChevalley f g h k ↔ (∀ a, h (f a) = k (g a)) ∧
      MiddleExchange (fun x a => f a = x) (h ∘ f) (fun a y => g a = y) ∧
        ∀ x y, h x = k y → x ∈ Set.range f ∧ y ∈ Set.range g := by
  rw [bc_iff_weakPullback]
  refine and_congr_right fun comm => ⟨fun H => ⟨?_, fun x y e => ?_⟩, ?_⟩
  · rintro _ _ ⟨_, ⟨a, rfl, rfl⟩, a', e, rfl⟩
    exact H _ _ (e.symm.trans (comm a'))
  · obtain ⟨a, e₁, e₂⟩ := H x y e
    exact ⟨⟨a, e₁⟩, a, e₂⟩
  · rintro ⟨hx, hc⟩ x y e
    obtain ⟨⟨a, rfl⟩, a', rfl⟩ := hc x y e
    exact hx _ _ ⟨_, ⟨a, rfl, rfl⟩, a', (comm a').trans e.symm, rfl⟩

theorem exchange_without_bc : ∃ f : Empty → Unit, (∀ a, id (f a) = id (f a)) ∧
    MiddleExchange (fun x a => f a = x) (id ∘ f) (fun a y => f a = y) ∧ ¬ BeckChevalley f f id id := by
  refine ⟨fun _ => (), fun _ => rfl, ?_, fun h => ?_⟩
  · rintro _ _ ⟨_, ⟨a, _⟩, _⟩
    exact a.elim
  · obtain ⟨a, _⟩ := ((bc_iff_weakPullback _ _ _ _).1 h).2 () () rfl
    exact a.elim

theorem exists_col_ssubset (S : PreSurgery Γ X Y I) {O : Set Y}
    (h : S.ins '' (Γ ∩ S.out ⁻¹' O) ≠ (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) :
    ∃ y ∈ O, col S y ⊂ predicted S y := by
  by_contra! hno
  refine h (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨m, ⟨hm, ho⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨⟨m, hm, rfl⟩, ho⟩, (S.compat m hm).symm⟩
  · rintro x ⟨hx, y, ⟨hy, ho⟩, e⟩
    have hsub : col S y ⊆ predicted S y := by
      rintro _ ⟨m, hm, rfl, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    obtain ⟨m, hm, rfl, rfl⟩ := not_not.1 (fun hn => hno y ho ⟨hsub, hn⟩) ⟨hy, hx, e.symm⟩
    exact ⟨m, ⟨hm, ho⟩, rfl⟩

theorem narrows_without_determining : ∃ Γ : Set (Fin 3 × Bool), ¬ Amalg (pointSquare Γ) ∧
    col (pointSquare Γ) true = {0, 1} ∧ predicted (pointSquare Γ) true = Set.univ := by
  refine ⟨{(0, true), (1, true), (2, false)}, fun h => ?_, ?_, ?_⟩
  · simpa using (bc_point_iff_rect _).1 h (2, false) (by simp) (0, true) (by simp)
  · ext x; fin_cases x <;> simp [col, pointSquare]
  · ext x; fin_cases x <;> simp [predicted, pointSquare]

theorem interface_determines_iff (S : PreSurgery Γ X Y I) :
    Resolves Γ (val S) S.ins ↔ Resolves Γ S.out S.ins ∧ Amalg S := by
  rw [LocalAmalgamation.amalg_iff_localAmalg_id]
  exact FieldLocality.InterfaceSummary.resolves_val_iff S id

end Cascade.Assembly.Compatibility.BeckChevalley
