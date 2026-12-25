import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.LawTransport.Descent.Basic

/-!
# What can be diagnosed about an exclusion

Histories `Ω`, record `T : Ω → τ`, target `q : Ω → α`.  An inquiry admits `H ⊆ G`.  `DeterminedAt T q F t` says that
all histories of `F` with record `t` agree on `q`.

* Tests cannot tell `H` from `G` iff `G` lies in the hull of `H` for those tests (`same_iff_subset_hull`); for all
  tests built from `T` this says that `H` and `G` have the same records (`same_preimages_iff`).
* A record `t` *confirms* the exclusion when every history of `G` with this record is admitted,
  `LawTransport.must G T H t`.  Some admitted record confirms it unless every admitted record also comes
  from an excluded history (`never_confirmed_iff`).  Equal record images do not imply that (`equal_images_confirm`);
  if `H` and `G` differ, they imply only that some admitted record leaves the exclusion unconfirmed
  (`exists_unconfirmed`).
* Let a history be a set of differences with the subset of them that controls exposed, and let the exclusion say that
  the whole set lies within a bound.  No exposed set confirms the exclusion, unless the bound is everything, and one
  refutes it iff some exposed difference lies outside the bound (`controls_one_sided`).
* Dependence of a determined answer on the exclusion is seen from `H ∪ K` iff `K` keeps one history with the
  same record and another value (`not_determinedAt_union_iff`, `retained_verdicts_iff`).  If at an admitted record `q`
  is determined on `H` and not on `G`, some excluded history has that record and another value (`reopening_overturns`).
* The verdicts depend only on the pairs of record and value that occur (`determinedAt_congr`).
* An encoding can itself exclude histories: with two facts in one field each record determines the second, and with the
  facts separate none does, though the records are the same (`coupled_field`).  A law and its version with a
  precondition leave the same members of a family iff the precondition holds wherever the law fails in it
  (`precondition_hidden_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Exclusion

open FutureTests.Calculus (Same hull hull_greatest)
open LawTransport (must)

variable {Ω τ α : Type*} (T : Ω → τ) (q : Ω → α) {H G K : Set Ω}

/-- All histories of `F` with record `t` agree on `q`. -/
def DeterminedAt (F : Set Ω) (t : τ) : Prop :=
  ∀ ω ∈ F, ∀ ω' ∈ F, T ω = t → T ω' = t → q ω = q ω'

theorem survives_iff {H G : Set Ω} (hHG : H ⊆ G) (t : τ) (η : Ω) (hη : η ∈ H) (eη : T η = t) :
    DeterminedAt T q G t ↔ ∀ g ∈ G, T g = t → q g = q η := by
  constructor
  · intro hD g hg eg; exact hD g hg η (hHG hη) eg eη
  · intro h ω hω ω' hω' e e'; rw [h ω hω e, h ω' hω' e']

theorem same_iff_subset_hull (S : Set (Set Ω)) (h : H ⊆ G) : Same S H G ↔ G ⊆ hull S H :=
  ⟨hull_greatest S H G, fun hG U hU =>
    ⟨fun ⟨x, hx, hxU⟩ => ⟨x, h hx, hxU⟩, fun ⟨_, hx, hxU⟩ => hG hx U hU hxU⟩⟩

theorem same_preimages_iff : Same (Set.range (T ⁻¹' ·)) H G ↔ T '' H = T '' G := by
  refine ⟨fun h => Set.ext fun t => h _ ⟨{t}, rfl⟩, ?_⟩
  rintro h _ ⟨V, rfl⟩
  have key (F : Set Ω) : FutureTests.Calculus.Hit F (T ⁻¹' V) ↔ ∃ t ∈ T '' F, t ∈ V := by
    simp [FutureTests.Calculus.Hit]
  rw [key, key, h]

theorem never_confirmed_iff : (∀ t ∈ T '' H, ¬ must G T H t) ↔ T '' H ⊆ T '' (G \ H) :=
  forall₂_congr fun t _ => (LawTransport.may_compl_iff G T H t).symm.trans (LawTransport.may_iff_mem_lawImage G T Hᶜ t)

theorem exists_unconfirmed (himg : T '' H = T '' G) (h : ¬ G ⊆ H) : ∃ t ∈ T '' H, ¬ must G T H t :=
  let ⟨g, hg, hn⟩ := Set.not_subset.1 h
  ⟨T g, himg ▸ ⟨g, hg, rfl⟩, fun hc => hn (hc g hg rfl)⟩

theorem equal_images_confirm :
    let T : Fin 3 → Bool := ![false, true, true]
    T '' {0, 1} = T '' Set.univ ∧ must Set.univ T {0, 1} false := by
  refine ⟨Set.ext fun b => ?_, fun g _ => ?_⟩
  · cases b <;> simp
  · fin_cases g <;> simp

theorem controls_one_sided {δ : Type*} {B : Set δ} (hB : B ≠ Set.univ) (R : Set δ) :
    let G : Set (Set δ × Set δ) := {ω | ω.2 ⊆ ω.1}
    let H := {ω ∈ G | ω.1 ⊆ B}
    ¬ must G Prod.snd H R ∧ (R ∉ Prod.snd '' H ↔ ∃ d ∈ R, d ∉ B) := by
  refine ⟨fun h => hB (Set.univ_subset_iff.1 (h (Set.univ, R) (Set.subset_univ R) rfl).2), ?_⟩
  rw [← Set.not_subset, not_iff_not]
  exact ⟨fun ⟨_, ⟨h, hD⟩, e⟩ => e ▸ h.trans hD, fun h => ⟨(R, R), ⟨Set.Subset.refl R, h⟩, rfl⟩⟩

variable {T q}

theorem not_determinedAt_union_iff {η : Ω} (hη : η ∈ H) (hH : DeterminedAt T q H (T η)) :
    ¬ DeterminedAt T q (H ∪ K) (T η) ↔ ∃ g ∈ K, T g = T η ∧ q g ≠ q η := by
  rw [survives_iff T q Set.subset_union_left _ η hη rfl]
  push Not
  exact ⟨fun ⟨g, hg, e, hn⟩ => ⟨g, hg.resolve_left fun h => hn (hH g h η hη e rfl), e, hn⟩,
    fun ⟨g, hg, h⟩ => ⟨g, .inr hg, h⟩⟩

variable (T q) in
theorem reopening_overturns {H G : Set Ω} (t : τ) (ht : ∃ η ∈ H, T η = t)
    (hH : DeterminedAt T q H t) (hG : ¬ DeterminedAt T q G t) :
    ∃ η ∈ H, ∃ g ∈ G, g ∉ H ∧ T η = t ∧ T g = t ∧ q η ≠ q g := by
  obtain ⟨η, hη, rfl⟩ := ht
  obtain ⟨g, hg, e, hn⟩ := (not_determinedAt_union_iff (K := G) hη hH).1
    fun h => hG fun a ha b hb => h a (.inr ha) b (.inr hb)
  exact ⟨η, hη, g, hg, fun h => hn (hH g h η hη e rfl), rfl, e, hn.symm⟩

theorem retained_verdicts_iff (hHG : H ⊆ G) :
    (∀ η ∈ H, DeterminedAt T q H (T η) → (DeterminedAt T q (H ∪ K) (T η) ↔ DeterminedAt T q G (T η))) ↔
      ∀ η ∈ H, DeterminedAt T q H (T η) →
        ((∃ g ∈ K, T g = T η ∧ q g ≠ q η) ↔ ∃ g ∈ G, T g = T η ∧ q g ≠ q η) := by
  refine forall₃_congr fun η hη hH => ?_
  rw [← not_determinedAt_union_iff hη hH, ← not_determinedAt_union_iff hη hH, Set.union_eq_self_of_subset_left hHG,
    not_iff_not]

theorem determinedAt_congr {F F' : Set Ω} (h : (fun ω => (T ω, q ω)) '' F = (fun ω => (T ω, q ω)) '' F') (t : τ) :
    DeterminedAt T q F t ↔ DeterminedAt T q F' t := by
  have key (F : Set Ω) : DeterminedAt T q F t ↔
      ∀ a b, (t, a) ∈ (fun ω => (T ω, q ω)) '' F → (t, b) ∈ (fun ω => (T ω, q ω)) '' F → a = b := by
    simp only [DeterminedAt, Set.mem_image, Prod.mk.injEq]
    exact ⟨fun h a b ⟨ω, hω, e, ea⟩ ⟨ω', hω', e', eb⟩ => ea ▸ eb ▸ h ω hω ω' hω' e e',
      fun h ω hω ω' hω' e e' => h _ _ ⟨ω, hω, e, rfl⟩ ⟨ω', hω', e', rfl⟩⟩
  rw [key, key, h]

theorem coupled_field :
    let H := Set.range fun c : Bool => (c, c)
    Prod.fst '' H = Prod.fst '' (Set.univ : Set (Bool × Bool)) ∧
      ∀ t, DeterminedAt Prod.fst Prod.snd H t ∧ ¬ DeterminedAt Prod.fst Prod.snd (Set.univ : Set (Bool × Bool)) t := by
  refine ⟨by ext; simp, fun t => ⟨?_, fun h => ?_⟩⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ e e'
    exact e.trans e'.symm
  · exact absurd (h (t, false) trivial (t, true) trivial rfl rfl) (by simp)

theorem precondition_hidden_iff {F : Set Ω} {P L : Ω → Prop} :
    {ω ∈ F | L ω} = {ω ∈ F | P ω → L ω} ↔ ∀ ω ∈ F, ¬ L ω → P ω := by
  simp only [Set.ext_iff, Set.mem_setOf_eq, and_congr_right_iff]
  exact forall₂_congr fun ω _ => by tauto

end Cascade.Inquiry.Exclusion
