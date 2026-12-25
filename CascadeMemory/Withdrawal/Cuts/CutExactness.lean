import CascadeMemory.Withdrawal.Cuts.CompositionLimits
import CascadeMemory.Withdrawal.Cuts.TwoNode

/-!
# When the field across a cut is the composition

Take a family and, for each side, a set that contains the parts of its members.  The joint field of a left and a right
reading lies in the composition of the side relations, and equals it iff every matched pair of side members has a
member of the family with its two readings (`image_pair_eq_field_iff`).  If the side sets are the parts that occur,
amalgamation gives this for all readings (`image_pair_eq_field_of_amalg`).  On a window system let the left half leave
out the windows `L` and the right half the windows `R`.  The field is then admission by the windows a configuration
violates, the composition is composed admission (`image_J_eq_admV`, `field_J_eq_composed`), and they agree after every
withdrawal iff `GlueCondV`, which is `GlueCond` when no window is left out on both sides.

On configurations `K → V`, equality for the restrictions to the two closed sides says that matched halves glue
(`image_restrict_eq_field_iff`); at a withdrawal of all windows this is `GlueClosed`.  Gluing at one withdrawal gives
equality there for all readings of the closed sides when the separator reading distinguishes configurations that differ
on the separator (`image_pair_eq_field_of_glue`).  A carrier closed under gluing has it at every withdrawal after which
the surviving windows each lie on a closed side (`cut_eq_of_surviving` in `TwoNode`).  A surviving window that meets
both sides can break equality on the free carrier, even if one half keeps it (`crossing_window_breaks`).  For given
readings gluing is not necessary (`constant_readings_exact`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.TwoNode

open Windows Composition Composition.Limits Assembly

section Family

variable {M X Y I U V : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) {A : Set X} {B : Set Y}

theorem image_pair_subset_field (hA : Set.MapsTo S.ins Γ A) (hB : Set.MapsTo S.out Γ B) (qL : X → U) (qR : Y → V) :
    (fun m => (qL (S.ins m), qR (S.out m))) '' Γ ⊆ field S.ι S.κ qL qR A B := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨(S.ins m, S.out m), ⟨hA hm, hB hm, S.compat m hm⟩, rfl⟩

theorem image_pair_eq_field_iff (hA : Set.MapsTo S.ins Γ A) (hB : Set.MapsTo S.out Γ B) (qL : X → U) (qR : Y → V) :
    (fun m => (qL (S.ins m), qR (S.out m))) '' Γ = field S.ι S.κ qL qR A B ↔
      ∀ x ∈ A, ∀ y ∈ B, S.ι x = S.κ y → ∃ m ∈ Γ, qL (S.ins m) = qL x ∧ qR (S.out m) = qR y := by
  rw [Set.Subset.antisymm_iff, and_iff_right (image_pair_subset_field S hA hB qL qR)]
  constructor
  · intro h x hx y hy e
    obtain ⟨m, hm, e⟩ := h ⟨(x, y), ⟨hx, hy, e⟩, rfl⟩
    exact ⟨m, hm, Prod.ext_iff.1 e⟩
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy, e⟩, rfl⟩
    obtain ⟨m, hm, h₁, h₂⟩ := h x hx y hy e
    exact ⟨m, hm, Prod.ext h₁ h₂⟩

theorem image_pair_eq_field_of_amalg (hS : Amalg S) (qL : X → U) (qR : Y → V) :
    (fun m => (qL (S.ins m), qR (S.out m))) '' Γ = field S.ι S.κ qL qR (S.ins '' Γ) (S.out '' Γ) := by
  rw [image_pair_eq_field_iff S (Set.mapsTo_image _ _) (Set.mapsTo_image _ _)]
  rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ e
  obtain ⟨n, hn, h₁, h₂⟩ := hS m hm m' hm' e
  exact ⟨n, hn, congrArg qL h₁, congrArg qR h₂⟩

theorem field_eq_join (ι : U → I) (κ : V → I) (qL : X → U) (qR : Y → V) (A : Set X) (B : Set Y) :
    field (ι ∘ qL) (κ ∘ qR) qL qR A B = join (qL '' A) (qR '' B) fun u v => ι u = κ v := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, e⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, e⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, e⟩
    exact ⟨(x, y), ⟨hx, hy, e⟩, rfl⟩

end Family

section WindowSystem

variable {X ι W T U U' : Type} (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (σ : X → T) (a : X → U) (b : X → U')
  (L R D : Set ι)

theorem image_J_eq_admV : (fun x => (a x, b x)) '' J Γ π E D =
    {p | AdmV (fun x : Γ => a x) (fun x : Γ => b x) id id (fun x => viol π E x) p.1 p.2 D} := by
  ext ⟨u, v⟩
  simp [AdmV, mem_J_iff_viol, and_assoc, and_comm]

theorem field_J_eq_composed : field σ σ a b (J Γ π E (D ∪ L)) (J Γ π E (D ∪ R)) =
    {p | Composed (fun x : Γ => σ x) (fun x => a x) (fun x => viol π E x \ L)
      (fun x : Γ => σ x) (fun x => b x) (fun x => viol π E x \ R) p.1 p.2 D} := by
  ext ⟨u, v⟩
  simp only [field_eq_comp, comp, rel, Composed, AdmS, Set.mem_image, mem_J_iff_viol, Set.mem_ofPred_eq, Prod.mk.injEq,
    Subtype.exists, Set.sdiff_subset_iff, Set.union_comm D, exists_prop]
  simp only [and_assoc, and_comm, and_left_comm]

theorem forall_cut_eq_iff : (∀ D, (fun x => (a x, b x)) '' J Γ π E D =
      field σ σ a b (J Γ π E (D ∪ L)) (J Γ π E (D ∪ R))) ↔
    GlueCondV (fun x : Γ => σ x) (fun x => a x) (fun x => viol π E x \ L) (fun x : Γ => σ x) (fun x => b x)
      (fun x => viol π E x \ R) id id fun x => viol π E x := by
  rw [← complete_iff_glueCondV]
  simp only [image_J_eq_admV, field_J_eq_composed, Set.ext_iff, Prod.forall, Set.mem_ofPred_eq]
  refine ⟨fun h u v D => (h D u v).2, fun h D u v =>
    ⟨sound_of_superset _ _ _ _ _ _ _ _ _ (fun _ => rfl) fun w => ?_, h u v D⟩⟩
  exact Set.union_subset Set.sdiff_subset Set.sdiff_subset

end WindowSystem

section Configurations

variable {K V ι W T U U' : Type} (side : K → Side) {Γ : Set (K → V)}

theorem image_restrict_eq_field_iff {A B C : Set (K → V)} (hA : C ⊆ A) (hB : C ⊆ B) :
    let a := fun (x : K → V) (k : {k // side k ≠ Side.R}) => x k
    let b := fun (x : K → V) (k : {k // side k ≠ Side.L}) => x k
    (fun x => (a x, b x)) '' C = field (restrictSep side) (restrictSep side) a b A B ↔
      ∀ x ∈ A, ∀ y ∈ B, (∀ k, side k = Side.S → x k = y k) → glue side x y ∈ C := by
  intro a b
  refine (image_pair_eq_field_iff ⟨id, id, restrictSep side, restrictSep side, fun _ _ => rfl⟩ hA hB a b).trans ?_
  refine forall₄_congr fun x _ y _ => (imp_congr_left (restrictSep_eq_iff side x y)).trans (forall_congr' fun hS => ?_)
  constructor
  · rintro ⟨w, hw, h₁, h₂⟩
    convert hw using 1
    funext k
    by_cases hk : side k = Side.R
    · exact (glue_right side x y hS k (by simp [hk])).trans (congrFun h₂ ⟨k, by simp [hk]⟩).symm
    · exact (glue_left side x y k hk).trans (congrFun h₁ ⟨k, hk⟩).symm
  · exact fun h => ⟨_, h, funext fun k => glue_left side x y k k.2, funext fun k => glue_right side x y hS k k.2⟩

theorem image_pair_eq_field_of_glue {A B C : Set (K → V)} (hA : C ⊆ A) (hB : C ⊆ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, (∀ k, side k = Side.S → x k = y k) → glue side x y ∈ C)
    (σ : (K → V) → T) (hσ : ∀ x y, σ x = σ y → ∀ k, side k = Side.S → x k = y k)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y) :
    (fun x => (a x, b x)) '' C = field σ σ a b A B :=
  (image_pair_eq_field_iff ⟨id, id, σ, σ, fun _ _ => rfl⟩ hA hB a b).2 fun x hx y hy e =>
    ⟨_, h x hx y hy (hσ x y e), ha _ _ (glue_left side x y), hb _ _ (glue_right side x y (hσ x y e))⟩

theorem crossing_window_breaks :
    let π : Unit → (Bool → Bool) → Bool → Bool := fun _ x => x
    let E : Unit → Set (Bool → Bool) := fun _ => {x | x false = x true}
    let σ : (Bool → Bool) → Unit := fun _ => ()
    (false, true) ∉ (fun x : Bool → Bool => (x false, x true)) '' J Set.univ π E ∅ ∧
      (false, true) ∈ field σ σ (fun x : Bool → Bool => x false) (fun x => x true)
        (J Set.univ π E (∅ ∪ {_i | ¬ True})) (J Set.univ π E (∅ ∪ {_i | True})) := by
  intro π E σ
  refine ⟨?_, (fun _ => false, fun _ => true), ⟨⟨trivial, fun _ _ => rfl⟩, ⟨trivial, fun _ h => ?_⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, e⟩
    have : x false = x true := hx () (by simp)
    simp_all
  · simp at h

theorem constant_readings_exact :
    let Γ : Set (Bool → Bool) := {x | x false = x true}
    let k : (Bool → Bool) → Unit := fun _ => ()
    ¬ GlueClosed bside Γ ∧ (fun x => (k x, k x)) '' Γ = field k k k k Γ Γ := by
  intro Γ k
  refine ⟨fun h => ?_, ?_⟩
  · simpa [Γ, glue, bside] using h (fun _ => false) rfl (fun _ => true) rfl (by simp [bside])
  · exact (image_pair_eq_field_iff ⟨id, id, k, k, fun _ _ => rfl⟩ (Set.mapsTo_id Γ) (Set.mapsTo_id Γ) k k).2
      fun x hx _ _ _ => ⟨x, hx, rfl, rfl⟩

end Configurations

end Cascade.Withdrawal.Cuts.TwoNode

namespace Cascade.Withdrawal.Cuts.Composition.Limits

theorem sound_iff_dominated {XL XR W T U V C : Type*} (σL : XL → T) (qL : XL → U) (vL : XL → Set C) (σR : XR → T)
    (qR : XR → V) (vR : XR → Set C) (rL : W → XL) (rR : W → XR) (viol : W → Set C) :
    (∀ u v D, AdmV qL qR rL rR viol u v D → Composed σL qL vL σR qR vR u v D) ↔
      ∀ w, ∃ x y, σL x = σR y ∧ qL x = qL (rL w) ∧ qR y = qR (rR w) ∧ vL x ∪ vR y ⊆ viol w := by
  constructor
  · intro h w
    obtain ⟨_, ⟨x, rfl, h₁, h₂⟩, y, h₃, h₄, h₅⟩ := h _ _ (viol w) ⟨w, rfl, rfl, subset_rfl⟩
    exact ⟨x, y, h₃.symm, h₁, h₄, Set.union_subset h₂ h₅⟩
  · rintro h _ _ D ⟨w, rfl, rfl, hD⟩
    obtain ⟨x, y, h₁, h₂, h₃, h₄⟩ := h w
    exact ⟨_, ⟨x, rfl, h₂, (Set.subset_union_left.trans h₄).trans hD⟩, y, h₁.symm, h₃,
      (Set.subset_union_right.trans h₄).trans hD⟩

theorem exact_without_containment :
    let k {X : Type} : X → Unit := fun _ => ()
    let vL : Bool → Set Unit := fun x => {_c | x = true}
    let viol : Bool → Set Unit := fun w => {_c | w = false}
    (∀ u v D, AdmV k k id k viol u v D ↔ Composed k k vL k k (fun _ : Unit => ∅) u v D) ∧
      ¬ vL true ⊆ viol true ∧ ¬ viol false ⊆ vL false := by
  intro k vL viol
  refine ⟨fun u v D => ⟨(sound_iff_dominated ..).2 (fun w => ⟨false, (), by simp [k, vL]⟩) u v D,
    (complete_iff_glueCondV ..).2 (fun x y _ => ⟨true, by simp [k, viol]⟩) u v D⟩, ?_, ?_⟩ <;> simp [vL, viol]

end Cascade.Withdrawal.Cuts.Composition.Limits
