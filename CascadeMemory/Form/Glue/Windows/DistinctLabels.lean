import CascadeMemory.Form.Glue.Windows.ExposingFamilies

/-!
# How many finite windows expose distinct labels

All windows are finite.  With injective labels in `ℕ` as local sets, each local reading extends compatibly over any
countable family of windows (`Agreement.Rejoining.Examples.Uncountable.extends_over_countable`).  On an uncountable set
the least refuting family and the least one exposing any local reading have size `ℵ₁` (`least_sizes_injective`).

With a switch added, the readings are: switch off and the default at every point, or switch on and distinct labels from
an infinite set `L`.  The report is compatible, and every reading with the switch off extends to a whole.  When `L` has
fewer members than the set has points, the least family exposing a reading with the switch on has the size of the
successor of `#L`.  So the cover, the value types and the reading do not determine it: on `ℵ₂` points it can be the
least size of a family that is not countably covered or, strictly above it, that of a cofinal family.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Examples.Uncountable

open Form.Glue.Windows JoinDependency ExactRealization
open Factorization (W W_cover)
open FiniteLocalSets (W_directed)
open ExposingFamilies (not_exposes_of_countablyCovered countablyCovered_of_countable)

variable {Q : Type}

/-- On each window: injective `ℕ`-labellings. -/
def inj (F : Finset Q) : Set (W F → ℕ) := {x | Function.Injective x}

theorem inj_eq_codes (F : Finset Q) : inj F = codes (V := fun _ : Q => ℕ) (fun _ _ => .refl ℕ) (W F) := by
  have : Infinite ℕ := inferInstance
  ext x
  exact ⟨fun h => ⟨x, fun _ _ => rfl, fun _ _ _ _ e => h e⟩,
    fun ⟨l, h, hl⟩ p q e => hl p q this this ((h p this).symm.trans (e.trans (h q this)))⟩

theorem compatible : PairwiseCompatible (V := fun _ : Q => ℕ) W inj := fun F G => by
  rw [inj_eq_codes, inj_eq_codes]
  exact (codes_image _ Set.inter_subset_left F.finite_toSet).trans
    (codes_image _ Set.inter_subset_right G.finite_toSet).symm

theorem extends_over_countable {J : Set (Finset Q)} (hJ : J.Countable) (F : Finset Q) {z : W F → ℕ} (hz : z ∈ inj F) :
    ∃ g : Q → ℕ, res (W F) g = z ∧ ∀ K ∈ J, res (W K) g ∈ inj K := by
  classical
  exact not_not.1 (not_exposes_of_countablyCovered W_directed W_cover compatible hz (countablyCovered_of_countable hJ))

end Cascade.Agreement.Rejoining.Examples.Uncountable

namespace Cascade.Form.Glue.Windows.DistinctLabels

open JoinDependency ExactRealization ExposingFamilies Cardinal

variable {X A : Type}

theorem pairs_refute {B : Type} {Y : Set X} (h : #B < #Y) (f : X → B) :
    ¬ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Set.InjOn f {x, y} := fun hf =>
  h.not_ge <| mk_le_of_injective (f := fun y : Y => f y) fun a b hab => by_contra fun hne =>
    hne (Subtype.ext (hf a a.2 b b.2 (fun h => hne (Subtype.ext h)) (by simp) (by simp) hab))

theorem exists_pairs_refuting {B : Type} (h : #B < #X) :
    ∃ J : Set (Finset X), #J ≤ max ℵ₀ (Order.succ #B) ∧ ∀ f : X → B, ¬ ∀ K ∈ J, Set.InjOn f K := by
  classical
  obtain ⟨Y, hY⟩ := le_mk_iff_exists_set.1 (Order.succ_le_of_lt h)
  refine ⟨Set.range fun a : Y × Y => {a.1.1, a.2.1}, mk_range_le.trans ?_, fun f hf => ?_⟩
  · simpa [hY, or_comm] using mul_le_max (#Y) (#Y)
  · exact pairs_refute (hY ▸ Order.lt_succ (#B)) f fun x hx y hy _ => by
      simpa using hf _ ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

open Agreement.Rejoining Factorization FiniteLocalSets Examples.Uncountable in
theorem least_sizes_injective [Uncountable X] [DecidableEq X] {F : Finset X} {z : W F → ℕ} (hz : z ∈ inj F) :
    leastSize (fun J => ¬ ∃ g : X → ℕ, ∀ K ∈ J, res (V := fun _ => ℕ) (W K) g ∈ inj K) = (ℵ₁ : Cardinal) ∧
      leastSize (Exposes (V := fun _ => ℕ) W (inj (Q := X)) F z) = (ℵ₁ : Cardinal) := by
  have h1 := uncovered_le_exposing (V := fun _ => ℕ) W_directed W_cover compatible hz
  rw [(least_sizes_of_finite (U := W (Q := X)) W_directed W_cover fun F => F.finite_toSet).1] at h1
  have h2 := leastSize_anti (C := fun J => ¬ ∃ g : X → ℕ, ∀ K ∈ J, res (V := fun _ => ℕ) (W K) g ∈ inj K)
    (D := Exposes (V := fun _ => ℕ) W (inj (Q := X)) F z) fun J h ⟨g, hg⟩ => h ⟨g, hg.2⟩
  obtain ⟨J, hJ, h⟩ := exists_pairs_refuting (X := X) (B := ℕ) (by simp)
  have h3 : leastSize (fun J => ¬ ∃ g : X → ℕ, ∀ K ∈ J, res (V := fun _ => ℕ) (W K) g ∈ inj K) ≤ (ℵ₁ : Cardinal) :=
    (iInf₂_le J fun ⟨g, hg⟩ => h g fun K hK => Set.injOn_iff_injective.2 (hg K hK)).trans
      (WithTop.coe_le_coe.2 (hJ.trans (by simp [aleph0_le_aleph])))
  exact ⟨h3.antisymm (h1.trans h2), (h2.trans h3).antisymm h1⟩

/-! ## With a switch -/

/-- The switch `none` is on or off, and each point carries a value in `A`. -/
abbrev Value (X A : Type) : Option X → Type
  | none => Bool
  | some _ => A

/-- The switch and the points of `F`. -/
def window (F : Finset X) : Set (Option X) := {o | ∀ x ∈ o, x ∈ F}

/-- Switch off and the default `d` everywhere, or switch on and distinct labels from `L`. -/
def report (L : Set A) (d : A) (F : Finset X) : Set (∀ o : window F, Value X A o) :=
  {z | (z ⟨none, nofun⟩ = false ∧ ∀ x : F, z ⟨some x, by simp [window]⟩ = d) ∨
    (z ⟨none, nofun⟩ = true ∧ (∀ x : F, z ⟨some x, by simp [window]⟩ ∈ L) ∧
      Function.Injective fun x : F => (z ⟨some x, by simp [window]⟩ : A))}

theorem window_mono {F G : Finset X} : window F ⊆ window G ↔ F ⊆ G :=
  ⟨fun h x hx => h (a := some x) (by simpa [window] using hx) x rfl, fun h _ ho x hx => h (ho x hx)⟩

theorem directed_window : Directed (· ⊆ ·) (window (X := X)) := by
  classical
  exact fun F G => ⟨F ∪ G, window_mono.2 Finset.subset_union_left, window_mono.2 Finset.subset_union_right⟩

theorem window_cover (o : Option X) : ∃ F, o ∈ window F := by
  obtain _ | x := o
  · exact ⟨∅, nofun⟩
  · exact ⟨{x}, by simp [window]⟩

theorem finite_window (F : Finset X) : (window F).Finite := by
  classical
  refine (F.finite_toSet.image some |>.insert none).subset ?_
  rintro (_ | x) h
  · exact Or.inl rfl
  · exact Or.inr ⟨x, h x rfl, rfl⟩

theorem exists_labels {L : Set A} (hL : L.Infinite) (d : A) {F : Finset X} {z : ∀ o : window F, Value X A o}
    (hz : z ∈ report L d F) (hon : z ⟨none, nofun⟩ = true) {T : Set X} (hT : #T ≤ #L) :
    ∃ g : ∀ o, Value X A o, res (window F) g = z ∧ ∀ G : Finset X, ↑G ⊆ T → res (window G) g ∈ report L d G := by
  classical
  obtain ⟨-, hzL, hzi⟩ := hz.resolve_left (by simp [hon])
  have : Infinite L := hL.to_subtype
  let y : F → L := fun x => ⟨_, hzL x⟩
  have hy : #((Set.range y)ᶜ : Set L) = #L := mk_compl_of_infinite _
    ((lt_aleph0_iff_set_finite.2 (Set.finite_range y)).trans_le (aleph0_le_mk L))
  obtain ⟨f⟩ : Nonempty (T ↪ ((Set.range y)ᶜ : Set L)) := by rwa [← le_def, hy]
  let u : X → A := fun x => if h : x ∈ F then y ⟨x, h⟩ else if h : x ∈ T then f ⟨x, h⟩ else d
  refine ⟨fun | none => true | some x => u x, funext fun ⟨o, ho⟩ => ?_, fun G hG => Or.inr ⟨rfl, fun x => ?_, ?_⟩⟩
  · obtain _ | x := o
    · exact hon.symm
    · have hx : x ∈ F := ho x rfl
      simp [res, u, y, hx]
  · by_cases h : x.1 ∈ F <;> simp [res, u, h, hG x.2]
  · intro a b hab
    have hne : ∀ (p : F) (q : T), (y p : A) ≠ (f q : L) := fun p q h => (f q).2 ⟨p, Subtype.ext h⟩
    by_cases ha : a.1 ∈ F <;> by_cases hb : b.1 ∈ F <;>
      simp only [res, u, ha, hb, hG a.2, hG b.2, dite_true, dite_false] at hab
    · exact Subtype.ext (Subtype.mk.inj (hzi hab))
    · exact (hne _ _ hab).elim
    · exact (hne _ _ hab.symm).elim
    · exact Subtype.ext (Subtype.mk.inj (f.injective (Subtype.ext (Subtype.ext hab))))

theorem off_extends (L : Set A) (d : A) {F : Finset X} {z : ∀ o : window F, Value X A o} (hz : z ∈ report L d F)
    (hoff : z ⟨none, nofun⟩ = false) :
    ∃ g : ∀ o, Value X A o, (∀ G, res (window G) g ∈ report L d G) ∧ res (window F) g = z := by
  refine ⟨fun | none => false | some _ => d, fun G => Or.inl ⟨rfl, fun _ => rfl⟩, funext fun ⟨o, ho⟩ => ?_⟩
  obtain _ | x := o
  · exact hoff.symm
  · exact ((hz.resolve_right (by simp [hoff])).2 ⟨x, ho x rfl⟩).symm

theorem compatible {L : Set A} (hL : L.Infinite) (d : A) : PairwiseCompatible window (report (X := X) L d) := by
  refine (pairwise_iff_subCompatible directed_window _).2 fun F G h => Set.Subset.antisymm ?_ fun z hz => ?_
  · have h' := window_mono.1 h
    rintro _ ⟨z, hz, rfl⟩
    exact hz.imp (fun hz => ⟨hz.1, fun x => hz.2 ⟨x, h' x.2⟩⟩) fun hz => ⟨hz.1, fun x => hz.2.1 ⟨x, h' x.2⟩,
      fun a b hab => Subtype.ext (Subtype.mk.inj (hz.2.2 (a₁ := ⟨a, h' a.2⟩) (a₂ := ⟨b, h' b.2⟩) hab))⟩
  · obtain hoff | hon := Bool.eq_false_or_eq_true (z ⟨none, nofun⟩) |>.symm
    · obtain ⟨g, hg, rfl⟩ := off_extends L d hz hoff
      exact ⟨_, hg G, rfl⟩
    · obtain ⟨g, rfl, hg⟩ := exists_labels hL d hz hon (T := G)
        ((lt_aleph0_of_finite G).le.trans (aleph0_le_mk_iff.2 hL.to_subtype))
      exact ⟨_, hg G subset_rfl, rfl⟩

theorem least_exposing_size {L : Set A} (hL : L.Infinite) (hLX : #L < #X) (d : A) {F : Finset X}
    {z : ∀ o : window F, Value X A o} (hz : z ∈ report L d F) (hon : z ⟨none, nofun⟩ = true) :
    leastSize (Exposes window (report L d) F z) = (Order.succ #L : Cardinal) := by
  have hL' : ℵ₀ ≤ #L := aleph0_le_mk_iff.2 hL.to_subtype
  refine le_antisymm ?_ (le_iInf₂ fun J hJ => WithTop.coe_le_coe.2 ?_)
  · obtain ⟨J, hJ, h⟩ := exists_pairs_refuting hLX
    refine (iInf₂_le J ?_).trans (WithTop.coe_le_coe.2 (hJ.trans_eq (max_eq_right (hL'.trans (Order.le_succ _)))))
    rintro ⟨g, rfl, hg⟩
    have hg' : ∀ K ∈ J, (∀ x : K, (g (some x) : A) ∈ L) ∧ Function.Injective fun x : K => (g (some x) : A) :=
      fun K hK => ((hg K hK).resolve_left fun h => Bool.false_ne_true (h.1.symm.trans hon)).2
    classical
    obtain ⟨a, ha⟩ := hL.nonempty
    refine h (fun x => if h : g (some x) ∈ L then ⟨g (some x), h⟩ else ⟨a, ha⟩) fun K hK x hx y hy hxy => ?_
    simp only [(hg' K hK).1 ⟨x, hx⟩, (hg' K hK).1 ⟨y, hy⟩, dite_true] at hxy
    exact Subtype.mk.inj ((hg' K hK).2 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.mk.inj hxy))
  · refine Order.succ_le_of_lt (not_le.1 fun h => hJ ?_)
    obtain ⟨g, hg, hT⟩ := exists_labels hL d hz hon (T := ⋃ K ∈ J, ↑K) <|
      (mk_biUnion_le _ _).trans <| (mul_le_mul' h (ciSup_le' fun K => (lt_aleph0_of_finite _).le)).trans
        (mul_aleph0_eq hL').le
    exact ⟨g, hg, fun K hK => hT K (Set.subset_biUnion_of_mem (u := fun K : Finset X => (K : Set X)) hK)⟩

theorem cover_does_not_determine (hX : #X = ℵ_ 2) (hA : #A = ℵ₁) (d : A) {L : Set A} (hL : L.Infinite)
    (hc : L.Countable) {F : Finset X} {z : ∀ o : window F, Value X A o} (hz : z ∈ report L d F)
    (hon : z ⟨none, nofun⟩ = true) :
    leastSize (Exposes window (report L d) F z) = leastSize (¬ CountablyCovered (window (X := X)) ·) ∧
      leastSize (Exposes window (report Set.univ d) F z) = leastSize (Cofinal (window (X := X))) ∧
      leastSize (¬ CountablyCovered (window (X := X)) ·) < leastSize (Cofinal (window (X := X))) := by
  have h12 : (ℵ₁ : Cardinal.{0}) < ℵ_ 2 := aleph_lt_aleph.2 one_lt_two
  have hsucc : Order.succ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 := by
    rw [succ_aleph, one_add_one_eq_two]
  have hL' : #L = ℵ₀ := (le_aleph0_iff_set_countable.2 hc).antisymm (aleph0_le_mk_iff.2 hL.to_subtype)
  have hP : #(Option X) = ℵ_ 2 := by rw [mk_option, hX, add_one_eq (aleph0_le_aleph 2)]
  have : Uncountable (Option X) := aleph0_lt_mk_iff.1 (hP ▸ (aleph0_lt_aleph_one.trans h12))
  have : Infinite A := infinite_iff.2 (hA ▸ aleph0_lt_aleph_one.le)
  obtain ⟨h1, h2⟩ := least_sizes_of_finite directed_window window_cover (finite_window (X := X))
  rw [h1, h2, hP, least_exposing_size hL (by rw [hL', hX]; exact aleph0_lt_aleph_one.trans h12) d hz hon, hL',
    succ_aleph0, least_exposing_size Set.infinite_univ (by rwa [mk_univ, hA, hX]) d
      (hz.imp id fun h => ⟨h.1, fun _ => trivial, h.2.2⟩) hon, mk_univ, hA, hsucc]
  exact ⟨rfl, rfl, WithTop.coe_lt_coe.2 h12⟩

end Cascade.Form.Glue.Windows.DistinctLabels
