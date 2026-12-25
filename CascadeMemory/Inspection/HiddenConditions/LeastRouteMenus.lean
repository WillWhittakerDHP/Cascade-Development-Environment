import CascadeMemory.Inspection.HiddenConditions.RouteCriterion
import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# When a least exact menu of monitored routes exists

A menu taken from the full routes is exact on the admitted passing sets iff it holds a passing route wherever one
passes, since a passing monitored route is always a leak (`exact_iff_detects`): it has to meet the set of passing routes
of each leaking case (`exact_iff_hitting`).  A route lies in every exact menu iff somewhere it is the only one passing
(`mem_every_exact_iff`).  These routes form the least exact menu if they are exact, and otherwise there is none
(`isLeast_exact_iff`).  No finiteness is assumed.

When two single-member routes pass only together and do pass somewhere, either alone is exact, so there is no least
exact menu (`correlated_routes_exact`).  Two labels of one route, a route being its set of members, can also stand in
for each other: all labels but either one of the two give an exact menu, and when that route is forced there is no least
exact menu of labels (`no_least_label_menu`).  If the routes have a least exact menu, the labels have one iff no two
labels name the same route of it (`exists_least_label_menu_iff`).

Exactness is a hitting condition, while a menu of tests, route `r` reading whether `r` passes, has to separate the
pairs of cases with different answers.  An exact menu is sufficient as a menu of tests
(`sufficient_of_exact`), but not conversely: when the two routes `{false}` and `{true}` are admitted only as the passing
sets `{false}` and `{true}`, every admitted case leaks, so no test is needed, yet only both routes together are exact
(`exact_not_sufficient_converse`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

variable {P : Type*} {full adm : Set (Set P)}

/-- `seen` is taken from the full routes and leaks at the same admitted passing sets. -/
def Exact (full adm seen : Set (Set P)) : Prop := seen ⊆ full ∧ ∀ w ∈ adm, leaks full w ↔ leaks seen w

/-- The routes that are the only one passing at some admitted passing set. -/
def forced (full adm : Set (Set P)) : Set (Set P) := {r | ∃ w ∈ adm, {s | s ∈ full ∧ s ⊆ w} = {r}}

theorem exact_iff_detects {seen : Set (Set P)} :
    Exact full adm seen ↔ seen ⊆ full ∧ ∀ w ∈ adm, leaks full w → leaks seen w :=
  and_congr_right fun h => forall₂_congr fun _ _ => ⟨Iff.mp, fun e => ⟨e, fun ⟨s, hs, hw⟩ => ⟨s, h hs, hw⟩⟩⟩

theorem exact_iff_hitting {seen : Set (Set P)} :
    Exact full adm seen ↔ seen ∈ Sufficiency.PointDetermination.hitting
      {F | F.Nonempty ∧ ∃ w ∈ adm, F = {r | r ∈ full ∧ r ⊆ w}} full := by
  refine exact_iff_detects.trans (and_congr_right fun h => ⟨?_, fun H w hw ⟨r, hr⟩ => ?_⟩)
  · rintro H _ ⟨⟨r, hr⟩, w, hw, rfl⟩
    obtain ⟨s, hs, hsw⟩ := H w hw ⟨r, hr⟩
    exact ⟨s, ⟨h hs, hsw⟩, hs⟩
  · obtain ⟨s, hs, hs'⟩ := H _ ⟨⟨r, hr⟩, w, hw, rfl⟩
    exact ⟨s, hs', hs.2⟩

theorem mem_every_exact_iff {r : Set P} : (∀ seen, Exact full adm seen → r ∈ seen) ↔ r ∈ forced full adm := by
  have h := Sufficiency.PointDetermination.sInter_hitting_eq_forced
    (𝒜 := {F | F.Nonempty ∧ ∃ w ∈ adm, F = {r | r ∈ full ∧ r ⊆ w}}) (U := full)
    fun A ⟨hne, w, _, e⟩ => ⟨e ▸ fun _ h => h.1, hne⟩
  simp only [exact_iff_hitting]
  exact (Set.ext_iff.1 h r).trans
    ⟨fun ⟨_, w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨⟨r, rfl⟩, w, hw, e.symm⟩⟩

theorem isLeast_exact_iff {seen : Set (Set P)} :
    IsLeast {s | Exact full adm s} seen ↔ seen = forced full adm ∧ Exact full adm seen := by
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨Set.Subset.antisymm (fun r hr => mem_every_exact_iff.1 fun s hs => hl hs hr)
      fun r hr => mem_every_exact_iff.2 hr _ h, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, fun s hs r hr => mem_every_exact_iff.2 hr s hs⟩

theorem sufficient_of_exact {Q : Type} {full adm seen : Set (Set Q)} (h : Exact full adm seen) :
    Choice.Transversal.Sufficient (_root_.Inquiry.Resolution.partIssue (leaks full)) (fun r w => r ⊆ w) seen adm := by
  rw [Choice.Transversal.sufficient_partIssue_iff]
  have key : ∀ w ∈ adm, ∀ w' ∈ adm, leaks full w → ¬ leaks full w' → ∃ r ∈ seen, (r ⊆ w) ≠ (r ⊆ w') := by
    intro w hw w' hw' hl hl'
    obtain ⟨r, hr, hrw⟩ := ((h.2 w hw).1 hl)
    exact ⟨r, hr, fun e => hl' ((h.2 w' hw').2 ⟨r, hr, e ▸ hrw⟩)⟩
  intro w hw w' hw' hne
  by_cases hl : leaks full w
  · exact key w hw w' hw' hl fun hl' => hne (propext ⟨fun _ => hl', fun _ => hl⟩)
  · have hl' : leaks full w' := by_contra fun hl' => hne (propext ⟨fun h => (hl h).elim, fun h => (hl' h).elim⟩)
    exact (key w' hw' w hw hl' hl).imp fun r ⟨hr, hne⟩ => ⟨hr, Ne.symm hne⟩

theorem exact_not_sufficient_converse :
    let full : Set (Set Bool) := {{false}, {true}}
    Choice.Transversal.Sufficient (_root_.Inquiry.Resolution.partIssue (leaks full)) (fun r w => r ⊆ w) ∅ full ∧
      ∀ seen, Exact full full seen ↔ seen = full := by
  intro full
  have hl : ∀ w ∈ full, leaks full w := fun w hw => ⟨w, hw, subset_rfl⟩
  refine ⟨(Choice.Transversal.sufficient_partIssue_iff _).2 fun w hw w' hw' hne =>
    (hne (propext ⟨fun _ => hl w' hw', fun _ => hl w hw⟩)).elim, fun seen => ⟨fun h => ?_, ?_⟩⟩
  · refine h.1.antisymm fun r hr => ?_
    obtain ⟨s, hs, hsr⟩ := (h.2 r hr).1 (hl r hr)
    have : s = r := by
      rcases h.1 hs with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all
    exact this ▸ hs
  · rintro rfl
    exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem correlated_routes_exact {P : Type*} {a b : P} {adm : Set (Set P)} (hab : a ≠ b)
    (h : ∀ w ∈ adm, a ∈ w ↔ b ∈ w) (hp : ∃ w ∈ adm, a ∈ w) :
    Exact {{a}, {b}} adm {{a}} ∧ Exact {{a}, {b}} adm {{b}} ∧
      ¬ ∃ seen, IsLeast {s | Exact {{a}, {b}} adm s} seen := by
  have ha : Exact {{a}, {b}} adm {{a}} := ⟨by simp, fun w hw => by simp [leaks, h w hw]⟩
  have hb : Exact {{a}, {b}} adm {{b}} := ⟨by simp, fun w hw => by simp [leaks, h w hw]⟩
  refine ⟨ha, hb, fun ⟨seen, hs, hl⟩ => ?_⟩
  obtain ⟨w, hw, haw⟩ := hp
  obtain ⟨s, hs', -⟩ := (hs.2 w hw).1 ⟨{a}, by simp, by simpa using haw⟩
  exact hab (Set.singleton_injective ((hl ha hs').symm.trans (hl hb hs')))

theorem no_least_label_menu {P I : Type*} {support : I → Set P} {adm : Set (Set P)} {i j : I} (hij : i ≠ j)
    (h : support i = support j) (hi : support i ∈ forced (Set.range support) adm) :
    Exact (Set.range support) adm (support '' {i}ᶜ) ∧ Exact (Set.range support) adm (support '' {j}ᶜ) ∧
      ¬ ∃ T, IsLeast {T | Exact (Set.range support) adm (support '' T)} T := by
  have key : ∀ k l, k ≠ l → support k = support l → Exact (Set.range support) adm (support '' {k}ᶜ) := by
    intro k l hkl e
    have : support '' {k}ᶜ = Set.range support := by
      refine (Set.image_subset_range _ _).antisymm ?_
      rintro _ ⟨m, rfl⟩
      by_cases hm : m = k
      · exact ⟨l, hkl.symm, hm ▸ e.symm⟩
      · exact ⟨m, hm, rfl⟩
    exact this ▸ ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  refine ⟨key i j hij h, key j i hij.symm h.symm, fun ⟨T, hT, hl⟩ => ?_⟩
  obtain ⟨k, hk, e⟩ := mem_every_exact_iff.2 hi _ hT
  by_cases hki : k = i
  · exact hl (key i j hij h) hk hki
  · exact hl (key k i hki e) hk rfl

theorem exists_least_label_menu_iff {P I : Type*} {support : I → Set P} {adm : Set (Set P)} {M : Set (Set P)}
    (hM : IsLeast {T | Exact (Set.range support) adm T} M) :
    (∃ T, IsLeast {T | Exact (Set.range support) adm (support '' T)} T) ↔ Set.InjOn support (support ⁻¹' M) := by
  constructor
  · rintro ⟨T, hT, hl⟩ i hi j hj e
    have hf : ∀ {k}, support k ∈ M → support k ∈ forced (Set.range support) adm := fun hk =>
      mem_every_exact_iff.1 fun _ h => hM.2 h hk
    by_contra hij
    exact (no_least_label_menu hij e (hf hi)).2.2 ⟨T, hT, hl⟩
  · intro h
    have hMr : M ⊆ Set.range support := hM.1.1
    refine ⟨support ⁻¹' M, ?_, fun T hT i hi => ?_⟩
    · rw [Set.mem_setOf_eq, Set.image_preimage_eq_of_subset hMr]
      exact hM.1
    · obtain ⟨j, hj, e⟩ := hM.2 hT hi
      exact h (show support j ∈ M from e ▸ hi) hi e ▸ hj

end Cascade.Inspection.HiddenConditions.RouteCriterion
