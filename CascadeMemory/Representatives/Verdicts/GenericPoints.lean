import CascadeMemory.Observation.FibreConstancy.QuestionTopology
import CascadeMemory.Representatives.Verdicts.Basic
import Mathlib.Topology.Order.Category.FrameAdjunction

/-!
# When some situation decides what is possible in a family

The verdict "possible in `Γ`" reads conjunctions of questions of `Qs` as conjunctions exactly when `Γ` is pairwise
directed on `Qs` (`pairDirected_iff_poss_and`).  The other results say when it is the reading of a single situation, a
member of `M` that need not lie in `Γ`.

* Let the sets where the questions of `Qs` hold, with the whole space, be a basis of a topology on the situations, as
  they are for the topology they generate when `Qs` is closed under conjunction.  A nonempty `Γ` is pairwise directed
  iff it is irreducible (`pairDirected_iff_isIrreducible`), and `t` decides iff it is a generic point of the closure of
  `Γ` (`decides_iff_isGenericPoint`).  Every nonempty directed family has a deciding situation iff the space is
  quasi-sober (`quasiSober_iff_decides_of_pairDirected`).  In any space, `Γ` is irreducible iff the closure of its image
  in the sobrification has a generic point that reads the open sets as `Γ` does
  (`isIrreducible_iff_exists_isGenericPoint`).
* If the questions are clopen in a compact topology, some situation decides iff every finite set of the questions is
  answered as `Γ` answers it by some situation (`exists_decides_iff_finite`), whether or not `Qs` is closed under
  conjunction.  If it is, and `Γ` is nonempty, some situation decides iff `Γ` is pairwise directed
  (`exists_decides_iff_of_compactSpace`).
* If `Γ` is nonempty and compact in a topology in which the questions are closed, and `Qs` is closed under conjunction,
  a member decides iff `Γ` is pairwise directed (`exists_member_decides_iff_of_isCompact`).  So it is for finite
  nonempty `Γ` (`exists_member_decides_iff`), and not for every infinite one
  (`Examples.NaturalThresholds.member_vs_constructed`).
* `Examples.NaturalThresholds.top_decides`: the point at infinity decides the lower bounds `n ≤ ·` over the natural
  numbers and lies below none of them.
-/

set_option autoImplicit false

namespace Cascade.Representatives

open Set TopologicalSpace Observation.FibreConstancy

variable {M Q : Type*} {sat : M → Q → Prop} {Γ : Set M} {Qs : Set Q}

theorem pairDirected_iff_poss_and (and : Q → Q → Q) (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r) :
    PairDirected sat Γ Qs ↔
      ∀ q ∈ Qs, ∀ r ∈ Qs, (Poss sat Γ (and q r) ↔ Poss sat Γ q ∧ Poss sat Γ r) := by
  simp only [PairDirected, Poss, hsat]
  exact forall₄_congr fun q _ r _ => ⟨fun h => ⟨fun ⟨x, hx, hq, hr⟩ => ⟨⟨x, hx, hq⟩, x, hx, hr⟩, fun h' => h h'.1 h'.2⟩,
    fun h hq hr => h.2 ⟨hq, hr⟩⟩

section Basis
variable [TopologicalSpace M]

theorem pairDirected_iff_isIrreducible (hB : IsTopologicalBasis (insert univ ((fun q => {x | sat x q}) '' Qs)))
    (hne : Γ.Nonempty) : PairDirected sat Γ Qs ↔ IsIrreducible Γ := by
  constructor
  · refine fun hD => ⟨hne, fun U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩ => ?_⟩
    obtain ⟨_, rfl | ⟨q, hq, rfl⟩, hxq, hqU⟩ := hB.exists_subset_of_mem_open hxU hU
    · exact ⟨y, hy, hqU trivial, hyV⟩
    obtain ⟨_, rfl | ⟨r, hr, rfl⟩, hyr, hrV⟩ := hB.exists_subset_of_mem_open hyV hV
    · exact ⟨x, hx, hxU, hrV trivial⟩
    obtain ⟨z, hz, hzq, hzr⟩ := hD q hq r hr ⟨x, hx, hxq⟩ ⟨y, hy, hyr⟩
    exact ⟨z, hz, hqU hzq, hrV hzr⟩
  · exact fun h q hq r hr => h.2 _ _ (hB.isOpen (.inr ⟨q, hq, rfl⟩)) (hB.isOpen (.inr ⟨r, hr, rfl⟩))

theorem decides_iff_isGenericPoint (hB : IsTopologicalBasis (insert univ ((fun q => {x | sat x q}) '' Qs)))
    (hne : Γ.Nonempty) {t : M} : Decides sat Γ Qs (sat t) ↔ IsGenericPoint t (closure Γ) := by
  rw [← decides_open_iff]
  refine ⟨fun h U hU => ⟨fun ⟨x, hx, hxU⟩ => ?_, fun ht => ?_⟩, fun h q hq => h _ (hB.isOpen (.inr ⟨q, hq, rfl⟩))⟩
  · obtain ⟨_, rfl | ⟨q, hq, rfl⟩, hxq, hqU⟩ := hB.exists_subset_of_mem_open hxU hU
    exacts [hqU trivial, hqU ((h q hq).1 ⟨x, hx, hxq⟩)]
  · obtain ⟨_, rfl | ⟨q, hq, rfl⟩, htq, hqU⟩ := hB.exists_subset_of_mem_open ht hU
    · exact hne.imp fun x hx => ⟨hx, hqU trivial⟩
    · exact ((h q hq).2 htq).imp fun x hx => ⟨hx.1, hqU hx.2⟩

theorem quasiSober_iff_decides_of_pairDirected
    (hB : IsTopologicalBasis (insert univ ((fun q => {x | sat x q}) '' Qs))) :
    QuasiSober M ↔ ∀ Γ : Set M, Γ.Nonempty → PairDirected sat Γ Qs → ∃ t, Decides sat Γ Qs (sat t) := by
  simp only [quasiSober_iff_decides, decides_open_iff]
  refine forall_congr' fun Γ => ⟨fun h hne hD => ?_, fun h hi => ?_⟩
  · simpa only [decides_iff_isGenericPoint hB hne] using h ((pairDirected_iff_isIrreducible hB hne).1 hD)
  · simpa only [decides_iff_isGenericPoint hB hi.1] using h hi.1 ((pairDirected_iff_isIrreducible hB hi.1).2 hi)

theorem isIrreducible_iff_exists_isGenericPoint :
    IsIrreducible Γ ↔ ∃ p : Locale.PT (Opens M),
      (∀ U, p U ↔ (Γ ∩ U).Nonempty) ∧ IsGenericPoint p (closure (Locale.localePointOfSpacePoint M '' Γ)) := by
  have key (p : Locale.PT (Opens M)) : IsGenericPoint p (closure (Locale.localePointOfSpacePoint M '' Γ)) ↔
      ∀ U, p U ↔ (Γ ∩ U).Nonempty := by
    rw [← decides_open_iff]
    refine ⟨fun h U => (h _ ⟨U, rfl⟩).symm.trans ?_, ?_⟩
    · simp [Set.Nonempty]
    · rintro h _ ⟨U, rfl⟩
      exact .trans (by simp [Set.Nonempty]) (h U).symm
  simp only [key, and_self]
  constructor
  · refine fun h => ⟨⟨⟨⟨fun U => (Γ ∩ U).Nonempty, fun U V => propext ?_⟩, ?_⟩, fun S => ?_⟩, fun _ => Iff.rfl⟩
    · exact ⟨fun ⟨x, hx, hU, hV⟩ => ⟨⟨x, hx, hU⟩, x, hx, hV⟩, fun ⟨hU, hV⟩ => h.2 _ _ U.2 V.2 hU hV⟩
    · simpa using h.1
    · simp only [sSup_image, iSup_Prop_eq, Set.Nonempty, mem_inter_iff, SetLike.mem_coe, Opens.mem_sSup]
      exact propext ⟨fun ⟨x, hx, U, hU, hxU⟩ => ⟨U, hU, x, hx, hxU⟩, fun ⟨U, hU, x, hx, hxU⟩ => ⟨x, hx, U, hU, hxU⟩⟩
  · rintro ⟨p, hp⟩
    refine ⟨by simpa using (hp ⊤).1 (by simp), fun U V hU hV h1 h2 => ?_⟩
    refine (hp (⟨U, hU⟩ ⊓ ⟨V, hV⟩)).1 ?_
    rw [map_inf]
    exact ⟨(hp ⟨U, hU⟩).2 h1, (hp ⟨V, hV⟩).2 h2⟩

end Basis

section Compact
variable [TopologicalSpace M]

theorem exists_decides_iff_finite [CompactSpace M] (hQ : ∀ q ∈ Qs, IsClopen {x | sat x q}) :
    (∃ t, Decides sat Γ Qs (sat t)) ↔ ∀ L : Finset Q, ↑L ⊆ Qs → ∃ x, ∀ q ∈ L, (Poss sat Γ q ↔ sat x q) := by
  classical
  refine ⟨fun ⟨t, ht⟩ L hL => ⟨t, fun q hq => ht q (hL hq)⟩, fun h => ?_⟩
  have key : (⋂ q : Qs, {x | Poss sat Γ q ↔ sat x q}).Nonempty := by
    refine CompactSpace.iInter_nonempty (fun q => ?_) fun s => ?_
    · by_cases hq : Poss sat Γ q
      · simpa [hq] using (hQ q q.2).1
      · simp only [hq, false_iff]; exact (hQ q q.2).compl.1
    · obtain ⟨x, hx⟩ := h (s.image Subtype.val) (by simp)
      exact ⟨x, by simpa using hx⟩
  exact key.imp fun t ht q hq => mem_iInter.1 ht ⟨q, hq⟩

variable (and : Q → Q → Q) (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
  (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hne : Γ.Nonempty)
include hsat hcl hne

theorem exists_decides_iff_of_compactSpace [CompactSpace M] (hQ : ∀ q ∈ Qs, IsClopen {x | sat x q}) :
    (∃ t, Decides sat Γ Qs (sat t)) ↔ PairDirected sat Γ Qs := by
  classical
  refine ⟨fun ⟨t, h⟩ => pairDirected_of_decides and hsat hcl (fun q r hq hr => (hsat t q r).2 ⟨hq, hr⟩) h,
    fun hD => (exists_decides_iff_finite hQ).2 fun L hL => ?_⟩
  obtain ⟨x, hx, h⟩ := jointList_of_pairDirected and hsat hcl hne hD (L.filter (Poss sat Γ)).toList
    fun q hq => by simp at hq; exact ⟨hL hq.1, hq.2⟩
  exact ⟨x, fun q hq => ⟨fun hp => h q (by simp [hq, hp]), fun hs => ⟨x, hx, hs⟩⟩⟩

theorem exists_member_decides_iff_of_isCompact (hΓ : IsCompact Γ) (hQ : ∀ q ∈ Qs, IsClosed {x | sat x q}) :
    (∃ t ∈ Γ, Decides sat Γ Qs (sat t)) ↔ PairDirected sat Γ Qs := by
  classical
  refine ⟨fun ⟨t, _, h⟩ => pairDirected_of_decides and hsat hcl (fun q r hq hr => (hsat t q r).2 ⟨hq, hr⟩) h,
    fun hD => ?_⟩
  obtain ⟨t, ht, h⟩ := hΓ.inter_iInter_nonempty (fun q : {q ∈ Qs | Poss sat Γ q} => {x | sat x q})
    (fun q => hQ q q.2.1) fun s => by
      obtain ⟨x, hx, h⟩ := jointList_of_pairDirected and hsat hcl hne hD (s.toList.map Subtype.val)
        fun q hq => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq; exact q.2
      exact ⟨x, hx, by simpa using h⟩
  exact ⟨t, ht, fun q hq => ⟨fun hp => mem_iInter.1 h ⟨q, hq, hp⟩, fun hs => ⟨t, ht, hs⟩⟩⟩

end Compact

theorem exists_member_decides_iff (and : Q → Q → Q)
    (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hfin : Γ.Finite) (hne : Γ.Nonempty) :
    (∃ t ∈ Γ, Decides sat Γ Qs (sat t)) ↔ PairDirected sat Γ Qs := by
  let _ : TopologicalSpace M := ⊥
  have _ : DiscreteTopology M := ⟨rfl⟩
  exact exists_member_decides_iff_of_isCompact and hsat hcl hne hfin.isCompact fun _ _ => isClosed_discrete _

theorem Examples.NaturalThresholds.top_decides :
    Decides (fun (x : ℕ∞) (n : ℕ) => (n : ℕ∞) ≤ x) (range Nat.cast) univ (fun n => (n : ℕ∞) ≤ ⊤) ∧
      ∀ m ∈ range (Nat.cast : ℕ → ℕ∞), ¬ ⊤ ≤ m :=
  ⟨fun n _ => ⟨fun _ => le_top, fun _ => ⟨n, ⟨n, rfl⟩, le_rfl⟩⟩,
    fun _ ⟨n, hn⟩ h => ENat.coe_ne_top n (hn.trans (top_le_iff.1 h))⟩

end Cascade.Representatives
