import Cascade.Observation
import CascadeMemory.Histories.RunGrouping.Runs
import Mathlib.Data.Set.Restrict
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Thresholds reached by a level that is monotone between cuts

A level `f` on the times `I` is read at the cuts `E ⊆ I`.  "Some time has a level at least `θ`" agrees with "some cut
has a level at least `θ`", for every `θ`, exactly when every level is at most the level at some cut
(`forall_reached_iff`).

This holds if every time lies between two cuts between which `f` is monotone or antitone, in either sense from one pair
of cuts to the next (`reached_iff_at_cut`, and `reached_below_iff_at_cut` for levels at most `θ`), since each level then
lies between two readings (`mem_uIcc_of_monotone_between`).  It holds on the span of finitely many cuts in order if `f`
is monotone or antitone between each cut and the next (`monotoneBetween_of_consecutive`).  So on such levels the
readings at the cuts settle whether `θ` was reached (`cuts_resolve_reached`).  The readings at the two ends of `I` alone
do not (`ends_not_resolve_reached`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set Observation

variable {T L : Type*} [LinearOrder T] [LinearOrder L] {f : T → L} {E I : Set T}

/-- Every time of `I` lies between two cuts between which the level is monotone or antitone. -/
def MonotoneBetween (E I : Set T) (f : T → L) : Prop :=
  ∀ t ∈ I, ∃ s ∈ E, ∃ u ∈ E, t ∈ Icc s u ∧ (MonotoneOn f (Icc s u) ∨ AntitoneOn f (Icc s u))

theorem monotoneBetween_of_consecutive {n : ℕ} {c : Fin (n + 1) → T}
    (hf : ∀ i : Fin n, MonotoneOn f (Icc (c i.castSucc) (c i.succ)) ∨ AntitoneOn f (Icc (c i.castSucc) (c i.succ))) :
    MonotoneBetween (range c) (Icc (c 0) (c (Fin.last n))) f := by
  intro t ht
  by_cases hr : t ∈ range c
  · exact ⟨t, hr, t, hr, ⟨le_rfl, le_rfl⟩, .inl (by rw [Icc_self]; exact subsingleton_singleton.monotoneOn f)⟩
  · obtain ⟨g, hg⟩ := RunGrouping.exists_gap (ht.1.lt_of_ne fun e => hr ⟨_, e⟩) hr _
      (ht.2.lt_of_ne fun e => hr ⟨_, e.symm⟩)
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, Ioo_subset_Icc_self hg, hf g⟩

theorem mem_uIcc_of_monotone_between (h : MonotoneBetween E I f) {t : T} (ht : t ∈ I) :
    ∃ s ∈ E, ∃ u ∈ E, t ∈ Icc s u ∧ f t ∈ uIcc (f s) (f u) := by
  obtain ⟨s, hs, u, hu, hst, hf⟩ := h t ht
  have hsu := hst.1.trans hst.2
  refine ⟨s, hs, u, hu, hst, ?_⟩
  rcases hf with hf | hf
  · exact mem_uIcc_of_le (hf (left_mem_Icc.2 hsu) hst hst.1) (hf hst (right_mem_Icc.2 hsu) hst.2)
  · exact mem_uIcc_of_ge (hf hst (right_mem_Icc.2 hsu) hst.2) (hf (left_mem_Icc.2 hsu) hst hst.1)

omit [LinearOrder T] in
theorem forall_reached_iff (hE : E ⊆ I) :
    (∀ θ, (∃ t ∈ I, θ ≤ f t) ↔ ∃ t ∈ E, θ ≤ f t) ↔ ∀ t ∈ I, ∃ s ∈ E, f t ≤ f s :=
  ⟨fun h t ht => (h (f t)).1 ⟨t, ht, le_rfl⟩, fun h _ =>
    ⟨fun ⟨t, ht, hθ⟩ => (h t ht).imp fun _ hs => ⟨hs.1, hθ.trans hs.2⟩, fun ⟨t, ht, hθ⟩ => ⟨t, hE ht, hθ⟩⟩⟩

theorem reached_iff_at_cut (hE : E ⊆ I) (h : MonotoneBetween E I f) (θ : L) :
    (∃ t ∈ I, θ ≤ f t) ↔ ∃ t ∈ E, θ ≤ f t := by
  refine (forall_reached_iff hE).2 (fun t ht => ?_) θ
  obtain ⟨s, hs, u, hu, -, hf⟩ := mem_uIcc_of_monotone_between h ht
  exact (le_sup_iff.1 hf.2).elim (fun h => ⟨s, hs, h⟩) fun h => ⟨u, hu, h⟩

theorem reached_below_iff_at_cut (hE : E ⊆ I) (h : MonotoneBetween E I f) (θ : L) :
    (∃ t ∈ I, f t ≤ θ) ↔ ∃ t ∈ E, f t ≤ θ :=
  reached_iff_at_cut (L := Lᵒᵈ) (f := f) hE (fun t ht => by
    obtain ⟨s, hs, u, hu, hst, hf⟩ := h t ht
    exact ⟨s, hs, u, hu, hst, hf.symm.imp (fun h => h.dual_right) fun h => h.dual_right⟩) θ

theorem cuts_resolve_reached {T L : Type} [LinearOrder T] [LinearOrder L] {E I : Set T} (hE : E ⊆ I) (θ : L) :
    Resolves {f : T → L | MonotoneBetween E I f} E.domRestrict fun f => ∃ t ∈ I, θ ≤ f t := by
  intro f hf g hg e
  change (∃ t ∈ I, θ ≤ f t) = ∃ t ∈ I, θ ≤ g t
  rw [reached_iff_at_cut hE hf, reached_iff_at_cut hE hg]
  exact propext (exists_congr fun t => and_congr_right fun ht => by rw [show f t = g t from congrFun e ⟨t, ht⟩])

theorem ends_not_resolve_reached :
    ¬ Resolves {f : Fin 3 → ℕ | MonotoneBetween univ univ f} (({0, 2} : Set (Fin 3)).domRestrict)
      fun f => ∃ t ∈ univ, 1 ≤ f t := by
  intro h
  have mono (f : Fin 3 → ℕ) : MonotoneBetween univ univ f := fun t _ =>
    ⟨t, trivial, t, trivial, ⟨le_rfl, le_rfl⟩, .inl (by rw [Icc_self]; exact subsingleton_singleton.monotoneOn f)⟩
  have e := h (fun t => if t = 1 then 1 else 0) (mono _) (fun _ => 0) (mono _)
    (funext fun ⟨t, ht⟩ => by rcases ht with rfl | rfl <;> rfl)
  have : ∃ t ∈ (univ : Set (Fin 3)), 1 ≤ (fun _ : Fin 3 => 0) t := e.mp ⟨1, trivial, le_rfl⟩
  simp at this

end Cascade.Histories.Time
