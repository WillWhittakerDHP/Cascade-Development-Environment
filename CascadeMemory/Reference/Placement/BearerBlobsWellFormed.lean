import CascadeMemory.Reference.Placement.BearerBlobs
import Cascade.FinHigraph.Separations
import Organization.ProductMeaning

/-!
# The organization with a blob for each bearer is well formed

If `O` is well formed and its orthogonal components have disjoint reflexive descendants, then `finerOrg O m` is well
formed (`finerOrg_wellFormed`).  Well-formedness of `O` alone is not enough: it lets an atomic blob lie in one component
and below another, and the added blob is then strictly below both (`finerOrg_not_wellFormed`).

When every bearer placed at an atomic blob is below `m`, the blobs of `O` have the same constituents
(`finerOrg_constituentOf_iff`) and the same ordered meanings (`finerOrg_ordMeans_iff`) in `finerOrg O m` as in `O`,
whether or not `O` is well formed.  The bound is needed (`finerOrg_constituentOf_lost`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.FinHigraph

/-- `finer O m` with each added blob holding its one bearer. -/
def finerOrg (O : Org) (m : ℕ) : Org := ⟨O.n + m, finer O m, Fin.addCases O.μ fun b => [b.val]⟩

variable {O : Org} {m : ℕ}

theorem finer_subStar_castAdd {x y : Fin O.n} (h : (finer O m).SubStar (x.castAdd m) (y.castAdd m)) :
    O.H.SubStar x y := by
  generalize hv : y.castAdd m = v at h
  induction h generalizing y with
  | refl => obtain rfl := Fin.castAdd_injective _ _ hv; exact .refl
  | @tail u v _ huv ih =>
    subst hv
    induction u using Fin.addCases with
    | left u => exact (ih rfl).tail (finer_subRel_castAdd.1 huv)
    | right => simp [SubRel, finer] at huv

theorem finerOrg_wellFormed (h : O.wellFormed = true) (hs : O.H.disjointStar = true) :
    (finerOrg O m).wellFormed = true := by
  have hO := Org.acyclic_of_wellFormed O h
  have hc : (finer O m).acyclicCheck = true := check_of_acyclic _ (finer_acyclic hO)
  simp only [disjointStar, decide_eq_true_eq, ← subStar_iff_mem_desc _ hO] at hs
  simp only [Org.wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨⟨hc, ?_⟩, fun x y => ?_⟩
  · simp only [disjointSource, decide_eq_true_eq]
    intro x y hy z hz hne a hay haz
    have hay := (subStar_iff_mem_desc _ hc y a).2 (.tail _ hay)
    have haz := (subStar_iff_mem_desc _ hc z a).2 (.tail _ haz)
    induction x using Fin.addCases with
    | right => simp [finerOrg, finer] at hy; cases hy
    | left x => induction y using Fin.addCases with
      | right b => induction z using Fin.addCases with
        | right => simp [finerOrg, finer] at hne
        | left z =>
          have h1 := (finer_subRel_natAdd (O := O)).1 hy
          have h2 := (finer_subRel_castAdd (O := O)).1 hz
          simp [SubRel, h1.1] at h2
      | left y => induction z using Fin.addCases with
        | right b =>
          have h1 := (finer_subRel_natAdd (O := O)).1 hz
          have h2 := (finer_subRel_castAdd (O := O)).1 hy
          simp [SubRel, h1.1] at h2
        | left z =>
          have hy := (finer_subRel_castAdd (O := O)).1 hy
          have hz := (finer_subRel_castAdd (O := O)).1 hz
          have hne : O.H.comp x y ≠ O.H.comp x z := by simpa [finerOrg, finer] using hne
          induction a using Fin.addCases with
          | left a => exact hs x y hy z hz hne a (finer_subStar_castAdd hay) (finer_subStar_castAdd haz)
          | right b =>
            obtain ⟨a, ha, h1, h2⟩ := finer_subStar_iff.1 hay
            obtain ⟨a', ha', h1', h2'⟩ := finer_subStar_iff.1 haz
            by_cases e : a = a'
            · exact hs x y hy z hz hne a ha (e ▸ ha')
            · exact Org.atomic_disjoint O h e h1 h1' h2 h2'
  · by_cases hxy : x = y
    · simp [hxy]
    by_cases hx : (finer O m).sub x = []
    on_goal 2 => exact .inl (.inl (.inr hx))
    by_cases hy : (finer O m).sub y = []
    on_goal 2 => exact .inl (.inr hy)
    refine .inr fun b hbx hby => ?_
    have old {x : Fin O.n} (hx : (finer O m).sub (x.castAdd m) = []) : O.H.sub x = [] ∧ ∀ c : Fin m, c.val ∉ O.μ x := by
      by_cases h : O.H.sub x = []
      · exact ⟨h, fun c hc => by have := finer_subRel_natAdd.2 ⟨h, hc⟩; simp [SubRel, hx] at this⟩
      · simp [finer, h] at hx
    induction x using Fin.addCases with
    | left x => induction y using Fin.addCases with
      | left y =>
        simp only [finerOrg, Fin.addCases_left] at hbx hby
        exact Org.atomic_disjoint O h (fun e => hxy (congrArg _ e)) (old hx).1 (old hy).1 hbx hby
      | right c =>
        simp only [finerOrg, Fin.addCases_left, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact (old hx).2 c (hby ▸ hbx)
    | right c => induction y using Fin.addCases with
      | left y =>
        simp only [finerOrg, Fin.addCases_left, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact (old hy).2 c (hbx ▸ hby)
      | right d =>
        simp only [finerOrg, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact hxy (by rw [Fin.ext (hbx.symm.trans hby)])

theorem finerOrg_not_wellFormed :
    let O : Org := ⟨3, Separations.Hgap, fun x => if x = 1 then [0] else []⟩
    O.wellFormed = true ∧ (finerOrg O 1).wellFormed = false := by
  decide

theorem finerOrg_natAdd (b : Fin m) :
    (finerOrg O m).H.sub (b.natAdd O.n) = [] ∧ (finerOrg O m).μ (b.natAdd O.n) = [b.val] := by
  simp [finerOrg, finer]

theorem finerOrg_constituentOf_iff (hm : ∀ x, O.H.sub x = [] → ∀ b ∈ O.μ x, b < m) {X : Fin O.n} {b : ℕ} :
    ConstituentOf (finerOrg O m).H (finerOrg O m).μ (X.castAdd m) b ↔ ConstituentOf O.H O.μ X b := by
  constructor
  · rintro ⟨a, ha, hs, hb⟩
    induction a using Fin.addCases with
    | left a =>
      have hs : (finer O m).sub (a.castAdd m) = [] := hs
      refine ⟨a, finer_subStar_castAdd ha, ?_, by simpa [finerOrg] using hb⟩
      by_contra h
      simp [finer, h] at hs
    | right c =>
      obtain rfl : b = c := by simpa [finerOrg] using hb
      exact finer_subStar_iff.1 ha
  · rintro ⟨a, ha, hs, hb⟩
    exact ⟨Fin.natAdd O.n ⟨b, hm a hs b hb⟩, finer_subStar_iff.2 ⟨a, ha, hs, hb⟩,
      (finerOrg_natAdd _).1, by rw [(finerOrg_natAdd _).2]; exact List.mem_singleton.2 rfl⟩

theorem finerOrg_constituentOf_lost :
    let O : Org := ⟨1, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => [0, 5]⟩
    ConstituentOf O.H O.μ 0 5 ∧ ¬ ConstituentOf (finerOrg O 1).H (finerOrg O 1).μ (Fin.castAdd 1 0) 5 := by
  refine ⟨⟨0, .refl, rfl, by simp⟩, ?_⟩
  rintro ⟨a, -, ha, hb⟩
  revert a
  decide

theorem finer_labels {x : Fin O.n} (h : O.H.sub x ≠ []) : (finer O m).labels (x.castAdd m) = O.H.labels x := by
  simp [labels, finer, h, Function.comp_def]

theorem finer_partitioned (x : Fin O.n) : (finer O m).partitioned (x.castAdd m) = O.H.partitioned x := by
  by_cases h : O.H.sub x = []
  · rw [O.H.partitioned_false_of_sub_nil h]
    have : (finer O m).labels (x.castAdd m) ⊆ [0] := by
      intro c hc
      simp [labels, finer, h] at hc
      simp [hc]
    have := ((List.nodup_dedup _).subperm this).length_le
    exact decide_eq_false (Nat.not_le.2 (Nat.lt_succ_of_le this))
  · simp [partitioned, finer_labels h]

theorem finerOrg_ordMeans_iff (hm : ∀ x, O.H.sub x = [] → ∀ b ∈ O.μ x, b < m) {X : Fin O.n} {v : Value ℕ} :
    OrdMeans (finerOrg O m).H (finerOrg O m).μ (X.castAdd m) v ↔ OrdMeans O.H O.μ X v := by
  constructor
  · intro h
    generalize hu : X.castAdd m = u at h
    induction h using OrdMeans.rec (motive_2 := fun u cs vs _ => ∀ X : Fin O.n, X.castAdd m = u → O.H.sub X ≠ [] →
      OrdMeansTup O.H O.μ X cs vs) generalizing X with
    | atom hs hd =>
      subst hu
      have hs : (finer O m).sub (X.castAdd m) = [] := hs
      refine .atom ?_ (by simpa [finerOrg] using hd)
      by_contra h
      simp [finer, h] at hs
    | @union _ y v hs hp hy h ih =>
      subst hu
      induction y using Fin.addCases with
      | left y =>
        have hy := finer_subRel_castAdd.1 hy
        exact .union (List.ne_nil_of_mem hy) ((finer_partitioned X).symm.trans hp) hy (ih rfl)
      | right c =>
        obtain ⟨h1, h2⟩ := finer_subRel_natAdd.1 hy
        obtain ⟨d, hd, rfl⟩ := (ordMeans_atomic_iff _ _ (finerOrg_natAdd c).1 v).1 h
        obtain rfl : d = c := by simpa [finerOrg] using hd
        exact .atom h1 h2
    | prod hp _ ih =>
      subst hu
      have hp := (finer_partitioned X).symm.trans hp
      have hs : O.H.sub X ≠ [] := fun e => by simp [O.H.partitioned_false_of_sub_nil e] at hp
      exact .prod hp (finer_labels (m := m) hs ▸ ih X rfl hs)
    | nil => exact .nil
    | @cons _ y c cs v vs hy _ _ ih iht =>
      rename_i X hu hs
      subst hu
      obtain ⟨hy, hc⟩ := (mem_component_iff _ _ _ _).1 hy
      induction y using Fin.addCases with
      | left y => exact .cons ((mem_component_iff _ _ _ _).2 ⟨finer_subRel_castAdd.1 hy, by
          simpa [finerOrg, finer] using hc⟩) (ih rfl) (iht X rfl hs)
      | right => exact absurd (finer_subRel_natAdd.1 hy).1 hs
  · intro h
    induction h using OrdMeans.rec (motive_2 := fun X cs vs _ =>
      OrdMeansTup (finerOrg O m).H (finerOrg O m).μ (X.castAdd m) cs vs) with
    | @atom X d hs hd =>
      have hy : (finer O m).SubRel (X.castAdd m) (Fin.natAdd O.n ⟨d, hm X hs d hd⟩) := finer_subRel_natAdd.2 ⟨hs, hd⟩
      exact .union (List.ne_nil_of_mem hy) ((finer_partitioned X).trans (O.H.partitioned_false_of_sub_nil hs)) hy
        (.atom (finerOrg_natAdd _).1 (by rw [(finerOrg_natAdd _).2]; exact List.mem_singleton.2 rfl))
    | @union X y _ _ hp hy _ ih =>
      have hy : (finer O m).SubRel (X.castAdd m) (y.castAdd m) := finer_subRel_castAdd.2 hy
      exact .union (List.ne_nil_of_mem hy) ((finer_partitioned X).trans hp) hy ih
    | @prod X _ hp _ ih =>
      have hs : O.H.sub X ≠ [] := fun e => by simp [O.H.partitioned_false_of_sub_nil e] at hp
      refine .prod ((finer_partitioned X).trans hp) ?_
      rw [show (finerOrg O m).H.labels _ = _ from finer_labels hs]
      exact ih
    | nil => exact .nil
    | cons hy _ _ ih iht =>
      obtain ⟨hy, hc⟩ := (mem_component_iff _ _ _ _).1 hy
      exact .cons ((mem_component_iff _ _ _ _).2 ⟨finer_subRel_castAdd.2 hy, by simpa [finerOrg, finer] using hc⟩)
        ih iht

end Cascade.Reference.Placement
