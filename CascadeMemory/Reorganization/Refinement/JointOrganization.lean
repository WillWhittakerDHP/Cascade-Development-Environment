import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import CascadeMemory.Reorganization.Refinement.Subhierarchy
import CascadeMemory.Reorganization.Refinement.MergedComponents

/-!
# One organization for finitely many perspectives

Finitely many well-formed organizations of the same bearers, each satisfying the reflexive orthogonality clause, have a
joint one: their disjoint union, with a cell for each choice of at most one blob per perspective, placed beneath the
chosen atomic places.  A bearer goes to the cell of its atomic places, so only cells whose choices are atomic places
hold bearers.  The joint organization is well formed and keeps all four organizational atoms of each perspective, for
every bearer.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

variable {P : Type} [Fintype P] [DecidableEq P] (O : P → Org)

/-- The blobs of the joint organization: those of each perspective, and the cells. -/
abbrev JointBlob : Type := (Σ p, Fin (O p).n) ⊕ (∀ p, Option (Fin (O p).n))

/-- The atomic place of a bearer in each perspective, if it has one. -/
noncomputable def placeOf (b : ℕ) (p : P) : Option (Fin (O p).n) :=
  if h : ∃ x, (O p).H.sub x = [] ∧ b ∈ (O p).μ x then some h.choose else none

/-- The parts: an old atomic place gets the cells that choose it, an old compound place keeps its parts, and cells have
none. -/
noncomputable def jointSub : JointBlob O → List (JointBlob O)
  | .inl ⟨p, x⟩ => if (O p).H.sub x = [] then
      (Finset.univ.filter fun s : ∀ p, Option (Fin (O p).n) => s p = some x).toList.map .inr
      else ((O p).H.sub x).map fun y => .inl ⟨p, y⟩
  | .inr _ => []

/-- The component labels: the old ones between blobs of one perspective, and `0` otherwise. -/
noncomputable def jointComp : JointBlob O → JointBlob O → ℕ
  | .inl ⟨p, x⟩, .inl ⟨q, y⟩ => if h : q = p then (O p).H.comp x (h ▸ y) else 0
  | _, _ => 0

/-- The placement: a bearer placed in some perspective is at the cell of its atomic places, and nowhere else. -/
noncomputable def jointBearers : JointBlob O → List ℕ
  | .inl _ => []
  | .inr s => (Finset.univ.toList.flatMap fun q : Σ p, Fin (O p).n => (O q.1).μ q.2).filter fun b => placeOf O b = s

/-- A numbering of the blobs. -/
noncomputable def blobIndex : JointBlob O ≃ Fin (Fintype.card (JointBlob O)) := Fintype.equivFin _

/-- The hierarchy of the joint organization, with the edges of every perspective. -/
noncomputable def jointH : FinHigraph (Fintype.card (JointBlob O)) where
  sub i := (jointSub O ((blobIndex O).symm i)).map (blobIndex O)
  comp i j := jointComp O ((blobIndex O).symm i) ((blobIndex O).symm j)
  edge := Finset.univ.toList.flatMap fun p => (O p).H.edge.map fun e =>
      (blobIndex O (.inl ⟨p, e.1⟩), blobIndex O (.inl ⟨p, e.2⟩))

/-- The joint organization of the perspectives `O`. -/
noncomputable abbrev joint : Org := ⟨_, jointH O, fun i => jointBearers O ((blobIndex O).symm i)⟩

/-- The blob of the joint organization for blob `X` of perspective `p`; other indices stay out of range. -/
noncomputable def jointMap (p : P) (X : ℕ) : ℕ :=
    if h : X < (O p).n then blobIndex O (.inl ⟨p, X, h⟩) else (joint O).n + X

variable {O} {p : P}

theorem mem_joint_sub {a c : JointBlob O} :
    blobIndex O c ∈ (jointH O).sub (blobIndex O a) ↔ c ∈ jointSub O a := by simp [jointH]

theorem joint_sub_atomic {x : Fin (O p).n} (h : (O p).H.sub x = []) {c : JointBlob O} :
    c ∈ jointSub O (.inl ⟨p, x⟩) ↔ ∃ s, s p = some x ∧ .inr s = c := by simp [jointSub, h]

theorem joint_sub_compound {x : Fin (O p).n} (h : (O p).H.sub x ≠ []) :
    jointSub O (.inl ⟨p, x⟩) = ((O p).H.sub x).map fun y => .inl ⟨p, y⟩ := by simp [jointSub, h]

theorem joint_star_forth {x y : Fin (O p).n} (h : (O p).H.SubStar x y) :
    (jointH O).SubStar (blobIndex O (.inl ⟨p, x⟩)) (blobIndex O (.inl ⟨p, y⟩)) := by
  refine Relation.ReflTransGen.lift (p := (jointH O).SubRel)
      (fun y => blobIndex O (.inl ⟨p, y⟩)) (fun x y h => ?_) _ _ h
  have h : y ∈ (O p).H.sub x := h
  exact mem_joint_sub.2 (by rw [joint_sub_compound (List.ne_nil_of_mem h)]; exact List.mem_map_of_mem h)

theorem joint_star_back {x : Fin (O p).n} {c : JointBlob O}
    (h : (jointH O).SubStar (blobIndex O (.inl ⟨p, x⟩)) (blobIndex O c)) :
    ∃ y, (O p).H.SubStar x y ∧ (c = .inl ⟨p, y⟩ ∨ (O p).H.sub y = [] ∧ ∃ s, c = .inr s ∧ s p = some y) := by
  generalize hi : blobIndex O c = i at h
  induction h generalizing c with
  | refl => exact ⟨x, .refl, .inl ((blobIndex O).injective hi)⟩
  | @tail j _ _ hs ih =>
    subst hi
    obtain ⟨d, rfl⟩ := (blobIndex O).surjective j
    have hs := mem_joint_sub.1 hs
    obtain ⟨y, hy, rfl | ⟨_, s, rfl, _⟩⟩ := ih rfl
    · by_cases h0 : (O p).H.sub y = []
      · obtain ⟨s, hsp, rfl⟩ := (joint_sub_atomic h0).1 hs
        exact ⟨y, hy, .inr ⟨h0, s, rfl, hsp⟩⟩
      · rw [joint_sub_compound h0] at hs
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
        exact ⟨z, .tail hy hz, .inl rfl⟩
    · simp [jointSub] at hs

omit [Fintype P] [DecidableEq P] in
theorem placeOf_eq_some (hw : (O p).wellFormed = true) {b : ℕ} {x : Fin (O p).n} :
    placeOf O b p = some x ↔ (O p).H.sub x = [] ∧ b ∈ (O p).μ x := by
  unfold placeOf
  constructor
  · intro h
    split at h
    · next h' => exact Option.some.inj h ▸ h'.choose_spec
    · cases h
  · intro h
    have h' : ∃ x, (O p).H.sub x = [] ∧ b ∈ (O p).μ x := ⟨x, h⟩
    rw [dif_pos h', ((wellFormed_iff _).1 hw).2.2 _ _ b h'.choose_spec.1 h.1 h'.choose_spec.2 h.2]

omit [DecidableEq P] in
theorem mem_jointBearers {s : ∀ p, Option (Fin (O p).n)} {b : ℕ} :
    b ∈ jointBearers O (.inr s) ↔ (∃ p x, b ∈ (O p).μ x) ∧ placeOf O b = s := by simp [jointBearers]

theorem joint_sub_inl_ne_nil (x : Fin (O p).n) : (jointH O).sub (blobIndex O (.inl ⟨p, x⟩)) ≠ [] := by
  by_cases h : (O p).H.sub x = []
  · exact List.ne_nil_of_mem (mem_joint_sub.2
        ((joint_sub_atomic h).2 ⟨Function.update (fun _ => none) p (some x), by simp, rfl⟩))
  · simpa [jointH, joint_sub_compound h] using h

theorem joint_constituent (hw : (O p).wellFormed = true) (x : Fin (O p).n) (b : ℕ) :
    ConstituentOf (jointH O) (joint O).μ (blobIndex O (.inl ⟨p, x⟩)) b ↔ ConstituentOf (O p).H (O p).μ x b := by
  constructor
  · rintro ⟨i, hi, h0, hb⟩
    obtain ⟨c, rfl⟩ := (blobIndex O).surjective i
    obtain ⟨y, hy, rfl | ⟨_, s, rfl, hs⟩⟩ := joint_star_back hi
    · exact absurd h0 (joint_sub_inl_ne_nil y)
    · simp only [Equiv.symm_apply_apply, mem_jointBearers] at hb
      obtain ⟨_, rfl⟩ := hb
      exact ⟨y, hy, (placeOf_eq_some hw).1 hs⟩
  · rintro ⟨y, hy, h0, hb⟩
    refine ⟨blobIndex O (.inr (placeOf O b)), .tail (joint_star_forth hy) (mem_joint_sub.2 ((joint_sub_atomic h0).2
      ⟨_, (placeOf_eq_some hw).2 ⟨h0, hb⟩, rfl⟩)), by simp [jointH, jointSub], ?_⟩
    simp only [Equiv.symm_apply_apply, mem_jointBearers]
    exact ⟨⟨p, y, hb⟩, trivial⟩

theorem joint_wellFormed (hw : ∀ p, (O p).wellFormed = true) (hs : ∀ p, (O p).H.disjointStar = true) :
    (joint O).wellFormed = true := by
  refine (wellFormed_iff _).2 ⟨fun i h => ?_, fun i j hj k hk hne a ha hb => ?_, fun i j b hi hj hb hb' => ?_⟩
  · obtain ⟨c, rfl⟩ := (blobIndex O).surjective i
    obtain ⟨j, hj, hs⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨d, rfl⟩ := (blobIndex O).surjective j
    have hj := mem_joint_sub.1 hj
    rcases c with ⟨p, x⟩ | s
    · by_cases h0 : (O p).H.sub x = []
      · obtain ⟨s, _, rfl⟩ := (joint_sub_atomic h0).1 hj
        rcases Relation.ReflTransGen.cases_head hs with e | ⟨_, h, _⟩
        · cases (blobIndex O).injective e
        · simp [SubRel, jointH, jointSub] at h
      · rw [joint_sub_compound h0] at hj
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
        obtain ⟨z, hz, e | ⟨_, _, e, _⟩⟩ := joint_star_back hs
        · cases e
          exact ((wellFormed_iff _).1 (hw p)).1 x (.head' hy hz)
        · cases e
    · simp [jointSub] at hj
  · obtain ⟨c, rfl⟩ := (blobIndex O).surjective i
    obtain ⟨d, rfl⟩ := (blobIndex O).surjective j
    obtain ⟨d', rfl⟩ := (blobIndex O).surjective k
    obtain ⟨f, rfl⟩ := (blobIndex O).surjective a
    have hj := mem_joint_sub.1 hj
    have hk := mem_joint_sub.1 hk
    rcases c with ⟨p, x⟩ | s
    · by_cases h0 : (O p).H.sub x = []
      · obtain ⟨s, _, rfl⟩ := (joint_sub_atomic h0).1 hj
        obtain ⟨s', _, rfl⟩ := (joint_sub_atomic h0).1 hk
        simp [jointH, jointComp] at hne
      · rw [joint_sub_compound h0] at hj hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
        obtain ⟨a, ha, h⟩ := joint_star_back ha.to_reflTransGen
        obtain ⟨a', ha', h'⟩ := joint_star_back hb.to_reflTransGen
        have e : a = a' := by
          rcases h with rfl | ⟨_, s, rfl, h⟩ <;> rcases h' with e | ⟨_, s', e, h'⟩ <;> cases e
          · rfl
          · exact Option.some.inj (h.symm.trans h')
        subst e
        have hd := hs p
        unfold disjointStar at hd
        rw [decide_eq_true_iff] at hd
        have hc := (O p).acyclic_of_wellFormed (hw p)
        refine hd x y hy z hz (by simpa [jointH, jointComp] using hne) a ?_ ?_
        · exact (subStar_iff_mem_desc _ hc _ _).1 ha
        · exact (subStar_iff_mem_desc _ hc _ _).1 ha'
    · simp [jointSub] at hj
  · obtain ⟨c, rfl⟩ := (blobIndex O).surjective i
    obtain ⟨d, rfl⟩ := (blobIndex O).surjective j
    rcases c with ⟨p, x⟩ | s
    · exact absurd hi (joint_sub_inl_ne_nil x)
    rcases d with ⟨p, x⟩ | s'
    · exact absurd hj (joint_sub_inl_ne_nil x)
    simp only [Equiv.symm_apply_apply, mem_jointBearers] at hb hb'
    rw [← hb.2, ← hb'.2]

theorem joint_atomCorrespondence (hw : (O p).wellFormed = true) :
    AtomCorrespondence (O p) (joint O) (jointMap O p) fun _ => True := by
  have hr : ∀ X, X < (O p).n → jointMap O p X < (joint O).n := fun X hX => by
    simp only [jointMap, hX, dite_true]; exact Fin.isLt _
  have hg : gF (jointMap O p) hr = fun x => blobIndex O (.inl ⟨p, x⟩) :=
      funext fun x => Fin.ext (by simp [gF, jointMap])
  have hout : ∀ X, (O p).n ≤ X → (joint O).n ≤ jointMap O p X := fun X hX => by simp [jointMap, not_lt.2 hX]
  refine atomCorrespondence_of (hr := hr) (fun X b _ => ?_) hout
      (fun x hx _ i hi => ?_)
      (keepsChildrenSet_of fun x hx => ?_) (fun x _ y _ => ?_)
    fun i y => ?_
  · by_cases hX : X < (O p).n
    · have h := joint_constituent hw ⟨X, hX⟩ b
      rw [← congrFun hg] at h
      exact ⟨fun ⟨_, h'⟩ => ⟨hX, h.1 h'⟩, fun ⟨_, h'⟩ => ⟨hr X hX, h.2 h'⟩⟩
    · exact ⟨fun ⟨h, _⟩ => absurd h (not_lt.2 (hout X (not_lt.1 hX))), fun ⟨h, _⟩ => absurd h hX⟩
  · rw [hg] at hi
    obtain ⟨c, rfl⟩ := (blobIndex O).surjective i
    obtain ⟨y, hy, rfl | ⟨_, s, rfl, _⟩⟩ := joint_star_back hi
    · cases subStar_atomic hx hy
      refine partitioned_false_of_merged (k := 0) _ fun j hj => ?_
      obtain ⟨d, rfl⟩ := (blobIndex O).surjective j
      obtain ⟨s, _, rfl⟩ := (joint_sub_atomic hx).1 (mem_joint_sub.1 hj)
      simp [jointH, jointComp]
    · exact partitioned_false_of_sub_nil _ (by simp [jointH, jointSub])
  · rw [hg]; simp [jointH, joint_sub_compound hx]
  · rw [hg]; simp [jointH, jointComp]
  · rw [hg]
    simp only [jointH, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    constructor
    · rintro ⟨q, ⟨a, c⟩, he, rfl, h⟩
      cases h
      exact ⟨a, he, rfl⟩
    · rintro ⟨x, he, rfl⟩
      exact ⟨p, (x, y), he, rfl, rfl⟩

theorem jointMap_injective {q : P} {X Y : ℕ} (hX : X < (O p).n) (hY : Y < (O q).n)
    (h : jointMap O p X = jointMap O q Y) :
    p = q ∧ X = Y := by
  simp only [jointMap, hX, hY, dite_true] at h
  cases (blobIndex O).injective (Fin.ext h)
  exact ⟨rfl, rfl⟩

end Cascade.Reorganization.Refinement
