import CascadeMemory.Reference.Placement.BearersAndBlobs

/-!
# Bearers under blobs, or bearers as blobs of a finer organization

The bearers below `m` are added to an organization as atomic blobs under the atomic blobs that hold them (`finer`).  A
bearer's blob lies under exactly the blobs of which the bearer is a constituent (`finer_subStar_iff`), and no cycle is
added (`finer_acyclic`).

Let two co-referring descriptions be constituents of blobs 0 and 1.  A well-formed organization in which both blobs are
atomic refuses this, since it places a bearer at no more than one atomic blob.  A finer organization can admit it and be
well formed, the bearer's blob lying under both (`coref_two_blobs`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.FinHigraph

/-- The blobs of `O` with one further atomic blob for each bearer below `m`, under the atomic blobs that hold it. -/
def finer (O : Org) (m : ℕ) : FinHigraph (O.n + m) where
  sub := Fin.addCases (fun x => (O.H.sub x).map (Fin.castAdd m) ++
    if O.H.sub x = [] then ((List.finRange m).filter (·.val ∈ O.μ x)).map (Fin.natAdd O.n) else []) fun _ => []
  comp := Fin.addCases (fun x => Fin.addCases (O.H.comp x) fun _ => 0) fun _ _ => 0
  edge := O.H.edge.map (Prod.map (Fin.castAdd m) (Fin.castAdd m))

variable {O : Org} {m : ℕ}

theorem finer_subRel_castAdd {x y : Fin O.n} :
    (finer O m).SubRel (x.castAdd m) (y.castAdd m) ↔ O.H.SubRel x y := by
  by_cases h : O.H.sub x = [] <;> simp [SubRel, finer, h]
  intro _ _ e; simp [Fin.ext_iff] at e; omega

theorem finer_subRel_natAdd {x : Fin O.n} {b : Fin m} :
    (finer O m).SubRel (x.castAdd m) (b.natAdd O.n) ↔ O.H.sub x = [] ∧ b.val ∈ O.μ x := by
  by_cases h : O.H.sub x = [] <;> simp [SubRel, finer, h]
  intro _ _ e; simp [Fin.ext_iff] at e; omega

theorem finer_subStar_iff {X : Fin O.n} {b : Fin m} :
    (finer O m).SubStar (X.castAdd m) (b.natAdd O.n) ↔ ConstituentOf O.H O.μ X b := by
  constructor
  · intro h
    generalize hu : X.castAdd m = u at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing X with
    | refl => simp [Fin.ext_iff] at hu; omega
    | @head u v huv hv ih =>
      subst hu
      induction v using Fin.addCases with
      | left y =>
        obtain ⟨a, ha, h⟩ := ih rfl
        exact ⟨a, .head (finer_subRel_castAdd.1 huv) ha, h⟩
      | right c =>
        obtain rfl : c = b := by
          rcases hv.cases_head with e | ⟨w, hw, -⟩
          · simpa using e
          · simp [SubRel, finer] at hw
        exact ⟨X, .refl, finer_subRel_natAdd.1 huv⟩
  · rintro ⟨a, ha, h⟩
    exact (Relation.ReflTransGen.lift (Fin.castAdd m) (fun _ _ => finer_subRel_castAdd.2) _ _ ha).tail
      (finer_subRel_natAdd.2 h)

theorem finer_acyclic (h : O.H.acyclicCheck = true) : (finer O m).Acyclic := by
  refine acyclic_of_rank _ (r := Fin.addCases (fun x => O.H.rankF O.n x + 1) fun _ => 0) fun u v huv => ?_
  induction u using Fin.addCases with
  | right => simp [finer] at huv
  | left x => induction v using Fin.addCases with
    | right => simp
    | left y => simpa using O.H.rankOK_of_check h _ _ (finer_subRel_castAdd.1 huv)

/-- Descriptions 0 and 1 co-refer, and what they denote is a constituent of whole 0 and of whole 1 respectively. -/
def corefInput (O : Org) : Input :=
  ⟨2, [[some 0], [some 0]], O, [], [],
    [.coref (.d 0) (.d 1), .constituent 0 (.d 0), .constituent 1 (.d 1)], []⟩

theorem coref_two_blobs :
    (∀ (O : Org) (h0 : 0 < O.n) (h1 : 1 < O.n), O.wellFormed = true → O.H.sub ⟨0, h0⟩ = [] → O.H.sub ⟨1, h1⟩ = [] →
      ∀ W, ¬ Admissible (corefInput O) W) ∧
    let O : Org := ⟨2, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => [0]⟩
    let O' : Org := ⟨3, finer O 1, fun x => if x = 2 then [0] else []⟩
    O'.wellFormed = true ∧ ∃ W, Admissible (corefInput O') W := by
  refine ⟨fun O h0 h1 hw s0 s1 W h => ?_, by decide,
    ⟨fun d => if d < 2 then some 0 else none, fun _ => true, fun _ _ => true⟩,
    fun d => ?_, by simp, ?_, by simp [corefInput]⟩
  · obtain ⟨⟨b, r0, r1⟩, ⟨b0, e0, _, a0, p0, _, m0⟩, b1, e1, _, a1, p1, _, m1⟩ := by
      simpa [corefInput, fsem, Tm.eval] using h.cons
    obtain rfl : b = b0 := by simpa [r0] using e0
    obtain rfl : b = b1 := by simpa [r1] using e1
    have top {x a : Fin O.n} (hx : O.H.sub x = []) (p : O.H.SubStar x a) : x = a := by
      rcases p.cases_head with e | ⟨c, hc, -⟩
      · exact e
      · simp [SubRel, hx] at hc
    cases top s0 p0; cases top s1 p1
    exact absurd (atomic_placement_unique O hw s0 s1 m0 m1) (by simp)
  · rcases d with _ | _ | d <;> simp [corefInput, Input.candOf]
  · simp only [corefInput, List.forall_mem_cons, fsem, Tm.eval]
    exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, by decide, 2, .single (by unfold SubRel; decide), by decide, by decide⟩,
      ⟨0, rfl, by decide, 2, .single (by unfold SubRel; decide), by decide, by decide⟩, by simp⟩

end Cascade.Reference.Placement
