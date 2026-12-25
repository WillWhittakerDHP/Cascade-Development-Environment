import CascadeMemory.Reorganization.Refinement.Subhierarchy

/-!
# Questions that read only constituency

With no further kind of atom allowed, `fsem_org` is `fsem_constituency`: the formulas allowed are the same, and on them
the renaming (`orgOK_false`, `mapOrg_eq_mapConst`).

For such questions, constraints that read only constituency, and laws that read no organization, all nesting can be
removed from an organization whose hierarchy is acyclic: make every blob atomic and place at it its constituents
(`semanticAnswer_flatten`).  The result is well formed exactly when no bearer is a constituent of two blobs
(`flatten_wellFormed_iff`), which nested blobs with a common constituent violate.  In it every constituent of a blob is
a member (`flatten_memAtom_iff`), so member atoms can change.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

theorem orgOK_false (φ : Fml) : φ.orgOK false false false = φ.constOnly := by
  induction φ <;> simp_all [Fml.orgOK, Fml.constOnly]

theorem mapOrg_eq_mapConst (g : ℕ → ℕ) {φ : Fml} (h : φ.constOnly = true) : φ.mapOrg g = φ.mapConst g := by
  induction φ <;> simp_all [Fml.mapOrg, Fml.mapConst, Fml.constOnly]

theorem mapConst_id (φ : Fml) : φ.mapConst id = φ := by
  induction φ <;> simp_all [Fml.mapConst]

/-- The same blobs without parts or edges, each with its constituents placed at it. -/
def flatten (O : Org) : Org := ⟨O.n, ⟨fun _ => [], fun _ _ => 0, []⟩, O.constSet⟩

theorem flatten_constituentOf {O : Org} (hc : O.H.acyclicCheck = true) (x : Fin O.n) (b : ℕ) :
    ConstituentOf (flatten O).H (flatten O).μ x b ↔ ConstituentOf O.H O.μ x b := by
  rw [← O.mem_constSet hc]
  exact ⟨fun ⟨_, ha, _, hb⟩ => subStar_atomic rfl ha ▸ hb, fun hb => ⟨x, .refl, rfl, hb⟩⟩

theorem semanticAnswer_flatten {I : Input} (ho : I.org.H.acyclicCheck = true)
    (hc : ∀ c ∈ I.constraints, c.constOnly = true)
    (hL : LawsOrgFree I.laws) {q : Question} (hq : q.presup.constOnly = true ∧ q.body.constOnly = true) :
    semanticAnswer (I.withOrg (flatten I.org)) q = semanticAnswer I q := by
  have h := semanticAnswer_constituency (O' := flatten I.org) (g := id)
    (fun X b _ => exists_congr fun h => flatten_constituentOf ho ⟨X, h⟩ b) hc hL hq
  simpa [Input.reorganizeBy, mapConst_id, funext mapConst_id, Input.withOrg] using h

theorem flatten_wellFormed_iff {O : Org} (hc : O.H.acyclicCheck = true) : (flatten O).wellFormed = true ↔
    ∀ x y b, ConstituentOf O.H O.μ x b → ConstituentOf O.H O.μ y b → x = y := by
  simp only [← O.mem_constSet hc]
  rw [wellFormed_iff]
  refine ⟨fun h x y b => h.2.2 x y b rfl rfl, fun h => ⟨fun x hx => ?_, fun x y hy => ?_, fun x y b _ _ => h x y b⟩⟩
  · obtain ⟨y, hy, _⟩ := Relation.TransGen.head'_iff.1 hx
    exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil

theorem flatten_memAtom_iff {O : Org} (hc : O.H.acyclicCheck = true) (x : Fin O.n) (b : ℕ) :
    (flatten O).memAtom x b = true ↔ ConstituentOf O.H O.μ x b := by
  rw [← O.mem_constSet hc]
  exact decide_eq_true_iff

end Cascade.Reorganization.Refinement
