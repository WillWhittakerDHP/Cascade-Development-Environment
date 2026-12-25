import Cascade.Reorganization

/-!
# A blob whose parts all carry one component label

A blob whose parts all carry one label is not partitioned (`partitioned_false_of_merged`), so every component atom about
it is false, since `Fml.inComponent` and `Org.compMember` require a partitioned blob.  If the blob has at least one
part, membership in the sole component, read without that requirement, is constituency of the blob
(`component_iff_constituent_of_merged`).  If a map `g` sends all labels of a partitioned blob to `k`, constituency of
the blob is being in one of the components whose label goes to `k` (`constituent_iff_inComponent_of_merged`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

variable {n : ℕ} (H : FinHigraph n) {x : Fin n} {k : ℕ} (hk : ∀ y ∈ H.sub x, H.comp x y = k)
include hk

theorem partitioned_false_of_merged : H.partitioned x = false := by
  have hs : H.labels x ⊆ [k] := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
    simp [hk y hy]
  have := ((List.nodup_dedup _).subperm hs).length_le
  simp only [partitioned, decide_eq_false_iff_not, not_le]
  exact Nat.lt_succ_of_le this

theorem component_iff_constituent_of_merged {D : Type} (μ : Fin n → List D) (h0 : H.sub x ≠ []) (b : D) :
    (∃ y ∈ H.component x k, ConstituentOf H μ y b) ↔ ConstituentOf H μ x b := by
  constructor
  · rintro ⟨y, hy, a, ha, h⟩
    exact ⟨a, .head (H.mem_sub_of_mem_component hy) ha, h⟩
  · rintro ⟨a, ha, h⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, ha⟩
    · exact absurd h.1 h0
    · exact ⟨y, (H.mem_component_iff ..).2 ⟨hy, hk y hy⟩, a, ha, h⟩

omit hk in
theorem constituent_iff_inComponent_of_merged (I : Input) {X : ℕ} (hX : X < I.org.n)
    (hp : I.org.H.partitioned ⟨X, hX⟩ = true) {g : ℕ → ℕ}
    (hg : ∀ y ∈ I.org.H.sub ⟨X, hX⟩, g (I.org.H.comp ⟨X, hX⟩ y) = k) (W : World) (L : List Law) (env : List ℕ)
    (t : Tm) :
    fsem I W L env (.constituent X t) ↔ ∃ c, g c = k ∧ fsem I W L env (.inComponent X c t) := by
  have h0 : I.org.H.sub ⟨X, hX⟩ ≠ [] := fun h => by simp [I.org.H.partitioned_false_of_sub_nil h] at hp
  have hc b := component_iff_constituent_of_merged
    { I.org.H with comp := fun x y => g (I.org.H.comp x y) } hg I.org.μ h0 b
  simp only [mem_component_iff] at hc
  simp only [fsem, mem_component_iff]
  constructor
  · rintro ⟨b, hb, _, h⟩
    obtain ⟨y, ⟨hy, e⟩, h⟩ := (hc b).2 h
    exact ⟨_, e, b, hb, hX, hp, y, ⟨hy, rfl⟩, h⟩
  · rintro ⟨c, e, b, hb, _, _, y, ⟨hy, rfl⟩, h⟩
    exact ⟨b, hb, hX, (hc b).1 ⟨y, ⟨hy, e⟩, h⟩⟩

end Cascade.Reorganization.Refinement
