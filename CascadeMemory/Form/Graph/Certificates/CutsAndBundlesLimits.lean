import CascadeMemory.Form.Graph.Certificates.CutsAndBundles

/-!
# Known edges, the least certificate, and pairwise verdicts under withdrawal

* The reachability certificate is the least certificate (`reach_le_of_cert`).
* `Between K U Bs` are the installations that contain the known edges `K`, lie in the pool `U` and avoid the bundles
  `Bs`.  When `K` and the family are nonempty it is not down-closed (`not_downClosed_between_of_nonempty`), so
  `exists_reach_iff_exists_simple` does not apply.  Possible reach asks for a walk whose edges together with `K` are
  allowed (`exists_between_reach_iff_simple`).  Necessary reach is reach along `K` when `K` itself is allowed
  (`necessary_between_iff`).
* The presentations `P1` and `P2` give equal verdicts on every pair at every set of sources, and a withdrawal followed
  by one accepted claim about a pair tells them apart (`C3_pairs_defeated_after_withdraw_accept`).
-/

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation
open Cascade.Excursion.Confinement (NoExit)

theorem reach_le_of_cert {V Sel : Type*} {E : Sel → V → V → Prop} {s t : V} {I : V → Set Sel}
    (hI : Cert E s t I) (σ : Sel) (v : V) (h : ReflTransGen (E σ) s v) : σ ∈ I v :=
  NoExit.mem (U := {y | σ ∈ I y}) (fun x y hx hxy => hI.2.2 σ x y hxy hx) (hI.1 σ) h

section Between
variable {V : Type*}

/-- Installations containing the known edges `K`, inside the pool `U`, avoiding every bundle. -/
def Between (K U : Set (V × V)) (Bs : Set (Set (V × V))) : Set (Set (V × V)) :=
  {F | K ⊆ F ∧ F ⊆ U ∧ F ∈ AllowedBy Bs}

theorem necessary_between_iff (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V)
    (hKU : K ⊆ U) (hK : K ∈ AllowedBy Bs) :
    (∀ F ∈ Between K U Bs, Reach F s t) ↔ Reach K s t :=
  ⟨fun h => h K ⟨subset_rfl, hKU, hK⟩, fun h _ hF => Reach.mono hF.1 h⟩

theorem not_downClosed_between_of_nonempty {K U : Set (V × V)} {Bs : Set (Set (V × V))}
    (hK : K.Nonempty) (h : (Between K U Bs).Nonempty) : ¬ IsLowerSet (Between K U Bs) :=
  fun hd => hK.not_subset_empty (hd (Set.empty_subset _) h.some_mem).1

end Between

theorem C3_pairs_defeated_after_withdraw_accept :
    Possible (fun ρ => ρ 1 2) (accept (fun ρ => ρ 0 1) (Models U3 P1 withdrawn)) ∧
      ¬ Possible (fun ρ => ρ 1 2) (accept (fun ρ => ρ 0 1) (Models U3 P2 withdrawn)) := by
  refine ⟨⟨U3, ⟨⟨subset_rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [active_P1_withdrawn]
    intro B hB
    simp at hB
  · show Reach U3 0 1
    exact ReflTransGen.single (by simp [U3])
  · show Reach U3 1 2
    exact ReflTransGen.single (by simp [U3])
  · rintro ⟨F, ⟨⟨hFU, hA⟩, h01⟩, h12⟩
    refine hA B3 B3_active_P2_withdrawn ?_
    intro e he
    simp only [B3, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact reach_sub_U3_01 hFU h01
    · exact reach_sub_U3_12 hFU h12

end Cascade.Form.Graph.Certificates.CutsAndBundles
