import CascadeMemory.Representatives.Verdicts.Instances.DisjointUnion
import CascadeMemory.Representatives.Verdicts.Instances.ExcursionPooling

/-!
# Representatives after evidence from the class

A representative that decides a conjunction-closed class and respects its conjunctions keeps deciding after evidence
from the class that is possible in the family (`Decides.inter`).  For a nonempty directed family without denoting
constants, the union of the survivors agrees with the old union on positive existential sentences (`union_inter`); for
excursion relations directed under "contains these edges", the pool of the survivors is the old pool (`pool_inter`).

Between pairwise directed families, evidence from the class keeps equal profiles equal, with no closure under
conjunction (`poss_inter_congr_of_pairDirected`).  Families with a deciding member are pairwise directed
(`PairDirected.of_member_decides`).  Between arbitrary families, even finite ones, evidence from the class need not keep
equal profiles equal (`poss_inter_not_congr`).
-/

set_option autoImplicit false

namespace Cascade.Representatives

section
variable {M Q : Type*} {sat : M → Q → Prop} {Γ Γ' : Set M} {Qs : Set Q} {v : Q → Prop} {e : Q}

theorem Decides.inter (h : Decides sat Γ Qs v) (and : Q → Q → Q)
    (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r) (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs)
    (hv : ∀ q r, v q → v r → v (and q r)) (he : e ∈ Qs) (hp : Poss sat Γ e) :
    Decides sat (Γ ∩ {x | sat x e}) Qs v := by
  refine fun q hq => ⟨fun ⟨x, hx, hxq⟩ => (h q hq).1 ⟨x, hx.1, hxq⟩, fun hvq => ?_⟩
  exact (poss_inter_iff and hsat e q).2 ((h _ (hcl e he q hq)).2 (hv e q ((h e he).1 hp) hvq))

theorem PairDirected.of_member_decides {t : M} (ht : t ∈ Γ) (h : Decides sat Γ Qs (sat t)) : PairDirected sat Γ Qs :=
  fun q hq r hr h1 h2 => ⟨t, ht, (h q hq).1 h1, (h r hr).1 h2⟩

theorem poss_inter_congr_of_pairDirected (hD : PairDirected sat Γ Qs) (hD' : PairDirected sat Γ' Qs)
    (hΓ : ∀ q ∈ Qs, (Poss sat Γ q ↔ Poss sat Γ' q)) (he : e ∈ Qs) :
    ∀ q ∈ Qs, (Poss sat (Γ ∩ {x | sat x e}) q ↔ Poss sat (Γ' ∩ {x | sat x e}) q) := by
  intro q hq
  have key {G : Set M} (h : PairDirected sat G Qs) :
      Poss sat (G ∩ {x | sat x e}) q ↔ Poss sat G e ∧ Poss sat G q :=
    ⟨fun ⟨x, hx, hs⟩ => ⟨⟨x, hx.1, hx.2⟩, x, hx.1, hs⟩,
      fun ⟨h1, h2⟩ => (h e he q hq h1 h2).imp fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩
  rw [key hD, key hD', hΓ e he, hΓ q hq]

end

theorem poss_inter_not_congr :
    let sat := fun (x : Fin 3) (q : Fin 3) => x ≠ q
    (∀ q ∈ ({0, 2} : Set (Fin 3)), (Poss sat {0, 2} q ↔ Poss sat {0, 1, 2} q)) ∧
      ¬ Poss sat ({0, 2} ∩ {x | sat x 2}) 0 ∧ Poss sat ({0, 1, 2} ∩ {x | sat x 2}) 0 := by
  refine ⟨by simp [Poss], by simp [Poss], 1, by simp, by simp⟩

open Cascade.Language DisjointUnion Instances.DisjointUnion in
theorem union_inter {σ : Signature} {E : Type} {Γ : Set (Interp σ E)} (hc : ∀ I ∈ Γ, ∀ c, I.const c = none)
    (hne : Γ.Nonempty) (hD : DisjointUnion.Directed Γ) {e : Formula σ} (he : e.PosEx) (hp : Poss sentSat Γ e) :
    UnionDecides (Γ ∩ {I | sentSat I e}) ∧
      ∀ φ ∈ posEx, (sentSat (union (Γ ∩ {I | sentSat I e})) φ ↔ sentSat (union Γ) φ) := by
  have h : Decides sentSat (Γ ∩ {I | sentSat I e}) posEx (sentSat (union Γ)) :=
    Decides.inter ((union_decides_iff hc).2 ⟨hne, hD⟩) .and sentSat_and (fun _ h1 _ h2 => ⟨h1, h2⟩)
      (fun _ _ h1 h2 => ⟨h1, h2⟩) he hp
  have h' : UnionDecides (Γ ∩ {I | sentSat I e}) := (union_decides_iff fun I (hI : I ∈ Γ ∩ _) => hc I hI.1).2
    ⟨hp.imp fun _ hI => ⟨hI.1, hI.2⟩, directed_iff_pairDirected.2 <| pairDirected_of_decides .and sentSat_and
      (fun _ h1 _ h2 => ⟨h1, h2⟩) (fun _ _ h1 h2 => ⟨h1, h2⟩) h⟩
  exact ⟨h', fun φ hφ => (h' φ hφ).symm.trans (h φ hφ)⟩

open Excursion.Pooling Instances.ExcursionPooling in
theorem pool_inter {V : Type} {Fm : Set (ℕ → V → V → Prop)} (hD : PairDirected edgesSat Fm Set.univ)
    {L : List (Edge V)} (hp : Poss edgesSat Fm L) : pool (Fm ∩ {σ | edgesSat σ L}) = pool Fm := by
  funext j x y
  refine propext ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ.1, h⟩, fun ⟨σ, hσ, h⟩ => ?_⟩
  obtain ⟨τ, hτ, h1, h2⟩ := hD L trivial [(j, x, y)] trivial hp ⟨σ, hσ, by simpa [edgesSat, edgeSat] using h⟩
  exact ⟨τ, ⟨hτ, h1⟩, by simpa [edgesSat, edgeSat] using h2⟩

end Cascade.Representatives
