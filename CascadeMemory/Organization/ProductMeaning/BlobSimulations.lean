import Cascade.FinHigraph.Meaning

/-!
# Simulations of blobs carry their meanings

A relation between the blobs of two higraphs is a simulation (`Sim`) when related blobs are both partitioned or both
not, offer the same atoms directly, and have related compound children, label by label under a partition.  Whatever a
blob means, a blob related to it means too (`Sim.means`).  So two blobs related by a simulation both ways have the same
label-ordered meaning (`ordMeans_iff_of_sim`).  The higraphs may have cycles.

In particular the meaning reads the model only at the atomic blobs (`ordMeans_congr_atomic`).
-/

set_option autoImplicit false

namespace Cascade.FinHigraph

variable {n n' : ℕ} {D : Type} {H : FinHigraph n} {μ : Fin n → List D} {H' : FinHigraph n'} {μ' : Fin n' → List D}

/-- Atoms a blob offers directly: its own if it is atomic, those of its atomic children if it takes a union. -/
def Direct (H : FinHigraph n) (μ : Fin n → List D) (x : Fin n) (d : D) : Prop :=
  (H.sub x = [] ∧ d ∈ μ x) ∨ (H.partitioned x = false ∧ ∃ y ∈ H.sub x, H.sub y = [] ∧ d ∈ μ y)

theorem Direct.means {x : Fin n} {d : D} (h : Direct H μ x d) : OrdMeans H μ x (.atom d) := by
  rcases h with ⟨h, hd⟩ | ⟨hp, y, hy, h, hd⟩
  · exact .atom h hd
  · exact .union (List.ne_nil_of_mem hy) hp hy (.atom h hd)

/-- One direction of invariance: `R` is a simulation of blobs. -/
structure Sim (H : FinHigraph n) (μ : Fin n → List D) (H' : FinHigraph n') (μ' : Fin n' → List D)
    (R : Fin n → Fin n' → Prop) : Prop where
  part : ∀ x x', R x x' → H.partitioned x = H'.partitioned x'
  direct : ∀ x x', R x x' → ∀ d, Direct H μ x d → Direct H' μ' x' d
  child : ∀ x x', R x x' → H.partitioned x = false → ∀ y ∈ H.sub x, H.sub y ≠ [] → ∃ y' ∈ H'.sub x', R y y'
  labels : ∀ x x', R x x' → H.partitioned x = true → H.labels x = H'.labels x'
  comp : ∀ x x', R x x' → H.partitioned x = true → ∀ c, ∀ y ∈ H.component x c, ∃ y' ∈ H'.component x' c, R y y'

theorem Sim.means {R : Fin n → Fin n' → Prop} (s : Sim H μ H' μ' R) {x : Fin n} {v : Value D}
    (h : OrdMeans H μ x v) : ∀ x', R x x' → OrdMeans H' μ' x' v := by
  refine OrdMeans.rec (motive_1 := fun x v _ => ∀ x', R x x' → OrdMeans H' μ' x' v)
    (motive_2 := fun x cs vs _ => ∀ x', (∀ c y, y ∈ H.component x c → ∃ y' ∈ H'.component x' c, R y y') →
      OrdMeansTup H' μ' x' cs vs) ?_ ?_ ?_ ?_ ?_ h
  · intro x d h1 h2 x' r
    exact (s.direct x x' r d (.inl ⟨h1, h2⟩)).means
  · intro x y v _ hp hy hm ih x' r
    by_cases hs : H.sub y = []
    · rcases ordMeans_cases H μ hm with ⟨-, d, hd, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (s.direct x x' r d (.inr ⟨hp, y, hy, hs, hd⟩)).means
      · exact absurd hs h
      · simp [FinHigraph.partitioned, FinHigraph.labels, hs] at h
    · obtain ⟨y', hy', r'⟩ := s.child x x' r hp y hy hs
      exact .union (List.ne_nil_of_mem hy') ((s.part x x' r).symm.trans hp) hy' (ih y' r')
  · intro x vs hp _ ih x' r
    refine .prod ((s.part x x' r).symm.trans hp) ?_
    rw [← s.labels x x' r hp]
    exact ih x' (fun c y hy => s.comp x x' r hp c y hy)
  · intro x x' _; exact .nil
  · intro x y c cs v vs hy _ _ ih ih' x' hc
    obtain ⟨y', hy', r'⟩ := hc c y hy
    exact .cons hy' (ih y' r') (ih' x' hc)

theorem ordMeans_iff_of_sim {R : Fin n → Fin n' → Prop} (s : Sim H μ H' μ' R)
    (t : Sim H' μ' H μ (fun a b => R b a)) {x x'} (r : R x x') (v : Value D) :
    OrdMeans H μ x v ↔ OrdMeans H' μ' x' v :=
  ⟨fun h => s.means h x' r, fun h => t.means h x r⟩

theorem ordMeans_congr_atomic {n : ℕ} {D : Type} (H : FinHigraph n) {μ μ' : Fin n → List D}
    (hμ : ∀ x, H.sub x = [] → μ x = μ' x) (x : Fin n) (v : Value D) : OrdMeans H μ x v ↔ OrdMeans H μ' x v := by
  have key : ∀ μ μ' : Fin n → List D, (∀ x, H.sub x = [] → μ x = μ' x) → Sim H μ H μ' Eq := by
    intro μ μ' h
    refine ⟨fun _ _ e => e ▸ rfl, ?_, fun x x' e _ y hy _ => ⟨y, e ▸ hy, rfl⟩,
      fun _ _ e _ => e ▸ rfl, fun x x' e _ c y hy => ⟨y, e ▸ hy, rfl⟩⟩
    rintro x _ rfl d (⟨hs, hd⟩ | ⟨hp, y, hy, hs, hd⟩)
    · exact .inl ⟨hs, h x hs ▸ hd⟩
    · exact .inr ⟨hp, y, hy, hs, h y hs ▸ hd⟩
  exact ordMeans_iff_of_sim (key μ μ' hμ) (R := Eq)
    ⟨fun a b (e : b = a) => e ▸ rfl, fun a b (e : b = a) d hd => e ▸ (key μ' μ fun x h =>
      (hμ x h).symm).direct a a rfl d (e ▸ hd),
      fun a b (e : b = a) _ y hy _ => ⟨y, e ▸ hy, rfl⟩, fun a b (e : b = a) _ => e ▸ rfl,
      fun a b (e : b = a) _ c y hy => ⟨y, e ▸ hy, rfl⟩⟩ rfl v

end Cascade.FinHigraph
