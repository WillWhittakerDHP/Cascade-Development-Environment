import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import CascadeMemory.Inquiry.Menus.SufficientPartitions

/-!
# Which installations a disconnection certificate may merge

A partition of the installations is admissible for `(s, t)` when the pooled graph of every block leaves `t` unreachable
from `s`. These are the partitions along which a certificate can be measurable
(`exists_measurable_cert_iff_admissible`), and the sufficient partitions for the sets of installations whose pooled
graph does not lead from `s` to `t` (`admissible_iff_sufficient`). They are closed under refinement (`Admissible.of_le`)
but not under join, so there may be no coarsest one (`no_greatest_admissible`); each lies below a maximal one
(`Admissible.exists_le_maximal`), and an admissible partition is maximal iff no two of its blocks can be merged
(`Admissible.maximal_iff`). For the network `edgeNetwork H` of a graph `H` the kernel of `c` is admissible iff `c` is a
proper colouring of `H` (`edgeNetwork_admissible_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation
open Cascade.Excursion.Confinement (NoExit)
open Cascade.Inquiry.Menus.SufficientPartitions

variable {V Sel : Type*}

/-- The edges of the installations in `S`, taken together, do not lead from `s` to `t`. -/
def PoolSeparates (E : Sel → V → V → Prop) (s t : V) (S : Set Sel) : Prop :=
  ¬ ReflTransGen (fun x y => ∃ σ ∈ S, E σ x y) s t

/-- No block of the partition `r` pools to a connection from `s` to `t`. -/
def Admissible (E : Sel → V → V → Prop) (s t : V) (r : Setoid Sel) : Prop :=
  ∀ σ, PoolSeparates E s t {τ | r τ σ}

variable {E : Sel → V → V → Prop} {s t : V}

theorem PoolSeparates.subset {S T : Set Sel} (h : PoolSeparates E s t T) (hST : S ⊆ T) :
    PoolSeparates E s t S :=
  fun hr => h (ReflTransGen.mono (fun _ _ ⟨σ, hσ, e⟩ => ⟨σ, hST hσ, e⟩) _ _ hr)

theorem exists_measurable_cert_iff_admissible {B : Type*} (π : Sel → B) :
    (∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔ Admissible E s t (Setoid.ker π) :=
  exists_measurable_cert_iff E s t π

theorem isLowerSet_poolSeparates : IsLowerSet {S | PoolSeparates E s t S} := fun _ _ hST h => h.subset hST

theorem admissible_iff_sufficient {r : Setoid Sel} :
    Admissible E s t r ↔ Sufficient (Subtype.val : {S | PoolSeparates E s t S} → Set Sel) r := by
  simp only [sufficient_val_iff isLowerSet_poolSeparates, Admissible, r.comm', Set.mem_setOf_eq]

theorem Admissible.of_le {r r' : Setoid Sel} (h : Admissible E s t r) (hr : r' ≤ r) :
    Admissible E s t r' :=
  admissible_iff_sufficient.2 ((admissible_iff_sufficient.1 h).of_le hr)

theorem admissible_bot_iff : Admissible E s t ⊥ ↔ ∀ σ, ¬ ReflTransGen (E σ) s t := by
  simp [Admissible, PoolSeparates]

theorem Admissible.exists_le_maximal {r : Setoid Sel} (h : Admissible E s t r) :
    ∃ m, r ≤ m ∧ Maximal (Admissible E s t) m := by
  simp only [funext fun r => propext (admissible_iff_sufficient (E := E) (s := s) (t := t) (r := r))] at h ⊢
  refine h.exists_le_maximal fun c ⟨B, hB⟩ hch hA => (offers_val_iff isLowerSet_poolSeparates).2 fun hr => ?_
  -- a chain of steps uses finitely many installations
  suffices ∀ v, ReflTransGen (fun x y => ∃ σ ∈ ⋃₀ c, E σ x y) s v →
      ∃ A ∈ c, ReflTransGen (fun x y => ∃ σ ∈ A, E σ x y) s v from
    let ⟨A, h, hr⟩ := this t hr; (offers_val_iff isLowerSet_poolSeparates).1 (hA A h) hr
  intro v hv
  induction hv with
  | refl => exact ⟨B, hB, .refl⟩
  | tail _ e ih =>
    obtain ⟨A, hA, hr⟩ := ih
    obtain ⟨σ, ⟨A', hA', hσ⟩, e⟩ := e
    obtain ⟨K, hK, h1, h2⟩ := hch.directedOn A hA A' hA'
    exact ⟨K, hK, (ReflTransGen.mono (fun _ _ ⟨ρ, hρ, e⟩ => ⟨ρ, h1 hρ, e⟩) _ _ hr).tail ⟨σ, h2 hσ, e⟩⟩

theorem Admissible.maximal_iff {r : Setoid Sel} (h : Admissible E s t r) :
    Maximal (Admissible E s t) r ↔
      ∀ σ τ, ¬ r σ τ → ¬ PoolSeparates E s t ({ρ | r ρ σ} ∪ {ρ | r ρ τ}) := by
  simp only [funext fun r => propext (admissible_iff_sufficient (E := E) (s := s) (t := t) (r := r))] at h ⊢
  simp only [h.maximal_iff, offers_val_iff isLowerSet_poolSeparates, r.comm', Set.mem_setOf_eq]

theorem E3_cert_explicit : Cert E3 0 2 ![Set.univ, {true}, ∅] := by
  refine ⟨by simp, by simp, ?_⟩
  rintro (_ | _) x y ⟨rfl, rfl⟩ <;> simp

/-- `0 → 1 → 2` with its two edges in different installations and a third, `2`, that has neither. -/
def splitRoute (σ x y : Fin 3) : Prop := σ = 0 ∧ x = 0 ∧ y = 1 ∨ σ = 1 ∧ x = 1 ∧ y = 2

theorem no_greatest_admissible :
    Admissible splitRoute 0 2 (Setoid.ker ![true, false, true]) ∧
      Admissible splitRoute 0 2 (Setoid.ker ![true, false, false]) ∧
      ∀ m, ¬ IsGreatest {r | Admissible splitRoute 0 2 r} m := by
  have key : ∀ f : Fin 3 → Bool, f 0 ≠ f 1 → Admissible splitRoute 0 2 (Setoid.ker f) := by
    intro f hf σ h
    by_cases h0 : f σ = f 0
    · have := NoExit.mem (U := {v : Fin 3 | v ≠ 2}) (by
        rintro x y _ ⟨τ, hτ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · exact (by decide : (1 : Fin 3) ≠ 2)
        · exact absurd (h0.symm.trans hτ.symm) hf) (by decide : (0 : Fin 3) ≠ 2) h
      exact this rfl
    · have := NoExit.mem (U := {v : Fin 3 | v = 0}) (by
        rintro x y hx ⟨τ, hτ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · exact absurd hτ.symm h0
        · exact absurd hx (by decide)) rfl h
      exact absurd this (by decide)
  have h1 := key ![true, false, true] (by decide)
  have h2 := key ![true, false, false] (by decide)
  refine ⟨h1, h2, fun m hm => hm.1 0 ?_⟩
  have h20 : m 2 0 := hm.2 h1 (rfl : (![true, false, true] : Fin 3 → Bool) 2 = _)
  have h12 : m 1 2 := hm.2 h2 (rfl : (![true, false, false] : Fin 3 → Bool) 1 = _)
  exact .tail (.single ⟨0, m.refl 0, .inl ⟨rfl, rfl, rfl⟩⟩)
    ⟨1, m.trans h12 h20, .inr ⟨rfl, rfl, rfl⟩⟩

/-- One installation for each vertex of `H`, and a middle vertex `some (some (u, v))` for each adjacent
pair, entered from `none` in installation `u` and left for `some none` in installation `v`. -/
def edgeNetwork {W : Type*} (H : SimpleGraph W) (w : W) (x y : Option (Option (W × W))) : Prop :=
  ∃ u v, H.Adj u v ∧
    (w = u ∧ x = none ∧ y = some (some (u, v)) ∨ w = v ∧ x = some (some (u, v)) ∧ y = some none)

theorem edgeNetwork_admissible_iff {W C : Type*} (H : SimpleGraph W) (c : W → C) :
    Admissible (edgeNetwork H) none (some none) (Setoid.ker c) ↔ ∀ u v, H.Adj u v → c u ≠ c v := by
  refine ⟨fun h u v huv hc => h v ?_, fun h w hr => ?_⟩
  · exact .tail (.single ⟨u, hc, u, v, huv, .inl ⟨rfl, rfl, rfl⟩⟩)
      ⟨v, rfl, u, v, huv, .inr ⟨rfl, rfl, rfl⟩⟩
  · have := NoExit.mem (U := {x | x = none ∨ ∃ u v, x = some (some (u, v)) ∧ c u = c w}) (by
      rintro x y hx ⟨a, ha, u, v, huv, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact .inr ⟨a, v, rfl, ha⟩
      · obtain hx | ⟨u', v', hx, hu⟩ := hx
        · cases hx
        · cases hx
          exact absurd (hu.trans ha.symm) (h _ _ huv)) (.inl rfl) hr
    simp at this

end Cascade.Form.Graph.Certificates.CutsAndBundles
