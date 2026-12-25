import CascadeMemory.Withdrawal.FollowUps.Referent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-!
# When a referent map leaves the grounds of the replies themselves

A follow-up about the referent `f a` compares replies by the Yes and No grounds of their referents.  If `f` is the reply
part of a symmetry of the whole setting, these can be replaced by the replies' own
(`interch_iff_own_grounds_of_symmetry`).  It is not enough that `f` commutes with every symmetry of the response
relation: interchangeability need then be neither being warranted together nor equality of `Dset R`
(`equivariant_referent_not_demand_level`, where the replies are acceptable at one, two and three situations, so every
symmetry of `R` fixes each reply).  The No grounds of two referents can be dropped, equal Yes grounds forcing equal No
grounds whatever the base, premises and catalogue, exactly when the two are acceptable at the same situations or at
every situation at least one of them is (`no_grounds_follow_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open _root_.Organization.Incidence Cascade.Support Support.Grounds

theorem interch_iff_own_grounds_of_symmetry {M A P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P}
    {R : M → A → Prop} {f : A → A} (σ : M ≃ M) (π : P ≃ P) (hb : ∀ m, σ m ∈ base ↔ m ∈ base)
    (hp : ∀ p m, prem (π p) (σ m) ↔ prem p m) (hC : ∀ p, π p ∈ C ↔ p ∈ C)
    (hR : ∀ m a, R (σ m) (f a) ↔ R m a) (a b : A) :
    Interch base prem C (fun a m => R m (f a)) a b ↔
      Dset R base prem C a = Dset R base prem C b ∧
        Dset (fun m c => ¬ R m c) base prem C a = Dset (fun m c => ¬ R m c) base prem C b := by
  refine Iff.trans ?_ (interch_referent_iff base prem C R id a b)
  have mem (S : Set P) (m : M) : σ m ∈ fam base prem S ↔ m ∈ fam base prem (π ⁻¹' S) := by
    refine and_congr (hb m) ⟨fun h p hS => (hp p m).1 (h _ hS), fun h p hS => ?_⟩
    simpa using (hp (π.symm p) m).2 (h _ (by simpa using hS))
  have key (S : Set P) (c : A) : verdict (fun m => R m (f c)) (fam base prem S) =
      verdict (fun m => R m c) (fam base prem (π ⁻¹' S)) := by
    simp only [verdict, ← σ.forall_congr_right (q := fun m => m ∈ fam base prem S → _), mem, hR]
  simp only [Interch, EvidenceInterch, key, id]
  refine ⟨fun h S hS => ?_, fun h S hS => h _ fun p hp => (hC p).1 (hS hp)⟩
  simpa using h (π.symm ⁻¹' S) fun p hp => by simpa using (hC _).2 (hS hp)

theorem no_grounds_follow_iff {M B : Type} (R : M → B → Prop) (c d : B) :
    (∀ (P : Type) (base : Set M) (prem : P → M → Prop) (C : Set P),
        Dset R base prem C c = Dset R base prem C d →
          Dset (fun m b => ¬ R m b) base prem C c = Dset (fun m b => ¬ R m b) base prem C d) ↔
      (∀ m, R m c ↔ R m d) ∨ ∀ m, R m c ∨ R m d := by
  simp only [Dset, Set.ext_iff, Set.mem_ofPred_eq, and_congr_right_iff, mem_up]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hn
    have := h Empty {m, n} nofun ∅
    simp [fam] at this
    grind
  · intro h P base prem C e S hS
    have := e S hS
    grind

theorem equivariant_referent_not_demand_level :
    let R : Fin 3 → Fin 3 → Prop := fun m a => m ≤ a
    let f : Fin 3 → Fin 3 := ![0, 2, 2]
    let prem : Fin 3 → Fin 3 → Prop := fun p m => m ≤ p
    (∀ σ τ : Equiv.Perm (Fin 3), (∀ m a, R (σ m) (τ a) ↔ R m a) → ∀ a, f (τ a) = τ (f a)) ∧
      (∀ a, a ∈ up R (fam Set.univ prem Set.univ)) ∧
      ¬ Interch Set.univ prem Set.univ (fun a m => R m (f a)) 0 1 ∧
      Interch Set.univ prem Set.univ (fun a m => R m (f a)) 1 2 ∧
      Dset R Set.univ prem Set.univ 1 ≠ Dset R Set.univ prem Set.univ 2 := by
  intro R f prem
  refine ⟨by decide, fun a m hm => hm.2 a trivial, fun h => ?_, fun _ _ => rfl, fun h => ?_⟩
  · have := congrArg Prod.fst (h ∅ (Set.empty_subset _))
    simp [verdict, fam, R, f] at this
    revert this; decide
  · have := (Set.ext_iff.1 h ∅).2 ⟨Set.empty_subset _, fun m _ => Fin.le_last m⟩
    exact absurd (show (2 : Fin 3) ≤ 1 from this.2 ⟨trivial, nofun⟩) (by decide)

end Cascade.Withdrawal.FollowUps.Referent
