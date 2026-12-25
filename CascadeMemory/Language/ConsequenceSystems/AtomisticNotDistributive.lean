import CascadeMemory.Language.ConsequenceSystems.ConvexGeometry
import Mathlib.Order.UpperLower.Closure

/-!
# Atomistic lattices of closed sets that are not distributive

With three distinct vertices the lattice of reachability relations is not meet-distributive
(`ReachR.not_meetDistributive`).  An atomistic meet-distributive lattice need not be distributive: the order-convex
subsets of a chain of three elements form one (`convex_atomistic_not_distributive`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Relation

theorem ReachR.not_meetDistributive {V : Type*} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ MeetDistributive (isConsequence (V := V)).toClosureOperator.Closeds := by
  intro h
  let I := isConsequence (V := V)
  -- the relations that let nothing leave `x` are coatoms, and only equality lies below all of them
  have hP (x : V) : cl {p : V × V | p.1 = x → p.2 = x} = {p | p.1 = x → p.2 = x} := by
    refine (I.ext _).antisymm' ?_
    rintro ⟨u, v⟩ (huv : ReflTransGen _ u v) rfl
    induction huv with
    | refl => rfl
    | tail _ h ih => exact h ih
  have hcov (x y : V) (hxy : x ≠ y) : I.closed {p | p.1 = x → p.2 = x} ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.2 fun e => ?_, fun Q hQ hQt => hQt.not_ge ?_⟩
    · have : (x, y) ∈ (I.closed {p : V × V | p.1 = x → p.2 = x}).1 :=
        e ▸ (le_top : I.closed univ ≤ ⊤) (I.ext _ trivial)
      exact hxy (((hP x).subset this) rfl).symm
    · obtain ⟨⟨u, z⟩, hz, hn⟩ := not_subset.1 hQ.not_ge
      have hPQ := I.closed_le.1 hQ.le
      obtain ⟨rfl, hzu⟩ : u = x ∧ z ≠ x := by simpa using fun h' => hn (I.ext _ h')
      rintro ⟨s, t⟩ -
      by_cases hs : s = u
      · subst hs
        exact (I.closed_coe Q).le ((ReflTransGen.single hz).tail (hPQ fun e => absurd e hzu))
      · exact hPQ fun e => absurd e hs
  have hbot : IsGLB {C | C ⋖ (⊤ : I.toClosureOperator.Closeds)} ⊥ := by
    refine ⟨fun _ _ => bot_le, fun Q hQ => ?_⟩
    rintro ⟨x, y⟩ hxy
    by_cases e : x = y
    · subst e; exact I.bot_eq.ge (loop_mem _ _)
    · exact absurd ((hP x).subset (hQ (hcov x y e) hxy) rfl).symm e
  have hle := h ⊤ ⊥ hbot (I.closed {(a, b)}) ⟨bot_le, le_top⟩ (I.closed {(a, c)}) ⟨bot_le, le_top⟩
    (I.closed {(c, b)}) ⟨bot_le, le_top⟩
  have hinf (q : V × V) (hq : (a, b) ≠ q) : I.closed {(a, b)} ⊓ I.closed {q} = ⊥ :=
    ((isAtom_closed hab).le_iff.1 inf_le_left).resolve_right fun e =>
      hq ((mem_cl_singleton hab).1 (inf_eq_left.1 e (I.ext _ rfl)))
  rw [hinf _ (by simp [hbc]), hinf _ (by simp [hac]), sup_bot_eq, I.closed_sup] at hle
  refine (isAtom_closed hab).1 (le_bot_iff.1 ((le_inf le_rfl (I.closed_le.2 ?_)).trans hle))
  rintro _ rfl
  exact (ReflTransGen.single (by simp [pairRel])).tail (by simp [pairRel] : pairRel _ c b)

theorem convex_atomistic_not_distributive :
    ∃ h : IsConsequence fun S : Set (Fin 3) => (upperClosure S ∩ lowerClosure S : Set (Fin 3)),
      IsAtomistic h.toClosureOperator.Closeds ∧ MeetDistributive h.toClosureOperator.Closeds ∧
        ¬ ∀ x y z : h.toClosureOperator.Closeds, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := by
  have I : IsConsequence fun S : Set (Fin 3) => (upperClosure S ∩ lowerClosure S : Set (Fin 3)) :=
    { ext := fun S => subset_inter subset_upperClosure subset_lowerClosure
      mono := fun h => inter_subset_inter (upperClosure_anti h) (lowerClosure_mono h)
      idem := fun S => (inter_subset_inter (upperClosure_min inter_subset_left (upperClosure S).upper)
        (lowerClosure_min inter_subset_right (lowerClosure S).lower)).antisymm
          (subset_inter subset_upperClosure subset_lowerClosure) }
  have hs (a : Fin 3) : (upperClosure {a} ∩ lowerClosure {a} : Set (Fin 3)) = {a} := by
    ext x; simp [le_antisymm_iff, and_comm]
  have hbot : (⊥ : I.toClosureOperator.Closeds).1 = ∅ :=
    (congrArg Subtype.val I.bot_eq).trans (eq_empty_of_forall_notMem fun a ⟨⟨_, h, _⟩, _⟩ => h)
  have hatom (a : Fin 3) : IsAtom (I.closed {a}) := by
    refine ⟨fun e => ?_, fun x hx => Subtype.ext ?_⟩
    · exact (hbot.subset (e.le (I.ext _ rfl)) : a ∈ (∅ : Set (Fin 3)))
    · rw [hbot]
      exact (subset_singleton_iff_eq.1 ((hs a).subset.trans' hx.le)).resolve_right
        fun e => hx.ne (Subtype.ext (e.trans (hs a).symm))
  refine ⟨I, ⟨fun x => ⟨{y | IsAtom y ∧ y ≤ x}, ⟨fun y hy => hy.2, fun z hz a ha => ?_⟩,
    fun y hy => hy.1⟩⟩, ?_, fun h => ?_⟩
  · exact hz ⟨hatom a, I.closed_le.2 (singleton_subset_iff.2 ha)⟩ (I.ext _ rfl)
  · have : Finite I.toClosureOperator.Closeds := Subtype.finite
    refine (meetDistributive_iff_closedSets_antiExchange _).2 ⟨Fin 3, inferInstance, _, I, ?_, by simp,
      ⟨(Equiv.subtypeEquivRight fun _ => I.toClosureOperator.isClosed_iff).toOrderIso (fun _ _ h => h)
        fun _ _ h => h⟩⟩
    intro S e f hne he hf hfe hef
    simp only [mem_inter_iff, SetLike.mem_coe, mem_upperClosure, mem_lowerClosure, mem_insert_iff, exists_eq_or_imp,
      not_and_or, not_exists] at *
    grind
  · have := h (I.closed {1}) (I.closed {0}) (I.closed {2})
    have h1 : (1 : Fin 3) ∈ (I.closed {1} ⊓ (I.closed {0} ⊔ I.closed {2})).1 := by
      rw [I.closed_sup, I.coe_inf]
      exact ⟨I.ext _ rfl, ⟨0, by simp, by decide⟩, 2, by simp, by decide⟩
    have hd (q : Fin 3) (hq : 1 ≠ q) : I.closed {1} ⊓ I.closed {q} = ⊥ :=
      ((hatom 1).le_iff.1 inf_le_left).resolve_right fun e => hq ((hs q).subset (inf_eq_left.1 e (I.ext _ rfl)))
    rw [hd 0 (by decide), hd 2 (by decide), sup_bot_eq] at this
    exact (hbot.subset (this h1) : (1 : Fin 3) ∈ (∅ : Set (Fin 3)))

end Cascade.Language.ConsequenceSystems
