import CascadeMemory.Contact.Relations.Symmetry
import CascadeMemory.Observation.Constancy.SymmetryAndLocality

/-!
# Which contacts an invariant observation resolves

The configurations are the reflexive symmetric adjacencies on a cell set.  `invariant_resolves_contact_iff` says for
which pairs of regions some observation invariant under a given group of permutations of the cells resolves contact.

* All permutations, with three cells or more: contact of `U` and `V` is resolved only where every configuration agrees
  on it, that is, where one region is empty or the two overlap (`permInvariant_resolves_contact_iff`).  The isomorphism
  type resolves more only with at most two cells (`orbit_resolves_contact_iff`).
* The permutations that fix the cells of a set `N`: contact of two distinct cells is resolvable exactly when both are
  in `N` or no third cell is outside `N` (`named_resolves_touch_iff`).
-/

set_option autoImplicit false

namespace Cascade.Contact.Relations

open Cascade.Observation Equiv

variable {W : Type}

theorem invariant_resolves_contact_iff (G : Subgroup (Perm W)) (U V : Set W) :
    (∃ (O : Type) (obs : (W → W → Prop) → O), (∀ σ ∈ G, ∀ Rc, obs (transport σ Rc) = obs Rc) ∧
      Resolves (Configs W) obs fun Rc => contact Rc U V) ↔
    (U ∩ V).Nonempty ∨ ∀ σ ∈ G, ∀ u ∈ U, ∀ v ∈ V, (σ u ∈ U ∧ σ v ∈ V) ∨ (σ u ∈ V ∧ σ v ∈ U) := by
  have hΓ : ∀ t ∈ transport '' (G : Set (Perm W)), ∀ Rc, t Rc ∈ Configs W ↔ Rc ∈ Configs W := by
    rintro _ ⟨σ, -, rfl⟩ Rc
    refine ⟨fun h => ?_, transport_mem⟩
    have := transport_mem (σ := σ⁻¹) h
    rwa [show transport σ⁻¹ (transport σ Rc) = Rc from funext₂ fun x y => by simp [transport, Perm.inv_def]] at this
  have := exists_invariant_resolves_iff hΓ fun Rc => contact Rc U V
  simp only [Set.forall_mem_image, SetLike.mem_coe] at this
  rw [this]
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hd σ hσ u hu v hv => ?_
    obtain ⟨x, hx, y, hy, h | ⟨h, h'⟩ | ⟨h, h'⟩⟩ :=
      (h hσ _ (edgeAdj_mem u v)).mpr ⟨u, hu, v, hv, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact absurd ⟨x, hx, σ.symm.injective h ▸ hy⟩ hd
    · rw [symm_apply_eq] at h h'; subst h h'; exact .inl ⟨hx, hy⟩
    · rw [symm_apply_eq] at h h'; subst h h'; exact .inr ⟨hy, hx⟩
  · rintro (hd | h) σ hσ Rc hR
    · exact propext (iff_of_true (contact_of_inter (transport_mem hR).1 hd) (contact_of_inter hR.1 hd))
    · refine propext ⟨fun ⟨x, hx, y, hy, r⟩ => ?_, fun ⟨u, hu, v, hv, r⟩ => ?_⟩
      · rcases h _ (inv_mem hσ) x hx y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨_, h1, _, h2, r⟩, ⟨_, h2, _, h1, hR.2.symm _ _ r⟩]
      · rcases h σ hσ u hu v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨_, h1, _, h2, by simpa [transport]⟩, ⟨_, h2, _, h1, by simpa [transport] using hR.2.symm _ _ r⟩]

theorem permInvariant_resolves_contact_iff {O : Type} {obs : (W → W → Prop) → O} (hobs : PermInvariantObs obs)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U V : Set W) :
    Resolves (Configs W) obs (fun Rc => contact Rc U V) ↔ U = ∅ ∨ V = ∅ ∨ (U ∩ V).Nonempty := by
  classical
  have third (u v : W) : ∃ w, w ≠ u ∧ w ≠ v := by
    by_contra hw
    have hw (w : W) : w = u ∨ w = v := by_contra fun h => hw ⟨w, not_or.1 h⟩
    have := hw a; have := hw b; have := hw c; grind
  constructor
  · intro h
    rcases U.eq_empty_or_nonempty with hU | ⟨u, hu⟩
    · exact .inl hU
    rcases V.eq_empty_or_nonempty with hV | ⟨v, hv⟩
    · exact .inr (.inl hV)
    refine .inr (.inr <| by_contra fun hd => ?_)
    have h := ((invariant_resolves_contact_iff ⊤ U V).1 ⟨O, obs, fun σ _ => hobs σ, h⟩).resolve_left hd
    have hn {x} (hx : x ∈ U) : x ∉ V := fun hx' => hd ⟨x, hx, hx'⟩
    have huv : u ≠ v := fun e => hn hu (e ▸ hv)
    obtain ⟨w, hwu, hwv⟩ := third u v
    have h1 := h (swap v w) trivial u hu v hv
    have h2 := h (swap u w) trivial u hu v hv
    rw [swap_apply_of_ne_of_ne huv hwu.symm, swap_apply_left] at h1
    rw [swap_apply_left, swap_apply_of_ne_of_ne huv.symm hwv.symm] at h2
    have := hn hu; have := @hn v; have := @hn w; tauto
  · rintro h R hR R' hR' -
    rcases h with rfl | rfl | h
    · simp [contact, _root_.Organization.Lift.Ex]
    · simp [contact, _root_.Organization.Lift.Ex]
    · exact propext (iff_of_true (contact_of_inter hR.1 h) (contact_of_inter hR'.1 h))

theorem orbit_resolves_contact_iff (U V : Set W) :
    Resolves (Configs W) orbitObs (fun Rc => contact Rc U V) ↔
      U = ∅ ∨ V = ∅ ∨ (U ∩ V).Nonempty ∨ ∀ x y z : W, x = y ∨ x = z ∨ y = z := by
  by_cases h3 : ∀ x y z : W, x = y ∨ x = z ∨ y = z
  · refine iff_of_true ?_ (.inr (.inr (.inr h3)))
    obtain ⟨O, obs, hobs, h⟩ := (invariant_resolves_contact_iff ⊤ U V).2 <| or_iff_not_imp_left.2
      fun hd σ _ u hu v hv => by
        have hne : u ≠ v := fun e => hd ⟨u, hu, e ▸ hv⟩
        have := σ.injective.ne hne
        have := h3 (σ u) u v; have := h3 (σ v) u v
        grind
    intro R hR R' hR' e
    have hmem : R' ∈ orbitObs R' := ⟨1, rfl⟩
    rw [← e] at hmem
    obtain ⟨σ, rfl⟩ := hmem
    exact h R hR _ hR' (hobs σ trivial R).symm
  · simp only [h3, or_false]
    push Not at h3
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
    exact permInvariant_resolves_contact_iff orbitObs_permInvariant hab hac hbc U V

theorem named_resolves_touch_iff (N : Set W) {a b : W} (hab : a ≠ b) :
    (∃ (O : Type) (obs : (W → W → Prop) → O),
      (∀ σ : Perm W, (∀ n ∈ N, σ n = n) → ∀ Rc, obs (transport σ Rc) = obs Rc) ∧
        Resolves (Configs W) obs (touchQ a b)) ↔ (a ∈ N ∧ b ∈ N) ∨ ∀ x ∉ N, x = a ∨ x = b := by
  classical
  have hG (σ : Perm W) : σ ∈ fixingSubgroup (Perm W) N ↔ ∀ n ∈ N, σ n = n := by
    simp [mem_fixingSubgroup_iff]
  have := invariant_resolves_contact_iff (fixingSubgroup (Perm W) N) {a} {b}
  simp only [hG] at this
  refine this.trans ?_
  simp only [Set.singleton_inter_nonempty, Set.mem_singleton_iff, forall_eq, hab, false_or]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hN, x, hx, hxa, hxb⟩ := hn
    by_cases ha : a ∈ N
    · have := h (swap b x) fun n hn => swap_apply_of_ne_of_ne (fun e => hN ha (e ▸ hn)) fun e => hx (e ▸ hn)
      simp_all
    · have := h (swap a x) fun n hn => swap_apply_of_ne_of_ne (fun e => ha (e ▸ hn)) fun e => hx (e ▸ hn)
      simp_all
  · rintro (⟨ha, hb⟩ | h) σ hσ
    · exact .inl ⟨hσ a ha, hσ b hb⟩
    · have hne := σ.injective.ne hab
      have key (x : W) (hx : x = a ∨ x = b) : σ x = a ∨ σ x = b := by
        by_cases hN : σ x ∈ N
        · rwa [σ.injective (hσ _ hN)]
        · exact h _ hN
      have := key a (.inl rfl); have := key b (.inr rfl)
      grind

end Cascade.Contact.Relations
