import CascadeMemory.Form.Graph.Certificates.GuardConditions
import CascadeMemory.Form.Graph.Certificates.PortContraction

/-!
# Routes that need a driving force

When a connection can be used only down a gradient, a target at least as high as the source and distinct from it is out
of reach, however the two are connected (`lt_of_reach_downhill`). A certificate that ignores the gradient exists, over
all gradients, only for a cut in the network (`state_blind_cert_iff_cut`). Possible reach asks for one route and one
state that drives all of it (`exists_reach_in_state_iff_walk`). Adding the steps `p → q` and `q → p` is exact for
bounded reach iff `p = q` or both are already connections (`merge_ports_reachLe_exact_iff`); for distinct ports it is
never exact on `Downhill C h` (`not_merge_ports_exact_downhill`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

variable {V : Type*}

/-- The connections of `C` along which `h` falls. The value `h v` stands for the potential at `v`, such as a height or
a pressure. -/
def Downhill {R : Type*} [LT R] (C : V → V → Prop) (h : V → R) (x y : V) : Prop := C x y ∧ h y < h x

theorem lt_of_reach_downhill {R : Type*} [Preorder R] {C : V → V → Prop} {h : V → R} {s t : V}
    (hr : ReflTransGen (Downhill C h) s t) : t = s ∨ h t < h s := by
  induction hr with
  | refl => exact .inl rfl
  | tail _ e ih => exact .inr (ih.elim (· ▸ e.2) e.2.trans)

theorem state_blind_cert_iff_cut (C : V → V → Prop) (s t : V) :
    (∃ I, Cert (fun h : V → ℕ => Downhill C h) s t I ∧ ∀ v h h', (h ∈ I v ↔ h' ∈ I v)) ↔
      ¬ ReflTransGen C s t := by
  classical
  rw [exists_constant_cert_iff, not_iff_not]
  constructor
  · exact fun hr => ReflTransGen.mono (fun _ _ ⟨_, e⟩ => e.1) _ _ hr
  · refine fun hr => reflTransGen_closed (fun x y e => ?_) _ _ hr
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    · exact .single ⟨fun v => if v = x then 1 else 0, e, by simp [Ne.symm hxy]⟩

theorem exists_reach_in_state_iff_walk {State : Type*} {A : Set (Set (V × V))} (hA : IsLowerSet A)
    (usable : State → Set (V × V)) (s t : V) :
    (∃ F ∈ A, ∃ z, Reach (F ∩ usable z) s t) ↔ ∃ p : Walk s t, p.edges ∈ A ∧ ∃ z, p.edges ⊆ usable z := by
  constructor
  · rintro ⟨F, hF, z, h⟩
    obtain ⟨p, hp⟩ := h.exists_walk
    exact ⟨p, hA (hp.trans Set.inter_subset_left) hF, z, hp.trans Set.inter_subset_right⟩
  · rintro ⟨p, hp, z, hz⟩
    exact ⟨_, hp, z, p.reach.mono (Set.subset_inter subset_rfl hz)⟩

open TranslatedObservation in
open Form.Graph.DirectedReach (add) in
theorem merge_ports_reachLe_exact_iff (E : V → V → Prop) (p q : V) :
    (∀ x y n, ReachLe (add (add E p q) q p) x y n ↔ ReachLe E x y n) ↔ p = q ∨ E p q ∧ E q p := by
  have one : ∀ {x y : V}, ReachLe E x y 1 → x = y ∨ E x y := by
    rintro x y ⟨m, hm, hr⟩
    interval_cases m
    · exact .inl hr
    · obtain ⟨z, hz, rfl⟩ := hr
      exact .inr hz
  constructor
  · intro h
    have h1 := one ((h p q 1).1 ⟨1, le_rfl, q, .inl (.inr ⟨rfl, rfl⟩), rfl⟩)
    have h2 := one ((h q p 1).1 ⟨1, le_rfl, p, .inr ⟨rfl, rfl⟩, rfl⟩)
    by_cases hpq : p = q
    · exact .inl hpq
    · exact .inr ⟨h1.resolve_left hpq, h2.resolve_left (Ne.symm hpq)⟩
  · intro h x y n
    rw [(contract_reachLe_exact_iff (add E p q) q p).2 (h.imp Eq.symm fun h => .inl h.2),
      (contract_reachLe_exact_iff E p q).2 (h.imp_right And.left)]

open TranslatedObservation in
open Form.Graph.DirectedReach (add) in
theorem not_merge_ports_exact_downhill {R : Type*} [Preorder R] (C : V → V → Prop) (h : V → R) {p q : V}
    (hpq : p ≠ q) : ¬ ∀ x y n, ReachLe (add (add (Downhill C h) p q) q p) x y n ↔
      ReachLe (Downhill C h) x y n := fun H =>
  ((merge_ports_reachLe_exact_iff _ p q).1 H).elim hpq fun h => lt_asymm h.1.2 h.2.2

end Cascade.Form.Graph.Certificates.CutsAndBundles
