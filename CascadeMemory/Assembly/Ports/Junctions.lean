import Cascade.Assembly
import Mathlib

/-!
# Junctions of relational port laws

Members meet at one value, and their flows add to a total that a supply law admits there.  Neither the supply nor the
members need be functions.  The supply's port states in the assembly are the common part of its own law and what the
members draw together (`port_image_junction`).  With the value alone as interface, the junction amalgamates exactly when
the value fixes the total flow (`junctionPS_amalg_iff`); with the whole port state as interface, it is the join of the
supply's law and the open junction of the members (`junction_eq_join`).

An open junction can be functional in two senses: the members' separate flows are fixed by the value
(`open_flows_subsingleton_iff`), or their total is (`open_port_subsingleton_iff`).  Where every member admits the value,
each holds exactly when every member's own law is functional there; the second needs flows that cancel.

Junctions over times are junctions of laws on functions of time (`mem_junction_pi`).  Two wholes with a member in common
can each have a state and have none together (`shared_member_couples_wholes`).  The value can be the unloaded one while
the draw and the slope of the supply's law are both nonzero (`value_kept_with_slope_and_draw`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Cascade.Assembly

section General
variable {V I κ T : Type*} [Fintype κ] [AddCommMonoid I]

/-- States `(v, j)` of members `S k` sharing the value `v`, with flows `j k` adding to a total that the supply `W`
admits at `v`.  The supply `{p | p.2 = 0}` closes the junction (the flows sum to zero), and `Set.univ` leaves it open.
Membership says that the laws permit a state, not that it occurred. -/
def Junction (W : Set (V × I)) (S : κ → Set (V × I)) : Set (V × (κ → I)) :=
  {m | (m.1, ∑ k, m.2 k) ∈ W ∧ ∀ k, (m.1, m.2 k) ∈ S k}

/-- The supply's port state in a state of the junction: the shared value and the total flow. -/
def port (m : V × (κ → I)) : V × I := (m.1, ∑ k, m.2 k)

variable {W : Set (V × I)} {S : κ → Set (V × I)}

theorem port_image_junction : port '' Junction W S = W ∩ port '' Junction Set.univ S := by
  ext p
  constructor
  · rintro ⟨m, ⟨h, hS⟩, rfl⟩
    exact ⟨h, m, ⟨trivial, hS⟩, rfl⟩
  · rintro ⟨h, m, ⟨-, hS⟩, rfl⟩
    exact ⟨m, ⟨h, hS⟩, rfl⟩

theorem port_image_zeroFlow :
    port '' Junction W (fun _ : κ => {p | p.2 = 0}) = W ∩ {p | p.2 = 0} := by
  ext ⟨v, i⟩
  constructor
  · rintro ⟨m, ⟨h, h0⟩, e⟩
    exact ⟨e ▸ h, by rw [← e]; exact Finset.sum_eq_zero fun k _ => h0 k⟩
  · rintro ⟨h, rfl : i = 0⟩
    exact ⟨(v, 0), ⟨by simpa using h, fun _ => rfl⟩, by simp [port]⟩

theorem mem_junction_pi (W : T → Set (V × I)) (S : T → κ → Set (V × I)) (m : (T → V) × (κ → T → I)) :
    m ∈ Junction {p : (T → V) × (T → I) | ∀ t, (p.1 t, p.2 t) ∈ W t} (fun k => {p | ∀ t, (p.1 t, p.2 t) ∈ S t k}) ↔
      ∀ t, (m.1 t, fun k => m.2 k t) ∈ Junction (W t) (S t) := by
  simp only [Junction, Set.mem_setOf_eq, Finset.sum_apply, forall_and]
  rw [forall_comm (α := κ)]

theorem open_flows_subsingleton_iff {v : V} (h : ∀ k, ∃ i, (v, i) ∈ S k) :
    {j | (v, j) ∈ Junction Set.univ S}.Subsingleton ↔ ∀ k, {i | (v, i) ∈ S k}.Subsingleton := by
  classical
  choose j hj using h
  constructor
  · intro H k i hi i' hi'
    have mem (x) (hx : (v, x) ∈ S k) : Function.update j k x ∈ {j | (v, j) ∈ Junction Set.univ S} :=
      ⟨trivial, fun l => by rcases eq_or_ne l k with rfl | hl <;> simp [*]⟩
    simpa using congrFun (H (mem i hi) (mem i' hi')) k
  · exact fun H a ha b hb => funext fun k => H k (ha.2 k) (hb.2 k)

end General

theorem flows_subsingleton {V I κ : Type*} [Fintype κ] [AddCancelCommMonoid I] {W : Set (V × I)}
    {S : κ → Set (V × I)} {v : V} (k₀ : κ) (hW : {i | (v, i) ∈ W}.Subsingleton)
    (hS : ∀ k ≠ k₀, {i | (v, i) ∈ S k}.Subsingleton) : {j | (v, j) ∈ Junction W S}.Subsingleton := by
  classical
  intro a ha b hb
  have h (k) (hk : k ≠ k₀) : a k = b k := hS k hk (ha.2 k) (hb.2 k)
  have e : ∑ k, a k = ∑ k, b k := hW ha.1 hb.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.add_sum_erase _ b (Finset.mem_univ k₀),
    Finset.sum_congr rfl fun k hk => h k (Finset.ne_of_mem_erase hk)] at e
  exact funext fun k => if hk : k = k₀ then hk ▸ add_right_cancel e else h k hk

theorem open_port_subsingleton_iff {V I κ : Type*} [Fintype κ] [AddCancelCommMonoid I] {S : κ → Set (V × I)} {v : V}
    (h : ∀ k, ∃ i, (v, i) ∈ S k) :
    {i | (v, i) ∈ port '' Junction Set.univ S}.Subsingleton ↔ ∀ k, {i | (v, i) ∈ S k}.Subsingleton := by
  classical
  constructor
  · choose j hj using h
    intro H k i hi i' hi'
    have mem (x) (hx : (v, x) ∈ S k) :
        x + ∑ l ∈ Finset.univ \ {k}, j l ∈ {i | (v, i) ∈ port '' Junction Set.univ S} :=
      ⟨(v, Function.update j k x), ⟨trivial, fun l => by rcases eq_or_ne l k with rfl | hl <;> simp [*]⟩,
        congrArg (Prod.mk v) (Finset.sum_update_of_mem (Finset.mem_univ k) j x)⟩
    exact add_right_cancel (H (mem i hi) (mem i' hi'))
  · rintro H _ ⟨⟨_, a⟩, ha, ⟨⟩⟩ _ ⟨⟨_, b⟩, hb, ⟨⟩⟩
    exact Finset.sum_congr rfl fun k _ => H k (ha.2 k) (hb.2 k)

theorem two_zeroDrop_not_subsingleton :
    ¬ {j | (0, j) ∈ Junction {p : ℤ × ℤ | p.2 = 0} (fun _ : Fin 2 => {p | p.1 = 0})}.Subsingleton := fun h => by
  have := congrFun (@h ![1, -1] ⟨by simp, fun _ => rfl⟩ 0 ⟨by simp, fun _ => rfl⟩) 0
  simp at this

theorem shared_member_couples_wholes :
    let W (w : Bool) : Set (Unit × ℕ) := {p | p.2 = w.toNat}
    let S : Set ((Bool → Unit) × (Bool → ℕ)) := {p | p.2 false = p.2 true}
    (∀ w, (Junction (W w) (fun _ : Unit => (fun p => (p.1 w, p.2 w)) '' S)).Nonempty) ∧
      Junction {p : (Bool → Unit) × (Bool → ℕ) | ∀ w, (p.1 w, p.2 w) ∈ W w} (fun _ : Unit => S) = ∅ := by
  refine ⟨fun w => ⟨((), fun _ => w.toNat), by simp, fun _ => ⟨(fun _ => (), fun _ => w.toNat), rfl, rfl⟩⟩, ?_⟩
  refine Set.eq_empty_of_forall_notMem fun m ⟨h, hS⟩ => ?_
  have h0 := h false
  have h1 := h true
  have := hS ()
  simp_all

section Amalgamation
variable {V I κ : Type} [Fintype κ] [AddCommMonoid I]

theorem junction_eq_join {W : Set (V × I)} {S : κ → Set (V × I)} :
    (fun m => (port m, m)) '' Junction W S = join W (Junction Set.univ S) (fun p m => p = port m) := by
  ext ⟨p, m⟩
  constructor
  · rintro ⟨m, ⟨h, hS⟩, e⟩
    cases e
    exact ⟨h, ⟨trivial, hS⟩, rfl⟩
  · rintro ⟨h, ⟨-, hS⟩, rfl : p = port m⟩
    exact ⟨m, ⟨h, hS⟩, rfl⟩

/-- The junction split into the supply's port and the members, with the value alone as interface. -/
def junctionPS (W : Set (V × I)) (S : κ → Set (V × I)) : PreSurgery (Junction W S) (V × I) (V × (κ → I)) V where
  ins := port
  out := id
  ι := Prod.fst
  κ := Prod.fst
  compat := fun _ _ => rfl

theorem junctionPS_amalg_iff {W : Set (V × I)} {S : κ → Set (V × I)} :
    Amalg (junctionPS W S) ↔ ∀ v, {i | (v, i) ∈ port '' Junction W S}.Subsingleton := by
  constructor
  · rintro h v _ ⟨m, hm, e⟩ _ ⟨m', hm', e'⟩
    obtain ⟨n, -, h1, h2⟩ := h m hm m' hm' ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
    have h3 : port m = port m' := h1.symm.trans (congrArg port h2)
    exact congrArg Prod.snd (e.symm.trans (h3.trans e'))
  · intro h m hm m' hm' (e : m.1 = m'.1)
    exact ⟨m', hm', Prod.ext e.symm (h m.1 ⟨m', hm', Prod.ext e.symm rfl⟩ ⟨m, hm, rfl⟩), rfl⟩

theorem fixedValues_not_amalg [Nontrivial I] (E : V) :
    ¬ Amalg (junctionPS {p : V × I | p.1 = E} (fun _ : Unit => {p | p.1 = E})) := fun h => by
  obtain ⟨i, i', hne⟩ := exists_pair_ne I
  have mem (i : I) : (E, i) ∈ port '' Junction {p : V × I | p.1 = E} (fun _ : Unit => {p | p.1 = E}) :=
    ⟨(E, fun _ => i), ⟨rfl, fun _ => rfl⟩, by simp [port]⟩
  exact hne (junctionPS_amalg_iff.1 h E (mem i) (mem i'))

end Amalgamation

theorem value_eq_iff_drop_eq_zero {V I κ : Type*} [Fintype κ] [AddCommMonoid I] [AddGroup V] {E : V} {d : I → V}
    {S : κ → Set (V × I)} {m : V × (κ → I)} (hm : m ∈ Junction {p | p.1 = E - d p.2} S) :
    m.1 = E ↔ d (∑ k, m.2 k) = 0 := by
  rw [show m.1 = E - d (∑ k, m.2 k) from hm.1, sub_eq_self]

theorem value_kept_with_slope_and_draw {E : ℝ} (hE : E ≠ 0) :
    (E, fun _ : Unit => (1 : ℝ)) ∈ Junction {p | p.1 = E - p.2 * (p.2 - 1)} (fun _ => {p | p.2 = p.1 / E}) ∧
      HasDerivAt (fun i : ℝ => E - i * (i - 1)) (-1) 1 := by
  refine ⟨⟨by simp, fun _ => (div_self hE).symm⟩, ?_⟩
  convert ((hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_id (1 : ℝ)).sub_const 1)).const_sub E using 1
  all_goals simp

end Cascade.Assembly.Ports
