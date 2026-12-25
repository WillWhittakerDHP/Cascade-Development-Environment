import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Programs run on a key

A program is built from single steps and tests on the key by sequence, alternatives and iteration (`Prog`).  The
quotient by the key gives, for every program and every present, exactly the keys at which the program can end, if and
only if equality of the key is a simulation (`keySim_iff_programs_exact`).  `traces_quot` is the case of words.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Bisimulation (LTS)
open Relation

/-- Programs over steps in `L` and tests on keys in `K`. -/
inductive Prog (L K : Type) where
  | act (a : L)
  | test (T : Set K)
  | seq (p q : Prog L K)
  | alt (p q : Prog L K)
  | star (p : Prog L K)

variable {X Y L K : Type}

/-- The pairs of presents between which a program can run, tests being made on the key. -/
def Prog.den (S : LTS X L) (κ : X → K) : Prog L K → X → X → Prop
  | .act a => S.step a
  | .test T => fun x y => x = y ∧ κ x ∈ T
  | .seq p q => Relation.Comp (p.den S κ) (q.den S κ)
  | .alt p q => fun x y => p.den S κ x y ∨ q.den S κ x y
  | .star p => ReflTransGen (p.den S κ)

theorem Prog.exists_of_simulation {S : LTS X L} {T : LTS Y L} {κ : X → K} {μ : Y → K} {r : X → Y → Prop}
    (hr : ∀ x y, r x y → κ x = μ y) (h : ∀ a x y x', r x y → S.step a x x' → ∃ y', T.step a y y' ∧ r x' y')
    (p : Prog L K) {x x' : X} {y : Y} (hxy : r x y) (hp : p.den S κ x x') : ∃ y', p.den T μ y y' ∧ r x' y' := by
  induction p generalizing x x' y with
  | act a => exact h a x y x' hxy hp
  | test A =>
    obtain ⟨rfl, hA⟩ := hp
    exact ⟨y, ⟨rfl, hr x y hxy ▸ hA⟩, hxy⟩
  | seq p q ihp ihq =>
    obtain ⟨m, h1, h2⟩ := hp
    obtain ⟨n, h3, h4⟩ := ihp hxy h1
    obtain ⟨y', h5, h6⟩ := ihq h4 h2
    exact ⟨y', ⟨n, h3, h5⟩, h6⟩
  | alt p q ihp ihq =>
    rcases hp with hp | hp
    · exact (ihp hxy hp).imp fun _ h => ⟨.inl h.1, h.2⟩
    · exact (ihq hxy hp).imp fun _ h => ⟨.inr h.1, h.2⟩
  | star p ih =>
    change ReflTransGen (p.den S κ) x x' at hp
    induction hp with
    | refl => exact ⟨y, .refl, hxy⟩
    | tail _ hs ih' =>
      obtain ⟨n, h1, h2⟩ := ih'
      obtain ⟨y', h3, h4⟩ := ih h2 hs
      exact ⟨y', h1.tail h3, h4⟩

theorem keySim_iff_programs_exact (S : LTS X L) (κ : X → K) :
    KeySim S κ ↔ ∀ (p : Prog L K) (x : X) (k : K), (∃ z, p.den S κ x z ∧ κ z = k) ↔ p.den (quot S κ) id (κ x) k := by
  refine ⟨fun h p x k => ⟨?_, fun hk => ?_⟩, fun h x x' a y e hs => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨_, h', rfl⟩ := p.exists_of_simulation (T := quot S κ) (μ := id) (r := fun x k => κ x = k)
      (fun _ _ e => e) (fun a x _ x' e hs => ⟨_, ⟨x, x', e, hs, rfl⟩, rfl⟩) rfl hz
    exact h'
  · exact p.exists_of_simulation (S := quot S κ) (T := S) (κ := id) (r := fun k x => κ x = k)
      (fun _ _ e => e.symm) (fun a _ x _ e ⟨u, v, hu, hs, hv⟩ =>
        (h u x a v (hu.trans e.symm) hs).imp fun _ h => ⟨h.1, h.2.symm.trans hv⟩) rfl hk
  · obtain ⟨z, h1, h2⟩ := (h (.act a) x' (κ y)).2 ⟨x, y, e, hs, rfl⟩
    exact ⟨z, h1, h2.symm⟩

end Cascade.Histories.Equivalence
