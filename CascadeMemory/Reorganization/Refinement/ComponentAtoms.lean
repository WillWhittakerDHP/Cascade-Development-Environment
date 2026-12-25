import Cascade.Correspondence.Harel
import Cascade.Relations
import CascadeMemory.Reorganization.Refinement.Directional

/-!
# When component atoms are kept

Let constituency correspond on the bearers `bs`, let indices out of range stay so, and let old compound places keep
their set of parts and the labels of these.  Then component atoms about `bs` correspond exactly when no old atomic place
that holds a bearer in `bs` becomes partitioned (`inComponentCorrespondence_iff_atomic`).  The assumptions on old
compound places are not necessary for the correspondence (`premises_not_necessary`).

Relabelling all components through one map can lose component atoms, and loses all of them at a blob whose labels it
makes equal (`partitioned_false_of_merged`, `merge_inComponent_degenerates`), but never creates one: each component atom
that holds under the new labels comes from one that held under the old (`inComponent_of_relabel`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph Correspondence.Harel

theorem inComponent_of_relabel (I : Input) (H' : FinHigraph I.org.n) (g : ℕ → ℕ) (hsub : H'.sub = I.org.H.sub)
    (hcomp : ∀ x y, H'.comp x y = g (I.org.H.comp x y)) (W : World) (L : List Law) (env : List ℕ) {X c : ℕ} {t : Tm}
    (h : fsem { I with org := { I.org with H := H' } } W L env (.inComponent X c t)) :
    ∃ c₀, g c₀ = c ∧ fsem I W L env (.inComponent X c₀ t) := by
  obtain ⟨hX, hp'⟩ : ∃ hX : X < I.org.n, H'.partitioned ⟨X, hX⟩ = true := by
    rw [fsem] at h; obtain ⟨_, _, hX, hp, _⟩ := h; exact ⟨hX, hp⟩
  have hp : I.org.H.partitioned ⟨X, hX⟩ = true := by
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩ := (partitioned_iff H' _).2 hp'
    simp only [toSource, hsub, Set.mem_setOf_eq] at hy hz
    exact (partitioned_iff _ _).1 ⟨⟨y, hy⟩, ⟨z, hz⟩, fun e =>
        h ((hcomp _ _).trans ((congrArg g e).trans (hcomp _ _).symm))⟩
  exact (inComponent_coarsen I H' g hsub hcomp hX hp hp' W L env c t).1 h

variable {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} {bs : ℕ → Prop}

theorem keepsPartitioned_of_set (h2 : KeepsChildrenSet O O' g hr) (h4 : KeepsLabels O O' g hr) :
    KeepsPartitioned O O' g hr := fun X hX => by
  rw [Bool.eq_iff_iff, ← partitioned_iff, ← partitioned_iff]
  constructor
  · rintro ⟨⟨_, hy⟩, ⟨_, hz⟩, h⟩
    obtain ⟨Y, hY, rfl⟩ := (h2 X hX _).1 hy
    obtain ⟨Z, hZ, rfl⟩ := (h2 X hX _).1 hz
    exact ⟨⟨Y, hY⟩, ⟨Z, hZ⟩, fun e => h ((h4 X hX Y hY).trans (e.trans (h4 X hX Z hZ).symm))⟩
  · rintro ⟨⟨Y, hY⟩, ⟨Z, hZ⟩, h⟩
    exact ⟨⟨_, (h2 X hX _).2 ⟨Y, hY, rfl⟩⟩, ⟨_, (h2 X hX _).2 ⟨Z, hZ, rfl⟩⟩,
      fun e => h ((h4 X hX Y hY).symm.trans (e.trans (h4 X hX Z hZ)))⟩

theorem inComponentCorrespondence_iff_atomic (hcc : ConstituencyCorrespondence O O' g bs)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (h2 : KeepsChildrenSet O O' g hr) (h4 : KeepsLabels O O' g hr) :
    InComponentCorrespondence O O' g bs ↔
      ∀ X : Fin O.n, O.H.sub X = [] → (∃ b ∈ O.μ X, bs b) → O'.H.partitioned (gF g hr X) = false := by
  constructor
  · rintro h X hX ⟨b, hb, hbs⟩
    by_contra hp
    rw [Bool.not_eq_false] at hp
    obtain ⟨a, ha, h0, hba⟩ := (cc_fin (hr := hr) hcc X hbs).2 ⟨X, .refl, hX, hb⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, ha⟩
    · exact absurd (O'.H.partitioned_false_of_sub_nil h0) (by simp [hp])
    · obtain ⟨_, hp, _⟩ := (h X _ b hbs).1 ⟨hr X X.2, hp, y, (O'.H.mem_component_iff ..).2 ⟨hy, rfl⟩, a, ha, h0, hba⟩
      exact absurd (O.H.partitioned_false_of_sub_nil hX) (by simp [hp])
  · intro h X c b hb
    by_cases hX : X < O.n
    · by_cases h0 : O.H.sub ⟨X, hX⟩ = []
      · refine ⟨fun ⟨_, hp, y, hy, a, ha, hc⟩ => ?_, fun ⟨_, hp, _⟩ => ?_⟩
        · have := mem_of_constituent_atomic _ _ h0
            ((cc_fin (hr := hr) hcc ⟨X, hX⟩ hb).1 ⟨a, .head (O'.H.mem_sub_of_mem_component hy) ha, hc⟩)
          exact absurd hp (by simpa [gF] using h ⟨X, hX⟩ h0 ⟨b, this, hb⟩)
        · exact absurd (O.H.partitioned_false_of_sub_nil h0) (by simp [hp])
      · have hp := keepsPartitioned_of_set h2 h4 ⟨X, hX⟩ h0
        simp only [mem_component_iff]
        constructor
        · rintro ⟨_, hp', y, ⟨hy, rfl⟩, hc⟩
          obtain ⟨Y, hY, rfl⟩ := (h2 ⟨X, hX⟩ h0 y).1 hy
          exact ⟨hX, hp ▸ hp', Y, ⟨hY, (h4 _ h0 Y hY).symm⟩, (cc_fin hcc Y hb).1 hc⟩
        · rintro ⟨_, hp', Y, ⟨hY, rfl⟩, hc⟩
          exact ⟨hr X hX, hp.trans hp', _, ⟨(h2 ⟨X, hX⟩ h0 _).2 ⟨Y, hY, rfl⟩, h4 _ h0 Y hY⟩, (cc_fin hcc Y hb).2 hc⟩
    · exact ⟨fun ⟨h, _⟩ => absurd h (not_lt.2 (hout X (not_lt.1 hX))), fun ⟨h, _⟩ => absurd h hX⟩

end Cascade.Reorganization.Refinement
