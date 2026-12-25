import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Questions that respect a report under every operation

A question respects the links of `p` after every word of deterministic operations exactly when it is a function of the
classes of the least equivalence that contains `p` and is preserved by every operation (`respects_words_iff`).  If there
are at least two answers, every such question is constant exactly when that equivalence relates everything
(`only_constant_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation.Deterministic

variable {S L O A : Type*} (D : Deterministic S L O) (p : Setoid S)

/-- The least equivalence that contains `p` and is preserved by every operation. -/
def stableClosure : Setoid S := sInf {r | p ≤ r ∧ IsBisim D.toLTS r}

theorem isLeast_stableClosure : IsLeast {r : Setoid S | p ≤ r ∧ IsBisim D.toLTS r} (D.stableClosure p) :=
  ⟨⟨le_sInf fun _ hr => hr.1, (D.isBisim_iff _).2 fun x y h a r hr => (D.isBisim_iff r).1 hr.2 x y (h r hr) a⟩,
    fun _ hr => sInf_le hr⟩

theorem respects_words_iff (q : S → A) :
    (∀ w x y, p x y → q (D.run w x) = q (D.run w y)) ↔ D.stableClosure p ≤ Setoid.ker q := by
  obtain ⟨hp, hs⟩ := (D.isLeast_stableClosure p).1
  constructor
  · intro h
    let r : Setoid S := Setoid.ker fun x w => q (D.run w x)
    have hr : D.stableClosure p ≤ r := (D.isLeast_stableClosure p).2
      ⟨fun x y hxy => funext fun w => h w x y hxy,
        (D.isBisim_iff _).2 fun x y h a => funext fun w => congrFun h (a :: w)⟩
    exact fun x y hxy => congrFun (hr hxy) []
  · intro h w x y hxy
    refine h ?_
    replace hxy := hp hxy
    induction w generalizing x y with
    | nil => exact hxy
    | cons a w ih => exact ih _ _ ((D.isBisim_iff _).1 hs x y hxy a)

theorem only_constant_iff [Nontrivial A] :
    (∀ q : S → A, (∀ w x y, p x y → q (D.run w x) = q (D.run w y)) → ∀ x y, q x = q y) ↔ D.stableClosure p = ⊤ := by
  classical
  simp only [respects_words_iff]
  refine ⟨fun h => Setoid.eq_top_iff.2 fun x y => ?_, fun h q hq x y => hq (h ▸ trivial)⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  by_contra hxy
  refine hab ?_
  simpa [hxy, (D.stableClosure p).refl' x] using h (fun z => if D.stableClosure p x z then a else b) (fun u v huv => by
    have : D.stableClosure p x u ↔ D.stableClosure p x v :=
      ⟨((D.stableClosure p).trans' · huv), ((D.stableClosure p).trans' · ((D.stableClosure p).symm' huv))⟩
    simp only [Setoid.ker_def, this]) x y

end Cascade.Dynamics.Bisimulation.Deterministic
