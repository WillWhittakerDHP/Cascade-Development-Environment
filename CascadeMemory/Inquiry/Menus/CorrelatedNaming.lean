import CascadeMemory.Inquiry.Menus.AdmittedCases

/-!
# Naming that carries evidence

A question `q` may be named only in the cases `G q`.  Dominating the guarantees that hold on all cases still secures
every menu guaranteed on all cases (`Preserves.of_all_cases`), and is not necessary for that
(`not_all_cases_of_preserves`). When `G` is the same set `Γ` for every question, the guarantees are those over the
admitted cases `Γ` (`guaranteedOn_eq_guaranteed`), and domination on all cases does not give domination there
(`preserves_not_of_restricted`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

variable {P R Q Case Z : Type*}

/-- The questions answered correctly after procedure `p`, when question `q` is named only in the cases `G q`. `W p`
holds the answer functions that continuations after `p` can realize, and `target q` is the correct answer. The
continuation is told the name, so each question is judged on the cases in which it can be named. -/
def guaranteed (W : P → Set (Case → Z)) (target : Q → Case → Z) (G : Q → Set Case) (p : P) : Set Q :=
  {q | ∃ w ∈ W p, Set.EqOn w (target q) (G q)}

theorem Preserves.of_all_cases {WC : P → Set (Case → Z)} {WD : R → Set (Case → Z)}
    {target : Q → Case → Z} {G : Q → Set Case}
    (h : Preserves Set.univ (guaranteed WC target fun _ => Set.univ)
      (guaranteed WD target fun _ => Set.univ)) :
    Preserves Set.univ (guaranteed WC target fun _ => Set.univ) (guaranteed WD target G) :=
  fun M _ hM => (h M trivial hM).imp fun _ hr _ hq =>
    (hr hq).imp fun _ hw => ⟨hw.1, hw.2.mono (Set.subset_univ _)⟩

theorem not_all_cases_of_preserves :
    let WC : Unit → Set (Bool → Bool) := fun _ => Set.univ
    let WD : Unit → Set (Bool → Bool) := fun _ => Set.range (Function.const Bool)
    let target : Unit → Bool → Bool := fun _ => id
    Preserves Set.univ (guaranteed WC target fun _ => Set.univ) (guaranteed WD target fun _ => {true}) ∧
      ¬ Preserves Set.univ (guaranteed WC target fun _ => Set.univ)
        (guaranteed WD target fun _ => Set.univ) := by
  simp only [preserves_univ_iff, guaranteed]
  refine ⟨fun _ => ⟨(), fun _ _ => ⟨_, ⟨true, rfl⟩, by simp [Set.EqOn]⟩⟩, fun h => ?_⟩
  obtain ⟨_, h⟩ := h ()
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h (show () ∈ _ from ⟨id, trivial, fun _ _ => rfl⟩)
  exact Bool.false_ne_true ((hb (Set.mem_univ false)).symm.trans (hb (Set.mem_univ true)))

theorem guaranteedOn_eq_guaranteed {Case O K Z P Q : Type} [Nonempty Z] (Γ : Set Case) (armed : P → Set K)
    (obs : K → Case → O) (ask : Q → Case → Z) :
    guaranteedOn Γ armed obs ask =
      guaranteed (fun p => {w | ∃ k ∈ armed p, ∃ f : O → Z, w = f ∘ obs k}) ask fun _ => Γ := by
  ext p q
  constructor
  · rintro ⟨k, hk, h⟩
    classical
    let f : O → Z := fun o => if ho : ∃ m ∈ Γ, obs k m = o then ask q ho.choose else Classical.arbitrary Z
    refine ⟨_, ⟨k, hk, f, rfl⟩, fun m hm => ?_⟩
    have ho : ∃ m' ∈ Γ, obs k m' = obs k m := ⟨m, hm, rfl⟩
    simpa [f, dif_pos ho] using h _ ho.choose_spec.1 _ hm ho.choose_spec.2
  · rintro ⟨_, ⟨k, hk, f, rfl⟩, h⟩
    exact ⟨k, hk, fun m hm m' hm' e => (h hm).symm.trans ((congrArg f e).trans (h hm'))⟩

end Cascade.Inquiry.Menus.Preservation
