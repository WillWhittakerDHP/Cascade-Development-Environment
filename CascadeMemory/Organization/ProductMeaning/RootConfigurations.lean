import Organization.ProductMeaning

/-!
# Which bearers occur in a configuration of a product root

With at least two perspectives, a bearer is an entry of some tuple in the root's meaning iff it is a constituent of the
root and no perspective is empty (`exists_root_entry_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning
open _root_.Organization.CellGen Cascade.Correspondence.Harel

theorem exists_root_entry_iff (S : Spec) (h2 : 2 ≤ S.np) (b : ℕ) :
    (∃ v, FinHigraph.OrdMeans S.prodH S.μF S.rootF v ∧ b ∈ entries v) ↔
      FinHigraph.ConstituentOf S.prodH S.μF S.rootF b ∧ ∀ q < S.np, ∃ c, S.Bearer q c := by
  rw [(S.root_const_not_member h2 b).1]
  constructor
  · rintro ⟨v, hv, hb⟩
    obtain ⟨f, rfl, hf⟩ := (S.root_meaning h2 v).1 hv
    rw [S.entries_tuple] at hb
    obtain ⟨p, rfl⟩ := hb
    exact ⟨⟨p, p.2, hf p⟩, fun q hq => ⟨_, hf ⟨q, hq⟩⟩⟩
  · rintro ⟨⟨p, hp, hb⟩, hne⟩
    choose f hf using fun q : Fin S.np => hne q q.2
    refine ⟨_, (S.root_meaning h2 _).2 ⟨Function.update f ⟨p, hp⟩ b, rfl, fun q => ?_⟩, ?_⟩
    · by_cases h : q = ⟨p, hp⟩
      · subst h; simpa using hb
      · simpa [h] using hf q
    · rw [S.entries_tuple]
      exact ⟨⟨p, hp⟩, by simp⟩

end Cascade.Organization.ProductMeaning
