import Mathlib
import COMMISSIONS.«B3-A08».organized.Formation

open B3A08.Formation (Sys Viab formedN formedN_antitone viab_greatest_fixed viab_sub_formedN)

/-!
# Finitely many admitted successor states per state suffice for the viability limit

Card pc3ewn6a (B3-A08).  `Sys`, `pre`, `formedN`, `ViabDomain`, `Viab` and the lemmas `pre_mono`,
`pre_sub_adm`, `formedN_succ_sub`, `formedN_antitone`, `viab_domain`, `viab_largest`, `viab_fixed`,
`viab_greatest_fixed`, `viab_sub_formedN` are those of `B3A08.Formation`
(`COMMISSIONS/B3-A08/organized/Formation.lean`), which this file imports.  That file proved
`Viab T = ⋂ n, formedN T n` for a finite state type; that statement is the case of the theorem below in
which every `succSet` is finite because the state type is.

* `viab_eq_iInter_of_finiteSucc`: the same equality when each state of `⋂ n, formedN T n` (in particular:
  each admitted state) has only finitely many admitted successor states (over all inputs).  States and
  inputs may be infinite.  For a hypothesis `hfin : ∀ s ∈ T.adm, (succSet T s).Finite` on all admitted
  states, use `viab_eq_iInter_of_finiteSucc T fun s hs => hfin s (Set.mem_iInter.1 hs 0)`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.ViabilityFiniteSuccessors

variable {S X : Type}

variable (T : Sys S X)

/-- Admitted successor states of `s`, over all inputs. -/
def succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

/-- **Finitely many admitted successors suffice for `Viab = ⋂ formedN`**: at each state of
`⋂ formedN` (so, in particular, when every admitted state has finitely many admitted successors). -/
theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ ⋂ n, formedN T n, (succSet T s).Finite) :
    Viab T = ⋂ n, formedN T n := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter (viab_sub_formedN T)
  · apply viab_greatest_fixed
    intro s hs
    have hsn : ∀ n, s ∈ formedN T n := Set.mem_iInter.1 hs
    have hadm : s ∈ T.adm := hsn 0
    haveI : Finite (succSet T s) := (hfin s hs).to_subtype
    let c : ℕ → Set (succSet T s) := fun n => {t | t.1 ∈ formedN T n}
    have hc : Antitone c := fun m n hmn t ht => formedN_antitone T hmn ht
    have hne : ∀ n, (c n).Nonempty := by
      intro n
      obtain ⟨-, x, t, hst, ht⟩ := hsn (n + 1)
      have htadm : t ∈ T.adm := formedN_antitone T (Nat.zero_le n) ht
      exact ⟨⟨t, htadm, x, hst⟩, ht⟩
    obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
    obtain ⟨t, ht⟩ := hne n₀
    have hall : ∀ m, t.1 ∈ formedN T m := by
      intro m
      rcases le_total m n₀ with h | h
      · exact formedN_antitone T h ht
      · have : c n₀ = c m := hn₀ m h
        have ht' : t ∈ c m := this ▸ ht
        exact ht'
    obtain ⟨x, hx⟩ := t.2.2
    exact ⟨hadm, x, t.1, hx, Set.mem_iInter.2 hall⟩

end RR18.ViabilityFiniteSuccessors
