import Mathlib
import COMMISSIONS.«B3-A08».organized.Formation

open B3A08.Formation (Sys viabChoice mem_P_viabChoice_iff mem_iter_viabChoice_succ_iff)
open B040.ChoicePredecessor (P iter L V V_sub_L iter_antitone)

/-!
# Finitely many admitted successor states per state suffice for the viability limit

Card pc3ewn6a (B3-A08).  `Sys` and its choice system `viabChoice` are those of `B3A08.Formation`
(`COMMISSIONS/B3-A08/organized/Formation.lean`), which this file imports; the predecessor `P`, the
`n`-step formed sets `iter (viabChoice T) n`, their intersection `L (viabChoice T)` and the viability
kernel `V (viabChoice T)` are the general construction of `Research/ChoicePredecessor/Basic.lean`
at that system.  For a finite state type `V (viabChoice T) = L (viabChoice T)`; that statement is the
case of the theorem below in which every `succSet` is finite because the state type is.

* `viab_eq_iInter_of_finiteSucc`: the same equality when each state of `L (viabChoice T)` (in particular:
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

/-- **Finitely many admitted successors suffice for the viability kernel to be the limit of the
formed sets**: at each state of the limit (so, in particular, when every admitted state has finitely
many admitted successors). -/
theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ L (viabChoice T), (succSet T s).Finite) :
    V (viabChoice T) = L (viabChoice T) := by
  apply Set.Subset.antisymm
  · exact V_sub_L _
  · apply OrderHom.le_gfp
    intro s hs
    have hsn : ∀ n, s ∈ iter (viabChoice T) n := Set.mem_iInter.1 hs
    have hadm : s ∈ T.adm := hsn 0
    haveI : Finite (succSet T s) := (hfin s hs).to_subtype
    let c : ℕ → Set (succSet T s) := fun n => {t | t.1 ∈ iter (viabChoice T) n}
    have hc : Antitone c := fun m n hmn t ht => iter_antitone _ hmn ht
    have hne : ∀ n, (c n).Nonempty := by
      intro n
      obtain ⟨-, x, t, hst, ht⟩ := (mem_iter_viabChoice_succ_iff T).1 (hsn (n + 1))
      have htadm : t ∈ T.adm := iter_antitone _ (Nat.zero_le n) ht
      exact ⟨⟨t, htadm, x, hst⟩, ht⟩
    obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
    obtain ⟨t, ht⟩ := hne n₀
    have hall : ∀ m, t.1 ∈ iter (viabChoice T) m := by
      intro m
      rcases le_total m n₀ with h | h
      · exact iter_antitone _ h ht
      · have : c n₀ = c m := hn₀ m h
        have ht' : t ∈ c m := this ▸ ht
        exact ht'
    obtain ⟨x, hx⟩ := t.2.2
    exact (mem_P_viabChoice_iff T).2 ⟨hadm, x, t.1, hx, t.2.1, Set.mem_iInter.2 hall⟩

end RR18.ViabilityFiniteSuccessors
