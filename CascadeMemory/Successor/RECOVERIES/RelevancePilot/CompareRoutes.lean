import RECOVERIES.RelevancePilot.Counting
import Form.LeafClaimWitness
open Form Form.Pres BookIIQ BookIIR
namespace RelevancePilot
open Form.LeafClaim

def oneLeaf : Claim := .all 0 2 (.all 1 2 (.same 0 1))

theorem native_counts_pair :
    Claim.eval OneHolder.P Gr Env.empty oneLeaf = true ∧
    Claim.eval OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf = false ∧
    Claim.bodyClass oneLeaf = none := by decide

/-- No claim of the native bare-completion sort reads a feature that can vary at fixed G. -/
theorem no_bare_claim_for_free_leak :
    ¬ ∃ p : Claim, ∀ G w, OneHolder.P.Completes G →
      (Claim.holds OneHolder.P G Env.empty p ↔ (QF.exs 2 (.feat 30)).holds OneHolder.P G w) := by
  rintro ⟨p, hp⟩
  have yes : (QF.exs 2 (.feat 30)).holds OneHolder.P Gr wr2 :=
    ⟨100, by decide, ⟨2, rfl, OneHolder.P.self_mem_ups _⟩, rfl⟩
  have no := (hp Gr (fun _ _ => false) Gr_completes).1 ((hp Gr wr2 Gr_completes).2 yes)
  obtain ⟨l, _, _, h⟩ := no
  exact Bool.noConfusion h

def pk : Pres := ⟨[1, 2], [], [2], [], [], [(1,2)], [], []⟩
def incidence : Claim := .ex 0 2 (.reach (.names [1]) (.var 0) 1)
#eval Claim.askStd pk incidence
end RelevancePilot
