import Form.LeafClaimWitness

/-!
# Finitely many least completions

A presentation with sound containment need not have one completion that maps into all the others. The least
completions of its resolved alternatives together do that: they are completions, and every completion receives a
homomorphism from one of them.  So a route is certain iff it holds in each of them (`forall_ans_iff_alternatives`, the
route case of `Form.LeafClaim.Claim.possNo_alts`), and a presentation that is not resolved can still have a single
completion that decides which routes are certain: it does when it has one resolved alternative, as when the only thing
unresolved is a known connection to a closed whole with one holder (`unresolved_single_bot`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres Language Language.Completions

theorem alternatives_bot_coinitial {P : Pres} (hs : P.struct = true) :
    (∀ A ∈ P.resolveAlts, P.Completes A.bot) ∧
      ∀ G, P.Completes G → ∃ A ∈ P.resolveAlts, Nonempty (Hom (compInterp P A.bot) (compInterp P G)) := by
  refine ⟨fun A hA => (P.resolveAlts_exact hs _).2 ⟨A, hA, A.bot_completes (P.resolveAlts_resolved hA)⟩,
    fun G hG => ?_⟩
  obtain ⟨A, hA, hAG⟩ := (P.resolveAlts_exact hs G).1 hG
  have e : ∀ H, compInterp A H = compInterp P H := fun H => by
    have : A.den = P.den := by funext K x a; exact propext ((P.resolveAlts_tree hA).den K x a)
    unfold compInterp; congr 1; funext r es; cases r <;> simp [compHolds, this]
  exact ⟨A, hA, e A.bot ▸ e G ▸ ⟨botHom ((P.resolveAlts_struct hA).trans hs) hAG⟩⟩

theorem forall_ans_iff_alternatives {P : Pres} (hs : P.struct = true) (S T : List ℕ) (l : ℕ) :
    (∀ G, P.Completes G → P.Ans G S T l) ↔ ∀ A ∈ P.resolveAlts, P.Ans A.bot S T l := by
  have := LeafClaim.Claim.possNo_alts hs (φ := .reach (.names S) (.names T) l) trivial
  simp only [LeafClaim.Claim.holds, LeafClaim.holds_reach_names] at this
  simpa using not_congr this

theorem unresolved_single_bot :
    let P : Pres := ⟨[1, 2, 4], [(2, 1)], [], [], [], [(1, 4)], [], []⟩
    let P' : Pres := { P with known := [(2, 4)] }
    P.wellDeclared = true ∧ P.resolved = false ∧ P'.resolved = true ∧ (∀ G, P.Completes G ↔ P'.Completes G) ∧
      P.Completes P'.bot ∧ ∀ S T l, (∀ G, P.Completes G → P.Ans G S T l) ↔ P.Ans P'.bot S T l := by
  intro P P'
  have hs : P.struct = true := by decide
  have ha : P.resolveAlts = [P'] := by decide
  exact ⟨by decide, by decide, by decide, fun G => by simpa [ha] using P.resolveAlts_exact hs G,
    (alternatives_bot_coinitial hs).1 P' (by simp [ha]),
    fun S T l => by simpa [ha] using forall_ans_iff_alternatives hs S T l⟩

end Cascade.Form.Pres
