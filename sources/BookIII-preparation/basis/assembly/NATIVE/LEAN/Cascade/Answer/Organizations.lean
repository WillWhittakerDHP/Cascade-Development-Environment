import Cascade.Answer.Polar
import Cascade.Alternatives

/-!
# Cascade.Answer.Organizations — a polar question over listed alternative organizations

An input whose organization is uncertain among a listed family `Os` of alternatives, with `k`
declared port blobs (the same boundary blobs in every alternative), has the declarative verdict
`Cascade.Alternatives.semanticAnswerF I Os q` over all alternatives (`OrgsCorrect`).  The route
`listedOrganizationsRoute n` runs `Cascade.Alternatives.runF` — one reference search per alternative, each
with state allowance `n` — and is proved by `Cascade.Alternatives.runF_sound`.  Validation refuses a question
that names a non-port blob, an alternative lacking a port, or an alternative that fails
well-formedness or scope.
-/

namespace Cascade.Answer
open Cascade

structure OrgsAsk where
  I : Input
  alternatives : List Org
  ports : Nat
  q : Question

def OrgsCorrect (a : OrgsAsk) (v : Verdict) : Prop :=
  v = Cascade.Alternatives.semanticAnswerF a.I a.alternatives a.q

theorem orgsCorrect_functional : ∀ a v w, OrgsCorrect a v → OrgsCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

def orgsCls (a : OrgsAsk) : Bool :=
  (Cascade.Alternatives.blobsIn a.I a.q).all (fun x => decide (x < a.ports)) &&
    a.alternatives.all (fun O => decide (a.ports ≤ O.n)) &&
    a.alternatives.all (fun O => (Cascade.Alternatives.withOrg a.I O).checkWF &&
      (Cascade.Alternatives.withOrg a.I O).checkQ a.q)

def orgsExec (n : Nat) (a : OrgsAsk) : RouteOut Verdict :=
  ofOutcome "reference search of one alternative organization"
    (Cascade.Alternatives.runF a.I a.alternatives a.ports a.q (some n))

theorem listedOrganizations_agree (n : Nat) (a : OrgsAsk) (v : Verdict) (hp : orgsCls a = true)
    (h : orgsExec n a = .answer v) : OrgsCorrect a v := by
  simp only [orgsCls, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  exact Cascade.Alternatives.runF_sound a.I a.alternatives a.ports a.q (some n) (List.all_eq_true.mpr h1)
    (List.all_eq_true.mpr h2) (fun O hO => by simpa [Bool.and_eq_true] using h3 O hO)
    (ofOutcome_answer h)

def validateOrgs (a : OrgsAsk) : Option Decline :=
  if orgsCls a then none
  else some (.malformed "listed organizations: a blob beyond the declared ports, an alternative with fewer blobs than the ports, or an alternative failing checkWF/checkQ")

/-- On its class the route declines only at its state allowance. -/
theorem listedOrganizations_declines_resource (n : Nat) (a : OrgsAsk) (hp : orgsCls a = true)
    {d : Decline} (h : orgsExec n a = .decline d) : d.isSupplyOrResource = true := by
  simp only [orgsCls, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hruns : ∀ o ∈ a.alternatives.map (fun O => Reference.run (Cascade.Alternatives.withOrg a.I O) (.polar a.q) (some n)),
      Cascade.Alternatives.isUnsupported o = false := by
    intro o ho
    obtain ⟨O, hO, rfl⟩ := List.mem_map.mp ho
    have hw := h3 O hO
    rcases Reference.run_budget_cases _ _ hw.1 hw.2 (some n) with e | ⟨k, i, e⟩ <;>
      rw [e] <;> rfl
  unfold orgsExec at h
  rw [Cascade.Alternatives.runF, List.all_eq_true.mpr h1, List.all_eq_true.mpr h2] at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  unfold Cascade.Alternatives.combine at h
  rw [List.find?_eq_none.mpr (fun o ho => by simp [hruns o ho])] at h
  dsimp only at h
  split at h
  · rename_i o ho
    have hx := List.find?_some ho
    cases o with
    | exhausted k i => simp only [ofOutcome, RouteOut.decline.injEq] at h; subst h; rfl
    | verdict v => simp [Cascade.Alternatives.isExhausted] at hx
    | unsupported r => simp [Cascade.Alternatives.isExhausted] at hx
  · simp [ofOutcome] at h

/-- **The listed-organizations route** (state allowance `n` per alternative). -/
def listedOrganizationsRoute (n : Nat) : Route RouteId OrgsAsk Verdict OrgsCorrect where
  id := .listedOrganizations
  Pre := fun a => orgsCls a = true
  cls := orgsCls
  cls_sound := fun _ h => h
  exec := orgsExec n
  agree := listedOrganizations_agree n

end Cascade.Answer
