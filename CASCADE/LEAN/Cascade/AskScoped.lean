import Cascade.Ask
import Cascade.Answer.PolarScope
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope
import Organization.CellScope

/-!
# Cascade.AskScoped — asking a question, with what its answer rests on and what it speaks of

`Cascade.ask` returns an answer proved correct for its setting over the **declared** family.  Two things
the reply does not say are returned here, beside the unchanged reply.

**What the answer rests on** (`Cascade.askScoped`).  For polar, relational and supplied questions the
caller tags each premise — constraints and reports, or constraint sentences — with its supplied status
(`Cascade.Answer.Status`: recorded, justified, convention, hypothetical, unknown), and receives the reply
of `Cascade.ask` together with a `Cascade.Answer.ScopeReport`: whether the answer is established by the
warranted premises alone, rests on added supply, depends on premises whose status was not supplied, or
could not be analysed, and what removing alone each premise that is not warranted (added or untagged)
does.  The contract is
`Cascade.Answer.Setting.askScoped` and its theorems (`scope_warranted`, `scope_restsOnAdded`,
`scope_dependsOnUnclassified`, `scope_notAnalysed`, `ablation_needed`, `ablation_dispensable`).  Other
settings return their reply with `notOffered`: no dependence is claimed.

**What an answer over a generated classification speaks of** (`Cascade.askCellScoped`).  A question
asked of the organization generated from a finite classification
(`Organization.CellGen.Spec.org`) receives the polar reply together with the marker
`Organization.CellGen.CellScope`: `listed` — the answer is the same over every listing extension
(`askCellScoped_listed`); `unlisted bs` — these candidate bearers are not listed, and every structural
atom about them is false by construction (`askCellScoped_unlisted`); `cellBlobs` — the question reads
cells by number; `unclassifiedAlong` — every candidate is listed, but some are in no class of a
perspective the question reads, so a *no* about them along it says only that the classification puts them
in none of its classes (`askCellScoped_unclassifiedAlong`).  `listed` is returned only when every
candidate bearer is in some class of each perspective read (`askCellScoped_listed_covered`).

In every case the reply is exactly the reply of the unscoped entry (`askScoped_reply`,
`askCellScoped_reply`).
-/

namespace Cascade
open Cascade.Answer

/-- **A reply with its scope report**, in the setting of its question. -/
inductive ScopedReply where
  | polar (r : ScopeReport PolarRoute Verdict)
  | relational (r : ScopeReport RelationalRoute Verdict)
  | supplied (r : ScopeReport SuppliedRoute Verdict)
  /-- a setting with no premise catalogue: the reply, and no scope analysis -/
  | notOffered (reply : Reply)

/-- The reply inside a scoped reply. -/
def ScopedReply.reply : ScopedReply → Reply
  | .polar r => .polar r.reply
  | .relational r => .relational r.reply
  | .supplied r => .supplied r.reply
  | .notOffered r => r

/-- **Ask a question and report what its answer rests on.**  `tags` gives the status of each premise,
in the catalogue's order (constraints, then reports; or constraint sentences); a missing tag is
`unknown`. -/
def askScoped (q : Ask) (tags : List Status) : ScopedReply :=
  match q with
  | .polar a => .polar (askPolarScoped a tags)
  | .relational a => .relational (askRelationalScoped a tags)
  | .supplied a => .supplied (askSuppliedScoped a tags)
  | q => .notOffered (ask q)

/-- **The reply is the reply of `Cascade.ask`.** -/
theorem askScoped_reply (q : Ask) (tags : List Status) : (askScoped q tags).reply = ask q := by
  cases q <;> simp only [askScoped, ScopedReply.reply, askPolarScoped, askRelationalScoped,
    askSuppliedScoped, Setting.askScoped_reply] <;> rfl

/-- **Ask a polar question of a generated classification, with its listing marker.** -/
def askCellScoped (S : Organization.CellGen.Spec) (I : Input) (q : Question) :
    Out PolarRoute Verdict × Organization.CellGen.CellScope :=
  (askIn Setting.polar ⟨{ I with org := S.org }, q⟩, S.cellScope I q)

theorem askCellScoped_reply (S : Organization.CellGen.Spec) (I : Input) (q : Question) :
    Reply.polar (askCellScoped S I q).1 = ask (.polar ⟨{ I with org := S.org }, q⟩) := rfl

/-- **A `listed` answer speaks of the classification**: it is the verdict over the organization of
every listing extension. -/
theorem askCellScoped_listed {S : Organization.CellGen.Spec} {I : Input} {q : Question} {v : Verdict}
    {r : PolarRoute} (h1 : (askCellScoped S I q).1 = .answered v r)
    (h2 : (askCellScoped S I q).2 = .listed) {S' : Organization.CellGen.Spec}
    (hS : Organization.CellGen.Spec.ListingExtension S S') :
    v = semanticAnswer { I with org := S'.org } q := by
  have hv : v = semanticAnswer { I with org := S.org } q := askIn_sound h1
  obtain ⟨hb, hk⟩ := S.cellScope_listed h2
  rw [hv]
  exact Organization.CellGen.Spec.listing_invariant hS I q hb hk

/-- **An `unlisted` marker names candidate bearers about which every structural atom of the generated
organization is false by construction.** -/
theorem askCellScoped_unlisted {S : Organization.CellGen.Spec} {I : Input} {q : Question}
    {bs' : List Nat} (h : (askCellScoped S I q).2 = .unlisted bs') :
    ∀ b ∈ bs', b ∈ I.toA.candBearers ∧ b ∉ S.bs ∧ ∀ k : Reference.Key, ¬ S.org.atoms.holds k b := by
  obtain ⟨-, hb⟩ := S.cellScope_unlisted h
  intro b hm
  obtain ⟨h1, h2⟩ := hb b hm
  exact ⟨h1, h2, S.unlisted_holds_nowhere h2⟩

/-- **A `listed` marker also says that every candidate bearer is in some class of each perspective the
question reads.** -/
theorem askCellScoped_listed_covered {S : Organization.CellGen.Spec} {I : Input} {q : Question}
    (h : (askCellScoped S I q).2 = .listed) :
    ∀ p ∈ S.readPersps I q, ∀ b ∈ I.toA.candBearers, S.inPersp p b = true :=
  S.cellScope_listed_covered h

/-- **An `unclassifiedAlong` marker names, for a perspective, listed bearers that are constituents of no
class blob of that perspective.** -/
theorem askCellScoped_unclassifiedAlong {S : Organization.CellGen.Spec} {I : Input} {q : Question}
    {g : List (Nat × List Nat)} (h : (askCellScoped S I q).2 = .unclassifiedAlong g) {p : Nat}
    {bs' : List Nat} (hp : (p, bs') ∈ g) {b : Nat} (hb : b ∈ bs') {k : Nat} (hk : k < S.K)
    (hkp : S.ks.getD k 0 = p) : ¬ S.org.atoms.constituent (1 + S.np + k) b :=
  S.cellScope_unclassifiedAlong h hp hb hk hkp

end Cascade
