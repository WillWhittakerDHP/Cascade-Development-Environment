import Cascade.Observation

/-! Draft for a read-only question: does this notion already exist?
Two versions of one proposed definition, to ask `existing.py file` about each. -/

namespace DemoFresh

variable {M S O A : Type}

/-- Version 1, from scratch. An observation `o` completes a schema `s` for a question `q` on a set `Γ`
of situations: whenever two situations in `Γ` agree on `s` and on `o`, they agree on `q`. -/
def CompletesScratch (Γ : Set M) (s : M → S) (o : M → O) (q : M → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, s m = s m' → o m = o m' → q m = q m'

/-- Version 2, as the existing notion applied to suitable arguments: the adopted `Resolves` at the
paired observation `m ↦ (s m, o m)`. -/
def CompletesViaResolves (Γ : Set M) (s : M → S) (o : M → O) (q : M → A) : Prop :=
  Cascade.Observation.Resolves Γ (fun m => (s m, o m)) q

end DemoFresh
