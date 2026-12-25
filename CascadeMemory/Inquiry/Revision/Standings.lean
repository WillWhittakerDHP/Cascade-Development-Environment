import Cascade.Support

/-!
# The standing of an entry beside its date of admission

An entry has a standing, such as observed, reported or stipulated, beside the date at which it was admitted, and a use
of the record counts the entries whose standing is in a set `P`.  Two records give the same family for every `P` at
every cut exactly when they do for each single standing (`fam_standings_iff`).  Changing the standing of an entry
removes it from the family and restricts by it again if the new standing is counted and the entry was admitted by the
cut (`fam_regrade`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Standings

variable {M E T S : Type} [LE T]

/-- The cases left by the entries admitted by `c` whose standing is in `P`; an admitted entry whose standing is
outside `P` restricts nothing. -/
def famOf (base : Set M) (content : E → M → Prop) (adm : E → T) (st : E → S) (P : Set S) (c : T) : Set M :=
  Support.fam base content {e | adm e ≤ c ∧ st e ∈ P}

variable {base : Set M} {content : E → M → Prop} {adm : E → T}

theorem fam_standings_iff {E' : Type} {content' : E' → M → Prop} {adm' : E' → T} {st : E → S} {st' : E' → S} :
    (∀ P c, famOf base content adm st P c = famOf base content' adm' st' P c) ↔
      ∀ s c, famOf base content adm st {s} c = famOf base content' adm' st' {s} c := by
  refine ⟨fun h s => h {s}, fun h P c => Set.ext fun m => and_congr_right fun hm => ?_⟩
  have key (s : S) : (∀ e, adm e ≤ c ∧ st e = s → content e m) ↔ ∀ e, adm' e ≤ c ∧ st' e = s → content' e m := by
    simpa [famOf, Support.fam, hm] using Set.ext_iff.1 (h s c) m
  exact ⟨fun H e he => (key _).1 (fun u hu => H u ⟨hu.1, hu.2 ▸ he.2⟩) e ⟨he.1, rfl⟩,
    fun H e he => (key _).2 (fun u hu => H u ⟨hu.1, hu.2 ▸ he.2⟩) e ⟨he.1, rfl⟩⟩

theorem fam_regrade [DecidableEq E] (st : E → S) (e : E) (s : S) (P : Set S) (c : T) :
    famOf base content adm (Function.update st e s) P c =
      Support.fam base content ({u | adm u ≤ c ∧ st u ∈ P} \ {e}) ∩ {m | adm e ≤ c → s ∈ P → content e m} := by
  ext m
  simp only [famOf, Support.fam, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff,
    Function.update_apply]
  grind

end Cascade.Inquiry.Revision.Standings
