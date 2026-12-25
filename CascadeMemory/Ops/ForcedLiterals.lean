import Cascade.Language.ImplicationTable
import Reduce.Settlement

/-!
# Literals forced through two-sided disjunctions

Settlement reads literals off constraints that are conjunctions of literals.  A constraint that is a disjunction, an
implication for instance, carries a literal of one side to every literal of the other.  Closing the known literals under
these links with `Language.Reach` gives literals that hold in every admissible interpretation (`forced_holds`), so
`Reduce.gEval3_sound` and `Reduce.gwalk_ctx_iff` apply to them.  With `L` the links, the closure makes at most
`L.length + 1` passes (`Reach.passes_le`) and adds at most `L.length` literals (`Reach.reach_length_le`).  It settles
gates that the known literals leave open (`forced_settles_more`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ForcedLiterals

open Reduce Language

/-- The literal of opposite sign. -/
def neg (l : Lit) : Lit := { l with pos := !l.pos }

theorem neg_holds (W : World) (l : Lit) : (neg l).Holds W ↔ ¬ l.Holds W := by
  rcases l with ⟨a, d, v, _ | _⟩ <;> simp [neg, Lit.Holds]

/-- If a literal of one side of a disjunction fails, every literal of the other side holds. -/
def links : Fml → List (Lit × Lit)
  | .and p q => links p ++ links q
  | .or p q => (litsOfFml p).flatMap fun l => (litsOfFml q).flatMap fun m => [(neg l, m), (neg m, l)]
  | _ => []

theorem links_sound (I : Input) (W : World) (L : List Law) (env : List ℕ) :
    ∀ φ, fsem I W L env φ → ∀ p ∈ links φ, p.1.Holds W → p.2.Holds W := by
  intro φ
  induction φ with
  | and p q ihp ihq =>
    intro h r hr
    rw [fsem_and] at h
    exact (List.mem_append.1 hr).elim (ihp h.1 r) (ihq h.2 r)
  | or p q =>
    intro h r hr h1
    rw [fsem_or] at h
    simp only [links, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨l, hl, m, hm, rfl | rfl⟩ := hr <;> rw [neg_holds] at h1
    · exact litsOfFml_sound I W L env q (h.resolve_left fun hp => h1 (litsOfFml_sound I W L env p hp l hl)) m hm
    · exact litsOfFml_sound I W L env p (h.resolve_right fun hq => h1 (litsOfFml_sound I W L env q hq m hm)) l hl
  | _ => intro _ r hr; cases hr

/-- The known literals closed under the links of the constraints. -/
def forced (I : Input) : List Lit := Reach.reach (I.constraints.flatMap links) (known I)

theorem forced_holds {I : Input} {W : World} (hW : Admissible I W) : ∀ l ∈ forced I, l.Holds W := fun _ hl =>
  Reach.reach_least _ (·.Holds W) (fun p hp => by
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    exact links_sound I W I.laws [] c (hW.cons c hc) p hp) (known_sound hW) hl

/-- Attribute `0` of description `0` is reported true, and if it is, attribute `0` of description `1` is. -/
def input : Input :=
  ⟨2, [[some 0], [some 1]], ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0, 1]⟩, [⟨0, 0, 0, true⟩], [(0, .strict)],
    [.or (.not (.attrIs 0 (.d 0) true)) (.attrIs 0 (.d 1) true)], []⟩

theorem forced_settles_more : input.checkWF = true ∧ gEval3 (known input) (.attr 0 1 true) = none ∧
    gEval3 (forced input) (.attr 0 1 true) = some true := by decide

end Cascade.Ops.ForcedLiterals
