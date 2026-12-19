import Organization.Redescription.Joint
import Organization.Redescription

/-!
# A003 — relaxed sections: the boundary case of a point extra that is also a coarse point

A relaxed section (`Organization.Redescription.Gen.RelSection`) is a section whose extras may be
settled points, with the side premise `extras_point`: a point extra that is also a coarse point is its
own chosen holder.  The definition, its certificate (`relSectionB`, `RelSection.ofCheck`), its lift
(`RelSection.lift`, `RelSection.lift_completes`, `RelSection.route_conservative`), the joint
conservativity it gives (`RelSection.jointConservative`, of which the theorem for sections is the case
`RelSection.ofSection`) and the relaxed section of `WithoutSection`
(`Organization.Redescription.Joint.WithoutSection.relSection`, `relaxed_strict`) are the foundation's.

This file keeps the one case the foundation does not carry: a presentation in which the side premise
is used, because a coarse completion may already contain the leaf that the point extra must receive
(`Settle`).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Research.A003.RelaxedSection
open Form Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint

/-! ## Boundary case: a point extra that is also a coarse point (`extras_point` is used)

Coarse: open settled `2` and a point `9` of unsettled existence.  Fine: the same, with `9` settled.
A coarse completion may already contain the leaf `9` (owned by `9`); the relaxed lift keeps it, and
the point extra `9` is given the same leaf with the same owner. -/

namespace Settle

def Pc : Pres := ⟨[2, 9], [], [2], [], [9], [], [], []⟩
def Pf : Pres := ⟨[2, 9], [], [2], [], [], [], [], []⟩

theorem wd : Pc.wellDeclared = true ∧ Pf.wellDeclared = true := by decide

def K : Coarsening Pf Pc := Coarsening.ofCheck id (by decide)

/-- The relaxed section: `sec = id`, the point `9` as an extra (it is also a coarse point). -/
def RS : RelSection K := RelSection.ofCheck K id [9] (by decide)

theorem nine_points : Pf.isPoint 9 = true ∧ Pc.isPoint 9 = true := by decide

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 2 ∨ o = 9 := by
  have hm := Pf.mem_refs_of_isHolder h
  simpa [Pf] using hm

/-- **No section**: the settled fine point `9` cannot be covered by a non-point extra, nor by the
chosen holder of `2`. -/
theorem no_section : Section K → False := by
  intro Sc
  obtain ⟨hh, hc, -⟩ := Sc.sec_holder 2 (by decide)
  have hs : Sc.sec 2 = 2 := hc
  rcases Sc.pres 9 (by decide) (by decide) with ⟨h, hmem, h9⟩ | ⟨y, hy, hyu, hall⟩
  · obtain ⟨hhol, hnp⟩ := Sc.extras_holder h hmem
    rcases Pf_holder hhol with rfl | rfl
    · exact absurd h9 (by decide)
    · exact absurd hnp (by decide)
  · have hy2 : y = 2 := by
      simp only [Pc, List.mem_cons, List.not_mem_nil, or_false] at hy hyu
      omega
    subst hy2
    have := hall 2 (by decide) (by decide)
    rw [hs] at this
    exact absurd this (by decide)

theorem jointConservative : JointConservative K := RS.jointConservative

/-- A coarse completion that already uses the leaf `9`. -/
def G9 : Comp := ⟨[9, 1], fun a => if a = 9 then some 9 else if a = 1 then some 2 else none, [(1, 9)]⟩

theorem G9_completes : Pc.Completes G9 := (Pc.completesB_iff G9).1 (by decide)

/-- On `G9` the relaxed lift is a fine completion whose coarsening answers every route question as
`G9` does. -/
theorem G9_lift : Pf.Completes (RS.lift G9) ∧
    ∀ S T ℓ, (Pc.Ans (K.coarsen (RS.lift G9)) S T ℓ ↔ Pc.Ans G9 S T ℓ) :=
  ⟨RS.lift_completes G9_completes, RS.route_conservative G9_completes⟩

end Settle

end Research.A003.RelaxedSection
