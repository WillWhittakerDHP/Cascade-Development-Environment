import Cascade.Assembly
import Cascade.Observation

/-!
# Exterior recovery of an inside target through an interface (B3-A06, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Question.**  Functional observability asks whether a target is a function of what is read.  In
an assembled family (`Cascade.Assembly.PreSurgery`), read the *outside* part and ask about an
*inside* target.  When is the exterior reading enough?

* `ext_resolves_of_iface`: if the inside target is a function of the interface value, every
  exterior reading resolves it.  No amalgamation is needed: `compat` carries the interface value
  across.
* `ext_resolves_iff_iface`: **under amalgamation** (`Cascade.Assembly.Amalg`, the premise of
  `field_of_amalg`), the converse holds — exterior resolution of an inside target is *exactly*
  factorization through the interface value.  This is a checkable recovery criterion of the same
  shape as the kernel inclusion of `Linear.lean`, with the interface in place of the kernel.
* `diag_ext_resolves_more`: without amalgamation the exterior can resolve an inside target that
  the interface does not carry (N-r2's `diagS`): a supplied correlation does the work.  The
  criterion is then sound but not complete, and the correlation is a premise to establish, not a
  consequence of the interface.

Functional observability supplies none of these assembly premises; the interface, `compat` and
`Amalg` must be established for the actual family.
-/

namespace B3A06.Interface

open Cascade.Assembly Cascade.Observation

variable {M X Y I A : Type} {Γ : Set M}

theorem ext_resolves_of_iface (S : PreSurgery Γ X Y I) (q : X → A)
    (hq : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → q (S.ins m) = q (S.ins m')) :
    Resolves Γ S.out (q ∘ S.ins) := by
  intro m hm m' hm' ho
  apply hq m hm m' hm'
  rw [S.compat m hm, S.compat m' hm', ho]

/-- **Exterior resolution of an inside target is interface factorization, under amalgamation.** -/
theorem ext_resolves_iff_iface (S : PreSurgery Γ X Y I) (hA : Amalg S) (q : X → A) :
    Resolves Γ S.out (q ∘ S.ins) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → q (S.ins m) = q (S.ins m') := by
  refine ⟨fun h m hm m' hm' hι => ?_, ext_resolves_of_iface S q⟩
  have he : S.ι (S.ins m) = S.κ (S.out m') := hι.trans (S.compat m' hm')
  obtain ⟨m'', hm'', e1, e2⟩ := (amalg_iff S).1 hA m hm m' hm' he
  have := h m'' hm'' m' hm' e2
  simp only [Function.comp] at this
  rw [← e1]; exact this

/-- **Without amalgamation the exterior can carry more than the interface.**  On N-r2's diagonal
family with a one-point interface, the outside reading resolves the inside value, which the
interface does not determine. -/
theorem diag_ext_resolves_more :
    Resolves (Set.diagonal Bool) diagS.out (id ∘ diagS.ins) ∧
      ¬ (∀ m ∈ Set.diagonal Bool, ∀ m' ∈ Set.diagonal Bool, diagS.ι (diagS.ins m) = diagS.ι (diagS.ins m') →
          diagS.ins m = diagS.ins m') ∧
      ¬ Amalg diagS := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ (hab : a = b) ⟨a', b'⟩ (hab' : a' = b') (h : b = b')
    simp only [diagS, Function.comp, id]
    rw [hab, hab', h]
  · intro h
    have := h (true, true) rfl (false, false) rfl rfl
    simp [diagS] at this
  · intro hA
    obtain ⟨m, hm, e1, e2⟩ := (amalg_iff _).1 hA (true, true) rfl (false, false) rfl rfl
    have hm' : m.1 = m.2 := hm
    simp only [diagS] at e1 e2
    rw [e1, e2] at hm'
    exact absurd hm' (by decide)

end B3A06.Interface
