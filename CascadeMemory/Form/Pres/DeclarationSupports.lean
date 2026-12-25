import Cascade.Support
import Form.Pres

/-!
# The declarations of a presentation as premises

With referents, containment, open interiors and permitted connections fixed, the completions of a presentation are the
family admitted by its other declarations taken one by one (`completes_iff_fam`). The theory of premise supports
therefore applies to any question about them. There need not be a least set of declarations that settles an answer:
in `CrossedAndExcluded` an exclusion and a closed boundary each do so without the other.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres Cascade.Support

/-- One declaration of a presentation that restricts its completions. -/
inductive Decl
  | settled (x : ℕ)
  | known (e : Edge)
  | excluded (e : Edge)
  | closed (x : ℕ)

/-- What a declaration asks of a complete situation, given the containment and the permitted connections of `P`. -/
def Decl.Sat (P : Pres) (G : Comp) : Decl → Prop
  | settled x => ∃ a ∈ G.leaves, P.den G x a
  | known e => ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2
  | excluded e => ∀ f ∈ G.E, ¬ (P.den G e.1 f.1 ∧ P.den G e.2 f.2)
  | closed x => ∀ f ∈ G.E, P.sameSide x (G.owner f.1) (G.owner f.2) = true ∨
      P.auth x (G.owner f.1) (G.owner f.2) = true

/-- The declarations `P` makes. -/
def decls (P : Pres) : Set Decl := {d | match d with
  | .settled x => x ∈ P.refs ∧ x ∉ P.unsettled
  | .known e => e ∈ P.known
  | .excluded e => e ∈ P.excluded
  | .closed x => x ∈ P.closedB}

/-- The situations whose connections run between leaves and whose leaves are owned as `P` allows. -/
def ownedFrame (P : Pres) : Set Comp :=
  {G | (∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) ∧
    ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isHolder o = true ∧ (P.isPoint o = true → a = o)}

theorem completes_iff_fam {P : Pres} {G : Comp} :
    P.Completes G ↔ G ∈ fam (ownedFrame P) (fun d G => Decl.Sat P G d) (decls P) := by
  have den : ∀ x a, P.den G x a ↔ x ∈ P.upsO (G.owner a) := fun x a => by
    cases h : G.owner a <;> simp [Pres.den, upsO, h]
  constructor
  · intro h
    refine ⟨⟨h.edges, h.own⟩, ?_⟩
    rintro (x | e | e | x) hd
    · exact h.pres x hd.1 hd.2
    · exact h.kn e hd
    · exact fun f hf hx => (P.lic_iff.1 (h.lic f hf)).1 ⟨e, hd, (den _ _).1 hx.1, (den _ _).1 hx.2⟩
    · intro f hf
      have := h.lic f hf
      simp only [lic, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at this
      exact this.2 x hd
  · rintro ⟨⟨he, ho⟩, h⟩
    refine ⟨he, ho, fun x hx hu => h (.settled x) ⟨hx, hu⟩, fun f hf => ?_, fun e he => h (.known e) he⟩
    simp only [lic, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true]
    refine ⟨Bool.eq_false_iff.2 fun hx => ?_, fun x hx => h (.closed x) hx f hf⟩
    obtain ⟨e, hd, h1, h2⟩ := P.excl_iff.1 hx
    exact h (.excluded e) hd f hf ⟨(den _ _).2 h1, (den _ _).2 h2⟩

namespace CrossedAndExcluded

/-- Two points; the boundary of `0` is closed and the connection from `0` to `1` is excluded. -/
def P : Pres := ⟨[0, 1], [], [], [0], [], [], [], [(0, 1)]⟩

theorem two_disjoint_supports :
    IsSupport (ownedFrame P) (fun d G => Decl.Sat P G d) (fun G => P.Ans G [0] [1] 1) {True} (decls P)
        {Decl.excluded (0, 1)} ∧
      IsSupport (ownedFrame P) (fun d G => Decl.Sat P G d) (fun G => P.Ans G [0] [1] 1) {True}
        (decls P) {Decl.closed 0} := by
  have step : ∀ G, P.Ans G [0] [1] 1 → ∃ f ∈ G.E, P.den G 0 f.1 ∧ P.den G 1 f.2 := by
    rintro G ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain rfl : k = 1 := by omega
    cases w with
    | cons he w => cases w; exact ⟨_, he, by simpa using ha, by simpa using hc⟩
  have none : ¬ Excludes (ownedFrame P) (fun d G => Decl.Sat P G d) (fun G => P.Ans G [0] [1] 1) {True} ∅ := by
    intro h
    refine h ⟨[0, 1], some, [(0, 1)]⟩ ⟨⟨by simp, ?_⟩, by simp⟩ (eq_true ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a ha o ⟨⟩; rcases ha with rfl | rfl <;> decide
    · exact ⟨0, 1, 1, ⟨0, by simp, 0, rfl, by decide⟩, ⟨1, by simp, 1, rfl, by decide⟩, by omega, by omega,
        .cons (by simp) (.nil _)⟩
  refine ⟨(isSupport_iff_single ?_ ?_).2 ?_, (isSupport_iff_single ?_ ?_).2 ?_⟩
  · rintro _ rfl; exact List.mem_singleton_self _
  · rintro G ⟨-, h⟩ hq
    obtain ⟨f, hf, h1⟩ := step G (of_eq_true hq)
    exact h _ rfl f hf h1
  · rintro _ rfl; simpa using none
  · rintro _ rfl; exact List.mem_singleton_self _
  · rintro G ⟨⟨-, ho⟩, h⟩ hq
    obtain ⟨f, hf, ⟨o, h1, h1'⟩, o', h2, h2'⟩ := step G (of_eq_true hq)
    have : P.sameSide 0 (G.owner f.1) (G.owner f.2) = true ∨ P.auth 0 (G.owner f.1) (G.owner f.2) = true :=
      h _ rfl f hf
    have u : ∀ o, P.ups o = [o] := fun o => by simp [P, Pres.ups, upsF, parentOf]
    simp only [u, List.mem_singleton] at h1' h2'
    subst h1' h2'
    rw [h1, h2] at this
    exact absurd this (by decide)
  · rintro _ rfl; simpa using none

end CrossedAndExcluded
end Cascade.Form.Pres
