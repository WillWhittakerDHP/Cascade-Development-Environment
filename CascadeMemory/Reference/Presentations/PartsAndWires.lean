import Cascade.Assembly
import CascadeMemory.Reference.Presentations.DependentCarrier

/-!
# Parts, wires and comparison when the organization varies

Each organization of a presentation has its own coordinates and value types; here it also has its own parts and wires.
Within one organization, admitted configurations that agree where the kept and the dropped parts meet can be glued
(`Wiring.exists_glue`).  Over a family of organizations, amalgamation, and with it the field locality of
`Cascade.Assembly.fieldEq_iff_amalg`, holds exactly when it holds in each organization, provided the interface shows the
organization (`amalg_iff_organizations`).  A map of presentations carries questions back with their statuses
(`IQ.eval_along`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier

open Cascade.Assembly

variable {P P' : Pres} {A : Type}

/-- The parts and wires of each organization.  Each reads some coordinates and has a law on their values; parts meet
at the coordinates they both read.  A wire between coordinates of different value types is a law relating them. -/
structure Wiring (P : Pres) where
  Part : P.O → Type
  reads : (o : P.O) → Part o → Set (P.Coord o)
  law : (o : P.O) → (k : Part o) → ((c : reads o k) → P.Val o c) → Prop

/-- The configurations of `o` obeying the laws of the parts in `K`. -/
def Wiring.obeying (W : Wiring P) {o : P.O} (K : Set (W.Part o)) : Set (P.Cfg o) :=
  {f | ∀ k ∈ K, W.law o k fun c => f c}

theorem Wiring.exists_glue (W : Wiring P) {o : P.O} (K : Set (W.Part o)) {f g : P.Cfg o} (hf : f ∈ W.obeying K)
    (hg : g ∈ W.obeying Kᶜ) (h : ∀ k ∈ K, ∀ k' ∉ K, ∀ c ∈ W.reads o k ∩ W.reads o k', f c = g c) :
    ∃ e ∈ W.obeying Set.univ, (∀ k ∈ K, ∀ c ∈ W.reads o k, e c = f c) ∧ ∀ k ∉ K, ∀ c ∈ W.reads o k, e c = g c := by
  classical
  let e : P.Cfg o := fun c => if ∃ k ∈ K, c ∈ W.reads o k then f c else g c
  have h1 : ∀ k ∈ K, ∀ c ∈ W.reads o k, e c = f c := fun k hk c hc => if_pos ⟨k, hk, hc⟩
  have h2 : ∀ k ∉ K, ∀ c ∈ W.reads o k, e c = g c := fun k hk c hc => by
    by_cases hc' : ∃ k ∈ K, c ∈ W.reads o k
    · obtain ⟨k', hk', hc'⟩ := hc'
      exact (h1 k' hk' c hc').trans (h k' hk' k hk c ⟨hc', hc⟩)
    · exact if_neg hc'
  refine ⟨e, fun k _ => ?_, h1, h2⟩
  by_cases hk : k ∈ K
  · have he : (fun c : W.reads o k => e c.1) = fun c : W.reads o k => f c.1 := funext fun c => h1 k hk c.1 c.2
    exact he ▸ hf k hk
  · have he : (fun c : W.reads o k => e c.1) = fun c : W.reads o k => g c.1 := funext fun c => h2 k hk c.1 c.2
    exact he ▸ hg k hk

/-- The cases of one organization, with the same inside, outside and interface. -/
def atOrganization {X Y I : Type} {Γ : Set P.Case} (S : PreSurgery Γ X Y I) (o : P.O) :
    PreSurgery {f : P.Cfg o | (⟨o, f⟩ : P.Case) ∈ Γ} X Y I :=
  ⟨fun f => S.ins ⟨o, f⟩, fun f => S.out ⟨o, f⟩, S.ι, S.κ, fun f hf => S.compat ⟨o, f⟩ hf⟩

theorem amalg_iff_organizations {X Y I : Type} {Γ : Set P.Case} (S : PreSurgery Γ X Y I) (r : I → P.O)
    (hr : ∀ x ∈ Γ, r (S.ι (S.ins x)) = x.1) : Amalg S ↔ ∀ o, Amalg (atOrganization S o) := by
  constructor
  · intro h o f hf g hg e
    obtain ⟨⟨o', k⟩, hk, hi, hy⟩ := h ⟨o, f⟩ hf ⟨o, g⟩ hg e
    obtain rfl : o' = o := (hr _ hk).symm.trans (hi ▸ hr _ hf)
    exact ⟨k, hk, hi, hy⟩
  · rintro h ⟨o, f⟩ hf ⟨o', g⟩ hg e
    obtain rfl : o = o' := (hr _ hf).symm.trans ((congrArg r (e.trans (S.compat _ hg).symm)).trans (hr _ hg))
    obtain ⟨k, hk, hi, hy⟩ := h o f hf g hg e
    exact ⟨⟨o, k⟩, hk, hi, hy⟩

/-- A map of presentations: each coordinate of the image organization is read off one coordinate, by a translation of
its values.  Coordinates may be dropped or read twice, and value types may change.  Candidates are not constrained:
organizations of one candidate may go to organizations of different ones. -/
structure Pres.Map (P P' : Pres) where
  org : P.O → P'.O
  coord : (o : P.O) → P'.Coord (org o) → P.Coord o
  val : (o : P.O) → (c : P'.Coord (org o)) → P.Val o (coord o c) → P'.Val (org o) c

def Pres.Map.case (φ : P.Map P') (x : P.Case) : P'.Case := ⟨φ.org x.1, fun c => φ.val x.1 c (x.2 (φ.coord x.1 c))⟩

/-- The question asked of the image. -/
def IQ.along (q : IQ P' A) (φ : P.Map P') : IQ P A := ⟨fun o => (q.interp (φ.org o)).map fun m f => m (φ.case ⟨o, f⟩).2⟩

theorem IQ.eval_along (q : IQ P' A) (φ : P.Map P') : (q.along φ).eval = q.eval ∘ φ.case := by
  funext x
  cases h : q.interp (φ.org x.1) with
  | none => simp [IQ.eval, IQ.along, h, show q.interp (φ.case x).1 = _ from h]
  | some m => simp [IQ.eval, IQ.along, h, show q.interp (φ.case x).1 = _ from h]; rfl

end Cascade.Reference.Presentations.DependentCarrier
