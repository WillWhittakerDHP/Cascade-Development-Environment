import Cascade.Observation
import CascadeMemory.Reference.Presentations.PartsAndWires

/-!
# Which answers interpreted questions can give

An interpreted question has a meaning at an organization or has none.  So an assignment of statuses to the cases comes
from a question iff at each organization it is *uninterpreted* everywhere or nowhere (`exists_eval_eq_iff`).  With at
least one possible answer value, questions tell every two cases apart (`forall_eval_eq_iff`); with none they tell cases
apart only by their organization (`forall_eval_eq_iff_of_isEmpty`).

Suppose a view `obs` of the cases is given, for example the image under a map of presentations.  Questions indexed by
`ι` settle the case among those of `Γ` with the same view iff some assignment of `ι`-tables of statuses, each column of
which comes from a question, is injective together with the view (`exists_settling_iff`).  When there is only one
organization, having no meaning is of no use, and the tables can be taken with entries in `Option A`
(`exists_settling_iff_of_subsingleton`).  How many questions are needed depends on how the cases are spread over
organizations: with one answer value, one question settles three cases when they are spread over two organizations, and
not when they belong to one (`Examples.ThreeCases`).

Maps of presentations compose (`Pres.Map.comp`), and questions that settle each step settle the composite, once those of
the second step are carried back (`settles_comp`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier

open Cascade.Observation (Resolves)

variable {P P' P'' : Pres} {A ι ι' : Type}

theorem exists_eval_eq_iff (s : P.Case → DependentCarrier.Status A) : (∃ q : IQ P A, q.eval = s) ↔
    ∀ o, (∀ f, s ⟨o, f⟩ = .uninterpreted) ∨ ∀ f, s ⟨o, f⟩ ≠ .uninterpreted := by
  classical
  constructor
  · rintro ⟨q, rfl⟩ o
    by_cases h : q.interp o = none
    exacts [.inl fun _ => (q.eval_uninterpreted_iff _).2 h, .inr fun _ e => h ((q.eval_uninterpreted_iff _).1 e)]
  · intro h
    refine ⟨⟨fun o => if ∀ f, s ⟨o, f⟩ = .uninterpreted then none else
      some fun f => match s ⟨o, f⟩ with
        | .value a => some a
        | _ => none⟩, funext fun ⟨o, f⟩ => ?_⟩
    by_cases hu : ∀ f, s ⟨o, f⟩ = .uninterpreted
    · simp only [IQ.eval, ite_eq_left hu, hu f]
    · simp only [IQ.eval, ite_eq_right hu]
      have hne := (h o).resolve_left hu f
      cases hs : s ⟨o, f⟩ <;> simp_all

theorem forall_eval_eq_iff [Nonempty A] (x y : P.Case) : (∀ q : IQ P A, q.eval x = q.eval y) ↔ x = y := by
  classical
  refine ⟨fun h => ?_, fun e _ => e ▸ rfl⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨q, hq⟩ := (exists_eval_eq_iff fun z : P.Case => if z = x then .value a else .inapplicable).2
    fun o => .inr fun f => by split <;> simp
  by_contra hne
  simpa [hq, Ne.symm hne] using h q

theorem forall_eval_eq_iff_of_isEmpty [IsEmpty A] (x y : P.Case) :
    (∀ q : IQ P A, q.eval x = q.eval y) ↔ x.1 = y.1 := by
  classical
  constructor
  · intro h
    by_contra hne
    have := (IQ.eval_uninterpreted_iff ⟨fun o => if o = x.1 then none else some fun _ => none⟩ y).1
      ((h _).symm.trans ((IQ.eval_uninterpreted_iff _ x).2 (ite_eq_left rfl)))
    simp [Ne.symm hne] at this
  · obtain ⟨o, f⟩ := x
    obtain ⟨o', g⟩ := y
    rintro rfl q
    have c (k : Option A) : k = none := Option.eq_none_iff_forall_ne_some.2 fun a => isEmptyElim a
    unfold IQ.eval
    cases q.interp o with
    | none => rfl
    | some m => simp only [c (m f), c (m g)]

/-! ## Questions that settle the case -/

variable {O : Type}

theorem exists_settling_iff (obs : P.Case → O) (Γ : Set P.Case) :
    (∃ Q : ι → IQ P A, Resolves Γ (fun x => (obs x, fun i => (Q i).eval x)) id) ↔
      ∃ s : P.Case → ι → DependentCarrier.Status A,
        (∀ i o, (∀ f, s ⟨o, f⟩ i = .uninterpreted) ∨ ∀ f, s ⟨o, f⟩ i ≠ .uninterpreted) ∧
          Set.InjOn (fun x => (obs x, s x)) Γ := by
  constructor
  · rintro ⟨Q, h⟩
    exact ⟨fun x i => (Q i).eval x, fun i => (exists_eval_eq_iff _).1 ⟨Q i, rfl⟩, fun x hx y hy e => h x hx y hy e⟩
  · rintro ⟨s, hs, h⟩
    choose Q hQ using fun i => (exists_eval_eq_iff fun x => s x i).2 (hs i)
    exact ⟨Q, fun x hx y hy e => h hx hy (by simpa [hQ] using e)⟩

theorem exists_settling_iff_of_subsingleton [Subsingleton P.O] (obs : P.Case → O) (Γ : Set P.Case) :
    (∃ Q : ι → IQ P A, Resolves Γ (fun x => (obs x, fun i => (Q i).eval x)) id) ↔
      ∃ c : P.Case → ι → Option A, Set.InjOn (fun x => (obs x, c x)) Γ := by
  rw [exists_settling_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨fun x i => match s x i with | .value a => some a | _ => none, fun x hx y hy e => h hx hy ?_⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine Prod.ext e₁ (funext fun i => ?_)
    have c := congrFun e₂ i
    obtain ⟨o, f⟩ := x
    obtain ⟨o', g⟩ := y
    obtain rfl := Subsingleton.elim o o'
    dsimp only at c ⊢
    rcases hs i o with u | u
    · rw [u f, u g]
    · have hf := u f
      have hg := u g
      cases h1 : s ⟨o, f⟩ i <;> cases h2 : s ⟨o, g⟩ i <;> simp_all
  · rintro ⟨c, h⟩
    refine ⟨fun x i => (c x i).elim .inapplicable .value, fun i o => .inr fun f => ?_, fun x hx y hy e => h hx hy ?_⟩
    · cases h : c ⟨o, f⟩ i <;> simp [h]
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      refine Prod.ext e₁ (funext fun i => ?_)
      have e := congrFun e₂ i
      dsimp only at e ⊢
      cases h1 : c x i <;> cases h2 : c y i <;> simp_all

/-! ## Composition of maps -/

/-- First `φ`, then `ψ`. -/
def Pres.Map.comp (ψ : P'.Map P'') (φ : P.Map P') : P.Map P'' :=
  ⟨fun o => ψ.org (φ.org o), fun o c => φ.coord o (ψ.coord (φ.org o) c),
    fun o c v => ψ.val (φ.org o) c (φ.val o _ v)⟩

theorem Pres.Map.comp_case (ψ : P'.Map P'') (φ : P.Map P') : (ψ.comp φ).case = ψ.case ∘ φ.case := rfl

theorem IQ.along_comp (q : IQ P'' A) (ψ : P'.Map P'') (φ : P.Map P') :
    q.along (ψ.comp φ) = (q.along ψ).along φ := by
  simp only [IQ.along, Option.map_map]
  rfl

theorem settles_comp (φ : P.Map P') (ψ : P'.Map P'') (Γ : Set P.Case) {Q : ι → IQ P A} {Q' : ι' → IQ P' A}
    (h : Resolves Γ (fun x => (φ.case x, fun i => (Q i).eval x)) id)
    (h' : Resolves (φ.case '' Γ) (fun y => (ψ.case y, fun i => (Q' i).eval y)) id) :
    Resolves Γ (fun x => ((ψ.comp φ).case x, fun i => (Sum.elim Q (fun i => (Q' i).along φ) i).eval x)) id := by
  intro x hx y hy e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have e' := congrFun e₂
  refine h x hx y hy (Prod.ext (h' _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (Prod.ext e₁ (funext fun i => ?_)))
    (funext fun i => e' (.inl i)))
  simpa [IQ.eval_along] using e' (.inr i)

/-! ## Three cases -/

namespace Examples.ThreeCases

/-- One organization with three configurations. -/
def together : Pres := ⟨Unit, Unit, id, fun _ => Unit, fun _ _ => Fin 3⟩

/-- Two organizations, `false` with two configurations and `true` with one. -/
def spread : Pres := ⟨Unit, Bool, fun _ => (), fun _ => Unit, fun o _ => {i : Fin 2 // o = true → i = 0}⟩

theorem together_not_injective : ¬ ∃ q : IQ together Unit, Function.Injective q.eval := by
  rintro ⟨q, h⟩
  let x : Fin 3 → together.Case := fun i => ⟨(), fun _ => i⟩
  have hx : Function.Injective x := fun i j e => congrFun (eq_of_heq (Sigma.mk.inj e).2) ()
  rcases (exists_eval_eq_iff q.eval).1 ⟨q, rfl⟩ () with u | u
  · exact absurd (hx (h ((u _).trans (u _).symm)) : (0 : Fin 3) = 1) (by decide)
  · have two (i : Fin 3) : q.eval (x i) = .inapplicable ∨ q.eval (x i) = .value () := by
      cases e : q.eval (x i) with
      | uninterpreted => exact absurd e (u _)
      | inapplicable => exact .inl rfl
      | value => exact .inr rfl
    have := @h (x 0) (x 1)
    have := @h (x 0) (x 2)
    have := @h (x 1) (x 2)
    have := hx.ne (show (0 : Fin 3) ≠ 1 by decide)
    have := hx.ne (show (0 : Fin 3) ≠ 2 by decide)
    have := hx.ne (show (1 : Fin 3) ≠ 2 by decide)
    rcases two 0 with a | a <;> rcases two 1 with b | b <;> rcases two 2 with c | c <;> simp_all

theorem spread_injective : ∃ q : IQ spread Unit, Function.Injective q.eval := by
  obtain ⟨q, hq⟩ := (exists_eval_eq_iff (P := spread) (A := Unit) fun x =>
    match x with
      | ⟨true, _⟩ => .uninterpreted
      | ⟨false, f⟩ => if (f ()).1 = 0 then .value () else .inapplicable).2 fun o => by
      cases o
      · exact .inr fun f => by dsimp only; split <;> simp
      · exact .inl fun f => rfl
  refine ⟨q, fun ⟨o, f⟩ ⟨o', g⟩ e => ?_⟩
  rw [hq] at e
  have two : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
  cases o <;> cases o' <;> dsimp only at e
  · refine congrArg _ (funext fun _ => Subtype.ext (two _ _ ?_))
    change (f ()).1 = 0 ↔ (g ()).1 = 0
    split_ifs at e <;> simp_all
  · split_ifs at e
  · split_ifs at e
  · exact congrArg _ (funext fun _ => Subtype.ext (((f ()).2 rfl).trans ((g ()).2 rfl).symm))

end Examples.ThreeCases

end Cascade.Reference.Presentations.DependentCarrier
