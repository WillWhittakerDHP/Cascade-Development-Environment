import CascadeMemory.Language.Polarity.StrongKleene
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector

/-!
# Transfer of sentences between finite interpretations is one relation between their elements

A correspondence relates each element of a domain to an element of the same domain on the other side, in both
directions, and relates the values of names.  Along it the facts of symbols in `A` pass forward and those of symbols in
`B` backward to all related tuples (`Correspondence`).  The formulas whose positive occurrences are of symbols in `A`
and whose negative ones are of symbols in `B` pass along it if they have no equality, and with equality if the relation
is one-to-one (`Correspondence.carries`, where `q` says whether equality is allowed).

Between two finite interpretations of finitely many sorts, in which the same names and variables have values and only
finitely many variables have one, these formulas pass only along such a relation (`carries_iff_correspondence`).  So the
back-and-forth systems of `carries_polarized_iff` can be replaced by a single relation on the elements, and for
interpretations given by finite lists the transfer of all these sentences is decidable (`decidableCorrespondence`).
The same holds for transfer between strong Kleene readings over partial extents
(`splitSat_transfer_iff_correspondence`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {A B : Set σ.rel} {q : Prop}
  {ρ : Assign E} {ρ' : Assign E'}

/-- Formulas without equality. -/
def Formula.EqFree : Formula σ → Prop
  | .eq _ _ => False
  | .tt | .ff | .rel _ _ => True
  | .not φ | .ex _ _ φ | .all _ _ φ => EqFree φ
  | .and φ ψ | .or φ ψ => EqFree φ ∧ EqFree ψ

/-- The formulas of `Polarized A B`, without equality unless `q`. -/
def PolarizedEq (A B : Set σ.rel) (q : Prop) : Set (Formula σ) := {φ | φ ∈ Polarized A B ∧ (q ∨ φ.EqFree)}

/-- A relation, total and onto on each domain, along which facts of symbols in `A` pass forward and facts of symbols in
`B` backward; if `q`, it is one-to-one. -/
structure Correspondence (A B : Set σ.rel) (q : Prop) (I : Interp σ E) (J : Interp σ E') (R : E → E' → Prop) :
    Prop where
  forth : ∀ s, ∀ e ∈ I.dom s, ∃ e' ∈ J.dom s, R e e'
  back : ∀ s, ∀ e' ∈ J.dom s, ∃ e ∈ I.dom s, R e e'
  const : ∀ c, Option.Rel R (I.const c) (J.const c)
  pos : ∀ r ∈ A, ∀ es es', List.Forall₂ R es es' → I.holds r es → J.holds r es'
  neg : ∀ r ∈ B, ∀ es es', List.Forall₂ R es es' → J.holds r es' → I.holds r es
  eq : q → ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b')

theorem polarizedEq_swap (h : Carries (PolarizedEq A B q) I ρ J ρ') : Carries (PolarizedEq B A q) J ρ' I ρ :=
  Carries.symm (C := PolarizedEq A B q) (fun _ hφ => ⟨not_mem_polarized.2 hφ.1, hφ.2⟩) h

theorem exClosed_polarizedEq : ExClosed (PolarizedEq A B q) :=
  ⟨⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, .inr trivial⟩,
    fun _ h _ h' => ⟨and_mem_polarized.2 ⟨h.1, h'.1⟩, h.2.elim .inl fun h2 => h'.2.imp id fun h2' => ⟨h2, h2'⟩⟩,
    fun _ _ _ h => h⟩

theorem optionRel_swap {R : E → E' → Prop} {a : Option E} {b : Option E'} (h : Option.Rel R a b) :
    Option.Rel (fun b a => R a b) b a := by
  cases h <;> constructor; assumption

theorem optionRel_update {R : E → E' → Prop} (hρ : ∀ x, Option.Rel R (ρ x) (ρ' x)) (x : ℕ) {e : E} {e' : E'}
    (hR : R e e') (y : ℕ) : Option.Rel R (update ρ x (some e) y) (update ρ' x (some e') y) := by
  by_cases hy : y = x
  · subst hy; simpa using hR
  · simpa [update_of_ne hy] using hρ y

namespace Correspondence

variable {R : E → E' → Prop}

theorem swap (h : Correspondence A B q I J R) : Correspondence B A q J I fun a b => R b a where
  forth := h.back
  back := h.forth
  const c := optionRel_swap (h.const c)
  pos r hr es es' hR := h.neg r hr es' es hR.flip
  neg r hr es es' hR := h.pos r hr es' es hR.flip
  eq hq a a' b b' h1 h2 := (h.eq hq a' a b' b h1 h2).symm

theorem rel_eval (h : Correspondence A B q I J R) (hρ : ∀ x, Option.Rel R (ρ x) (ρ' x)) :
    ∀ t : Term, Option.Rel R (t.eval I ρ) (t.eval J ρ')
  | .var x => hρ x
  | .const c => h.const c

theorem rel_evalList (h : Correspondence A B q I J R) (hρ : ∀ x, Option.Rel R (ρ x) (ρ' x)) :
    ∀ ts : List Term, Option.Rel (List.Forall₂ R) (Term.evalList I ρ ts) (Term.evalList J ρ' ts)
  | [] => .some .nil
  | t :: ts => by
    simp only [Term.evalList]
    have h1 := h.rel_eval hρ t
    have h2 := h.rel_evalList hρ ts
    generalize t.eval I ρ = a at h1 ⊢
    generalize t.eval J ρ' = a' at h1 ⊢
    generalize Term.evalList I ρ ts = b at h2 ⊢
    generalize Term.evalList J ρ' ts = b' at h2 ⊢
    cases h1 <;> cases h2 <;> constructor
    exact .cons ‹_› ‹_›

theorem carries (h : Correspondence A B q I J R) (hρ : ∀ x, Option.Rel R (ρ x) (ρ' x)) :
    Carries (PolarizedEq A B q) I ρ J ρ' := by
  intro φ
  induction φ generalizing E E' A B with
  | tt => exact fun _ h => h
  | ff => exact fun _ h => h
  | not φ ih =>
    exact fun hφ hs hs' => hs (ih h.swap (fun x => optionRel_swap (hρ x)) ⟨not_mem_polarized.1 hφ.1, hφ.2⟩ hs')
  | and φ ψ ih ih' =>
    have e2 (h : q ∨ (Formula.and φ ψ).EqFree) : q ∨ φ.EqFree ∧ ψ.EqFree := h
    have e (hφ : .and φ ψ ∈ PolarizedEq A B q) : φ ∈ PolarizedEq A B q ∧ ψ ∈ PolarizedEq A B q :=
      ⟨⟨(and_mem_polarized.1 hφ.1).1, (e2 hφ.2).imp id And.left⟩,
        ⟨(and_mem_polarized.1 hφ.1).2, (e2 hφ.2).imp id And.right⟩⟩
    exact fun hφ hs => ⟨ih h hρ (e hφ).1 hs.1, ih' h hρ (e hφ).2 hs.2⟩
  | or φ ψ ih ih' =>
    have e2 (h : q ∨ (Formula.or φ ψ).EqFree) : q ∨ φ.EqFree ∧ ψ.EqFree := h
    have e (hφ : .or φ ψ ∈ PolarizedEq A B q) : φ ∈ PolarizedEq A B q ∧ ψ ∈ PolarizedEq A B q :=
      ⟨⟨(and_mem_polarized (φ := φ) (ψ := ψ).1 hφ.1).1, (e2 hφ.2).imp id And.left⟩,
        ⟨(and_mem_polarized (φ := φ) (ψ := ψ).1 hφ.1).2, (e2 hφ.2).imp id And.right⟩⟩
    exact fun hφ hs => hs.imp (ih h hρ (e hφ).1) (ih' h hρ (e hφ).2)
  | rel r ts =>
    rintro hφ ⟨es, hes, hr⟩
    have := h.rel_evalList hρ ts
    rw [hes] at this
    generalize hv : Term.evalList J ρ' ts = v at this
    cases this with
    | some hR => exact ⟨_, hv, h.pos r (hφ.1.1 r (by simp [Formula.occ])) _ _ hR hr⟩
  | eq t u =>
    rintro hφ ⟨e, h1, h2⟩
    have r1 := h.rel_eval hρ t
    have r2 := h.rel_eval hρ u
    rw [h1] at r1
    rw [h2] at r2
    generalize hv : t.eval J ρ' = v at r1
    generalize hw : u.eval J ρ' = w at r2
    cases r1 with
    | some r1 =>
      cases r2 with
      | some r2 =>
        refine ⟨_, hv, hw.trans (congrArg some ?_)⟩
        exact ((h.eq (hφ.2.resolve_right id) _ _ _ _ r1 r2).1 rfl).symm
  | ex x s φ ih =>
    rintro hφ ⟨e, he, hs⟩
    obtain ⟨e', he', hR⟩ := h.forth s e he
    exact ⟨e', he', ih h (optionRel_update hρ x hR) hφ hs⟩
  | all x s φ ih =>
    intro hφ hs e' he'
    obtain ⟨e, he, hR⟩ := h.back s e' he'
    exact ih h (optionRel_update hρ x hR) hφ (hs e he)

end Correspondence

theorem carries_iff_correspondence [Finite E] [Finite E'] [Finite σ.sort] {N : ℕ} (hρ : Unbound ρ N)
    (hρ' : Unbound ρ' N) (ht : ∀ t : Term, (t.eval I ρ).isSome ↔ (t.eval J ρ').isSome) :
    Carries (PolarizedEq A B q) I ρ J ρ' ↔
      ∃ R, Correspondence A B q I J R ∧ ∀ x, Option.Rel R (ρ x) (ρ' x) := by
  refine ⟨fun h => ?_, fun ⟨R, h, hR⟩ => h.carries hR⟩
  have all {F : Type} [Finite F] (K : Interp σ F) : ∃ L : List (σ.sort × F), ∀ p, p ∈ L ↔ p.2 ∈ K.dom p.1 :=
    ⟨(Set.toFinite {p : σ.sort × F | p.2 ∈ K.dom p.1}).toFinset.toList, by simp⟩
  obtain ⟨L, hL⟩ := all I
  obtain ⟨L', hL'⟩ := all J
  obtain ⟨ρ₁, ρ₁', M, h1, hM, hM', g4, hNM, hp⟩ := h.extend exClosed_polarizedEq L (fun p => (hL p).1) hρ hρ'
  obtain ⟨ρ₂', ρ₂, M', h2, -, -, h4, -, hq⟩ := (polarizedEq_swap h1).extend exClosed_polarizedEq L'
    (fun p => (hL' p).1) hM' hM
  have h3 := polarizedEq_swap h2
  have hlt {F : Type} {τ : Assign F} {K x e} (hτ : Unbound τ K) (hx : τ x = some e) : x < K := by
    by_contra hn; rw [hτ x (by omega)] at hx; cases hx
  have rel {F F' : Type} {R : F → F' → Prop} {a : Option F} {b : Option F'} (h : a.isSome ↔ b.isSome)
      (hR : ∀ x y, a = some x → b = some y → R x y) : Option.Rel R a b := by
    cases a <;> cases b <;> simp_all
  have lists {es : List E} {es' : List E'} (hR : List.Forall₂ (fun e e' => ∃ t : Term, t.eval I ρ₂ = some e ∧
      t.eval J ρ₂' = some e') es es') : ∃ ts : List Term, Term.evalList I ρ₂ ts = some es ∧
        Term.evalList J ρ₂' ts = some es' := by
    simp only [evalList_eq_some_iff]
    induction hR with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons ht _ ih =>
      obtain ⟨t, h5, h6⟩ := ht
      obtain ⟨ts, h7, h8⟩ := ih
      exact ⟨t :: ts, .cons h5 h7, .cons h6 h8⟩
  refine ⟨fun e e' => ∃ t : Term, t.eval I ρ₂ = some e ∧ t.eval J ρ₂' = some e', ⟨fun s e he => ?_, fun s e' he' => ?_,
    fun c => rel (ht (.const c)) fun x y h h' => ⟨.const c, h, h'⟩, fun r hr es es' hR hs => ?_,
    fun r hr es es' hR hs => ?_, fun hq' => ?_⟩, fun x => rel (ht (.var x)) fun a b ha hb => ⟨.var x, ?_, ?_⟩⟩
  · obtain ⟨x, hx, e', he', hx'⟩ := hp (s, e) ((hL _).2 he)
    have := h4 x (hlt hM hx)
    exact ⟨e', he', .var x, this.2.trans hx, this.1.trans hx'⟩
  · obtain ⟨x, hx, e, he, hx'⟩ := hq (s, e') ((hL' _).2 he')
    exact ⟨e, he, .var x, hx', hx⟩
  · obtain ⟨ts, h5, h6⟩ := lists hR
    obtain ⟨vs, hvs, hJ⟩ := h3 (.rel r ts) ⟨⟨by simpa [Formula.occ] using hr, by simp [Formula.occ]⟩, .inr trivial⟩
      ⟨es, h5, hs⟩
    rw [h6, Option.some.injEq] at hvs
    exact hvs ▸ hJ
  · obtain ⟨ts, h5, h6⟩ := lists hR
    obtain ⟨vs, hvs, hJ⟩ := h2 (.rel r ts) ⟨⟨by simpa [Formula.occ] using hr, by simp [Formula.occ]⟩, .inr trivial⟩
      ⟨es', h6, hs⟩
    rw [h5, Option.some.injEq] at hvs
    exact hvs ▸ hJ
  · rintro a a' b b' ⟨t, ha, ha'⟩ ⟨u, hb, hb'⟩
    have mem {A B : Set σ.rel} : .eq t u ∈ PolarizedEq A B q :=
      ⟨⟨by simp [Formula.occ], by simp [Formula.occ]⟩, .inl hq'⟩
    constructor
    · rintro rfl
      obtain ⟨v, h5, h6⟩ := h3 _ mem ⟨a, ha, hb⟩
      exact Option.some.inj (ha'.symm.trans (h5.trans (h6.symm.trans hb')))
    · rintro rfl
      obtain ⟨v, h5, h6⟩ := h2 _ mem ⟨a', ha', hb'⟩
      exact Option.some.inj (ha.symm.trans (h5.trans (h6.symm.trans hb)))
  · have := hlt hρ ha
    exact ((h4 x (by omega)).2.trans (g4 x this).1).trans ha
  · have := hlt hρ' hb
    exact ((h4 x (by omega)).1.trans (g4 x this).2).trans hb

set_option synthInstance.maxSize 512 in
/-- Whether there is a correspondence between two finite interpretations whose names and facts are listed. -/
def decidableCorrespondence [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E'] [Fintype σ.sort]
    [Fintype σ.rel] [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [Decidable q]
    [∀ s, DecidablePred (· ∈ I.dom s)] [∀ s, DecidablePred (· ∈ J.dom s)] (names : List ℕ)
    (hn : ∀ c, (I.const c).isSome ∨ (J.const c).isSome → c ∈ names)
    (L : σ.rel → List (List E)) (hL : ∀ r es, I.holds r es ↔ es ∈ L r)
    (L' : σ.rel → List (List E')) (hL' : ∀ r es, J.holds r es ↔ es ∈ L' r) :
    Decidable (∃ R, Correspondence A B q I J R) :=
  decidable_of_iff (∃ R : E → E' → Bool, (∀ s, ∀ e, e ∈ I.dom s → ∃ e', e' ∈ J.dom s ∧ R e e') ∧
      (∀ s, ∀ e', e' ∈ J.dom s → ∃ e, e ∈ I.dom s ∧ R e e') ∧
      (∀ c ∈ names, (∀ e, I.const c = some e → ∃ e', J.const c = some e' ∧ R e e') ∧
        ∀ e', J.const c = some e' → ∃ e, I.const c = some e ∧ R e e') ∧
      (∀ r, r ∈ A → ∀ es ∈ L r, ∀ es' : List.Vector E' es.length, List.Forall₂ (fun a b => R a b) es es'.1 →
        es'.1 ∈ L' r) ∧
      (∀ r, r ∈ B → ∀ es' ∈ L' r, ∀ es : List.Vector E es'.length, List.Forall₂ (fun a b => R a b) es.1 es' →
        es.1 ∈ L r) ∧
      (q → ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b'))) <| by
    classical
    constructor
    · rintro ⟨R, h1, h2, h3, h4, h5, h6⟩
      refine ⟨fun a b => R a b, h1, h2, fun c => ?_, fun r hr es es' h hs => ?_, fun r hr es es' h hs => ?_, h6⟩
      · have a := fun h => h3 c (hn c h)
        cases h : I.const c <;> cases h' : J.const c <;> simp_all
      · exact (hL' r es').2 (h4 r hr es ((hL r es).1 hs) ⟨es', h.length_eq.symm⟩ h)
      · exact (hL r es).2 (h5 r hr es' ((hL' r es').1 hs) ⟨es, h.length_eq⟩ h)
    · rintro ⟨R, h⟩
      refine ⟨fun a b => decide (R a b), by simpa using h.forth, by simpa using h.back, fun c _ => ?_, ?_, ?_,
        by simpa using h.eq⟩
      · have := h.const c
        cases h1 : I.const c <;> cases h2 : J.const c <;> simp_all
      · intro r hr es hs es' hR
        exact (hL' r _).1 (h.pos r hr es _ (by simpa using hR) ((hL r es).2 hs))
      · intro r hr es' hs es hR
        exact (hL r _).1 (h.neg r hr _ es' (by simpa using hR) ((hL' r es').2 hs))

/-! ## Strong Kleene readings -/

section Split

variable {base : Interp σ E} {base' : Interp σ E'} {P N : σ.rel → List E → Prop} {P' N' : σ.rel → List E' → Prop}

theorem Formula.eqFree_signed (φ : Formula σ) : ∀ b, (φ.signed b).EqFree ↔ φ.EqFree := by
  induction φ with
  | tt | ff | eq | rel => exact fun _ => Iff.rfl
  | not φ ih => exact fun b => ih !b
  | and φ ψ ih ih' | or φ ψ ih ih' => exact fun b => and_congr (ih b) (ih' b)
  | ex x s φ ih | all x s φ ih => exact ih

theorem image_signed_eqFree : Formula.signed true '' {φ : Formula σ | q ∨ φ.EqFree} =
    PolarizedEq {r : σ.signed.rel | r.2 = true} {r | r.2 = false} q := by
  refine Set.Subset.antisymm ?_ fun ψ h => ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨signed_mem_polarized φ true, hφ.imp_right (φ.eqFree_signed true).2⟩
  · have e := signed_unsigned (b := true) h.1
    exact ⟨_, h.2.imp_right fun h => (Formula.eqFree_signed _ true).1 (e.symm ▸ h), e⟩

theorem splitSat_transfer_iff_correspondence [Finite E] [Finite E'] [Finite σ.sort]
    (hc : ∀ c, (base.const c).isSome ↔ (base'.const c).isSome) :
    (∀ φ : Formula σ, q ∨ φ.EqFree → splitSat base P N Assign.empty φ → splitSat base' P' N' Assign.empty φ) ↔
      ∃ R, Correspondence {r : σ.signed.rel | r.2 = true} {r | r.2 = false} q (signedInterp base P N)
        (signedInterp base' P' N') R := by
  have : Finite σ.signed.sort := ‹Finite σ.sort›
  refine (splitSat_carries_iff (D := {φ | q ∨ φ.EqFree})).trans ?_
  rw [image_signed_eqFree]
  refine (carries_iff_correspondence (N := 0) (fun _ _ => rfl) (fun _ _ => rfl) ?_).trans
    (exists_congr fun R => and_iff_left fun _ => .none)
  rintro (x | c)
  exacts [Iff.rfl, hc c]

end Split

end Cascade.Language
