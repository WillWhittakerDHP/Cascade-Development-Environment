import CascadeMemory.Language.DisjointUnion.PositiveExistential
import CascadeMemory.Language.Preservation.HomomorphismCounts
import Mathlib.Data.Fintype.Lattice

/-!
# Which maps are recovered from agreement on a class of formulas

Let `C` be a class of formulas closed under conjunction and existential quantification that contains the relation atoms
and the equalities.  Between finite interpretations, the first with every element reachable, a finite tuple all of whose
`C`-formulas hold of a second tuple is carried to it by a homomorphism, injective if `C` also contains the negated
equalities (`Carries.exists_hom`).  For both classes used here it is enough that the formulas whose free variables have
values pass over (`Carries.exists_hom_of_free`).  So on such an interpretation two tuples satisfy the same positive
existential formulas iff homomorphisms carry each to the other (`exists_hom_of_posEx` in each direction, with
`Hom.sat_of_posEx`), and the same such formulas with inequality iff an automorphism does (`exists_iso_of_posExNe`, with
`Iso.sat_iff`); the orbit of a tuple is defined by one formula with inequality (`exists_orbit_formula`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function DisjointUnion

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {C : Set (Formula σ)}
  {ρ : Assign E} {ρ' : Assign E'}

/-- Closure under finite conjunction and existential quantification. -/
structure ExClosed (C : Set (Formula σ)) : Prop where
  tt : .tt ∈ C
  and : ∀ φ ∈ C, ∀ ψ ∈ C, .and φ ψ ∈ C
  ex : ∀ x s, ∀ φ ∈ C, .ex x s φ ∈ C

/-- Every formula of `C` true in `I` under `ρ` is true in `J` under `ρ'`. -/
def Carries (C : Set (Formula σ)) (I : Interp σ E) (ρ : Assign E) (J : Interp σ E') (ρ' : Assign E') : Prop :=
  ∀ φ ∈ C, sat I ρ φ → sat J ρ' φ

theorem Carries.symm {C' : Set (Formula σ)} (hC : ∀ φ ∈ C', .not φ ∈ C) (h : Carries C I ρ J ρ') :
    Carries C' J ρ' I ρ :=
  fun φ hφ hs => by_contra fun hn => h _ (hC φ hφ) hn hs

theorem exists_separating (htt : .tt ∈ C) (hand : ∀ φ ∈ C, ∀ ψ ∈ C, .and φ ψ ∈ C) {A : Set (Assign E')}
    (hA : A.Finite) (h : ∀ ρ' ∈ A, ¬ Carries C I ρ J ρ') : ∃ φ ∈ C, sat I ρ φ ∧ ∀ ρ' ∈ A, ¬ sat J ρ' φ := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨.tt, htt, trivial, by simp⟩
  | insert _ _ ih =>
    obtain ⟨φ, hφ, hs, hn⟩ := ih fun ρ' h' => h ρ' (.inr h')
    have := h _ (.inl rfl)
    simp only [Carries, not_forall] at this
    obtain ⟨ψ, hψ, hs', hn'⟩ := this
    refine ⟨.and φ ψ, hand φ hφ ψ hψ, ⟨hs, hs'⟩, ?_⟩
    rintro ρ' (rfl | h') ⟨h1, h2⟩
    exacts [hn' h2, hn ρ' h' h1]

/-- Variables from `N` on have no value. -/
def Unbound (ρ : Assign E) (N : ℕ) : Prop := ∀ x ≥ N, ρ x = none

theorem Carries.extend [Finite E'] (hC : ExClosed C) (L : List (σ.sort × E)) (hL : ∀ p ∈ L, p.2 ∈ I.dom p.1) :
    ∀ {ρ ρ'} {N : ℕ}, Carries C I ρ J ρ' → Unbound ρ N → Unbound ρ' N → ∃ ρ₁ ρ₁' M, Carries C I ρ₁ J ρ₁' ∧
      Unbound ρ₁ M ∧ Unbound ρ₁' M ∧ (∀ x < N, ρ₁ x = ρ x ∧ ρ₁' x = ρ' x) ∧ N ≤ M ∧
      ∀ p ∈ L, ∃ x, ρ₁ x = some p.2 ∧ ∃ e' ∈ J.dom p.1, ρ₁' x = some e' := by
  induction L with
  | nil => exact fun h hN hN' => ⟨_, _, _, h, hN, hN', fun _ _ => ⟨rfl, rfl⟩, le_rfl, by simp⟩
  | cons p L ih =>
    intro ρ ρ' N h hN hN'
    obtain ⟨e', he', h'⟩ : ∃ e' ∈ J.dom p.1, Carries C I (update ρ N (some p.2)) J (update ρ' N (some e')) := by
      by_contra hn
      push Not at hn
      obtain ⟨φ, hφ, hs, hns⟩ := exists_separating (I := I) (J := J) hC.tt hC.and
        ((J.dom p.1).toFinite.image fun e' => update ρ' N (some e')) (by simpa using hn)
      obtain ⟨e', he', hs'⟩ := h _ (hC.ex N p.1 φ hφ) ⟨p.2, hL p (List.mem_cons_self ..), hs⟩
      exact hns _ ⟨e', he', rfl⟩ hs'
    have hb {F : Type} {τ : Assign F} {v : Option F} (hτ : Unbound τ N) : Unbound (update τ N v) (N + 1) :=
      fun x hx => by rw [update_of_ne (by omega)]; exact hτ x (by omega)
    obtain ⟨ρ₁, ρ₁', M, h1, h2, h3, h4, h5, h6⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h' (hb hN) (hb hN')
    refine ⟨ρ₁, ρ₁', M, h1, h2, h3, fun x hx => ?_, by omega, ?_⟩
    · obtain ⟨a, b⟩ := h4 x (by omega)
      rw [a, b, update_of_ne (by omega), update_of_ne (by omega)]; exact ⟨rfl, rfl⟩
    · rintro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · obtain ⟨a, b⟩ := h4 N (by omega)
        exact ⟨N, by rw [a, update_self], e', he', by rw [b, update_self]⟩
      · exact h6 q hq

theorem Carries.exists_hom [Finite E] [Finite E'] (hC : ExClosed C) (hrel : ∀ r ts, .rel r ts ∈ C)
    (heq : ∀ t u, .eq t u ∈ C) (hI : ∀ e, I.Reachable e) (h : Carries C I ρ J ρ') {N : ℕ} (hN : Unbound ρ N)
    (hN' : Unbound ρ' N) : ∃ f : Hom I J, (∀ x e, ρ x = some e → ρ' x = some (f.toFun e)) ∧
      ((∀ t u, .not (.eq t u) ∈ C) → Injective f.toFun) := by
  classical
  have := Fintype.ofFinite E
  let pick (e : E) : List (σ.sort × E) := if h : ∃ s, e ∈ I.dom s then [(h.choose, e)] else []
  obtain ⟨ρ₁, ρ₁', M, h1, -, -, h4, -, h6⟩ := h.extend hC (Finset.univ.toList.flatMap pick) (by
    rintro p hp
    obtain ⟨e, -, hp⟩ := List.mem_flatMap.1 hp
    simp only [pick] at hp
    split at hp
    · next h => rw [List.mem_singleton.1 hp]; exact h.choose_spec
    · cases hp) hN hN'
  have hvar : ∀ e s, e ∈ I.dom s → ∃ x, ρ₁ x = some e := fun e s he => by
    have hs : ∃ s, e ∈ I.dom s := ⟨s, he⟩
    obtain ⟨x, hx, -⟩ := h6 (hs.choose, e) (List.mem_flatMap.2 ⟨e, by simp, by simp [pick, hs]⟩)
    exact ⟨x, hx⟩
  have hterm : ∀ e, ∃ t : Term, t.eval I ρ₁ = some e := fun e => (hI e).elim
    (fun ⟨s, hs⟩ => (hvar e s hs).imp' .var fun _ h => h) fun ⟨c, hc⟩ => ⟨.const c, hc⟩
  choose t ht using hterm
  have hval : ∀ e, ∃ e', (t e).eval J ρ₁' = some e' := fun e =>
    (h1 _ (heq (t e) (t e)) ⟨e, ht e, ht e⟩).imp fun _ h => h.1
  choose f hf using hval
  have key : ∀ (u : Term) e, u.eval I ρ₁ = some e → u.eval J ρ₁' = some (f e) := fun u e hu => by
    obtain ⟨e', h, h'⟩ := h1 _ (heq u (t e)) ⟨e, hu, ht e⟩
    rwa [← h', hf e] at h
  refine ⟨⟨f, fun s e he => ?_, fun c => key (.const c), fun r es hr => ?_⟩, fun x e hx => ?_, fun hne e₁ e₂ he => ?_⟩
  · obtain ⟨x, hx⟩ := hvar e s he
    obtain ⟨v, hv, hd⟩ := sat_memSort.1 (h1 (Formula.memSort x s) (hC.ex _ _ _ (heq _ _)) (sat_memSort.2 ⟨e, hx, he⟩))
    rw [show ρ₁' x = _ from key (.var x) e hx, Option.some.injEq] at hv
    exact hv ▸ hd
  · have hl {F : Type} {K : Interp σ F} {τ : Assign F} {g : E → F} (hg : ∀ e, (t e).eval K τ = some (g e)) :
        Term.evalList K τ (es.map t) = some (es.map g) := by
      rw [evalList_eq_some_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => hg e
    obtain ⟨vs, hvs, hJ⟩ := h1 _ (hrel r (es.map t)) ⟨es, by simpa using hl ht, hr⟩
    rw [hl hf, Option.some.injEq] at hvs
    exact hvs ▸ hJ
  · have hxN : x < N := by by_contra hx'; rw [hN x (by omega)] at hx; cases hx
    rw [← (h4 x hxN).2]; exact key (.var x) e (by rw [← hx]; exact (h4 x hxN).1)
  · by_contra hn
    refine h1 _ (hne (t e₁) (t e₂)) ?_ ⟨f e₁, hf e₁, (hf e₂).trans (congrArg some he.symm)⟩
    rintro ⟨e, h, h'⟩
    rw [ht] at h h'; cases h; cases h'; exact hn rfl

/-- Positive existential formulas with inequality: atoms, equalities and negated equalities
under `and`, `or` and `ex`. -/
def Formula.PosExNe : Formula σ → Prop
  | .tt | .ff | .rel _ _ | .eq _ _ | .not (.eq _ _) => True
  | .and φ ψ | .or φ ψ => PosExNe φ ∧ PosExNe ψ
  | .ex _ _ φ => PosExNe φ
  | .not _ | .all _ _ _ => False

theorem Formula.PosEx.posExNe : ∀ {φ : Formula σ}, φ.PosEx → φ.PosExNe
  | .tt, _ | .ff, _ | .rel _ _, _ | .eq _ _, _ => trivial
  | .and _ _, h | .or _ _, h => ⟨posExNe h.1, posExNe h.2⟩
  | .ex _ _ φ, h => posExNe (φ := φ) h

theorem Formula.PosExNe.exists_bound : ∀ {φ : Formula σ}, φ.PosExNe → ∀ B : Set ℕ,
    ∃ ψ : Formula σ, ψ.PosExNe ∧ (φ.PosEx → ψ.PosEx) ∧
    (∀ x, free x ψ → x ∈ B) ∧ ∀ {E : Type} (I : Interp σ E) (ρ : Assign E), (∀ x, ρ x = none ↔ x ∉ B) →
      (sat I ρ φ ↔ sat I ρ ψ) := by
  classical
  have eval {E : Type} {I : Interp σ E} {ρ : Assign E} {t : Term} {x e} (hx : freeT x t) (h : ρ x = none) :
      t.eval I ρ ≠ some e := by
    cases t with
    | var y => cases hx; simp [Term.eval, h]
    | const c => exact hx.elim
  have atom {φ : Formula σ} (hφ : (∃ r ts, φ = .rel r ts) ∨ ∃ t u, φ = .eq t u) {E : Type} (I : Interp σ E)
      (ρ : Assign E) {x} (hx : free x φ) (h : ρ x = none) : ¬ sat I ρ φ := by
    rcases hφ with ⟨r, ts, rfl⟩ | ⟨t, u, rfl⟩
    · rintro ⟨es, hes, -⟩
      obtain ⟨t, ht, hx⟩ := hx
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ht
      have := evalList_eq_some_iff.1 hes
      exact eval hx h (this.get hn (this.length_eq ▸ hn))
    · rintro ⟨e, h1, h2⟩
      exact hx.elim (fun hx => eval hx h h1) fun hx => eval hx h h2
  have lit {φ : Formula σ} (hφ : (∃ r ts, φ = .rel r ts) ∨ ∃ t u, φ = .eq t u) (hp : φ.PosExNe) (B : Set ℕ) :
      ∃ ψ : Formula σ, ψ.PosExNe ∧ (φ.PosEx → ψ.PosEx) ∧ (∀ x, free x ψ → x ∈ B) ∧
        ∀ {E : Type} (I : Interp σ E) (ρ : Assign E),
        (∀ x, ρ x = none ↔ x ∉ B) → (sat I ρ φ ↔ sat I ρ ψ) := by
    by_cases hB : ∀ x, free x φ → x ∈ B
    · exact ⟨φ, hp, id, hB, fun _ _ _ => Iff.rfl⟩
    · push Not at hB
      obtain ⟨x, hx, hn⟩ := hB
      exact ⟨.ff, trivial, fun _ => trivial, fun _ h => h.elim,
        fun I ρ hρ => iff_of_false (atom hφ I ρ hx ((hρ x).2 hn)) id⟩
  intro φ
  induction φ with
  | tt => exact fun _ _ => ⟨.tt, trivial, fun _ => trivial, fun _ h => h.elim, fun _ _ _ => Iff.rfl⟩
  | ff => exact fun _ _ => ⟨.ff, trivial, fun _ => trivial, fun _ h => h.elim, fun _ _ _ => Iff.rfl⟩
  | rel r ts => exact lit (.inl ⟨_, _, rfl⟩)
  | eq t u => exact lit (.inr ⟨_, _, rfl⟩)
  | all => exact False.elim
  | not φ =>
    intro h B
    cases φ with
    | eq t u =>
      by_cases hB : ∀ x, free x (.eq t u : Formula σ) → x ∈ B
      · exact ⟨.not (.eq t u), h, id, hB, fun _ _ _ => Iff.rfl⟩
      · push Not at hB
        obtain ⟨x, hx, hn⟩ := hB
        exact ⟨.tt, trivial, fun _ => trivial, fun _ h => h.elim,
          fun I ρ hρ => iff_of_true (atom (.inr ⟨_, _, rfl⟩) I ρ hx ((hρ x).2 hn)) trivial⟩
    | _ => exact h.elim
  | and φ φ' ih ih' =>
    intro h B
    obtain ⟨ψ, h1, hp, h2, h3⟩ := ih h.1 B
    obtain ⟨ψ', h1', hp', h2', h3'⟩ := ih' h.2 B
    exact ⟨.and ψ ψ', ⟨h1, h1'⟩, fun h => ⟨hp h.1, hp' h.2⟩, fun x hx => hx.elim (h2 x) (h2' x),
      fun I ρ hρ => and_congr (h3 I ρ hρ) (h3' I ρ hρ)⟩
  | or φ φ' ih ih' =>
    intro h B
    obtain ⟨ψ, h1, hp, h2, h3⟩ := ih h.1 B
    obtain ⟨ψ', h1', hp', h2', h3'⟩ := ih' h.2 B
    exact ⟨.or ψ ψ', ⟨h1, h1'⟩, fun h => ⟨hp h.1, hp' h.2⟩, fun x hx => hx.elim (h2 x) (h2' x),
      fun I ρ hρ => or_congr (h3 I ρ hρ) (h3' I ρ hρ)⟩
  | ex y s φ ih =>
    intro h B
    obtain ⟨ψ, h1, hp, h2, h3⟩ := ih h (insert y B)
    refine ⟨.ex y s ψ, h1, hp, fun x hx => (h2 x hx.2).resolve_left fun e => hx.1 e.symm, fun I ρ hρ =>
      exists_congr fun e => and_congr_right fun _ => h3 I _ fun x => ?_⟩
    by_cases hx : x = y
    · simp [hx]
    · simp [hx, hρ x]

theorem Carries.exists_hom_of_free [Finite E] [Finite E'] (hC : ExClosed C) (hrel : ∀ r ts, .rel r ts ∈ C)
    (heq : ∀ t u, .eq t u ∈ C) (hb : ∀ φ ∈ C, φ.PosExNe ∧ ∀ ψ : Formula σ, ψ.PosExNe → (φ.PosEx → ψ.PosEx) → ψ ∈ C)
    (hI : ∀ e, I.Reachable e) {N : ℕ} (hN : Unbound ρ N)
    (h : ∀ φ ∈ C, (∀ x, free x φ → ρ x ≠ none) → sat I ρ φ → sat J ρ' φ) :
    ∃ f : Hom I J, (∀ x e, ρ x = some e → ρ' x = some (f.toFun e)) ∧
      ((∀ t u, .not (.eq t u) ∈ C) → Injective f.toFun) := by
  classical
  let τ : Assign E' := fun x => if ρ x = none then none else ρ' x
  have hτ {x} (hx : ρ x ≠ none) : τ x = ρ' x := if_neg hx
  have hn x : τ x = none ↔ ρ x = none := by
    refine ⟨fun hx => by_contra fun hn => ?_, fun hx => if_pos hx⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨e', he', -⟩ := h (.eq (.var x) (.var x)) (heq _ _) (by rintro _ (rfl | rfl) <;> exact hn) ⟨e, he, he⟩
    rw [hτ hn] at hx
    exact absurd (hx.symm.trans he') (by simp)
  have hc : Carries C I ρ J τ := fun φ hφ hs => by
    obtain ⟨ψ, h1, hp, h2, h3⟩ := (hb φ hφ).1.exists_bound {x | ρ x ≠ none}
    exact (h3 J τ fun x => by simp [hn]).2 ((sat_congr_free ψ τ ρ' fun x hx => hτ (h2 x hx)).2
      (h ψ ((hb φ hφ).2 ψ h1 hp) h2 ((h3 I ρ fun x => by simp).1 hs)))
  obtain ⟨f, hf, hi⟩ := hc.exists_hom hC hrel heq hI hN fun x hx => (hn x).2 (hN x hx)
  exact ⟨f, fun x e hx => by rw [← hf x e hx, hτ (by simp [hx])], hi⟩

theorem exists_hom_of_posEx [Finite E] [Finite E'] (hI : ∀ e, I.Reachable e) {N : ℕ} (hN : Unbound ρ N)
    (h : ∀ φ : Formula σ, φ.PosEx → (∀ x, free x φ → ρ x ≠ none) → sat I ρ φ → sat J ρ' φ) :
    ∃ f : Hom I J, ∀ x e, ρ x = some e → ρ' x = some (f.toFun e) :=
  (Carries.exists_hom_of_free (C := {φ : Formula σ | φ.PosEx})
    ⟨trivial, fun _ h _ h' => ⟨h, h'⟩, fun _ _ _ h => h⟩ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ h => ⟨h.posExNe, fun _ _ h' => h' h⟩) hI hN h).imp fun _ h => h.1

theorem exists_iso_of_posExNe [Finite E] (hI : ∀ e, I.Reachable e) {ρ ρ' : Assign E} {N : ℕ} (hN : Unbound ρ N)
    (h : ∀ φ : Formula σ, φ.PosExNe → (∀ x, free x φ → ρ x ≠ none) → sat I ρ φ → sat I ρ' φ) :
    ∃ g : Iso I I, ∀ x e, ρ x = some e → ρ' x = some (g.equiv e) := by
  obtain ⟨f, hf, hi⟩ := Carries.exists_hom_of_free (C := {φ : Formula σ | φ.PosExNe})
    ⟨trivial, fun _ h _ h' => ⟨h, h'⟩, fun _ _ _ h => h⟩ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ h => ⟨h, fun _ h _ => h⟩) hI hN h
  have hi := hi fun _ _ => trivial
  obtain ⟨g, hg⟩ := iso_of_injective_homs f f hi hi
  exact ⟨g, fun x e hx => by rw [hg, hf x e hx]⟩

theorem exists_orbit_formula [Finite E] (hI : ∀ e, I.Reachable e) {N : ℕ} (hN : Unbound ρ N) :
    ∃ φ : Formula σ, φ.PosExNe ∧ (∀ x, free x φ → ρ x ≠ none) ∧ ∀ ρ' : Assign E,
      sat I ρ' φ ↔ ∃ g : Iso I I, ∀ x e, ρ x = some e → ρ' x = some (g.equiv e) := by
  classical
  let A : Set (Assign E) := {τ | (∀ x, ρ x = none → τ x = none) ∧
    ¬ ∃ g : Iso I I, ∀ x e, ρ x = some e → τ x = some (g.equiv e)}
  have hA : A.Finite := by
    refine .of_injOn (f := fun τ (i : Fin N) => τ i) (t := Set.univ) (fun _ _ => trivial) (fun τ h τ' h' he => ?_)
      Set.finite_univ
    funext x
    by_cases hx : x < N
    · exact congrFun he ⟨x, hx⟩
    · rw [h.1 x (hN x (by omega)), h'.1 x (hN x (by omega))]
  obtain ⟨φ, hφ, h1, h2⟩ := exists_separating (I := I) (J := I) (ρ := ρ)
    (C := {φ : Formula σ | φ.PosExNe ∧ ∀ x, free x φ → ρ x ≠ none}) ⟨trivial, fun _ h => h.elim⟩
    (fun φ h ψ h' => ⟨⟨h.1, h'.1⟩, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩) hA
    fun τ hτ hc => hτ.2 (exists_iso_of_posExNe hI hN fun φ h h' => hc φ ⟨h, h'⟩)
  refine ⟨φ, hφ.1, hφ.2, fun ρ' => ⟨fun hs => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · by_contra hn
    refine h2 (fun x => if ρ x = none then none else ρ' x) ⟨fun x hx => if_pos hx,
      fun ⟨g, hg⟩ => hn ⟨g, fun x e hx => ?_⟩⟩
      ((sat_congr_free φ _ ρ' fun x hx => if_neg (hφ.2 x hx)).2 hs)
    simpa [hx] using hg x e hx
  · refine (sat_congr_free φ _ _ fun x hx => ?_).1 ((g.sat_iff φ ρ).2 h1)
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (hφ.2 x hx)
    simp [mapAssign, he, hg x e he]

end Cascade.Language
