import CascadeMemory.Representatives.Verdicts.Basic
import Cascade.Language.Horn
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Products and ultraproducts that decide necessity

`Interp.reducedProduct F I` reads satisfaction in the interpretations `I i` along a filter `F`
(`sat_reducedProduct_iff`).  Let `Γ` be a nonempty family of interpretations on a nonempty carrier.

* The product of the members decides necessity over `Γ` of every sentence built from atoms, equalities,
  conjunction, existential quantifiers, and universal quantifiers over sorts inhabited in every member
  (`sat_product_iff`).  It is the meet of `Γ` in the homomorphism order (`nonempty_hom_product_iff`).  A
  product can miss a disjunction true in every member, and satisfy a Horn rule that a member violates
  (`product_limits`).
* Some ultraproduct of the members decides necessity over `Γ` for a class of sentences iff finitely many of
  them that can each fail can fail together (`exists_ultraproduct_iff`).
* If the class is closed under disjunction, an interpretation on any carrier decides necessity only when an
  ultraproduct does, and pairs of sentences suffice for the test (`exists_necessity_decider_iff`).

Necessity of `sat` is possibility of its complement (`Representatives.decides_not_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Filter Representatives

variable {σ : Signature} {E E' ι : Type}

/-- Atoms, equalities, conjunction, existential quantifiers, and universal quantifiers over the sorts in `D`. -/
def Formula.Conjunctive (D : Set σ.sort) : Formula σ → Prop
  | .tt | .ff | .rel _ _ | .eq _ _ => True
  | .and φ ψ => φ.Conjunctive D ∧ ψ.Conjunctive D
  | .ex _ _ φ => φ.Conjunctive D
  | .all _ s φ => s ∈ D ∧ φ.Conjunctive D
  | .not _ | .or _ _ => False

open Classical in
/-- **The reduced product** of interpretations along a filter: its elements are the families of elements up
to eventual equality, a name denotes when it denotes eventually, and a sort or a relation contains what it
contains eventually (at any representatives).  At `⊤` it is the product, at an ultrafilter the ultraproduct. -/
noncomputable def Interp.reducedProduct [Nonempty E] (F : Filter ι) (I : ι → Interp σ E) :
    Interp σ (F.Germ E) where
  dom s := {g | ∀ᶠ i in F, g.out i ∈ (I i).dom s}
  const c := if ∀ᶠ i in F, ((I i).const c).isSome then
    some (Germ.ofFun fun i => ((I i).const c).getD (Classical.arbitrary E)) else none
  holds r gs := ∀ᶠ i in F, (I i).holds r (gs.map (·.out i))

section Reduced
variable [Nonempty E] {F : Filter ι} {I : ι → Interp σ E}

omit [Nonempty E] in
theorem germ_out_ofFun (f : ι → E) : ∀ᶠ i in F, (Germ.ofFun f : F.Germ E).out i = f i :=
  Germ.coe_eq.1 (Quotient.out_eq (s := germSetoid F E) (Germ.ofFun f))

omit [Nonempty E] in
theorem germ_eq_iff {g h : F.Germ E} : g = h ↔ ∀ᶠ i in F, g.out i = h.out i := by
  conv_lhs => rw [← Quotient.out_eq g, ← Quotient.out_eq h]
  exact Germ.coe_eq

theorem germ_exists_iff {p : ι → E → Prop} :
    (∃ g : F.Germ E, ∀ᶠ i in F, p i (g.out i)) ↔ ∀ᶠ i in F, ∃ e, p i e := by
  classical
  refine ⟨fun ⟨g, h⟩ => h.mono fun i hi => ⟨_, hi⟩, fun h => ?_⟩
  refine ⟨Germ.ofFun fun i => if hi : ∃ e, p i e then hi.choose else Classical.arbitrary E, ?_⟩
  filter_upwards [h, germ_out_ofFun (F := F) _] with i hi hg
  rw [hg, dif_pos hi]; exact hi.choose_spec

variable [F.NeBot] {ρ : Assign (F.Germ E)}

theorem Term.eval_reducedProduct {t : Term} {g : F.Germ E} :
    t.eval (Interp.reducedProduct F I) ρ = some g ↔
      ∀ᶠ i in F, t.eval (I i) (mapAssign (·.out i) ρ) = some (g.out i) := by
  cases t with
  | var x => cases h : ρ x <;> simp [Term.eval, mapAssign, h, germ_eq_iff, ‹F.NeBot›.ne]
  | const c =>
    simp only [Term.eval, Interp.reducedProduct]
    split_ifs with h
    · rw [Option.some.injEq, germ_eq_iff]
      refine eventually_congr ?_
      filter_upwards [h, germ_out_ofFun (F := F) _] with i hi hg
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hi
      rw [hg, he]; simp
    · simp only [false_iff]
      exact fun h' => h (h'.mono fun i hi => by simp [hi])

theorem Term.evalList_reducedProduct : ∀ {ts : List Term} {gs : List (F.Germ E)},
    Term.evalList (Interp.reducedProduct F I) ρ ts = some gs ↔
      ∀ᶠ i in F, Term.evalList (I i) (mapAssign (·.out i) ρ) ts = some (gs.map (·.out i))
  | [], gs => by cases gs <;> simp [Term.evalList, ‹F.NeBot›.ne]
  | t :: ts, gs => by
    have ih {gs} := Term.evalList_reducedProduct (ts := ts) (gs := gs)
    simp only [evalList_eq_some_iff] at ih ⊢
    cases gs with
    | nil => simp [‹F.NeBot›.ne]
    | cons g gs =>
      rw [List.forall₂_cons, ih, Term.eval_reducedProduct]
      simp only [List.map_cons, List.forall₂_cons, eventually_and]

theorem Term.exists_evalList {ts : List Term}
    (h : ∀ᶠ i in F, ∃ es, Term.evalList (I i) (mapAssign (·.out i) ρ) ts = some es) :
    ∃ gs, Term.evalList (Interp.reducedProduct F I) ρ ts = some gs := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    simp only [evalList_eq_some_iff, List.forall₂_cons_left_iff] at h ih ⊢
    obtain ⟨gs, hgs⟩ := ih (h.mono fun i ⟨_, _, es, _, h2, _⟩ => ⟨es, h2⟩)
    obtain ⟨g, hg⟩ := (germ_exists_iff (F := F)
      (p := fun i e => t.eval (I i) (mapAssign (·.out i) ρ) = some e)).2
        (h.mono fun i ⟨_, h⟩ => ⟨h.choose, h.choose_spec.choose_spec.1⟩)
    exact ⟨_, g, gs, Term.eval_reducedProduct.2 hg, hgs, rfl⟩

theorem sat_reducedProduct_iff (φ : Formula σ) (ρ : Assign (F.Germ E))
    (h : φ.Conjunctive {s | ∀ᶠ i in F, ((I i).dom s).Nonempty} ∨
      ∀ p : ι → Prop, (∀ᶠ i in F, p i) ∨ ∀ᶠ i in F, ¬ p i) :
    sat (Interp.reducedProduct F I) ρ φ ↔ ∀ᶠ i in F, sat (I i) (mapAssign (·.out i) ρ) φ := by
  induction φ generalizing ρ with
  | tt | ff => simp [sat, ‹F.NeBot›.ne]
  | not φ ih =>
    have hu := h.resolve_left id
    simp only [sat, ih ρ (.inr hu)]
    exact ⟨(hu _).resolve_left, fun h1 h2 => (h1.and h2).exists.elim fun _ h => h.1 h.2⟩
  | and φ ψ ih1 ih2 =>
    simp only [sat, eventually_and, ih1 ρ (h.imp_left And.left), ih2 ρ (h.imp_left And.right)]
  | or φ ψ ih1 ih2 =>
    have hu := h.resolve_left id
    simp only [sat, ih1 ρ (.inr hu), ih2 ρ (.inr hu)]
    refine ⟨fun h => h.elim (·.mono fun _ => .inl) (·.mono fun _ => .inr), fun h => ?_⟩
    exact (hu _).imp_right fun h' => (h.and h').mono fun _ h => h.1.resolve_left h.2
  | rel r ts =>
    simp only [sat]
    constructor
    · rintro ⟨gs, hgs, hr⟩
      exact ((Term.evalList_reducedProduct.1 hgs).and hr).mono fun i hi => ⟨_, hi⟩
    · intro h
      obtain ⟨gs, hgs⟩ := Term.exists_evalList (h.mono fun i ⟨es, h1, _⟩ => ⟨es, h1⟩)
      refine ⟨gs, hgs, ((Term.evalList_reducedProduct.1 hgs).and h).mono ?_⟩
      rintro i ⟨h1, es, h2, h3⟩
      rw [h1, Option.some.injEq] at h2; exact h2 ▸ h3
  | eq t u =>
    simp only [sat, Term.eval_reducedProduct, ← germ_exists_iff, eventually_and]
  | ex x s φ ih =>
    simp only [sat, ih _ h, mapAssign_update, ← germ_exists_iff, eventually_and]; rfl
  | all x s φ ih =>
    simp only [sat, ih _ (h.imp_left And.right), mapAssign_update]
    refine ⟨fun hall => ?_, fun hall g hg =>
      (hall.and (show ∀ᶠ i in F, g.out i ∈ (I i).dom s from hg)).mono fun i hi => hi.1 _ hi.2⟩
    have hd : (∀ᶠ i in F, ((I i).dom s).Nonempty) ∨ ∀ᶠ i in F, ¬ ((I i).dom s).Nonempty :=
      h.elim (fun h => .inl h.1) fun h => h _
    rcases hd with hd | hd
    · obtain ⟨g, hg⟩ := germ_exists_iff.2 (hd.mono fun i ⟨e0, h0⟩ => show ∃ e, e ∈ (I i).dom s ∧
          (sat (I i) (Function.update (mapAssign (·.out i) ρ) x (some e)) φ → ∀ e' ∈ (I i).dom s,
            sat (I i) (Function.update (mapAssign (·.out i) ρ) x (some e')) φ) by
        by_contra hno
        push Not at hno
        obtain ⟨-, e', h1, h2⟩ := hno e0 h0
        obtain ⟨h3, -⟩ := hno e' h1
        exact h2 h3)
      exact (hg.and (hall g (hg.mono fun _ => And.left))).mono fun i hi => hi.1.2 hi.2
    · exact hd.mono fun i hi e he => (hi ⟨e, he⟩).elim

end Reduced

/-! ## The product of a family -/

variable [Nonempty E] {Γ : Set (Interp σ E)}

/-- The product of the members of a family. -/
noncomputable abbrev Interp.product (Γ : Set (Interp σ E)) : Interp σ (Germ (⊤ : Filter Γ) E) :=
  Interp.reducedProduct ⊤ (fun I : Γ => I.1)

theorem sat_product_iff (hne : Γ.Nonempty) {φ : Formula σ}
    (hφ : φ.Conjunctive {s | ∀ I ∈ Γ, (I.dom s).Nonempty}) :
    (∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat (Interp.product Γ) Assign.empty φ := by
  have := hne.to_subtype
  rw [sat_reducedProduct_iff φ _ (.inl (by simpa using hφ))]
  simp

theorem nonempty_hom_product_iff (hne : Γ.Nonempty) {K : Interp σ E'} :
    Nonempty (Hom K (Interp.product Γ)) ↔ ∀ I ∈ Γ, Nonempty (Hom K I) := by
  have := hne.to_subtype
  have hc {c g} : (Interp.product Γ).const c = some g ↔ ∀ I : Γ, I.1.const c = some (g.out I) :=
    (Term.eval_reducedProduct (ρ := Assign.empty) (t := .const c)).trans eventually_top
  constructor
  · rintro ⟨f⟩ I hI
    refine ⟨fun k => (f.toFun k).out ⟨I, hI⟩, fun s k h => eventually_top.1 (f.dom s k h) ⟨I, hI⟩,
      fun c k h => hc.1 (f.const c k h) ⟨I, hI⟩, fun r ks h => ?_⟩
    simpa only [List.map_map, Function.comp_def] using eventually_top.1 (f.holds r ks h) ⟨I, hI⟩
  · intro h
    let f (I : Γ) : Hom K I.1 := (h I.1 I.2).some
    have ho (k I) : (Germ.ofFun fun I => (f I).toFun k : Germ (⊤ : Filter Γ) E).out I = (f I).toFun k :=
      eventually_top.1 (germ_out_ofFun _) I
    refine ⟨fun k => Germ.ofFun fun I => (f I).toFun k, fun s k h => eventually_top.2 fun I => ?_,
      fun c k h => hc.2 fun I => ?_, fun r ks h => eventually_top.2 fun I => ?_⟩
    · rw [ho]; exact (f I).dom s k h
    · rw [ho]; exact (f I).const c k h
    · simpa [Function.comp_def, ho] using (f I).holds r ks h

open Boundary in
theorem product_limits :
    (∀ J ∈ ({only0, only1} : Set (Interp sig ℕ)), sat J Assign.empty (.or (R 0) (R 1))) ∧
      ¬ sat (Interp.product {only0, only1}) Assign.empty (.or (R 0) (R 1)) ∧
      ¬ (∀ J ∈ ({only0, only1} : Set (Interp sig ℕ)), sat J Assign.empty (.or (.not (R 0)) (S 0))) ∧
      sat (Interp.product {only0, only1}) Assign.empty (.or (.not (R 0)) (S 0)) := by
  have hp (b c) := sat_product_iff (Γ := {only0, only1}) ⟨_, .inl rfl⟩
    (φ := .rel (σ := sig) b [.const c]) trivial
  have h0 : ¬ sat (Interp.product {only0, only1}) Assign.empty (R 0) := fun h => by
    simpa using (sat_mk _ true 0).1 ((hp true 0).2 h only1 (.inr rfl))
  have h1 : ¬ sat (Interp.product {only0, only1}) Assign.empty (R 1) := fun h => by
    simpa using (sat_mk _ true 1).1 ((hp true 1).2 h only0 (.inl rfl))
  refine ⟨?_, fun h => h.elim h0 h1, fun h => ?_, .inl h0⟩
  · rintro J (rfl | rfl)
    · exact .inl ((sat_mk _ true 0).2 (by simp))
    · exact .inr ((sat_mk _ true 1).2 (by simp))
  · exact (h only0 (.inl rfl)).elim (fun h => h ((sat_mk _ true 0).2 (by simp)))
      fun h => by simpa using (sat_mk _ false 0).1 h

/-! ## Ultraproducts -/

theorem exists_ultraproduct_iff {Qs : Set (Formula σ)} :
    (∃ U : Ultrafilter Γ, ∀ φ ∈ Qs, ((∀ I ∈ Γ, sat I Assign.empty φ) ↔
        sat (Interp.reducedProduct U (fun I : Γ => I.1)) Assign.empty φ)) ↔
      ∀ L : List (Formula σ), (∀ φ ∈ L, φ ∈ Qs ∧ ∃ I ∈ Γ, ¬ sat I Assign.empty φ) →
        ∃ I ∈ Γ, ∀ φ ∈ L, ¬ sat I Assign.empty φ := by
  classical
  have key (U : Ultrafilter Γ) (φ : Formula σ) : sat (Interp.reducedProduct U (fun I : Γ => I.1)) Assign.empty φ ↔
      ∀ᶠ I in (U : Filter Γ), sat I.1 Assign.empty φ := by
    simpa using sat_reducedProduct_iff (F := (U : Filter Γ)) (I := fun I => I.1) φ Assign.empty
      (.inr fun p => (em _).imp_right Ultrafilter.eventually_not.2)
  constructor
  · rintro ⟨U, hU⟩ L hL
    have : ∀ᶠ I in (U : Filter Γ), ∀ φ ∈ L.toFinset, ¬ sat I.1 Assign.empty φ := by
      refine (Filter.eventually_all_finset _).2 fun φ hφ => ?_
      obtain ⟨hQ, I, hI, h⟩ := hL φ (List.mem_toFinset.1 hφ)
      exact Ultrafilter.eventually_not.2 fun h' => h ((hU φ hQ).2 ((key U φ).2 h') I hI)
    obtain ⟨I, hI⟩ := this.exists
    exact ⟨I.1, I.2, by simpa using hI⟩
  · intro hL
    let S (φ : Formula σ) : Set Γ := {I | ¬ sat I.1 Assign.empty φ}
    let P : Set (Formula σ) := {φ | φ ∈ Qs ∧ ∃ I ∈ Γ, ¬ sat I Assign.empty φ}
    have hF : (generate (S '' P)).NeBot := generate_neBot_iff.2 fun t ht hfin => by
      obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
      obtain ⟨L, hP, rfl⟩ := Finset.subset_set_image_iff.1 ht
      obtain ⟨I, hI, h⟩ := hL L.toList fun φ hφ => hP (by simpa using hφ)
      exact ⟨⟨I, hI⟩, by simpa [S] using h⟩
    refine ⟨Ultrafilter.of (generate (S '' P)), fun φ hφ => ?_⟩
    rw [key]
    refine ⟨fun h => .of_forall fun I => h I.1 I.2, fun h => ?_⟩
    by_contra hno
    push Not at hno
    have hS : S φ ∈ Ultrafilter.of (generate (S '' P)) :=
      Ultrafilter.of_le _ (mem_generate_of_mem ⟨φ, ⟨hφ, hno⟩, rfl⟩)
    exact Ultrafilter.eventually_not.1 hS h

theorem exists_necessity_decider_iff {Qs : Set (Formula σ)} (hne : Γ.Nonempty)
    (hQ : ∀ φ ∈ Qs, ∀ ψ ∈ Qs, .or φ ψ ∈ Qs) :
    (∃ (E' : Type) (T : Interp σ E'), ∀ φ ∈ Qs, ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat T Assign.empty φ)) ↔
      PairDirected (fun I φ => ¬ sat I Assign.empty φ) Γ Qs := by
  refine ⟨fun ⟨_, T, hT⟩ => ?_, fun hD => ?_⟩
  · exact pairDirected_of_decides .or (fun _ _ _ => not_or) hQ (fun _ _ h1 h2 => not_or.2 ⟨h1, h2⟩)
      (decides_not_iff.2 hT)
  · obtain ⟨U, hU⟩ := exists_ultraproduct_iff.2
      (jointList_of_pairDirected .or (fun _ _ _ => not_or) hQ hne hD)
    exact ⟨_, _, hU⟩

end Cascade.Language
