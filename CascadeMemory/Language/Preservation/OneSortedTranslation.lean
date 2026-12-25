import Cascade.Language.Canonical
import Mathlib.ModelTheory.Skolem

/-!
# Interpretations as classical one-sorted structures

An interpretation is a one-sorted relational structure with a predicate for each sort, one for each name, and one for
each relation symbol and length of tuple.  The structures so obtained are those in which each name holds of at most one
element (`exists_oneSorted_eq_iff`), homomorphisms are the classical ones (`homEquivOneSorted`), and every formula has a
classical translation, with its quantifiers relativised to the sorts (`exists_oneSorted_formula`).  There is no
converse translation: some classical sentence is equivalent, over the interpretations on `ℕ`, to no formula evaluated at
the empty assignment (`exists_oneSorted_not_sentence`).  By the downward Löwenheim–Skolem
theorem an interpretation of a countable signature on an infinite carrier satisfies the same sentences as some
interpretation on `ℕ` (`exists_nat_model`).
-/

set_option autoImplicit false

namespace Cascade.Language

open FirstOrder FirstOrder.Language

variable {σ : Signature} {E E' : Type}

/-- The predicates of the one-sorted language of a signature.  Every number is a name in every signature. -/
inductive OneSortedRel (σ : Signature) : ℕ → Type
  | dom (s : σ.sort) : OneSortedRel σ 1
  | name (c : ℕ) : OneSortedRel σ 1
  | holds (r : σ.rel) (n : ℕ) : OneSortedRel σ n

/-- The classical one-sorted relational language of a signature. -/
abbrev Signature.oneSorted (σ : Signature) : FirstOrder.Language := ⟨fun _ => Empty, OneSortedRel σ⟩

/-- What each predicate of the one-sorted language holds of in an interpretation. -/
def Interp.relMap (I : Interp σ E) : ∀ {n : ℕ}, OneSortedRel σ n → (Fin n → E) → Prop
  | _, .dom s, x => x 0 ∈ I.dom s
  | _, .name c, x => I.const c = some (x 0)
  | _, .holds r _, x => I.holds r (List.ofFn x)

/-- An interpretation as a classical structure on its whole carrier, elements that no formula reaches included. -/
abbrev Interp.oneSorted (I : Interp σ E) : σ.oneSorted.Structure E where
  funMap f := nomatch f
  RelMap := I.relMap

theorem exists_oneSorted_eq_iff (S : σ.oneSorted.Structure E) : (∃ I : Interp σ E, I.oneSorted = S) ↔
    ∀ (c : ℕ) (a b : E), S.RelMap (OneSortedRel.name c) ![a] → S.RelMap (OneSortedRel.name c) ![b] → a = b := by
  classical
  constructor
  · rintro ⟨I, rfl⟩ c a b (ha : I.const c = some a) (hb : I.const c = some b)
    exact Option.some.inj (ha.symm.trans hb)
  · intro h
    refine ⟨⟨fun s => {e | S.RelMap (OneSortedRel.dom s) ![e]}, fun c =>
      if hc : ∃ e, S.RelMap (OneSortedRel.name c) ![e] then some hc.choose else none,
      fun r es => S.RelMap (OneSortedRel.holds r es.length) es.get⟩, ?_⟩
    have h1 (x : Fin 1 → E) : ![x 0] = x := (List.ofFn_inj.1 (by simp))
    refine Structure.ext (by funext n f; exact nomatch f) ?_
    funext n R x
    apply propext
    cases R with
    | dom s => exact iff_of_eq (congrArg _ (h1 x))
    | name c =>
      show dite _ _ _ = some (x 0) ↔ _
      conv_rhs => rw [← h1 x]
      split_ifs with hc
      · exact ⟨fun e => Option.some.inj e ▸ hc.choose_spec, fun e => congrArg _ (h c _ _ hc.choose_spec e)⟩
      · exact ⟨nofun, fun e => (hc ⟨_, e⟩).elim⟩
    | holds r =>
      have key : ∀ (m : ℕ) (y : Fin m → E) (hm : m = n), (∀ i, y i = x (i.cast hm)) →
          (S.RelMap (OneSortedRel.holds r m) y ↔ S.RelMap (OneSortedRel.holds r n) x) := by
        rintro m y rfl hy
        rw [show y = x from funext hy]
      exact key _ _ List.length_ofFn fun i => by simp; rfl

/-- Homomorphisms of interpretations are the classical homomorphisms, total on the carrier. -/
def homEquivOneSorted (I : Interp σ E) (J : Interp σ E') :
    Hom I J ≃ @FirstOrder.Language.Hom σ.oneSorted E E' I.oneSorted J.oneSorted :=
  letI := I.oneSorted
  letI := J.oneSorted
  { toFun f := 
      { toFun := f.toFun
        map_fun' := fun f => nomatch f
        map_rel' := fun R x h => match R, x, h with
          | .dom s, _, h => f.dom s _ h
          | .name c, _, h => f.const c _ h
          | .holds r _, x, h => by
            have := f.holds r _ h
            rwa [List.map_ofFn] at this }
    invFun g := 
      { toFun := g
        dom := fun s e h => g.map_rel (OneSortedRel.dom s) ![e] h
        const := fun c e h => g.map_rel (OneSortedRel.name c) ![e] h
        holds := fun r es h => by
          have : J.holds r (List.ofFn (g ∘ es.get)) := g.map_rel (OneSortedRel.holds r es.length) es.get
            (show I.holds r (List.ofFn es.get) by rwa [List.ofFn_get])
          rwa [← List.map_ofFn, List.ofFn_get] at this } }

open Classical in
/-- The variables in `B` have the values `v`, the others none. -/
noncomputable def Assign.on (B : Set ℕ) (v : ℕ → E) : Assign E := fun x => if x ∈ B then some (v x) else none

theorem exists_oneSorted_formula (φ : Formula σ) : ∀ B : Set ℕ, ∃ χ : σ.oneSorted.Formula ℕ,
    ∀ (E : Type) (I : Interp σ E) (v : ℕ → E), @Formula.Realize _ E I.oneSorted _ χ v ↔ sat I (.on B v) φ := by
  classical
  have hterm (B : Set ℕ) {β : Type} (b : β) (t : Term) : ∃ χ : σ.oneSorted.Formula (ℕ ⊕ β),
      ∀ (E : Type) (I : Interp σ E) (v : ℕ → E) (w : β → E),
        @Formula.Realize _ E I.oneSorted _ χ (Sum.elim v w) ↔ t.eval I (.on B v) = some (w b) := by
    cases t with
    | var x =>
      by_cases hx : x ∈ B
      · refine ⟨(var (.inl x)).equal (var (.inr b)), fun E I v w => ?_⟩
        let := I.oneSorted
        simp [Term.eval, hx, Assign.on, Formula.realize_equal]
      · exact ⟨⊥, fun E I v w => by simp [Term.eval, hx, Assign.on]⟩
    | const c =>
      refine ⟨Relations.formula (L := σ.oneSorted) (OneSortedRel.name c) ![var (.inr b)], fun E I v w => ?_⟩
      let := I.oneSorted
      exact Formula.realize_rel
  have hq (x : ℕ) (s : σ.sort) {B : Set ℕ} {χ : σ.oneSorted.Formula ℕ} {φ : Formula σ}
      (h : ∀ (E : Type) (I : Interp σ E) (v : ℕ → E),
        @Formula.Realize _ E I.oneSorted _ χ v ↔ sat I (.on (insert x B) v) φ) :
      ∃ χ : σ.oneSorted.Formula ℕ, ∀ (E : Type) (I : Interp σ E) (v : ℕ → E),
        @Formula.Realize _ E I.oneSorted _ χ v ↔ sat I (.on B v) (.ex x s φ) := by
    refine ⟨Formula.iExs Unit (Relations.formula (L := σ.oneSorted) (OneSortedRel.dom s) ![var (.inr ())] ⊓
      Formula.relabel (fun y => if y = x then .inr () else .inl y) χ), fun E I v => ?_⟩
    let := I.oneSorted
    have key (e : E) : (Relations.formula (L := σ.oneSorted) (OneSortedRel.dom s) ![var (.inr ())] ⊓ Formula.relabel
        (fun y => if y = x then .inr () else .inl y) χ : σ.oneSorted.Formula (ℕ ⊕ Unit)).Realize
          (Sum.elim v fun _ => e) ↔
          e ∈ I.dom s ∧ sat I (Function.update (Assign.on B v) x (some e)) φ := by
      rw [Formula.realize_inf, Formula.realize_relabel, h]
      refine and_congr Formula.realize_rel (iff_of_eq (congrArg (sat I · φ) ?_))
      funext y
      by_cases hy : y = x <;> simp [Assign.on, hy]
    rw [Formula.realize_iExs]
    exact ⟨fun ⟨i, hi⟩ => ⟨i (), (key _).1 hi⟩, fun ⟨e, hi⟩ => ⟨fun _ => e, (key e).2 hi⟩⟩
  induction φ with
  | tt => exact fun B => ⟨⊤, fun E I v => by simp [sat]⟩
  | ff => exact fun B => ⟨⊥, fun E I v => by simp [sat]⟩
  | not φ ih => intro B; obtain ⟨χ, h⟩ := ih B; exact ⟨χ.not, fun E I v => by simp [sat, h]⟩
  | and φ ψ ih ih' =>
    intro B; obtain ⟨χ, h⟩ := ih B; obtain ⟨χ', h'⟩ := ih' B
    exact ⟨χ ⊓ χ', fun E I v => by simp [sat, h, h']⟩
  | or φ ψ ih ih' =>
    intro B; obtain ⟨χ, h⟩ := ih B; obtain ⟨χ', h'⟩ := ih' B
    exact ⟨χ ⊔ χ', fun E I v => by simp [sat, h, h']⟩
  | rel r ts =>
    intro B
    choose χ h using fun i : Fin ts.length => hterm B i (ts.get i)
    refine ⟨Formula.iExs (Fin ts.length) (Relations.formula (L := σ.oneSorted) (OneSortedRel.holds r ts.length)
      (fun i => var (.inr i)) ⊓ BoundedFormula.iInf χ), fun E I v => ?_⟩
    let := I.oneSorted
    have hr (i : Fin ts.length → E) : (Relations.formula (L := σ.oneSorted) (OneSortedRel.holds r ts.length)
        fun i => var (.inr i)).Realize (Sum.elim v i) ↔ I.holds r (List.ofFn i) := Formula.realize_rel
    have hi (i : Fin ts.length → E) : Formula.Realize (BoundedFormula.iInf χ) (Sum.elim v i) ↔
        ∀ k, (χ k).Realize (Sum.elim v i) := BoundedFormula.realize_iInf
    simp only [Formula.realize_iExs, Formula.realize_inf, hr, hi, h, sat, evalList_eq_some_iff]
    constructor
    · exact fun ⟨i, h1, h2⟩ => ⟨_, List.forall₂_iff_get.2 ⟨by simp, fun k hk _ => by simpa using h2 ⟨k, hk⟩⟩, h1⟩
    · rintro ⟨es, h1, h2⟩
      obtain ⟨hl, h1⟩ := List.forall₂_iff_get.1 h1
      refine ⟨fun k => es.get (k.cast hl), ?_, fun k => h1 k k.2 (hl ▸ k.2)⟩
      convert h2
      exact List.ext_get (by simp [hl]) fun k _ _ => by simp
  | eq t u =>
    intro B
    obtain ⟨χ, h⟩ := hterm B () t
    obtain ⟨χ', h'⟩ := hterm B () u
    refine ⟨Formula.iExs Unit (χ ⊓ χ'), fun E I v => ?_⟩
    simp only [Formula.realize_iExs, Formula.realize_inf, h, h', sat]
    exact ⟨fun ⟨i, h⟩ => ⟨i (), h⟩, fun ⟨e, h⟩ => ⟨fun _ => e, h⟩⟩
  | ex x s φ ih => exact fun B => hq x s (ih _).choose_spec
  | all x s φ ih =>
    intro B
    obtain ⟨χ, h⟩ := ih (insert x B)
    obtain ⟨χ', h'⟩ := hq x s (B := B) (χ := χ.not) (φ := .not φ) fun E I v => by simp [sat, h]
    exact ⟨χ'.not, fun E I v => by simp [h', sat]⟩

theorem exists_oneSorted_not_sentence : ∃ χ : Ghost.sig.oneSorted.Sentence,
    ¬ ∃ φ : Formula Ghost.sig, ∀ I : Interp Ghost.sig ℕ,
      @Sentence.Realize _ ℕ I.oneSorted χ ↔ sat I Assign.empty φ := by
  let χ : Ghost.sig.oneSorted.Sentence :=
    ∃' (Relations.boundedFormula (L := Ghost.sig.oneSorted) (OneSortedRel.holds () 1) ![&0])
  have h (I : Interp Ghost.sig ℕ) : @Sentence.Realize _ ℕ I.oneSorted χ ↔ ∃ e, I.holds () [e] := by
    let := I.oneSorted
    simp only [χ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_rel]
    exact exists_congr fun e => by
      show I.holds () (List.ofFn _) ↔ _
      simp [Fin.snoc]
  refine ⟨χ, fun ⟨φ, hφ⟩ => ?_⟩
  have a := (hφ Ghost.ghost.toInterp).1 ((h _).2 ⟨0, List.mem_singleton.2 rfl⟩)
  obtain ⟨e, he⟩ := (h _).1 ((hφ Ghost.empty.toInterp).2 ((Ghost.sentence_iff φ).1 a))
  exact List.not_mem_nil he

theorem exists_nat_model [Countable σ.sort] [Countable σ.rel] [Infinite E] (I : Interp σ E)
    {K : Interp σ ℕ} (f : Hom K I) :
    ∃ J : Interp σ ℕ, HomLE K J ∧ ∀ φ : Formula σ, sat J Assign.empty φ ↔ sat I Assign.empty φ := by
  classical
  let := I.oneSorted
  have : Countable (Σ n, OneSortedRel σ n) := by
    let g : (Σ n, OneSortedRel σ n) → σ.sort ⊕ ℕ ⊕ σ.rel × ℕ
      | ⟨_, .dom s⟩ => .inl s
      | ⟨_, .name c⟩ => .inr (.inl c)
      | ⟨n, .holds r _⟩ => .inr (.inr (r, n))
    refine Function.Injective.countable (f := g) ?_
    rintro ⟨_, _ | _ | _⟩ ⟨_, _ | _ | _⟩ h <;> simp_all [g]
    obtain ⟨rfl, rfl⟩ := h; rfl
  obtain ⟨S, hS, hc⟩ := exists_elementarySubstructure_card_eq σ.oneSorted (Set.range f.toFun) Cardinal.aleph0 le_rfl
    (by rw [Cardinal.lift_le]; exact (Set.countable_range f.toFun).le_aleph0)
    (by rw [Cardinal.lift_le]; exact Cardinal.mk_le_aleph0 (α := (Σ _, Empty) ⊕ _)) (by simp)
  obtain ⟨_⟩ := Cardinal.denumerable_iff.2 (by simpa using hc)
  let e : S ≃ ℕ := Denumerable.eqv S
  obtain ⟨J, hJ⟩ := (exists_oneSorted_eq_iff (σ := σ) e.inducedStructure).2 fun c a b
    (ha : I.const c = some (e.symm a).1) (hb : I.const c = some (e.symm b).1) =>
      e.symm.injective (Subtype.ext (Option.some.inj (ha.symm.trans hb)))
  let k : @FirstOrder.Language.Hom σ.oneSorted ℕ ℕ K.oneSorted e.inducedStructure :=
    @FirstOrder.Language.Hom.mk _ _ _ K.oneSorted e.inducedStructure (fun k => e ⟨f.toFun k, hS ⟨k, rfl⟩⟩)
      (fun f => nomatch f) fun {n} R x h => by
        have : I.relMap R (f.toFun ∘ x) :=
          @FirstOrder.Language.Hom.map_rel _ _ _ K.oneSorted _ (homEquivOneSorted K I f) n R x h
        show I.relMap R fun i => (e.symm (e ⟨f.toFun (x i), _⟩)).1
        simp only [Equiv.symm_apply_apply]
        exact this
  refine ⟨J, ⟨(homEquivOneSorted K J).symm (hJ ▸ k)⟩, fun φ => ?_⟩
  let := e.inducedStructure (L := σ.oneSorted)
  obtain ⟨χ, h⟩ := exists_oneSorted_formula φ ∅
  have h0 (F : Type) (v : ℕ → F) : Assign.on ∅ v = Assign.empty := by funext; simp [Assign.on, Assign.empty]
  simp only [h0] at h
  rw [← h ℕ J id, ← h E I fun n => (e.symm n).1, hJ]
  exact ((S.subtype.comp (e.inducedStructureEquiv (L := σ.oneSorted)).symm.toElementaryEmbedding).map_formula χ id).symm

end Cascade.Language
