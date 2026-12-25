import CascadeMemory.Language.DisjointUnion.PositiveExistential
import CascadeMemory.Language.Horn.ReducedProducts

/-!
# The coproduct of interpretations with names

`coproduct I` is the disjoint sum of the interpretations `I k` in which the elements that one name denotes in several
summands are identified.  Homomorphisms out of it are families of homomorphisms out of the summands
(`existsUnique_hom_coproduct`).  The coproduct of a family `Γ`, with any partial names and no assumption of
visibility, decides "somewhere" for every positive existential sentence iff `Γ` is nonempty and positive existentially
directed (`coproduct_decides_iff`).  A path through a named element can hold in the coproduct and in no member
(`path_through_name`).
-/

set_option autoImplicit false

namespace Cascade.Language.DisjointUnion

open Filter

variable {σ : Signature} {E E' κ : Type}

/-- Two elements of the disjoint sum that some name denotes, each in its own summand. -/
def SameName (I : κ → Interp σ E) (p q : κ × E) : Prop :=
  ∃ c, (I p.1).const c = some p.2 ∧ (I q.1).const c = some q.2

open Classical in
/-- **The coproduct** of interpretations: the disjoint sum of the carriers with the denotations of each name
identified; domains, extents and denotations are the unions of the images.  An element that a name fuses may lie in the
domains of several summands. -/
noncomputable def coproduct (I : κ → Interp σ E) : Interp σ (Quot (SameName I)) where
  dom s := {q | ∃ k, ∃ e ∈ (I k).dom s, q = Quot.mk _ (k, e)}
  const c := if h : ∃ p : κ × E, (I p.1).const c = some p.2 then some (Quot.mk _ h.choose) else none
  holds r qs := ∃ k es, qs = es.map (fun e => Quot.mk _ (k, e)) ∧ (I k).holds r es

variable {I : κ → Interp σ E}

theorem coproduct_const {c : ℕ} {k : κ} {e : E} (h : (I k).const c = some e) :
    (coproduct I).const c = some (Quot.mk _ (k, e)) := by
  have h' : ∃ p : κ × E, (I p.1).const c = some p.2 := ⟨(k, e), h⟩
  simp only [coproduct, dif_pos h', Option.some.injEq]
  exact Quot.sound ⟨c, h'.choose_spec, h⟩

/-- The map of a summand into the coproduct. -/
noncomputable def coproductIncl (I : κ → Interp σ E) (k : κ) : Hom (I k) (coproduct I) where
  toFun e := Quot.mk _ (k, e)
  dom _ e h := ⟨k, e, h, rfl⟩
  const _ _ h := coproduct_const h
  holds _ es h := ⟨k, es, rfl, h⟩

theorem existsUnique_hom_coproduct {J : Interp σ E'} (f : ∀ k, Hom (I k) J) :
    ∃! h : Hom (coproduct I) J, ∀ k, h.comp (coproductIncl I k) = f k := by
  let g : Quot (SameName I) → E' := Quot.lift (fun p => (f p.1).toFun p.2) fun p q ⟨c, hp, hq⟩ =>
    Option.some.inj (((f p.1).const c _ hp).symm.trans ((f q.1).const c _ hq))
  refine ⟨⟨g, ?_, fun c q h => ?_, ?_⟩, fun k => rfl, fun h hh => ?_⟩
  · rintro s _ ⟨k, e, he, rfl⟩
    exact (f k).dom s e he
  · by_cases h' : ∃ p : κ × E, (I p.1).const c = some p.2
    · obtain ⟨p, hp⟩ := h'
      obtain rfl := Option.some.inj ((coproduct_const hp).symm.trans h)
      exact (f p.1).const c _ hp
    · simp [coproduct, h'] at h
  · rintro r _ ⟨k, es, rfl, h⟩
    simpa [g, Function.comp_def] using (f k).holds r es h
  · obtain ⟨g', _, _, _⟩ := h
    obtain rfl : g' = g := funext (Quot.ind fun p => congrFun (congrArg Hom.toFun (hh p.1)) p.2)
    rfl

/-! ## Finitely many facts of a member as one sentence -/

/-- A fact about elements of an interpretation: membership in a domain, a denotation, or a tuple. -/
inductive ElementFact (σ : Signature) (E : Type)
  | dom (s : σ.sort) (e : E)
  | const (c : ℕ) (e : E)
  | holds (r : σ.rel) (es : List E)

/-- The fact holds in `J` of the images of its elements. -/
def ElementFact.In (J : Interp σ E') (f : E → E') : ElementFact σ E → Prop
  | .dom s e => f e ∈ J.dom s
  | .const c e => J.const c = some (f e)
  | .holds r es => J.holds r (es.map f)

theorem exists_posEx_of_facts [Nonempty E] {I : Interp σ E} (L : List (ElementFact σ E))
    (hL : ∀ a ∈ L, a.In I.visiblePart id) :
    ∃ φ : Formula σ, φ.PosEx ∧ sat I Assign.empty φ ∧
      ∀ J : Interp σ E, ∃ f : E → E, sat J Assign.empty φ → ∀ a ∈ L, a.In J f := by
  classical
  let el : ElementFact σ E → List E | .dom _ e | .const _ e => [e] | .holds _ es => es
  let S := L.flatMap el
  have hS {a e} (ha : a ∈ L) (he : e ∈ el a) : e ∈ S := List.mem_flatMap.2 ⟨a, ha, he⟩
  have hR e (he : e ∈ S) : I.Reachable e := by
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
    have := hL a ha
    cases a with
    | dom s => obtain rfl := List.mem_singleton.1 he; exact .inl ⟨s, this⟩
    | const c => obtain rfl := List.mem_singleton.1 he; exact .inr ⟨c, this⟩
    | holds r es => exact this.2 e (by simpa using he)
  let t (e : E) : Term := if h : ∃ c, I.const c = some e then .const h.choose else .var (S.idxOf e)
  let Q : List (ℕ × σ.sort) := S.filterMap fun e => if h : ∃ s, e ∈ I.dom s then some (S.idxOf e, h.choose) else none
  let q : ElementFact σ E → Formula σ
    | .dom s e => .ex (S.idxOf e + 1) s (.eq (.var (S.idxOf e + 1)) (t e))
    | .const c e => .eq (.const c) (t e)
    | .holds r es => .rel r (es.map t)
  have ht (J : Interp σ E) (ρ : Assign E) (e v : E) :
      (t e).eval J (Function.update ρ (S.idxOf e + 1) (some v)) = (t e).eval J ρ := by
    simp only [t]; split_ifs <;> simp [Term.eval]
  refine ⟨Formula.exs Q (Formula.conj (L.map q)), exs_posEx (conj_posEx _ ?_) Q, ?_, fun J => ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    cases a <;> trivial
  · have hg e (he : e ∈ S) : S.getD (S.idxOf e) (Classical.arbitrary E) = e := by
      simp [List.getD, List.getElem?_idxOf he]
    refine sat_exs_of (fun n => S.getD n (Classical.arbitrary E)) Q _ (fun p hp => ?_) ?_
    · obtain ⟨e, he, h⟩ := List.mem_filterMap.1 hp
      split_ifs at h with hs
      cases h
      simpa only [hg e he] using hs.choose_spec
    · set ρ : Assign E := fun x => if x ∈ Q.map Prod.fst then some (S.getD x (Classical.arbitrary E))
          else Assign.empty x
      have he e (he : e ∈ S) : (t e).eval I ρ = some e := by
        by_cases h : ∃ c, I.const c = some e
        · simp only [t, dif_pos h]; exact h.choose_spec
        · have hs := (hR e he).resolve_right h
          have : S.idxOf e ∈ Q.map Prod.fst :=
            List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨e, he, dif_pos hs⟩, rfl⟩
          simp only [t, dif_neg h, Term.eval, ρ, if_pos this, hg e he]
      simp only [sat_conj, List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      have h := hL a ha
      cases a with
      | dom s e => exact ⟨e, h, e, by simp [Term.eval], (ht ..).trans (he e (hS ha (by simp [el])))⟩
      | const c e => exact ⟨e, h, he e (hS ha (by simp [el]))⟩
      | holds r es =>
        refine ⟨es, evalList_eq_some_iff.2 ?_, by simpa [ElementFact.In] using h.1⟩
        rw [List.forall₂_map_left_iff, List.forall₂_same]
        exact fun e h => he e (hS ha h)
  · by_cases hJ : sat J Assign.empty (Formula.exs Q (Formula.conj (L.map q)))
    swap
    · exact ⟨id, fun h => (hJ h).elim⟩
    obtain ⟨ρ, hρ⟩ := exists_of_sat_exs Q _ hJ
    rw [sat_conj] at hρ
    refine ⟨fun e => ((t e).eval J ρ).getD (Classical.arbitrary E), fun _ a ha => ?_⟩
    have h := hρ _ (List.mem_map_of_mem ha)
    cases a with
    | dom s e =>
      obtain ⟨v, hv, w, h1, h2⟩ := h
      simp only [Term.eval, Function.update_self, Option.some.injEq] at h1
      rw [ht] at h2
      simpa [ElementFact.In, h2, ← h1] using hv
    | const c e =>
      obtain ⟨v, h1, h2⟩ := h
      simp only [ElementFact.In, h2]; exact h1
    | holds r es =>
      obtain ⟨vs, h1, h2⟩ := h
      rw [evalList_eq_some_iff, List.forall₂_map_left_iff] at h1
      obtain rfl : es.map (fun e => ((t e).eval J ρ).getD (Classical.arbitrary E)) = vs := by
        clear h2 ha
        induction h1 with
        | nil => rfl
        | cons h _ ih => rw [List.map_cons, h, ih]; rfl
      exact h2

/-! ## Deciding possibility -/

variable {Γ : Set (Interp σ E)}

theorem exists_ultraproduct_of_directed [Nonempty E] (hne : Γ.Nonempty) (hD : DisjointUnion.Directed Γ) :
    ∃ (ι : Type) (U : Ultrafilter ι) (M : ι → Γ),
      ∀ k : Γ, Nonempty (Hom k.1.visiblePart (Interp.reducedProduct U fun i => (M i).1)) := by
  classical
  let F := {a : Γ × ElementFact σ E // a.2.In a.1.1.visiblePart id}
  have key (L : Finset F) : ∃ (M : Γ) (f : Γ → E → E), ∀ a ∈ L, a.1.2.In M.1 (f a.1.1) := by
    choose φ hφ hs f hf using fun k : Γ => exists_posEx_of_facts (I := k.1)
      ((L.toList.filter (·.1.1 = k)).map (·.1.2)) (by
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        rintro _ ⟨a, ⟨-, rfl⟩, rfl⟩; exact a.2)
    obtain ⟨M, hM, h⟩ := joint hne hD (L.toList.map fun a => (a.1.1, φ a.1.1)) (by
      simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; exact ⟨hφ _, hs _⟩)
    exact ⟨⟨M, hM⟩, fun k => f k M, fun a ha => hf _ M (h _ (List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩)) _
      (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨Finset.mem_toList.2 ha, by simp⟩, rfl⟩)⟩
  choose M f hf using key
  refine ⟨Finset F, .of atTop, M, fun k => ?_⟩
  have hU (a : ElementFact σ E) (ha : a.In k.1.visiblePart id) :
      ∀ᶠ L in ((Ultrafilter.of atTop : Ultrafilter (Finset F)) : Filter (Finset F)), a.In (M L).1 (f L k) :=
    Ultrafilter.of_le _ ((eventually_ge_atTop {⟨(k, a), ha⟩}).mono fun L hL =>
      hf L _ (hL (Finset.mem_singleton_self _)))
  have ho := fun e => germ_out_ofFun
    (F := ((Ultrafilter.of atTop : Ultrafilter (Finset F)) : Filter (Finset F))) fun L => f L k e
  refine ⟨⟨fun e => Germ.ofFun fun L => f L k e, fun s e h => ?_, fun c e h => ?_, fun r es h => ?_⟩⟩
  · filter_upwards [hU (.dom s e) h, ho e] with L h h'
    rwa [h']
  · refine (Term.eval_reducedProduct (ρ := Assign.empty) (t := .const c)).2 ?_
    filter_upwards [hU (.const c e) h, ho e] with L h h'
    rwa [h']
  · filter_upwards [hU (.holds r es) (by simpa [ElementFact.In] using h),
      (eventually_all_finset es.toFinset).2 fun e _ => ho e] with L h h'
    rw [List.map_map]
    exact (congrArg _ (List.map_congr_left fun e he => h' e (List.mem_toFinset.2 he))).mpr h

theorem reachable_of_coproduct {k : κ} {e : E} (h : (coproduct I).Reachable (Quot.mk _ (k, e))) :
    (I k).Reachable e := by
  let R : Quot (SameName I) → Prop := Quot.lift (fun p => (I p.1).Reachable p.2) fun p q ⟨c, hp, hq⟩ =>
    propext (iff_of_true (.inr ⟨c, hp⟩) (.inr ⟨c, hq⟩))
  have key {q} : (coproduct I).Reachable q → R q := by
    rintro (⟨s, k, e, he, rfl⟩ | ⟨c, hc⟩)
    · exact .inl ⟨s, he⟩
    · by_cases h' : ∃ p : κ × E, (I p.1).const c = some p.2
      · obtain ⟨p, hp⟩ := h'
        obtain rfl := Option.some.inj ((coproduct_const hp).symm.trans hc)
        exact .inr ⟨c, hp⟩
      · simp [coproduct, h'] at hc
  exact key h

theorem exists_of_coproduct (hne : Γ.Nonempty) (hD : DisjointUnion.Directed Γ) {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat (coproduct fun k : Γ => k.1) Assign.empty φ) : ∃ I ∈ Γ, sat I Assign.empty φ := by
  rcases isEmpty_or_nonempty E with hE | hE
  · have he : IsEmpty (Quot (SameName fun k : Γ => k.1)) := ⟨Quot.ind fun p => hE.elim p.2⟩
    refine exists_of_union hne hD hφ
      (Hom.sentence_of_posEx ⟨he.elim, fun _ e => he.elim e, fun _ e => he.elim e, ?_⟩ hφ hs)
    rintro r _ ⟨k, es, rfl, h⟩
    cases es with
    | nil => exact ⟨k, [], rfl, h⟩
    | cons e => exact hE.elim e
  · obtain ⟨ι, U, M, f⟩ := exists_ultraproduct_of_directed hne hD
    obtain ⟨g, -⟩ := (existsUnique_hom_coproduct fun k => (f k).some).exists
    let i : Hom (coproduct fun k : Γ => k.1).visiblePart (coproduct fun k : Γ => k.1.visiblePart) :=
      ⟨_root_.id, fun _ _ h => h, fun _ _ h => h, by
        rintro r _ ⟨⟨k, es, rfl, h⟩, hv⟩
        exact ⟨k, es, List.map_id _, h, fun e he => reachable_of_coproduct (hv _ (List.mem_map_of_mem he))⟩⟩
    have h := (g.comp i).sentence_of_posEx hφ ((Interp.sentence_visiblePart_iff _ φ).2 hs)
    rw [sat_reducedProduct_iff φ _ (.inr fun p => (em _).imp_right Ultrafilter.eventually_not.2)] at h
    obtain ⟨i, hi⟩ := h.exists
    exact ⟨_, (M i).2, by simpa using hi⟩

theorem coproduct_decides_iff :
    (∀ φ : Formula σ, φ.PosEx →
      ((∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat (coproduct fun k : Γ => k.1) Assign.empty φ)) ↔
      Γ.Nonempty ∧ DisjointUnion.Directed Γ := by
  refine ⟨fun h => ⟨?_, fun φ ψ hφ hψ h1 h2 => (h (.and φ ψ) ⟨hφ, hψ⟩).2 ⟨(h φ hφ).1 h1, (h ψ hψ).1 h2⟩⟩,
    fun ⟨hne, hD⟩ φ hφ => ⟨fun ⟨I, hI, hs⟩ => ?_, exists_of_coproduct hne hD hφ⟩⟩
  · obtain ⟨I, hI, -⟩ := (h .tt trivial).2 trivial
    exact ⟨I, hI⟩
  · exact (coproductIncl (fun k : Γ => k.1) ⟨I, hI⟩).sentence_of_posEx hφ hs

theorem nonempty_iso_union (h : ∀ I ∈ Γ, ∀ c, I.const c = none) :
    Nonempty (Iso (union Γ) (coproduct fun k : Γ => k.1)) := by
  have hs : ∀ p q : Γ × E, ¬ SameName (fun k : Γ => k.1) p q := fun p q ⟨c, hp, _⟩ => by simp [h p.1.1 p.1.2 c] at hp
  have hinj : Function.Injective (Quot.mk (SameName fun k : Γ => k.1)) := fun p q e => by
    have := Quot.eqvGen_exact e
    induction this with
    | rel _ _ h => exact (hs _ _ h).elim
    | refl => rfl
    | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
    | trans _ _ _ _ _ ih ih' => exact (ih (Quot.eqvGen_sound ‹_›)).trans (ih' (Quot.eqvGen_sound ‹_›))
  refine ⟨⟨Equiv.ofBijective _ ⟨hinj, Quot.mk_surjective⟩, fun s p => ?_, fun c => ?_, fun r ps => ?_⟩⟩
  · constructor
    · rintro ⟨k, e, he, hq⟩
      obtain rfl := hinj hq
      exact he
    · exact fun hp => ⟨p.1, p.2, hp, rfl⟩
  · have : ¬ ∃ p : Γ × E, p.1.1.const c = some p.2 := fun ⟨p, hp⟩ => by simp [h p.1.1 p.1.2 c] at hp
    simp [coproduct, union, this]
  · constructor
    · rintro ⟨k, es, he, hr⟩
      exact ⟨k, es, List.map_injective_iff.2 hinj (he.trans (List.map_map (f := Prod.mk k)).symm), hr⟩
    · rintro ⟨k, es, rfl, hr⟩
      exact ⟨k, es, List.map_map, hr⟩

/-! ## A path through a name -/

/-- One arrow between two elements, and the name `0` for one of them. -/
def arrowAt (a b c : Fin 3) : Interp ⟨Unit, Unit, fun _ => [(), ()]⟩ (Fin 3) :=
  ⟨fun _ => Set.univ, fun n => if n = 0 then some c else none, fun _ es => es = [a, b]⟩

theorem path_through_name :
    let φ : Formula ⟨Unit, Unit, fun _ => [(), ()]⟩ :=
      .ex 0 () (.ex 1 () (.and (.rel () [.var 0, .const 0]) (.rel () [.const 0, .var 1])))
    let Γ : Set (Interp _ (Fin 3)) := {arrowAt 0 1 1, arrowAt 1 2 1}
    sat (coproduct fun k : Γ => k.1) Assign.empty φ ∧ ¬ ∃ I ∈ Γ, sat I Assign.empty φ := by
  intro φ Γ
  constructor
  · let f := coproductIncl fun k : Γ => k.1
    let A : Γ := ⟨_, .inl rfl⟩
    let B : Γ := ⟨_, .inr rfl⟩
    have hA := coproduct_const (I := fun k : Γ => k.1) (k := A) (c := 0) (e := 1) rfl
    have hB := coproduct_const (I := fun k : Γ => k.1) (k := B) (c := 0) (e := 1) rfl
    refine ⟨(f A).toFun 0, (f A).dom () 0 trivial, (f B).toFun 2, (f B).dom () 2 trivial,
      ⟨_, ?_, (f A).holds () [0, 1] rfl⟩, ⟨_, ?_, (f B).holds () [1, 2] rfl⟩⟩
    · simp [Term.evalList, Term.eval, hA]; rfl
    · simp [Term.evalList, Term.eval, hB]; rfl
  · rintro ⟨I, rfl | rfl, h⟩ <;> simp [φ, sat, Term.evalList, Term.eval, arrowAt] at h

end Cascade.Language.DisjointUnion
