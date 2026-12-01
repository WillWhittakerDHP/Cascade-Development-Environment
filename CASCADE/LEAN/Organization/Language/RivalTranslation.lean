import Organization.Rival
import Organization.Language.Connections

/-!
# Organization.Language.RivalTranslation — the integrated family and its rival in one signature

The integrated landing family (`Organization.Integrated`, premise sets `Organization.Rival.ΓT`) and
the rival presentation (`Organization.Rival.τ`) are read as families of interpretations of the
completion signature of Book I (`Cascade.Language.Completions.compSig`): a situation `s` by its
translation `J s` (one connection from `q`'s leaf to the leaf of the landing), a completion by
itself.

## Certain answers agree on positive existential questions

* `cover`: for every premise set `T` and every completion `G` of `τ T` there is a situation of
  `ΓT T` whose translation maps **homomorphically** into `G` (`homInto`): the known connection of `G`
  from `q` lands at a holder the translation licenses, and a situation landing there exists in the
  premise set.
* `certain_posEx_iff`: hence a positive existential sentence holds in the translation of every
  situation iff it holds in every completion.  This is the homomorphism-preservation argument of
  Book I §11 applied to a covering set of interpretations.

## Where agreement stops

* **Possible answers.**  `possible_not_agree`: with the cross law deleted, a completion satisfies the
  positive existential sentence "`q`'s connection reaches `p₂` and the open interior"
  (`twoLandings`), and no translated situation does.  The translated family is a covering set, not
  the whole family: possibility can differ, certainty cannot.
* **A negative occurrence of the connection symbol.**  `atMostOne_separates`: under all premises
  "every leaf has at most one outgoing connection" holds in every translated situation and fails in
  a completion (a licensed loop at `q`'s leaf added).

## One signature with attributes

`attrSig` extends the completion signature by unary attribute symbols.  The integrated family reads
its perspectives as attributes (`attrOf`: supply incidence and the assembly classes, at the portion of
each leaf), giving `integratedFam`; the rival family is every completion with any attribute
interpretation (`rivalFam`).  Attributes are invisible to the shared vocabulary (`sat_lift`), so:

* `shared_certain_iff`: positive existential sentences of the shared vocabulary have the same certain
  answers over the two families;
* `shared_separates`: the at-most-one sentence separates them;
* `attribute_not_shared`: a positive existential sentence that reads an attribute — "`q`'s connection
  lands on a leaf in `S`" (`landsInS`) — is certain over the integrated family and not over the rival
  family, whose attributes are unconstrained.  Agreement is a statement about the shared vocabulary.
-/

namespace Organization.Language.RivalTranslation
open Cascade.Language Cascade.Language.Completions Form Organization.Rival Organization.Integrated

/-- The owner of the landing's leaf in the translated structure. -/
theorem Gl_owner_leaf (n : ℕ) : (Gl (leafOf n) (refOf n)).owner (leafOf n) = some (refOf n) := by
  rcases leaf_ref n with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; simp [Gl]
  · rw [ha, hb]; simp [Gl]
  · rw [hb]
    have h1 : leafOf n ≠ 1 := by omega
    have h10 : leafOf n ≠ 10 := by omega
    have h11 : leafOf n ≠ 11 := by omega
    simp [Gl, h1, h10, h11]

theorem leafOf_ne_one (n : ℕ) : leafOf n ≠ 1 := by
  unfold leafOf; split_ifs <;> omega

/-- The map of leaves: the landing leaf to `ft`, `q`'s leaf to `fq`, `p₁`'s and `p₂`'s leaves to
`f3`, `f4`. -/
def leafMap (n fq f3 f4 ft : ℕ) (x : ℕ) : ℕ :=
  if x = leafOf n then ft else if x = 1 then fq else if x = 10 then f3 else if x = 11 then f4 else x

/-- **A translated situation maps homomorphically into every completion that realizes its landing's
owner by a connection from `q`.** -/
def homInto (P : Pres) (G : Comp) (n : ℕ) {fq f3 f4 ft : ℕ}
    (hq : fq ∈ G.leaves) (h3 : f3 ∈ G.leaves) (h4 : f4 ∈ G.leaves) (ht : ft ∈ G.leaves)
    (oq : G.owner fq = some 1) (o3 : G.owner f3 = some 3) (o4 : G.owner f4 = some 4)
    (ot : G.owner ft = some (refOf n)) (he : (fq, ft) ∈ G.E) :
    Hom (compInterp P (Gl (leafOf n) (refOf n))) (compInterp P G) where
  toFun := leafMap n fq f3 f4 ft
  dom _ e he' := by
    have he'' : e ∈ [1, 10, 11, leafOf n] := he'
    show leafMap n fq f3 f4 ft e ∈ G.leaves
    unfold leafMap
    split_ifs with h1 h2 h3' h4'
    · exact ht
    · exact hq
    · exact h3
    · exact h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
      rcases he'' with rfl | rfl | rfl | rfl <;> simp_all
  const _ _ h := by cases h
  holds r es h := by
    have key : ∀ a ∈ [1, 10, 11, leafOf n],
        G.owner (leafMap n fq f3 f4 ft a) = (Gl (leafOf n) (refOf n)).owner a := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      unfold leafMap
      by_cases hl : a = leafOf n
      · simp only [hl, ↓reduceIte, ot, Gl_owner_leaf]
      · simp only [hl, ↓reduceIte]
        rcases ha with rfl | rfl | rfl | rfl
        · simp [Gl, oq]
        · simp [Gl, o3]
        · simp [Gl, o4]
        · exact absurd rfl hl
    match r, es, h with
    | .edge, [a, b], h =>
      have hab : (a, b) ∈ [(1, leafOf n)] := h
      simp only [List.mem_singleton, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      show (leafMap n fq f3 f4 ft 1, leafMap n fq f3 f4 ft (leafOf n)) ∈ G.E
      unfold leafMap
      simp only [Ne.symm (leafOf_ne_one n), ↓reduceIte]
      exact he
    | .den x, [a], h =>
      obtain ⟨ha, o, ho, hx⟩ := h
      refine ⟨?_, o, ?_, hx⟩
      · show leafMap n fq f3 f4 ft a ∈ G.leaves
        have ha' : a ∈ [1, 10, 11, leafOf n] := ha
        unfold leafMap
        split_ifs
        · exact ht
        · exact hq
        · exact h3
        · exact h4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl | rfl | rfl <;> simp_all
      · rw [key a ha]; exact ho


/-- Structural facts of every variant of the rival presentation, by computation. -/
theorem variant_facts (b13 b15 : Bool) :
    (∀ o ∈ (PBv b13 b15).refs, 1 ∈ (PBv b13 b15).ups o → o = 1) ∧
    (∀ o ∈ (PBv b13 b15).refs, (PBv b13 b15).isHolder o = true → 2 ∈ (PBv b13 b15).ups o →
      o = 3 ∨ o = 4 ∨ o = 5) ∧
    (∀ o ∈ (PBv b13 b15).refs, (PBv b13 b15).isHolder o = true → 3 ∈ (PBv b13 b15).ups o → o = 3) ∧
    (∀ o ∈ (PBv b13 b15).refs, (PBv b13 b15).isHolder o = true → 4 ∈ (PBv b13 b15).ups o → o = 4) ∧
    (1, 2) ∈ (PBv b13 b15).known ∧ 3 ∈ (PBv b13 b15).refs ∧ 3 ∉ (PBv b13 b15).unsettled ∧
    4 ∈ (PBv b13 b15).refs ∧ 4 ∉ (PBv b13 b15).unsettled := by
  cases b13 <;> cases b15 <;> decide

/-- A leaf of the declared referent `x` (a holder with no declared part above itself but `x`). -/
theorem leaf_of_pres {b13 b15 : Bool} {G : Comp} (hG : (PBv b13 b15).Completes G) {x : ℕ}
    (hx : x ∈ (PBv b13 b15).refs) (hu : x ∉ (PBv b13 b15).unsettled)
    (huniq : ∀ o ∈ (PBv b13 b15).refs, (PBv b13 b15).isHolder o = true → x ∈ (PBv b13 b15).ups o → o = x) :
    ∃ a ∈ G.leaves, G.owner a = some x := by
  obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x hx hu
  have hH := (hG.own a ha o ho).1
  have := huniq o ((PBv b13 b15).mem_refs_of_isHolder hH) hH hxo
  subst this; exact ⟨a, ha, ho⟩

/-- **Every completion of a translated presentation receives a translated situation**: for every
premise set and every completion `G` of the translated presentation there is a situation of the
integrated family whose translation maps homomorphically into `G`. -/
theorem cover (T : Prem) {G : Comp} (hG : (τ T).Completes G) :
    ∃ s ∈ ΓT T, Nonempty (Hom (compInterp (τ T) (J s)) (compInterp (τ T) G)) := by
  obtain ⟨f1, f3, f4, f5, hkn, r3, u3, r4, u4⟩ := variant_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
  obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩⟩ := hG.kn _ hkn
  have hl := hG.edges f hf
  have hoH := (hG.own f.1 hl.1 o ho).1
  have ho'H := (hG.own f.2 hl.2 o' ho').1
  have hq : o = 1 := f1 o ((τ T).mem_refs_of_isHolder hoH) h1
  subst hq
  obtain ⟨a3, ha3, oa3⟩ := leaf_of_pres hG r3 u3 f4
  obtain ⟨a4, ha4, oa4⟩ := leaf_of_pres hG r4 u4 f5
  have hlic := hG.lic f hf
  rw [ho, ho'] at hlic
  change (PBv (T.outEv && T.persp) (T.outEv && T.interior && T.cross)).lic _ _ = true at hlic
  have facts := PBv_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
  have hf' : (f.1, f.2) ∈ G.E := hf
  have mkHom : ∀ s ∈ ΓT T, refOf s.land = o' →
      ∃ s ∈ ΓT T, Nonempty (Hom (compInterp (τ T) (J s)) (compInterp (τ T) G)) := by
    intro s hs hr
    exact ⟨s, hs, ⟨homInto (τ T) G s.land hl.1 ha3 ha4 hl.2 ho oa3 oa4 (by rw [hr]; exact ho') hf'⟩⟩
  rcases f3 o' ((τ T).mem_refs_of_isHolder ho'H) ho'H h2 with rfl | rfl | rfl
  · -- the landing on `p₁`, licensed only without `OutEv ∧ Persp`
    have hl3 : T.outEv = false ∨ T.persp = false := by
      have := facts.2.2.2.2.2.2.2.2.2.1; rw [this] at hlic; simpa using hlic
    cases hoe : T.outEv
    · exact mkHom (mk 0 0 false (sOf [1, 3]) stdCls)
        ⟨by decide, rfl, fun h => absurd h (by simp [hoe]), fun _ => rfl, fun _ => interior_std,
          fun _ => cross_std _ (by decide) (by decide)⟩ rfl
    · have hpe : T.persp = false := hl3.resolve_left (by simp [hoe])
      exact mkHom (mk 0 0 true (sOf [0, 1, 3]) stdCls)
        ⟨by decide, rfl, fun _ => rfl, fun h => absurd h (by simp [hpe]), fun _ => interior_std,
          fun _ => cross_std _ (by decide) (by decide)⟩ rfl
  · exact mkHom Integrated.base (base_mem_ΓT T) rfl
  · -- the landing on the open interior, licensed only without `OutEv ∧ Interior ∧ CrossLaw`
    have hl5 : (T.outEv = false ∨ T.interior = false) ∨ T.cross = false := by
      have := facts.2.2.2.2.2.2.2.2.2.2; rw [this] at hlic; simpa using hlic
    cases hoe : T.outEv
    · exact mkHom (mk 2 2 false (sOf [1, 3]) stdCls)
        ⟨by decide, rfl, fun h => absurd h (by simp [hoe]), fun _ => rfl, fun _ => interior_std,
          fun _ => cross_std _ (by decide) (by decide)⟩ rfl
    · cases hie : T.interior
      · exact mkHom (mk 2 2 true (sOf [1, 2, 3]) (bodyAt 2))
          ⟨by decide, rfl, fun _ => rfl, fun _ => rfl, fun h => absurd h (by simp [hie]),
            fun _ => cross_bodyAt 2 (by decide) _ (by decide) (by decide)⟩ rfl
      · have hce : T.cross = false := hl5.resolve_left (by simp [hoe, hie])
        exact mkHom (mk 2 2 true (sOf [1, 2, 3]) stdCls)
          ⟨by decide, rfl, fun _ => rfl, fun _ => rfl, fun _ => interior_std,
            fun h => absurd h (by simp [hce])⟩ rfl

/-- **Agreement on positive existential questions, certain answers**: for every premise set, a
positive existential sentence of the completion signature holds in the translation of every
situation of the integrated family iff it holds in every completion of the translated
presentation. -/
theorem certain_posEx_iff (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    (∀ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ) ↔
      ∀ G, (τ T).Completes G → sat (compInterp (τ T) G) Assign.empty φ := by
  constructor
  · intro h G hG
    obtain ⟨s, hs, ⟨hom⟩⟩ := cover T hG
    exact hom.sentence_of_posEx hφ (h s hs)
  · intro h s hs
    exact h _ (J_completes T hs)


/-! ### Where agreement stops -/

/-- "`q`'s connection reaches `p₂`, and it reaches the open interior": positive existential. -/
def twoLandings : Formula compSig := .and (routeFml [1] [4] 1) (routeFml [1] [5] 1)

theorem twoLandings_posEx : twoLandings.PosEx := ⟨routeFml_posEx _ _ _, routeFml_posEx _ _ _⟩

/-- **Possible answers do not agree**: with the cross law deleted, some completion of the translated
presentation satisfies the positive existential sentence `twoLandings`, and no translated situation
does.  Agreement on positive existential sentences is agreement of certain answers only. -/
theorem possible_not_agree :
    (∃ G, (τ ⟨true, true, true, false⟩).Completes G ∧
        sat (compInterp (τ ⟨true, true, true, false⟩) G) Assign.empty twoLandings) ∧
      ∀ s ∈ ΓT ⟨true, true, true, false⟩,
        ¬ sat (compInterp (τ ⟨true, true, true, false⟩) (J s)) Assign.empty twoLandings := by
  constructor
  · obtain ⟨G, hG, h4, h5⟩ := multiple_landings
    exact ⟨G, hG, (ans_iff_sat hG _ _ _).1 h4, (ans_iff_sat hG _ _ _).1 h5⟩
  · intro s hs ⟨h4, h5⟩
    have hJ := J_completes _ hs
    exact J_not_complete s hs ⟨(ans_iff_sat hJ _ _ _).2 h4, (ans_iff_sat hJ _ _ _).2 h5⟩

/-- The at-most-one sentence, read off the connections. -/
theorem sat_atMostOneOut_iff (P : Pres) (G : Comp) :
    sat (compInterp P G) Assign.empty atMostOneOut ↔
      ∀ a ∈ G.leaves, ∀ b ∈ G.leaves, ∀ c ∈ G.leaves, (a, b) ∈ G.E → (a, c) ∈ G.E → b = c := by
  simp only [atMostOneOut, sat, Term.evalList, Term.eval, Function.update, compInterp]
  constructor
  · intro h a ha b hb c hc hab hac
    have := h a ha b hb c hc
    rcases this with h1 | h1 | h1
    · exact absurd ⟨[a, b], by simp, hab⟩ h1
    · exact absurd ⟨[a, c], by simp, hac⟩ h1
    · obtain ⟨e, h1, h2⟩ := h1
      simp at h1 h2; omega
  · intro h a ha b hb c hc
    by_cases hab : (a, b) ∈ G.E
    · by_cases hac : (a, c) ∈ G.E
      · right; right
        exact ⟨c, by simp [h a ha b hb c hc hab hac], by simp⟩
      · right; left
        rintro ⟨es, hes, h'⟩
        simp at hes; subst hes; exact hac h'
    · left
      rintro ⟨es, hes, h'⟩
      simp at hes; subst hes; exact hab h'

/-- Every translated situation has one connection, so it satisfies the at-most-one sentence. -/
theorem J_atMostOne (P : Pres) (s : Sit) : sat (compInterp P (J s)) Assign.empty atMostOneOut := by
  rw [sat_atMostOneOut_iff]
  intro a _ b _ c _ hab hac
  have hab' : (a, b) ∈ [(1, leafOf s.land)] := hab
  have hac' : (a, c) ∈ [(1, leafOf s.land)] := hac
  simp only [List.mem_singleton, Prod.mk.injEq] at hab' hac'
  rw [hab'.2, hac'.2]

/-- **A separating question with a negative occurrence of the connection symbol**: under all
premises the at-most-one sentence holds in the translation of every situation, while a completion
of the translated presentation (the translation of `base` with a licensed loop at `q`'s leaf) fails
it.  The question is certain over one family and not over the other. -/
theorem atMostOne_separates :
    (∀ s ∈ ΓT full, sat (compInterp (τ full) (J s)) Assign.empty atMostOneOut) ∧
      ∃ G, (τ full).Completes G ∧ ¬ sat (compInterp (τ full) G) Assign.empty atMostOneOut := by
  refine ⟨fun s _ => J_atMostOne _ s, ?_⟩
  have hJ := J_completes full (base_mem_ΓT full)
  have hG := completes_addEdge hJ (e := (1, 1)) (by simp [J, Gl]) (by simp [J, Gl]) (by decide)
  refine ⟨_, hG, fun h => ?_⟩
  rw [sat_atMostOneOut_iff] at h
  have := h 1 (by simp [J, Gl]) 1 (by simp [J, Gl]) (leafOf Integrated.base.land) (by simp [J, Gl])
    (List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_self))
  exact absurd this (by decide)


/-! ### One signature for both: attribute symbols -/

/-- The symbols of the completion signature together with unary **attribute** symbols on leaves. -/
inductive ARel where
  | base (r : CRel)
  | attr (k : ℕ)

def ARel.arity : ARel → List CSort
  | .base r => r.arity
  | .attr _ => [.leaf]

/-- **The attribute signature**: the completion signature extended by unary attribute symbols. -/
abbrev attrSig : Signature := ⟨CSort, ARel, ARel.arity⟩

/-- What the attribute signature's symbols hold of, for an attribute interpretation `α`. -/
def attrHolds (P : Pres) (G : Comp) (α : ℕ → ℕ → Prop) : ARel → List ℕ → Prop
  | .base r, es => compHolds P G r es
  | .attr k, [a] => a ∈ G.leaves ∧ α k a
  | .attr _, _ => False

/-- A complete structure with attributes, as an interpretation of the attribute signature. -/
def attrInterp (P : Pres) (G : Comp) (α : ℕ → ℕ → Prop) : Interp attrSig ℕ where
  dom _ := {a | a ∈ G.leaves}
  const _ := none
  holds := attrHolds P G α

/-- A formula of the completion signature read in the attribute signature. -/
def lift : Formula compSig → Formula attrSig
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (lift φ)
  | .and φ ψ => .and (lift φ) (lift ψ)
  | .or φ ψ => .or (lift φ) (lift ψ)
  | .rel r ts => .rel (ARel.base r) ts
  | .eq t u => .eq t u
  | .ex x s φ => .ex x s (lift φ)
  | .all x s φ => .all x s (lift φ)

theorem lift_posEx : ∀ (φ : Formula compSig), φ.PosEx → (lift φ).PosEx
  | .tt, _ | .ff, _ | .rel _ _, _ | .eq _ _, _ => trivial
  | .and φ ψ, h => ⟨lift_posEx φ h.1, lift_posEx ψ h.2⟩
  | .or φ ψ, h => ⟨lift_posEx φ h.1, lift_posEx ψ h.2⟩
  | .ex _ _ φ, h => lift_posEx φ h
  | .not _, h | .all _ _ _, h => h.elim

theorem evalList_attr (P : Pres) (G : Comp) (α : ℕ → ℕ → Prop) (ρ : Assign ℕ) :
    ∀ ts : List Term, Term.evalList (attrInterp P G α) ρ ts = Term.evalList (compInterp P G) ρ ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.evalList, evalList_attr P G α ρ ts]
    cases t <;> rfl

/-- **Attributes are invisible to the shared vocabulary.** -/
theorem sat_lift (P : Pres) (G : Comp) (α : ℕ → ℕ → Prop) :
    ∀ (φ : Formula compSig) (ρ : Assign ℕ), sat (attrInterp P G α) ρ (lift φ) ↔ sat (compInterp P G) ρ φ
  | .tt, _ | .ff, _ => Iff.rfl
  | .not φ, ρ => by simp only [lift, sat, sat_lift P G α φ ρ]
  | .and φ ψ, ρ => by simp only [lift, sat, sat_lift P G α φ ρ, sat_lift P G α ψ ρ]
  | .or φ ψ, ρ => by simp only [lift, sat, sat_lift P G α φ ρ, sat_lift P G α ψ ρ]
  | .rel r ts, ρ => by
    simp only [lift, sat, evalList_attr]; rfl
  | .eq t u, ρ => by cases t <;> cases u <;> rfl
  | .ex x s φ, ρ => by
    simp only [lift, sat]
    exact exists_congr fun e => and_congr Iff.rfl (sat_lift P G α φ _)
  | .all x s φ, ρ => by
    simp only [lift, sat]
    exact forall_congr' fun e => imp_congr Iff.rfl (sat_lift P G α φ _)

/-- The portion a leaf of a translated situation stands for: `q`'s leaf, `p₁`'s, `p₂`'s, and the
anonymous leaves `100 + n`. -/
def portionOf (a : ℕ) : ℕ := if a = 1 then 3 else if a = 10 then 0 else if a = 11 then 1 else a - 100

theorem portionOf_leafOf (n : ℕ) : portionOf (leafOf n) = n := by
  unfold leafOf portionOf
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h1 : n = 1
    · simp [h1]
    · have e1 : 100 + n ≠ 1 := by omega
      have e10 : 100 + n ≠ 10 := by omega
      have e11 : 100 + n ≠ 11 := by omega
      simp only [h0, h1, e1, e10, e11, ↓reduceIte]; omega

/-- **The perspectives as attributes**: attribute `0` is the supply perspective (`inS`), attributes
`1`, `2`, `3` the assembly classes `body`, `liner`, `ext`, each read at the portion of the leaf. -/
def attrOf (s : Sit) : ℕ → ℕ → Prop
  | 0, a => s.inS (portionOf a) = true
  | 1, a => s.cls (portionOf a) = .body
  | 2, a => s.cls (portionOf a) = .liner
  | 3, a => s.cls (portionOf a) = .ext
  | _, _ => False

/-- **The integrated family as interpretations of the attribute signature**: the translation of each
situation, with its perspectives as attributes. -/
def integratedFam (T : Prem) : Set (Interp attrSig ℕ) :=
  {I | ∃ s ∈ ΓT T, I = attrInterp (τ T) (J s) (attrOf s)}

/-- **The rival family extended by attributes**: every completion of the translated presentation,
with any interpretation of the attribute symbols. -/
def rivalFam (T : Prem) : Set (Interp attrSig ℕ) :=
  {I | ∃ G α, (τ T).Completes G ∧ I = attrInterp (τ T) G α}

/-- **Agreement on positive existential questions over the shared vocabulary**: a positive
existential sentence of the completion signature is certain over the integrated family iff it is
certain over the extended rival family. -/
theorem shared_certain_iff (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    (∀ I ∈ integratedFam T, sat I Assign.empty (lift φ)) ↔
      ∀ I ∈ rivalFam T, sat I Assign.empty (lift φ) := by
  constructor
  · rintro h _ ⟨G, α, hG, rfl⟩
    rw [sat_lift]
    refine (certain_posEx_iff T hφ).1 (fun s hs => ?_) G hG
    have := h _ ⟨s, hs, rfl⟩
    rwa [sat_lift] at this
  · rintro h _ ⟨s, hs, rfl⟩
    rw [sat_lift]
    have := (certain_posEx_iff T hφ).2 (fun G hG => by
      have := h _ ⟨G, fun _ _ => False, hG, rfl⟩
      rwa [sat_lift] at this) s hs
    exact this

/-- **The separating question with a negative occurrence of the connection symbol**, in the one
signature: certain over the integrated family, not certain over the extended rival family. -/
theorem shared_separates :
    (∀ I ∈ integratedFam full, sat I Assign.empty (lift atMostOneOut)) ∧
      ∃ I ∈ rivalFam full, ¬ sat I Assign.empty (lift atMostOneOut) := by
  obtain ⟨h1, G, hG, h2⟩ := atMostOne_separates
  refine ⟨?_, attrInterp (τ full) G (fun _ _ => False), ⟨G, _, hG, rfl⟩, by rwa [sat_lift]⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [sat_lift]; exact h1 s hs

/-- "`q`'s connection lands on a leaf in `S`": a positive existential sentence that reads an
attribute. -/
def landsInS : Formula attrSig :=
  .ex 0 CSort.leaf (.ex 1 CSort.leaf (.and (.rel (ARel.base .edge) [.var 0, .var 1])
    (.and (.rel (ARel.base (.den 1)) [.var 0]) (.rel (ARel.attr 0) [.var 1]))))

theorem landsInS_posEx : landsInS.PosEx := by simp [landsInS, Formula.PosEx]

/-- **Agreement stops at the shared vocabulary**: with the outside record and its assembly the
landing is in `S`, so `landsInS` is certain over the integrated family; over the rival family, whose
attributes are free, it fails (no attribute holds). -/
theorem attribute_not_shared :
    (∀ I ∈ integratedFam full, sat I Assign.empty landsInS) ∧
      ∃ I ∈ rivalFam full, ¬ sat I Assign.empty landsInS := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, hc, ho, -⟩ := hs
    have hS : s.inS s.land = true := hc ▸ ho rfl
    refine ⟨1, by simp [attrInterp, J, Gl], leafOf s.land, by simp [attrInterp, J, Gl], ?_, ?_, ?_⟩
    · refine ⟨[1, leafOf s.land], by simp [Term.evalList, Term.eval, Function.update], ?_⟩
      show (1, leafOf s.land) ∈ (J s).E
      simp [J, Gl]
    · refine ⟨[1], by simp [Term.evalList, Term.eval, Function.update], ?_⟩
      exact ⟨by simp [J, Gl], 1, by simp [J, Gl], (τ full).self_mem_ups 1⟩
    · refine ⟨[leafOf s.land], by simp [Term.evalList, Term.eval, Function.update], ?_⟩
      refine ⟨by simp [J, Gl], ?_⟩
      show s.inS (portionOf (leafOf s.land)) = true
      rw [portionOf_leafOf]; exact hS
  · have hJ := J_completes full (base_mem_ΓT full)
    refine ⟨attrInterp (τ full) (J Integrated.base) (fun _ _ => False), ⟨_, _, hJ, rfl⟩, ?_⟩
    rintro ⟨_, _, _, _, -, -, es, -, h⟩
    match es, h with
    | [_], h => exact h.2

end Organization.Language.RivalTranslation
