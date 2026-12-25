import CascadeMemory.Organization.Rival.OneConnection
import CascadeMemory.Organization.Rival.PossibleAnswers.AttributeSentences

/-!
# When an attributed completion is a translated situation with its perspectives

`OneConnection.exists_homEquiv` says which completions are translated situations up to homomorphic equivalence.  Let a
completion have one connection and no unconnected leaf of the open interior.  With attributes it is homomorphically
equivalent, attributes included, to a translated situation of the same premise selection exactly when there is one
lawful value of the perspectives per owner that bounds the attributes of the owner's leaves and is attained at the ends
of the connection and at some leaf of every owner that has one, and unowned leaves add nothing (`Attributed`,
`exists_homEquiv_attr_iff`).  A second leaf of an owner may carry fewer attributes than the first.  For every premise
selection some completion with both connection conditions, having no attributes, is equivalent to no situation
(`no_attributes`).  Neither connection condition can be dropped (`two_connections`, `unconnected_interior`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.OneConnection

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation
open PossibleAnswers.AttributeSentences

/-- The attributes of a portion that is in `S` or not and has an assembly class, numbered as in `attrOf`. -/
def attrVal (v : Bool × AClass) : ℕ → Prop
  | 0 => v.1 = true
  | 1 => v.2 = .body
  | 2 => v.2 = .liner
  | 3 => v.2 = .ext
  | _ => False

/-- Each owner `o` has a value `v o` that bounds the attributes `α` of its leaves in `G`, is attained at the ends of
connections and, if `o` has a leaf, at some leaf of `o`; for a leaf without an owner, some owned leaf has all its
attributes.  The values obey the selected premises: a connection ends in `S`, `p₁` (3) is outside `S`, the open
interior (5) is liner, and class and `S` obey the cross law. -/
structure Attributed (T : Prem) (G : Comp) (α : ℕ → ℕ → Prop) (v : ℕ → Bool × AClass) : Prop where
  bound : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → ∀ k, α k a → attrVal (v o) k
  ends : ∀ e ∈ G.E, ∀ a, a = e.1 ∨ a = e.2 → ∀ o, G.owner a = some o → ∀ k, attrVal (v o) k → α k a
  attained : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → ∃ b ∈ G.leaves, G.owner b = some o ∧ ∀ k, attrVal (v o) k → α k b
  unowned : ∀ a ∈ G.leaves, G.owner a = none → ∃ b ∈ G.leaves, G.owner b ≠ none ∧ ∀ k, α k a → α k b
  outEv : T.outEv = true → ∀ e ∈ G.E, α 0 e.2
  persp : T.persp = true → (v 3).1 = false
  interior : T.interior = true → (v 5).2 = .liner
  cross : T.cross = true → ∀ o, Cross (v o).2 (v o).1

theorem attrOf_iff (s : Sit) (k a : ℕ) : attrOf s k a ↔ attrVal (s.inS (portionOf a), s.cls (portionOf a)) k := by
  match k with
  | 0 | 1 | 2 | 3 | _ + 4 => exact Iff.rfl

theorem owner_J {s : Sit} {a : ℕ} (ha : a ∈ (J s).leaves) :
    ∃ o, (J s).owner a = some o ∧ (o = 1 ∧ portionOf a = 3 ∨ o = refOf (portionOf a) ∧ (portionOf a = 0 ∨
      portionOf a = 1 ∨ portionOf a = s.land)) := by
  have ha : a ∈ [1, 10, 11, leafOf s.land] := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [J, Gl], .inl ⟨rfl, rfl⟩⟩
  · exact ⟨3, by simp [J, Gl], .inr ⟨rfl, .inl rfl⟩⟩
  · exact ⟨4, by simp [J, Gl], .inr ⟨rfl, .inr (.inl rfl)⟩⟩
  · exact ⟨_, Gl_owner_leaf _, .inr (by simp [portionOf_leafOf])⟩

theorem exists_values {T : Prem} {s : Sit} (hs : s ∈ ΓT T) : ∃ v : ℕ → Bool × AClass,
    (∀ a ∈ (J s).leaves, ∀ o, (J s).owner a = some o → ∀ k, attrOf s k a ↔ attrVal (v o) k) ∧
      (T.persp = true → (v 3).1 = false) ∧ (T.interior = true → (v 5).2 = .liner) ∧
        (T.cross = true → ∀ o, Cross (v o).2 (v o).1) := by
  obtain ⟨hl, hc, ho, hp, hi, hx⟩ := hs
  let p (o : ℕ) : ℕ := if o = 1 then 3 else if o = 3 then 0 else if o = 4 then 1 else
    if refOf s.land = 5 then s.land else 2
  refine ⟨fun o => (s.inS (p o), s.cls (p o)), fun a ha o hoa k => ?_, hp, fun h => ?_, fun h o => hx h _⟩
  · obtain ⟨o', ho', h⟩ := owner_J ha
    obtain rfl := Option.some.inj (ho'.symm.trans hoa)
    have : p o' = portionOf a := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h | h | h⟩
      · simp [p, h]
      · simp [p, h, refOf]
      · simp [p, h, refOf]
      · rw [h]; unfold p refOf; split_ifs <;> simp_all
    show _ ↔ attrVal (s.inS (p o'), s.cls (p o')) k
    rw [attrOf_iff, this]
  · refine hi h _ ?_
    simp only [p, refOf]
    unfold Named
    split_ifs <;> simp_all

theorem owner_map (T : Prem) {G H : Comp} (hG : (τ T).Completes G) (hH : (τ T).Completes H)
    (f : Hom (compInterp (τ T) G) (compInterp (τ T) H)) {a o : ℕ} (ha : a ∈ G.leaves) (ho : G.owner a = some o) :
    H.owner (f.toFun a) = some o := by
  obtain ⟨u1, u3, u4, u5⟩ := ups_eq T
  obtain ⟨hm, o', ho', h⟩ := f.holds (.den o) [a] ⟨ha, o, ho, (τ T).self_mem_ups o⟩
  rw [ho']
  rcases holders_eq T o (hG.own a ha o ho).1 with rfl | rfl | rfl | rfl <;>
    rcases holders_eq T o' (hH.own _ hm o' ho').1 with rfl | rfl | rfl | rfl <;> simp_all

theorem exists_homEquiv_attr_of_attributed (T : Prem) {G : Comp} {α : ℕ → ℕ → Prop} {v : ℕ → Bool × AClass}
    (hG : (τ T).Completes G) (h1 : ∃! e, e ∈ G.E) (h5 : InteriorConnected G) (hα : Attributed T G α v) :
    ∃ s ∈ ΓT T, HomEquiv (attrInterp (τ T) (J s) (attrOf s)) (attrInterp (τ T) G α) := by
  classical
  obtain ⟨s, hs, ⟨f⟩, ⟨g⟩⟩ := exists_homEquiv T hG h1 h5
  have hJ := J_completes T hs
  let w (n : ℕ) : Bool × AClass := v (if n = 3 then 1 else refOf n)
  let s' : Sit := ⟨s.land, s.readout, (w s.land).1, fun n => (w n).1, fun n => (w n).2, s.leak⟩
  have hw {a : ℕ} (ha : a ∈ (J s).leaves) {o : ℕ} (ho : (J s).owner a = some o) (k : ℕ) :
      attrOf s' k a ↔ attrVal (v o) k := by
    obtain ⟨o', ho', h⟩ := owner_J ha
    obtain rfl := Option.some.inj (ho'.symm.trans ho)
    rw [attrOf_iff]
    have : w (portionOf a) = v o' := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · simp [w, h]
      · have : portionOf a ≠ 3 := by have := hs.1; omega
        simp [w, this]
    rw [← this]
  have edge : (f.toFun 1, f.toFun (leafOf s.land)) ∈ G.E := f.holds .edge [1, leafOf s.land] (List.mem_singleton_self _)
  have hland : leafOf s.land ∈ (J s).leaves := by simp [J, Gl]
  have oq : G.owner (f.toFun 1) = some 1 := owner_map T hJ hG f (by simp [J, Gl]) (by simp [J, Gl])
  have ol : G.owner (f.toFun (leafOf s.land)) = some (refOf s.land) := owner_map T hJ hG f hland (Gl_owner_leaf _)
  have hs' : s' ∈ ΓT T := by
    refine ⟨hs.1, rfl, fun h => ?_, hα.persp, fun h n hn => ?_, fun h x => hα.cross h _⟩
    · have := hα.bound _ (hG.edges _ edge).2 _ ol 0 (hα.outEv h _ edge)
      have h3 : s.land ≠ 3 := hs.1
      simpa [s', w, h3, attrVal, OutEv] using this
    · have : (if n = 3 then 1 else refOf n) = 5 := by
        unfold Named at hn; unfold refOf; split_ifs <;> simp_all
      simp only [s', w, this]; exact hα.interior h
  -- an unowned leaf is first sent to an owned one with its attributes
  have hr (a : ℕ) : ∃ b, (a ∈ G.leaves → b ∈ G.leaves ∧ G.owner b ≠ none ∧ ∀ k, α k a → α k b) ∧
      (G.owner a ≠ none → b = a) := by
    by_cases h : G.owner a = none
    · by_cases ha : a ∈ G.leaves
      · obtain ⟨b, hb⟩ := hα.unowned a ha h
        exact ⟨b, fun _ => hb, fun h' => absurd h h'⟩
      · exact ⟨a, fun h => absurd h ha, fun _ => rfl⟩
    · exact ⟨a, fun ha => ⟨ha, h, fun _ h => h⟩, fun _ => rfl⟩
  choose r hr1 hr2 using hr
  let g' : Hom (compInterp (τ T) G) (compInterp (τ T) (J s)) :=
    { toFun := fun a => g.toFun (r a)
      dom := fun _ a ha => g.dom .leaf _ (hr1 a ha).1
      const := fun _ _ h => by cases h
      holds := fun c es h => by
        match c, es, h with
        | .edge, [a, b], h =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1.unique h edge)
          have := g.holds .edge _ h
          simpa [hr2 _ (oq ▸ Option.some_ne_none _), hr2 _ (ol ▸ Option.some_ne_none _)] using this
        | .den x, [a], h =>
          obtain ⟨-, o, ho, -⟩ := id h
          have := g.holds (.den x) [a] h
          simpa [hr2 a (ho ▸ Option.some_ne_none _)] using this }
  -- a leaf away from the connection is sent to one that attains its owner's value
  have hq (a : ℕ) : ∃ b, (a ∈ (J s).leaves → ∀ o, (J s).owner a = some o →
      b ∈ G.leaves ∧ G.owner b = some o ∧ ∀ k, attrVal (v o) k → α k b) ∧
        (a = 1 ∨ a = leafOf s.land → b = f.toFun a) := by
    by_cases he : a = 1 ∨ a = leafOf s.land
    · refine ⟨f.toFun a, fun ha o ho => ⟨f.dom .leaf a ha, owner_map T hJ hG f ha ho, ?_⟩, fun _ => rfl⟩
      exact hα.ends _ edge (f.toFun a) (he.imp (congrArg f.toFun) (congrArg f.toFun)) o (owner_map T hJ hG f ha ho)
    · by_cases ha : a ∈ (J s).leaves
      · obtain ⟨o, ho, -⟩ := owner_J ha
        obtain ⟨b, hb⟩ := hα.attained _ (f.dom .leaf a ha) o (owner_map T hJ hG f ha ho)
        exact ⟨b, fun _ o' ho' => Option.some.inj (ho.symm.trans ho') ▸ hb, fun h => absurd h he⟩
      · exact ⟨0, fun h => absurd h ha, fun h => absurd h he⟩
  choose q hq1 hq2 using hq
  let f' : Hom (compInterp (τ T) (J s)) (compInterp (τ T) G) :=
    { toFun := q
      dom := fun _ a ha => let ⟨_, ho, _⟩ := owner_J ha; (hq1 a ha _ ho).1
      const := fun _ _ h => by cases h
      holds := fun c es h => by
        match c, es, h with
        | .edge, [a, b], h =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
          show (q 1, q (leafOf s.land)) ∈ G.E
          rw [hq2 _ (.inl rfl), hq2 _ (.inr rfl)]; exact edge
        | .den x, [a], ⟨ha, o, ho, hx⟩ => exact ⟨(hq1 a ha o ho).1, o, (hq1 a ha o ho).2.1, hx⟩ }
  refine ⟨s', hs', ⟨attrHom (P := τ T) (G := J s') f' fun k a ha h => ?_⟩,
    ⟨attrHom (P := τ T) (G' := J s') g' fun k a ha h => ?_⟩⟩
  · obtain ⟨o, ho, -⟩ := owner_J ha
    exact (hq1 a ha o ho).2.2 k ((hw ha ho k).1 h)
  · obtain ⟨hb, hn, h'⟩ := hr1 a ha
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
    exact (hw (g.dom .leaf _ hb) (owner_map T hG hJ g hb ho) k).2 (hα.bound _ hb o ho k (h' k h))

theorem exists_homEquiv_attr_iff (T : Prem) {G : Comp} {α : ℕ → ℕ → Prop} (hG : (τ T).Completes G)
    (h1 : ∃! e, e ∈ G.E) (h5 : InteriorConnected G) :
    (∃ s ∈ ΓT T, HomEquiv (attrInterp (τ T) (J s) (attrOf s)) (attrInterp (τ T) G α)) ↔ ∃ v, Attributed T G α v := by
  refine ⟨?_, fun ⟨v, hv⟩ => exists_homEquiv_attr_of_attributed T hG h1 h5 hv⟩
  rintro ⟨s, hs, ⟨f⟩, ⟨g⟩⟩
  have hJ := J_completes T hs
  obtain ⟨v, hv, hp, hi, hx⟩ := exists_values hs
  let f₀ : Hom (compInterp (τ T) (J s)) (compInterp (τ T) G) :=
    ⟨f.toFun, f.dom, fun _ _ h => (by cases h), fun r es h => f.holds (.base r) es h⟩
  let g₀ : Hom (compInterp (τ T) G) (compInterp (τ T) (J s)) :=
    ⟨g.toFun, g.dom, fun _ _ h => (by cases h), fun r es h => g.holds (.base r) es h⟩
  have fα {a : ℕ} (ha : a ∈ (J s).leaves) (k : ℕ) (h : attrOf s k a) : α k (f.toFun a) :=
    (f.holds (.attr k) [a] ⟨ha, h⟩).2
  have gα {a : ℕ} (ha : a ∈ G.leaves) (k : ℕ) (h : α k a) : attrOf s k (g.toFun a) := (g.holds (.attr k) [a] ⟨ha, h⟩).2
  have fo {a o : ℕ} (ha : a ∈ (J s).leaves) (ho : (J s).owner a = some o) := owner_map T hJ hG f₀ ha ho
  have go {a o : ℕ} (ha : a ∈ G.leaves) (ho : G.owner a = some o) := owner_map T hG hJ g₀ ha ho
  have hq : 1 ∈ (J s).leaves := by simp [J, Gl]
  have hl : leafOf s.land ∈ (J s).leaves := by simp [J, Gl]
  have only {e : Edge} (he : e ∈ G.E) : e = (f.toFun 1, f.toFun (leafOf s.land)) :=
    h1.unique he (f₀.holds .edge [1, leafOf s.land] (List.mem_singleton_self _))
  have end_ {a : ℕ} (ha : a ∈ (J s).leaves) (o : ℕ) (ho : G.owner (f.toFun a) = some o) (k : ℕ) (h : attrVal (v o) k) :
      α k (f.toFun a) := by
    obtain ⟨o', ho', -⟩ := owner_J ha
    obtain rfl := Option.some.inj ((fo ha ho').symm.trans ho)
    exact fα ha k ((hv a ha _ ho' k).2 h)
  refine ⟨v, fun a ha o ho k h => (hv _ (g.dom .leaf a ha) o (go ha ho) k).1 (gα ha k h), fun e he a ha => ?_,
    fun a ha o ho => ?_, fun a ha _ => ?_, fun h e he => ?_, hp, hi, hx⟩
  · rw [only he] at ha
    rcases ha with rfl | rfl
    exacts [end_ hq, end_ hl]
  · have hm := g.dom .leaf a ha
    exact ⟨_, f.dom .leaf _ hm, fo hm (go ha ho), end_ hm o (fo hm (go ha ho))⟩
  · have hm := g.dom .leaf a ha
    obtain ⟨o, ho, -⟩ := owner_J hm
    exact ⟨_, f.dom .leaf _ hm, fo hm ho ▸ Option.some_ne_none o, fun k h => fα hm k (gα ha k h)⟩
  · rw [only he]
    exact fα hl 0 ((attrOf_iff s 0 _).2 (by rw [portionOf_leafOf]; exact hs.2.1 ▸ hs.2.2.1 h))

theorem no_attributes (T : Prem) : (∃! e, e ∈ (J base).E) ∧ InteriorConnected (J base) ∧ (τ T).Completes (J base) ∧
    ∀ s, ¬ HomEquiv (attrInterp (τ T) (J s) (attrOf s)) (attrInterp (τ T) (J base) fun _ _ => False) := by
  refine ⟨(J_conditions base).1, (J_conditions base).2, J_completes T (base_mem_ΓT T), ?_⟩
  rintro s ⟨⟨f⟩, -⟩
  have h : ∃ k, attrOf s k 1 := by
    cases h : s.cls (portionOf 1)
    exacts [⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  obtain ⟨k, hk⟩ := h
  exact (f.holds (.attr k) [1] ⟨by simp [J, Gl], hk⟩).2

end Cascade.Organization.Rival.OneConnection
