import CascadeMemory.Organization.Rival.PossibleAnswers.ShapeCriterion
import CascadeMemory.Organization.Rival.OneConnection
import CascadeMemory.Form.LeafClaim.SmallCompletions
import Cascade.Language.Locality

/-!
# Which positive existential sentences agree on possible truth

A positive existential sentence holds in a structure whose connections join its leaves exactly when a finite labelled
pattern in which it holds, with at most as many vertices as the sentence has existential quantifiers, maps into the
structure (`sat_iff_pattern`).  Two conditions on the labels and edges of a pattern say when it maps into the greatest
completion of the translated presentation and when into the situation landing at a given portion (`hom_top_iff`,
`hom_shape_iff`).  So possible truth agrees over the two families exactly when no pattern of the sentence meets the
first condition or some pattern meets the second (`possible_agree_iff_patterns`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.PossibleAnswers

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

/-- A finite directed graph whose vertices carry sets of referents, as an existential conjunction of atoms does. -/
structure Labelled where
  V : Finset ℕ
  edge : ℕ → ℕ → Prop
  label : ℕ → Set ℕ

namespace Labelled

def interp (D : Labelled) : Interp compSig ℕ where
  dom _ := {x | x ∈ D.V}
  const _ := none
  holds
    | .edge, [x, y] => x ∈ D.V ∧ y ∈ D.V ∧ D.edge x y
    | .den r, [x] => x ∈ D.V ∧ r ∈ D.label x
    | _, _ => False

/-- The labels of each vertex lie above one holder, and no edge needs an excluded connection from `q`: one from a
vertex labelled `q` to one labelled `p₁` (3) or the open interior (5), where the presentation excludes it. -/
def FitsTop (T : Prem) (D : Labelled) : Prop :=
  (∀ x ∈ D.V, ∃ h ∈ [1, 3, 4, 5], ∀ r ∈ D.label x, r ∈ (τ T).ups h) ∧
    ∀ x ∈ D.V, ∀ y ∈ D.V, D.edge x y → 1 ∈ D.label x → ∀ o ∈ [3, 5], o ∈ D.label y →
      (τ T).lic (some 1) (some o) = true

/-- No vertex is both a target and a source; sources carry labels above `q`, targets above the owner of the landing, and
every vertex above one of the four owners of the situation. -/
def FitsShape (T : Prem) (n : ℕ) (D : Labelled) : Prop :=
  (∀ x ∈ D.V, ∃ h ∈ [1, 3, 4, refOf n], ∀ r ∈ D.label x, r ∈ (τ T).ups h) ∧
    ∀ x ∈ D.V, ∀ y ∈ D.V, D.edge x y → (∀ z ∈ D.V, ¬ D.edge y z) ∧
      (∀ r ∈ D.label x, r ∈ (τ T).ups 1) ∧ ∀ r ∈ D.label y, r ∈ (τ T).ups (refOf n)

end Labelled

/-- A map that respects vertices, edges and labels is a homomorphism. -/
def Labelled.hom {D : Labelled} {P : Pres} {G : Comp} (f : ℕ → ℕ) (hV : ∀ x ∈ D.V, f x ∈ G.leaves)
    (hE : ∀ x ∈ D.V, ∀ y ∈ D.V, D.edge x y → (f x, f y) ∈ G.E)
    (hL : ∀ x ∈ D.V, ∀ r ∈ D.label x, P.den G r (f x)) : Hom D.interp (compInterp P G) where
  toFun := f
  dom _ := hV
  const _ _ h := by cases h
  holds r es h := by
    match r, es, h with
    | .edge, [x, y], h => exact hE x h.1 y h.2.1 h.2.2
    | .den r, [x], h => exact ⟨hV x h.1, hL x h.1 r h.2⟩

theorem sat_iff_pattern (P : Pres) {G : Comp} (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    {φ : Formula compSig} (hφ : φ.PosEx) :
    sat (compInterp P G) Assign.empty φ ↔ ∃ D : Labelled, D.V.card ≤ φ.exCount ∧ sat D.interp Assign.empty φ ∧
      Nonempty (Hom D.interp (compInterp P G)) := by
  constructor
  · intro h
    obtain ⟨W, hW, h⟩ := posEx_small_model hφ h
    let D : Labelled := ⟨W.toFinset.filter (· ∈ G.leaves), fun x y => (x, y) ∈ G.E, fun x => {r | P.den G r x}⟩
    have hD (x : ℕ) : x ∈ D.V ↔ x ∈ W ∧ x ∈ G.leaves := by simp [D]
    refine ⟨D, (Finset.card_filter_le _ _).trans ((List.toFinset_card_le W).trans hW), ?_,
      ⟨Labelled.hom id (fun x hx => ((hD x).1 hx).2) (fun _ _ _ _ h => h) fun _ _ _ h => h⟩⟩
    refine Hom.sentence_of_posEx (J := D.interp)
      ⟨id, fun _ e he => ?_, fun _ _ h => (by cases h), fun r es h => ?_⟩ hφ h
    · have he : e ∈ G.leaves ∧ (e ∈ W ∨ ∃ _ : ℕ, (none : Option ℕ) = some e) := he
      exact (hD e).2 ⟨by simpa using he.2, he.1⟩
    · have hW : ∀ e ∈ es, e ∈ W := fun e he => by simpa [compInterp] using h.2 e he
      match r, es, h.1 with
      | .edge, [x, y], h => exact ⟨(hD x).2 ⟨hW x (by simp), (hG _ h).1⟩, (hD y).2 ⟨hW y (by simp), (hG _ h).2⟩, h⟩
      | .den r, [x], h => exact ⟨(hD x).2 ⟨hW x (by simp), h.1⟩, h.2⟩
  · rintro ⟨D, -, h, ⟨f⟩⟩
    exact f.sentence_of_posEx hφ h

theorem hom_top_iff (T : Prem) (D : Labelled) :
    Nonempty (Hom D.interp (compInterp (τ T) (τ T).top)) ↔ D.FitsTop T := by
  obtain ⟨u1, u3, u4, u5⟩ := OneConnection.ups_eq T
  have hol : ∀ h, h ∈ (τ T).holders ↔ h ∈ [1, 3, 4, 5] := fun h =>
    ⟨fun hh => by simpa using OneConnection.holders_eq T h ((τ T).mem_holders.1 hh), by
      rcases T with ⟨a, b, c, d⟩
      revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
  have hlic : ∀ h ∈ [1, 3, 4, 5], ∀ h' ∈ [1, 3, 4, 5], (h = 1 → h' ∈ [3, 5] → (τ T).lic (some 1) (some h') = true) →
      (τ T).lic (some h) (some h') = true := by
    rcases T with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  constructor
  · rintro ⟨f⟩
    have own (x : ℕ) (hx : x ∈ D.V) (r : ℕ) (hr : r ∈ D.label x) :
        f.toFun x ∈ [1, 3, 4, 5] ∧ r ∈ (τ T).ups (f.toFun x) := by
      rw [← hol]; exact (τ T).den_top.1 (f.holds (.den r) [x] ⟨hx, hr⟩).2
    refine ⟨fun x hx => ?_, fun x hx y hy he h1 o ho hoy => ?_⟩
    · by_cases h : f.toFun x ∈ [1, 3, 4, 5]
      · exact ⟨_, h, fun r hr => (own x hx r hr).2⟩
      · exact ⟨4, by simp, fun r hr => absurd (own x hx r hr).1 h⟩
    · have hl := (((τ T).mem_topE).1 (f.holds .edge [x, y] ⟨hx, hy, he⟩)).2.2
      obtain ⟨m1, e1⟩ := own x hx 1 h1
      obtain ⟨m2, e2⟩ := own y hy o hoy
      have ex : f.toFun x = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m1
        rcases m1 with h | h | h | h <;> simp_all
      have ey : f.toFun y = o := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m2 ho
        rcases m2 with h | h | h | h <;> rcases ho with rfl | rfl <;> simp_all
      simpa [Pres.topOwner, ex, ey, (hol 1).2 (by simp), (hol o).2 (by simp at ho ⊢; omega)] using hl
  · classical
    rintro ⟨hV, hE⟩
    let f (x : ℕ) : ℕ := if 1 ∈ D.label x then 1 else if 3 ∈ D.label x then 3 else if 5 ∈ D.label x then 5 else 4
    have hf (x : ℕ) : f x ∈ [1, 3, 4, 5] := by simp only [f]; split_ifs <;> simp
    have hm (x : ℕ) : f x ∈ (τ T).topLeaves := List.mem_append_left _ ((hol _).2 (hf x))
    have ho (x : ℕ) : (τ T).topOwner (f x) = some (f x) := if_pos ((hol _).2 (hf x))
    refine ⟨Labelled.hom f (fun x _ => hm x) (fun x hx y hy he => ?_) fun x hx r hr => ?_⟩
    · refine ((τ T).mem_topE).2 ⟨hm x, hm y, ?_⟩
      rw [ho, ho]
      refine hlic _ (hf x) _ (hf y) fun h1 h2 => hE x hx y hy he ?_ _ h2 ?_
      · by_contra h; simp only [f, h, if_false] at h1; split_ifs at h1 <;> omega
      · simp only [f] at h2 ⊢; split_ifs at h2 ⊢ <;> simp_all
    · refine ((τ T).den_top).2 ⟨(hol _).2 (hf x), ?_⟩
      obtain ⟨h, hh, hl⟩ := hV x hx
      clear hE hV hlic hm ho hf hol
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      have l1 := hl 1
      have l3 := hl 3
      have l5 := hl 5
      have hr' := hl r hr
      rcases hh with rfl | rfl | rfl | rfl <;>
        simp only [u1, u3, u4, u5, List.mem_cons, List.not_mem_nil, or_false] at hr' l1 l3 l5
      · subst hr'; simp [f, hr, u1]
      all_goals rcases hr' with rfl | rfl <;> simp only [f] <;> split_ifs <;> simp_all

theorem hom_shape_iff (T : Prem) (n : ℕ) (D : Labelled) :
    Nonempty (Hom D.interp (compInterp (τ T) (shape n))) ↔ D.FitsShape T n := by
  have hol (o : ℕ) : o ∈ [1, 3, 4, refOf n] ↔ ∃ a ∈ (shape n).leaves, (shape n).owner a = some o := by
    have := Gl_owner_leaf n
    simp only [shape]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨1, by simp [Gl], by simp [Gl]⟩
      · exact ⟨10, by simp [Gl], by simp [Gl]⟩
      · exact ⟨11, by simp [Gl], by simp [Gl]⟩
      · exact ⟨leafOf n, by simp [Gl], this⟩
    · rintro ⟨a, ha, ho⟩
      have ha : a ∈ [1, 10, 11, leafOf n] := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simp [Gl] at ho; simp [← ho]
      · simp [Gl] at ho; simp [← ho]
      · simp [Gl] at ho; simp [← ho]
      · rw [this] at ho; simp [Option.some.inj ho]
  have o1 : (shape n).owner 1 = some 1 := by simp [shape, Gl]
  constructor
  · rintro ⟨f⟩
    have den (x : ℕ) (hx : x ∈ D.V) (o : ℕ) (ho : (shape n).owner (f.toFun x) = some o) (r : ℕ) (hr : r ∈ D.label x) :
        r ∈ (τ T).ups o := by
      obtain ⟨-, o', ho', h⟩ := f.holds (.den r) [x] ⟨hx, hr⟩
      rwa [Option.some.inj (ho.symm.trans ho')]
    have edge (x : ℕ) (hx : x ∈ D.V) (y : ℕ) (hy : y ∈ D.V) (he : D.edge x y) : f.toFun x = 1 ∧ f.toFun y = leafOf n :=
      Prod.mk.inj (List.mem_singleton.1 (f.holds .edge [x, y] ⟨hx, hy, he⟩))
    refine ⟨fun x hx => ?_, fun x hx y hy he => ⟨fun z hz he' => ?_, ?_, ?_⟩⟩
    · have hm : f.toFun x ∈ [1, 10, 11, leafOf n] := f.dom .leaf x hx
      have : ∃ o, (shape n).owner (f.toFun x) = some o := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h <;> rw [h]
        exacts [⟨_, o1⟩, ⟨3, by simp [shape, Gl]⟩, ⟨4, by simp [shape, Gl]⟩, ⟨_, Gl_owner_leaf n⟩]
      obtain ⟨o, ho⟩ := this
      exact ⟨o, (hol o).2 ⟨_, hm, ho⟩, den x hx o ho⟩
    · exact leafOf_ne_one n ((edge x hx y hy he).2.symm.trans (edge y hy z hz he').1)
    · exact den x hx 1 ((edge x hx y hy he).1 ▸ o1)
    · exact den y hy _ ((edge x hx y hy he).2 ▸ Gl_owner_leaf n)
  · classical
    rintro ⟨hV, hE⟩
    have : ∀ x, ∃ a, x ∈ D.V → a ∈ (shape n).leaves ∧ (∀ r ∈ D.label x, (τ T).den (shape n) r a) ∧
        ((∃ y ∈ D.V, D.edge x y) → a = 1) ∧ ((∃ y ∈ D.V, D.edge y x) → a = leafOf n) := by
      intro x
      by_cases hs : x ∈ D.V ∧ ∃ y ∈ D.V, D.edge x y
      · obtain ⟨hx, y, hy, he⟩ := hs
        exact ⟨1, fun _ => ⟨by simp [shape, Gl], fun r hr => ⟨1, o1, (hE x hx y hy he).2.1 r hr⟩, fun _ => rfl,
          fun ⟨z, hz, h⟩ => absurd he ((hE z hz x hx h).1 y hy)⟩⟩
      by_cases ht : x ∈ D.V ∧ ∃ y ∈ D.V, D.edge y x
      · obtain ⟨hx, y, hy, he⟩ := ht
        exact ⟨leafOf n, fun _ => ⟨by simp [shape, Gl], fun r hr => ⟨_, Gl_owner_leaf n, (hE y hy x hx he).2.2 r hr⟩,
          fun h => absurd ⟨hx, h⟩ hs, fun _ => rfl⟩⟩
      by_cases hx : x ∈ D.V
      · obtain ⟨h, hh, hl⟩ := hV x hx
        obtain ⟨a, ha, ho⟩ := (hol h).1 hh
        exact ⟨a, fun _ => ⟨ha, fun r hr => ⟨h, ho, hl r hr⟩, fun h => absurd ⟨hx, h⟩ hs, fun h => absurd ⟨hx, h⟩ ht⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose f hf using this
    refine ⟨Labelled.hom f (fun x hx => (hf x hx).1) (fun x hx y hy he => ?_) fun x hx => (hf x hx).2.1⟩
    rw [(hf x hx).2.2.1 ⟨y, hy, he⟩, (hf y hy).2.2.2 ⟨x, hx, he⟩]
    exact List.mem_singleton_self _

theorem possible_agree_iff_patterns (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    ((∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty φ) ↔
        ∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ) ↔
      ((∃ D : Labelled, D.V.card ≤ φ.exCount ∧ sat D.interp Assign.empty φ ∧ D.FitsTop T) →
        ∃ D : Labelled, D.V.card ≤ φ.exCount ∧ sat D.interp Assign.empty φ ∧
          ∃ n < 3, (τ T).lic (some 1) (some (refOf n)) = true ∧ D.FitsShape T n) := by
  have hs : (∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ) →
      ∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty φ :=
    fun ⟨_, hs, h⟩ => ⟨_, J_completes T hs, h⟩
  have hn (n : ℕ) : ∀ e ∈ (shape n).E, e.1 ∈ (shape n).leaves ∧ e.2 ∈ (shape n).leaves := by simp [shape, Gl]
  refine (iff_iff_implies_and_implies.trans (and_iff_left hs)).trans ?_
  rw [possible_iff_top T hφ, possible_iff_shapes T hφ, sat_iff_pattern _ (τ T).top_edges hφ]
  simp only [sat_iff_pattern _ (hn _) hφ, hom_top_iff, hom_shape_iff]
  refine imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, hn, hl, D, hc, hD, hf⟩; exact ⟨D, hc, hD, n, hn, hl, hf⟩
  · rintro ⟨D, hc, hD, n, hn, hl, hf⟩; exact ⟨n, hn, hl, D, hc, hD, hf⟩

def possible_unbounded : Cascade.Wanted :=
  ⟨∀ T : Prem, ¬ Form.LeafClaim.SmallCompletions.Bounded {τ T} Set.univ⟩

end Cascade.Organization.Rival.PossibleAnswers
