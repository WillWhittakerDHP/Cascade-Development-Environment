import Organization.Language.RivalTranslation
import CascadeMemory.Organization.Rival.FunctionalCompletions

/-!
# When a completion is a translated situation

Two conditions on a completion of the translated presentation: it has exactly one connection, and no leaf of the open
interior is unconnected (`InteriorConnected`).  Every translated situation meets both (`J_conditions`), and every
completion meeting both is homomorphically equivalent to a translated situation of the same premise selection
(`exists_homEquiv`).  Neither can be dropped for any premise selection, and "at most one connection out of each leaf"
is too weak for the first (`two_connections`, `unconnected_interior`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.OneConnection

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

/-- Every leaf owned by the open interior (referent 5) is an endpoint of a connection. -/
def InteriorConnected (G : Comp) : Prop := ∀ a ∈ G.leaves, G.owner a = some 5 → ∃ e ∈ G.E, a = e.1 ∨ a = e.2

theorem ups_eq (T : Prem) : (τ T).ups 1 = [1] ∧ (τ T).ups 3 = [3, 2] ∧ (τ T).ups 4 = [4, 2] ∧ (τ T).ups 5 = [5, 2] := by
  rcases T with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem holders_eq (T : Prem) : ∀ o, (τ T).isHolder o = true → o = 1 ∨ o = 3 ∨ o = 4 ∨ o = 5 := by
  have : ∀ o ∈ (τ T).refs, (τ T).isHolder o = true → o = 1 ∨ o = 3 ∨ o = 4 ∨ o = 5 := by
    rcases T with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact fun o h => this o ((τ T).mem_refs_of_isHolder h) h

theorem J_conditions (s : Sit) : (∃! e, e ∈ (J s).E) ∧ InteriorConnected (J s) := by
  refine ⟨⟨(1, leafOf s.land), List.mem_singleton_self _, fun _ => List.mem_singleton.1⟩, fun a ha ho => ?_⟩
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  have ha : a ∈ [1, 10, 11, leafOf s.land] := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | h
  · exact .inl rfl
  · simp [J, Gl] at ho
  · simp [J, Gl] at ho
  · exact .inr h

theorem exists_homEquiv (T : Prem) {G : Comp} (hG : (τ T).Completes G) (h1 : ∃! e, e ∈ G.E)
    (h5 : InteriorConnected G) : ∃ s ∈ ΓT T, HomEquiv (compInterp (τ T) (J s)) (compInterp (τ T) G) := by
  obtain ⟨s, hs, ⟨f⟩⟩ := cover T hG
  obtain ⟨u1, u3, u4, u5⟩ := ups_eq T
  have hE : (f.toFun 1, f.toFun (leafOf s.land)) ∈ G.E := f.holds .edge [1, leafOf s.land] (List.mem_singleton_self _)
  have hown (a : ℕ) (ha : a ∈ G.leaves) (o : ℕ) (ho : G.owner a = some o) := holders_eq T o (hG.own a ha o ho).1
  -- the ends of the connection have the owners they have in the situation
  have o1 : G.owner (f.toFun 1) = some 1 := by
    obtain ⟨ha, o, ho, hm⟩ := f.holds (.den 1) [1] ⟨by simp [J, Gl], 1, by simp [J, Gl], by simp [u1]⟩
    rcases hown _ ha o ho with rfl | rfl | rfl | rfl <;> simp_all
  have o2 : G.owner (f.toFun (leafOf s.land)) = some (refOf s.land) := by
    obtain ⟨ha, o, ho, hm⟩ := f.holds (.den (refOf s.land)) [leafOf s.land]
      ⟨by simp [J, Gl], _, Gl_owner_leaf _, (τ T).self_mem_ups _⟩
    rw [ho]
    rcases leaf_ref s.land with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hm ⊢ <;>
      rcases hown _ ha o ho with rfl | rfl | rfl | rfl <;> simp_all
  have only (e : Edge) (he : e ∈ G.E) : e = (f.toFun 1, f.toFun (leafOf s.land)) := h1.unique he hE
  have hne : f.toFun 1 ≠ f.toFun (leafOf s.land) := fun h => by
    rw [← h, o1] at o2
    rcases leaf_ref s.land with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e] at o2
  let g (a : ℕ) : ℕ := if a = f.toFun (leafOf s.land) then leafOf s.land else
    if G.owner a = some 3 then 10 else if G.owner a = some 4 then 11 else 1
  have hg (a : ℕ) : g a ∈ (J s).leaves := by
    change _ ∈ [1, 10, 11, leafOf s.land]
    simp only [g]; split_ifs <;> simp
  refine ⟨s, hs, ⟨f⟩, ⟨⟨g, fun _ a _ => hg a, fun _ _ h => (by cases h), fun r es h => ?_⟩⟩⟩
  match r, es, h with
  | .edge, [a, b], h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (only _ h)
    refine List.mem_singleton.2 (Prod.ext ?_ ?_)
    · simp [g, hne, o1]
    · simp [g]
  | .den x, [a], ⟨ha, o, ho, hx⟩ =>
    refine ⟨hg a, o, ?_, hx⟩
    by_cases h2 : a = f.toFun (leafOf s.land)
    · subst h2
      simp only [g, if_true]
      exact (Gl_owner_leaf _).trans (o2.symm.trans ho)
    · rcases hown a ha o ho with rfl | rfl | rfl | rfl
      · simp [g, h2, ho, J, Gl]
      · simp [g, h2, ho, J, Gl]
      · simp [g, h2, ho, J, Gl]
      · obtain ⟨e, he, h | h⟩ := h5 a ha ho
        · rw [h, only e he, o1] at ho; simp at ho
        · exact absurd (h.trans (congrArg Prod.snd (only e he))) h2

theorem two_connections (T : Prem) : ∃ G, (τ T).Completes G ∧ InteriorConnected G ∧
    sat (compInterp (τ T) G) Assign.empty Organization.Language.atMostOneOut ∧
      ∀ s, ¬ HomEquiv (compInterp (τ T) (J s)) (compInterp (τ T) G) := by
  refine ⟨_, completes_addEdge (J_completes T (base_mem_ΓT T)) (e := (10, 10)) (by simp [J, Gl]) (by simp [J, Gl]) ?_,
    ?_, ?_, ?_⟩
  · rcases T with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · intro a ha ho
    obtain ⟨e, he, h⟩ := (J_conditions base).2 a ha ho
    exact ⟨e, List.mem_cons_of_mem _ he, h⟩
  · rw [sat_atMostOneOut_iff]
    intro a _ b _ c _ hb hc
    have hb : (a, b) ∈ [(10, 10), (1, 11)] := hb
    have hc : (a, c) ∈ [(10, 10), (1, 11)] := hc
    simp at hb hc
    omega
  · rintro s ⟨-, ⟨f⟩⟩
    have := List.mem_singleton.1 (f.holds .edge [10, 10] (List.mem_cons_self ..))
    exact leafOf_ne_one s.land ((congrArg Prod.snd this).symm.trans (congrArg Prod.fst this))

theorem unconnected_interior (T : Prem) : ∃ G, (τ T).Completes G ∧ (∃! e, e ∈ G.E) ∧
    ∀ s ∈ ΓT T, ¬ HomEquiv (compInterp (τ T) (J s)) (compInterp (τ T) G) :=
  let ⟨G, _, hG, h1, _, hφ, h, hn⟩ := PossibleAnswers.exists_functional_completion T
  ⟨G, hG, h1, fun s hs e => hn s hs ((posEx_sat_iff_of_homEquiv e hφ).2 h)⟩

end Cascade.Organization.Rival.OneConnection
