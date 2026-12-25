import CascadeMemory.Inquiry.Schema.Silence

/-!
# When a schema only restates the question

Read on the pairs of an admissible situation and an outcome it predicts, a schema restates the question exactly when it
is a coarsest resolving schema (`restates_graph_iff_coarsest`).  This is more than restating through every selection: it
also asks each admissible situation to predict at most one outcome (`restates_graph_iff_selections`,
`selections_not_graph`).  The flag computed from the slices of a schema uses the reading on pairs
(`Flags.restates_flag_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Bridge.Rel

open Cascade.Observation (Resolves Restates)

variable {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A}

theorem restates_graph_iff_coarsest :
    Restates {p : W × O | Adm p.1 ∧ P p.1 p.2} Prod.snd (fun p => ans p.1) ↔
      AllResolve Adm P ans ∧ ∀ (O' : Type) (P' : W → O' → Prop), AllResolve Adm P' ans →
        ∀ w w' c, Adm w → Adm w' → P' w c → P' w' c → ∀ o o', P w o → P w' o' → o = o' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun O' P' h w w' c hw hw' hc hc' o o' hp hp' =>
      h2 (w, o) ⟨hw, hp⟩ (w', o') ⟨hw', hp'⟩ (h c _ _ ⟨w, hw, rfl, hc⟩ ⟨w', hw', rfl, hc'⟩)⟩
    rintro o _ _ ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    exact h1 (w, o) ⟨hw, hp⟩ (w', o) ⟨hw', hp'⟩ rfl
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun p hp p' hp' he => h2 A (fun w a => ans w = a) ?_ p.1 p'.1 _ hp.1 hp'.1 he rfl _ _ hp.2 hp'.2⟩
    · rintro ⟨w, o⟩ hp ⟨w', _⟩ hp' rfl
      exact h1 o _ _ ⟨w, hp.1, rfl, hp.2⟩ ⟨w', hp'.1, rfl, hp'.2⟩
    · rintro _ _ _ ⟨w, _, rfl, rfl⟩ ⟨w', _, rfl, h⟩; exact h.symm

theorem restates_graph_iff_selections :
    Restates {p : W × O | Adm p.1 ∧ P p.1 p.2} Prod.snd (fun p => ans p.1) ↔
      (∀ obs, Rel.Selection Adm P obs → Restates (Dom Adm P) obs ans) ∧
        ∀ w, Adm w → ∀ o o', P w o → P w o' → o = o' := by
  constructor
  · rintro ⟨h1, h2⟩
    have mem : ∀ obs, Rel.Selection Adm P obs → ∀ w ∈ Dom Adm P, Adm w ∧ P w (obs w) :=
      fun obs hs w hw => ⟨hw.1, hs w hw.1 hw.2⟩
    exact ⟨fun obs hs => ⟨fun w hw w' hw' he => h1 (w, _) (mem obs hs w hw) (w', _) (mem obs hs w' hw') he,
      fun w hw w' hw' he => h2 (w, _) (mem obs hs w hw) (w', _) (mem obs hs w' hw') he⟩,
      fun w hw o o' hp hp' => h2 (w, o) ⟨hw, hp⟩ (w, o') ⟨hw, hp'⟩ rfl⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ p : W × O, ∃ obs, Rel.Selection Adm P obs ∧
        ∀ q : W × O, Adm q.1 ∧ P q.1 q.2 → obs q.1 = q.2 := fun p =>
      have : Nonempty O := ⟨p.2⟩
      let ⟨obs, hs⟩ := exists_selection Adm P
      ⟨obs, hs, fun q hq => h2 _ hq.1 _ _ (hs _ hq.1 ⟨_, hq.2⟩) hq.2⟩
    constructor <;> intro p hp q hq he <;> obtain ⟨obs, hs, e⟩ := key p
    · exact (h1 _ hs).1 p.1 ⟨hp.1, _, hp.2⟩ q.1 ⟨hq.1, _, hq.2⟩ ((e p hp).trans (he.trans (e q hq).symm))
    · exact (e p hp).symm.trans (((h1 _ hs).2 p.1 ⟨hp.1, _, hp.2⟩ q.1 ⟨hq.1, _, hq.2⟩ he).trans (e q hq))

theorem selections_not_graph :
    let P : Unit → Bool → Prop := fun _ _ => True
    (∀ obs, Rel.Selection (fun _ => True) P obs → Restates (Dom (fun _ => True) P) obs id) ∧
      ¬ Restates {p : Unit × Bool | True ∧ P p.1 p.2} Prod.snd (fun p => id p.1) := by
  refine ⟨fun _ _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun h => ?_⟩
  exact absurd (h.2 ((), true) ⟨trivial, trivial⟩ ((), false) ⟨trivial, trivial⟩ rfl) (by decide)

end Cascade.Inquiry.Schema.Bridge.Rel
