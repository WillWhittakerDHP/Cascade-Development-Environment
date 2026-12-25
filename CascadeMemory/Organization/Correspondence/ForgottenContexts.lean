import CascadeMemory.Excursion.Pooling.PooledReach
import CascadeMemory.Organization.Correspondence.WalkRealization

/-!
# Testing label walks after a part of the bearers has been forgotten

The bearers are positions `P`, for example pairs of a body and a context, with steps `S` and labels `J`.  A map
`π : P → X` forgets part of a position.  What is left are the steps `push π S` and the labels `Forget π J`, and the
steps between labels computed from these include the transported steps (`transR_le_forget`).

A test by some relation `T` on labels that contains `transR J S` accepts only lists realized by the positions iff `T`
adds no step and `J` is walk exact for `S` (`test_sound_iff`); for the steps computed after forgetting this is
`forget_sound_iff`.  Neither condition implies the other: forgetting can join the target of one step to a label that it
has only in another context (`forgotten_step_added`), and it can realize a walk whose steps lie in different contexts
(`forgotten_walk_added`).  If the steps between positions depend only on the images, the test after forgetting accepts
only realized lists iff the labels left are walk exact (`forget_sound_pull_iff`).

If the labels do not depend on the context, there are no added steps (`transR_of_labels_factor`).  When the context may
change freely, realization is that by the pooled steps (`realized_freeStep_iff`); when a step keeps the context, it is
realization within one context (`RealizedWords.realized_sum_iff`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Organization.Correspondence.WalkRealization
open _root_.Organization.Correspondence RealizedWords Relation Cascade.Relational Excursion.Pooling

variable {P X O C : Type} {π : P → X} {J : P → O → Prop} {S : P → P → Prop} {T : X → X → Prop}

theorem test_sound_iff {T : O → O → Prop} (hT : transR J S ≤ T) :
    (∀ os : List O, os.IsChain T → Realized J S os) ↔ T ≤ transR J S ∧ WalkExact J S := by
  refine ⟨fun h => ⟨fun o o' ho => ?_, fun os hc => h os (hc.imp fun _ _ => hT _ _)⟩,
    fun ⟨h, hw⟩ os hc => hw os (hc.imp fun _ _ => h _ _)⟩
  exact (List.isChain_cons_cons.1 (h [o, o'] (.cons_cons ho (.singleton o'))).isChain).1

theorem transR_le_forget : transR J S ≤ transR (Forget π J) (push π S) :=
  fun _ _ ⟨p, q, hp, hq, h⟩ => ⟨π p, π q, ⟨p, rfl, hp⟩, ⟨q, rfl, hq⟩, p, q, rfl, rfl, h⟩

theorem realized_forget {os : List O} (h : Realized J S os) : Realized (Forget π J) (push π S) os := by
  obtain ⟨ps, h, hc⟩ := h
  exact ⟨ps.map π, List.forall₂_map_left_iff.2 (h.imp fun p _ hp => ⟨p, rfl, hp⟩),
    (List.isChain_map π).2 (hc.imp fun p q hpq => ⟨p, q, rfl, rfl, hpq⟩)⟩

theorem forget_sound_iff : (∀ os : List O, os.IsChain (transR (Forget π J) (push π S)) → Realized J S os) ↔
    transR (Forget π J) (push π S) ≤ transR J S ∧ WalkExact J S :=
  test_sound_iff transR_le_forget

theorem forget_sound_pull_iff :
    (∀ os : List O, os.IsChain (transR (Forget π J) (push π (pull π T))) → Realized J (pull π T) os) ↔
      WalkExact (Forget π J) T := by
  rw [forget_sound_iff, walkExact_pull_iff]
  refine and_iff_right fun o o' ⟨x, y, hx, hy, p, q, hp, hq, s⟩ => ?_
  rw [transR_pull]
  exact ⟨x, y, hx, hy, by subst hp hq; exact s⟩

theorem forgotten_step_added :
    let J : Fin 2 × Fin 2 → Fin 2 → Prop := fun p o => p.1 = o ∧ p.2 = o
    let S : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Prop := fun p q => p = (0, 1) ∧ q = (1, 1)
    WalkExact J S ∧ Realized (Forget Prod.fst J) (push Prod.fst S) [0, 1] ∧ ¬ transR J S 0 1 := by
  intro J S
  have h0 : ∀ o o', ¬ transR J S o o' := by unfold transR; decide
  refine ⟨walkExact_of_entered (fun o => ⟨(o, o), rfl, rfl⟩) fun _ _ _ _ _ _ _ _ h => (h0 _ _ h).elim, ?_, h0 0 1⟩
  exact ⟨[0, 1], .cons ⟨(0, 0), rfl, rfl, rfl⟩ (.cons ⟨(1, 1), rfl, rfl, rfl⟩ .nil),
    .cons_cons ⟨(0, 1), (1, 1), rfl, rfl, rfl, rfl⟩ (.singleton _)⟩

theorem forgotten_walk_added :
    let J : Fin 3 × Fin 2 → Fin 3 → Prop := fun p o => p.1 = o
    let S : Fin 3 × Fin 2 → Fin 3 × Fin 2 → Prop := fun p q => (p, q) ∈ [((0, 0), (1, 0)), ((1, 1), (2, 1))]
    transR (Forget Prod.fst J) (push Prod.fst S) ≤ transR J S ∧ WalkExact (Forget Prod.fst J) (push Prod.fst S) ∧
      ¬ WalkExact J S := by
  intro J S
  refine ⟨?_, walkExact_forall_iff.2 (fun o => ⟨o, ⟨(o, 0), rfl, rfl⟩, ?_⟩) _, fun h => ?_⟩
  · rintro _ _ ⟨_, _, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, p, q, hp, hq, h⟩
    exact ⟨p, q, hp, hq, h⟩
  · rintro _ ⟨_, rfl, h⟩
    exact h
  · exact absurd (realized_triple.1 (h [0, 1, 2] (.cons_cons ⟨(0, 0), (1, 0), rfl, rfl, by decide⟩
      (.cons_cons ⟨(1, 1), (2, 1), rfl, rfl, by decide⟩ (.singleton _))))) (by decide)

/-! ## Labels that do not depend on the context -/

theorem transR_of_labels_factor {K : X → O → Prop} (h : ∀ p o, J p o ↔ K (π p) o) :
    transR (Forget π J) (push π S) = transR J S := by
  funext o o'
  refine propext ⟨?_, transR_le_forget o o'⟩
  rintro ⟨_, _, ⟨p, hp, hpo⟩, ⟨q, hq, hqo⟩, p', q', rfl, rfl, s⟩
  exact ⟨p', q', (h _ _).2 (hp ▸ (h _ _).1 hpo), (h _ _).2 (hq ▸ (h _ _).1 hqo), s⟩

variable {L : X → O → Prop} {R : C → X → X → Prop}

theorem realized_freeStep_iff [Nonempty C] {os : List O} :
    Realized (fun p : X × C => L p.1) (fun p q => R p.2 p.1 q.1) os ↔ Realized L (PooledStep R) os := by
  have key : ∀ (os : List O) (x : X), Continues L (PooledStep R) x os →
      ∃ c, Continues (fun p : X × C => L p.1) (fun p q => R p.2 p.1 q.1) (x, c) os := by
    intro os
    induction os with
    | nil => exact fun x _ => ⟨Classical.arbitrary C, continues_nil _⟩
    | cons o os ih =>
      intro x h
      obtain ⟨y, ⟨c, hxy⟩, hy, h⟩ := continues_cons.1 h
      obtain ⟨d, h⟩ := ih y h
      exact ⟨c, continues_cons.2 ⟨(y, d), hxy, hy, h⟩⟩
  constructor
  · rintro ⟨ps, h, hc⟩
    exact ⟨ps.map Prod.fst, List.forall₂_map_left_iff.2 h, (List.isChain_map _).2 (hc.imp fun p _ h => ⟨p.2, h⟩)⟩
  · intro h
    cases os with
    | nil => exact realized_nil
    | cons o os =>
      obtain ⟨x, hx, h⟩ := realized_cons.1 h
      obtain ⟨c, h⟩ := key os x h
      exact realized_cons.2 ⟨(x, c), hx, h⟩

end Cascade.Organization.Correspondence.WalkRealization
