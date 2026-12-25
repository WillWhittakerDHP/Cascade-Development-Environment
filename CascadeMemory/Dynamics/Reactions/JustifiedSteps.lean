import CascadeMemory.Dynamics.Reactions.OrthogonalSteps

/-!
# Justified transition steps, their emissions, and constructive statuses

A Pnueli–Shalev step is a set of transitions that is consistent and inseparable. It is the least fixed point of
the enabling map with its negative guards and conflicts read off the step itself (`justified_iff`). Without
conflict the emitted events determine the step, and the reaction determines which emission sets are justified
once positive and negative guards read separate arguments (`justified_iff_of_conflictFree`); with positive
guards only there is exactly one justified step, the one of the least consistent emission set
(`justified_iff_of_positive`). With conflict the emissions do not determine the step (`conflict_same_emissions`), with
negative guards several steps may be justified (`negative_two_justified`), and the emission reaction alone does not
determine whether any step is justified (`reaction_not_determines_justified`).

Propagating established presence and absence from the external events, as in constructive Esterel, is stricter:
if it settles every signal of a conflict-free system there is exactly one justified step and it has those
statuses (`justified_iff_of_settled`). Without external events it settles nothing if every signal is emitted by some
transition and every transition has a guard (`statuses_eq_bot_of_guarded`), as for `f / f`, although there the empty
step is justified (`Selfish.statuses_empty`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

/-- Transitions with positive and negative event guards, emitted (broadcast) events, and conflict. -/
structure Transitions (T Ev : Type) where
  pos : T → Set Ev
  neg : T → Set Ev
  act : T → Set Ev
  conflict : T → T → Prop := fun _ _ => False

namespace Transitions

variable {T Ev : Type} (M : Transitions T Ev) (E : Set Ev)

/-- The events emitted by a set of transitions. -/
def emit : Set T →o Set Ev := ⟨fun S => ⋃ t ∈ S, M.act t, fun _ _ h => Set.biUnion_subset_biUnion_left h⟩

/-- The transitions whose positive guards hold at `X` and whose negative guards hold at `N`. -/
def fires (N : Set Ev) : Set Ev →o Set T :=
  ⟨fun X => {t | M.pos t ⊆ X ∧ Disjoint (M.neg t) N}, fun _ _ h _ ht => ⟨ht.1.trans h, ht.2⟩⟩

/-- The transitions enabled by a set `S` taken in the same step: triggered by the external events and the emissions
of `S`, and in conflict with no other member of `S`. -/
def enabled (S : Set T) : Set T :=
  {t | t ∈ M.fires (E ∪ M.emit S) (E ∪ M.emit S) ∧ ∀ s ∈ S, s ≠ t → ¬ M.conflict s t}

/-- A Pnueli–Shalev step: `S` enables exactly itself, and every proper part of it enables a further member. -/
def Justified (S : Set T) : Prop :=
  M.enabled E S = S ∧ ∀ S' ⊂ S, (M.enabled E S' ∩ (S \ S')).Nonempty

/-- Enabling with the negative guards and conflicts read at a fixed set `S`. -/
def enabledAt (S : Set T) : Set T →o Set T :=
  ⟨fun S' => {t | t ∈ M.fires (E ∪ M.emit S) (E ∪ M.emit S') ∧ ∀ s ∈ S, s ≠ t → ¬ M.conflict s t},
    fun _ _ h _ ht => ⟨(M.fires _).mono (Set.union_subset_union_right E (M.emit.mono h)) ht.1, ht.2⟩⟩

variable {M E}

theorem justified_iff {S : Set T} : M.Justified E S ↔ S = (M.enabledAt E S).lfp := by
  constructor
  · rintro ⟨hS, h⟩
    refine (((M.enabledAt E S).lfp_le hS.le).eq_or_ssubset.resolve_right fun hlt => ?_).symm
    obtain ⟨t, ht, htS, hn⟩ := h _ hlt
    rw [← hS] at htS
    exact hn ((M.enabledAt E S).map_lfp.le ⟨⟨ht.1.1, htS.1.2⟩, htS.2⟩)
  · intro h
    have hS : M.enabled E S = S := by
      have := (M.enabledAt E S).map_lfp
      rwa [← h] at this
    refine ⟨hS, fun S' hlt => by_contra fun hn => hlt.2 ?_⟩
    refine h.le.trans ((M.enabledAt E S).lfp_le fun t ht => by_contra fun hc => hn ⟨t, ⟨⟨ht.1.1, ?_⟩, ?_⟩, ?_, hc⟩)
    · exact ht.1.2.mono_right (Set.union_subset_union_right E (M.emit.mono hlt.1))
    · exact fun s hs => ht.2 s (hlt.1 hs)
    · exact hS ▸ (M.enabledAt E S).mono hlt.1 ht

/-- The emission reaction at `E`, with the negative guards read at the emissions `N`. -/
def response (M : Transitions T Ev) (E N : Set Ev) : Set Ev →o Set Ev :=
  stepHom (fun X => M.emit (M.fires (E ∪ N) X)) (M.emit.mono.comp (M.fires _).mono) E

theorem justified_iff_of_conflictFree (hc : ∀ s t, ¬ M.conflict s t) {S : Set T} :
    M.Justified E S ↔ S = M.fires (E ∪ M.emit S) (E ∪ M.emit S) ∧ M.emit S = (M.response E (M.emit S)).lfp := by
  let g : Set Ev →o Set T := (M.fires (E ∪ M.emit S)).comp ⟨(E ∪ ·), fun _ _ => Set.union_subset_union_right E⟩
  have e : M.enabledAt E S = g.comp M.emit := by ext; simp [enabledAt, g, hc]; rfl
  rw [justified_iff, e]
  constructor
  · intro h
    have hr : M.emit S = (M.response E (M.emit S)).lfp := (congrArg M.emit h).trans (M.emit.map_lfp_comp g)
    exact ⟨h.trans ((g.map_lfp_comp M.emit).symm.trans (congrArg g hr.symm)), hr⟩
  · rintro ⟨h, hr⟩
    exact h.trans ((congrArg g hr).trans (g.map_lfp_comp M.emit))

theorem justified_iff_of_positive (hc : ∀ s t, ¬ M.conflict s t) (hn : ∀ t, M.neg t = ∅) {S : Set T} :
    (M.Justified E S ↔ S = M.fires ∅ (E ∪ (M.response E ∅).lfp)) ∧
      M.emit (M.fires ∅ (E ∪ (M.response E ∅).lfp)) = (M.response E ∅).lfp := by
  have hf (N) : M.fires N = M.fires ∅ := by ext; simp [fires, hn]
  have hr (N) : M.response E N = M.response E ∅ := by
    ext G : 2; exact congrArg (fun h => M.emit (h (E ∪ G))) ((hf _).trans (hf _).symm)
  have hl : M.emit (M.fires ∅ (E ∪ (M.response E ∅).lfp)) = (M.response E ∅).lfp := by
    rw [← hf (E ∪ ∅)]; exact (M.response E ∅).map_lfp
  rw [justified_iff_of_conflictFree hc, hf, hr]
  refine ⟨⟨fun h => h.2 ▸ h.1, fun h => ?_⟩, hl⟩
  have : M.emit S = (M.response E ∅).lfp := by rw [h, hl]
  exact ⟨this ▸ h, this⟩

/-- One round of propagating established presences (first) and absences (second), as in constructive Esterel: an
event is present if it is external or emitted by a transition whose guards are established, and absent if it is not
external and every transition emitting it has a guard established to fail. -/
def statuses (M : Transitions T Ev) (E : Set Ev) : Set Ev × Set Ev →o Set Ev × Set Ev where
  toFun K := (E ∪ M.emit {t | M.pos t ⊆ K.1 ∧ M.neg t ⊆ K.2},
    {e | e ∉ E ∧ ∀ t, e ∈ M.act t → (M.pos t ∩ K.2).Nonempty ∨ (M.neg t ∩ K.1).Nonempty})
  monotone' _ _ h := ⟨Set.union_subset_union_right E (M.emit.mono fun _ ht => ⟨ht.1.trans h.1, ht.2.trans h.2⟩),
    fun _ he => ⟨he.1, fun t ht => (he.2 t ht).imp (·.mono (Set.inter_subset_inter_right _ h.2))
      (·.mono (Set.inter_subset_inter_right _ h.1))⟩⟩

theorem mem_emit {S : Set T} {e : Ev} : e ∈ M.emit S ↔ ∃ t ∈ S, e ∈ M.act t := by
  change e ∈ ⋃ t ∈ S, M.act t ↔ _; simp

theorem statuses_sound (hc : ∀ s t, ¬ M.conflict s t) {S : Set T} (hS : M.enabled E S = S) :
    (M.statuses E).lfp ≤ (E ∪ M.emit S, (E ∪ M.emit S)ᶜ) := by
  refine (M.statuses E).lfp_le ⟨Set.union_subset_union_right E (M.emit.mono fun t ht => ?_), ?_⟩
  · rw [← hS]
    exact ⟨⟨ht.1, Set.subset_compl_iff_disjoint_right.1 ht.2⟩, fun s _ _ => hc s t⟩
  · rintro e ⟨heE, he⟩ (h | h)
    · exact heE h
    obtain ⟨t, ht, hte⟩ := mem_emit.1 h
    rw [← hS] at ht
    rcases he t hte with ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩
    exacts [hx' (ht.1.1 hx), Set.disjoint_left.1 ht.1.2 hx hx']

theorem justified_iff_of_settled (hc : ∀ s t, ¬ M.conflict s t) {K : Set Ev × Set Ev}
    (hK : K = (M.statuses E).lfp) (h : ∀ e, e ∈ K.1 ∨ e ∈ K.2) {S : Set T} :
    M.Justified E S ↔ S = M.fires K.1 K.1 := by
  have hfix : M.statuses E K = K := hK ▸ (M.statuses E).map_lfp
  have h1 := Set.ext_iff.1 (congrArg Prod.fst hfix)
  have h2 := Set.ext_iff.1 (congrArg Prod.snd hfix)
  constructor
  · intro hS
    obtain ⟨l1, l2⟩ := hK ▸ statuses_sound hc hS.1
    have : E ∪ M.emit S = K.1 := Set.Subset.antisymm (fun e he => (h e).resolve_right fun h' => l2 h' he) l1
    exact this ▸ ((justified_iff_of_conflictFree hc).1 hS).1
  rintro rfl
  have hdis : Disjoint K.1 K.2 := by
    suffices ∀ a : Set Ev × Set Ev, a = (M.statuses E).lfp → Disjoint a.1 K.2 ∧ Disjoint a.2 K.1 from (this K hK).1
    rintro _ rfl
    refine (M.statuses E).lfp_induction (p := fun a => Disjoint a.1 K.2 ∧ Disjoint a.2 K.1) ?_ ?_
    · simp only [Set.disjoint_left]
      rintro a ⟨ha, hb⟩ -
      refine ⟨fun e he hk => ?_, fun e he hk => ?_⟩
      · obtain ⟨hE, hk⟩ := (h2 e).2 hk
        obtain ⟨t, ht, hte⟩ := mem_emit.1 (he.resolve_left hE)
        rcases hk t hte with ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩
        exacts [ha (ht.1 hx) hx', hb (ht.2 hx) hx']
      · obtain ⟨t, ht, hte⟩ := mem_emit.1 (((h1 e).2 hk).resolve_left he.1)
        rcases he.2 t hte with ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩
        exacts [hb hx' (ht.1 hx), ha hx' (ht.2 hx)]
    · simp only [Set.disjoint_left, Prod.fst_sSup, Prod.snd_sSup, Set.sSup_eq_sUnion, Set.mem_sUnion]
      exact fun s hs => ⟨fun e ⟨_, ⟨a, ha, rfl⟩, he⟩ => (hs a ha).1 he, fun e ⟨_, ⟨a, ha, rfl⟩, he⟩ => (hs a ha).2 he⟩
  have hneg {t} : M.neg t ⊆ K.2 ↔ Disjoint (M.neg t) K.1 :=
    ⟨fun h' => (hdis.mono_right h').symm, fun h' x hx => (h x).resolve_left (Set.disjoint_left.1 h' hx)⟩
  have hfire : M.fires K.1 K.1 = {t | M.pos t ⊆ K.1 ∧ M.neg t ⊆ K.2} := by ext t; simp only [hneg]; rfl
  have hE : E ∪ M.emit (M.fires K.1 K.1) = K.1 := by rw [hfire]; exact congrArg Prod.fst hfix
  refine (justified_iff_of_conflictFree hc).2 ⟨by rw [hE], Set.Subset.antisymm ?_ ?_⟩
  · set L := (M.response E (M.emit (M.fires K.1 K.1))).lfp with hL
    have hLfix : M.emit (M.fires K.1 (E ∪ L)) = L := by
      have := (M.response E (M.emit (M.fires K.1 K.1))).map_lfp
      change M.emit (M.fires (E ∪ M.emit (M.fires K.1 K.1)) (E ∪ L)) = L at this
      rwa [hE] at this
    have hKL : K.1 ⊆ E ∪ L := by
      suffices ∀ a : Set Ev × Set Ev, a = (M.statuses E).lfp → a.1 ⊆ E ∪ L from this K hK
      rintro _ rfl
      refine (M.statuses E).lfp_induction (p := fun a => a.1 ⊆ E ∪ L) (fun a ha hle => ?_) fun s hs => ?_
      · refine Set.union_subset_union_right E ((M.emit.mono fun t ht => ?_).trans hLfix.le)
        exact ⟨ht.1.trans ha, hneg.1 (ht.2.trans (hK ▸ hle.2))⟩
      · simpa [Prod.fst_sSup] using hs
    exact (M.emit.mono ((M.fires K.1).mono hKL)).trans hLfix.le
  · refine OrderHom.lfp_le _ ?_
    change M.emit (M.fires (E ∪ M.emit (M.fires K.1 K.1)) (E ∪ M.emit (M.fires K.1 K.1))) ⊆ _
    rw [hE]

theorem statuses_eq_bot_of_guarded (hg : ∀ t, (M.pos t ∪ M.neg t).Nonempty) (he : ∀ e, ∃ t, e ∈ M.act t) :
    (M.statuses ∅).lfp = (∅, ∅) := by
  refine le_bot_iff.1 ((M.statuses ∅).lfp_le ⟨?_, fun e h => ?_⟩)
  · rintro e (h | h)
    · exact h
    obtain ⟨t, ht, -⟩ := mem_emit.1 h
    exact ((hg t).ne_empty (Set.subset_empty_iff.1 (Set.union_subset ht.1 ht.2))).elim
  · obtain ⟨t, ht⟩ := he e
    rcases h.2 t ht with ⟨_, -, h⟩ | ⟨_, -, h⟩ <;> exact h.elim

/-! ## What emissions and reactions do not determine -/

theorem conflict_same_emissions : ∃ (M : Transitions Bool Bool) (E : Set Bool),
    M.Justified E {false} ∧ M.Justified E {true} ∧ M.emit {false} = M.emit {true} := by
  refine ⟨⟨fun _ => {false}, fun _ => ∅, fun _ => {true}, fun s t => s ≠ t⟩, {false}, ?_, ?_, by simp [emit]⟩
  all_goals
    refine ⟨by ext t; cases t <;> simp [enabled, fires], fun S' h => ?_⟩
    rw [Set.ssubset_singleton_iff.1 h]
    simp [enabled, fires, Set.Nonempty]

theorem negative_two_justified : ∃ M : Transitions Bool Bool, (∀ s t, ¬ M.conflict s t) ∧
    ∀ t, M.Justified ∅ {t} := by
  refine ⟨⟨fun _ => ∅, fun t => {t}, fun t => {!t}, fun _ _ => False⟩, by simp, fun t => ⟨?_, fun S' h => ?_⟩⟩
  · ext s; cases s <;> cases t <;> simp [enabled, fires, emit]
  · rw [Set.ssubset_singleton_iff.1 h]
    simp [enabled, fires, emit, Set.Nonempty]

theorem reaction_not_determines_justified : ∃ M M' : Transitions Bool Unit,
    (∀ X, M.emit (M.fires X X) = M'.emit (M'.fires X X)) ∧ (∃ S, M.Justified ∅ S) ∧ ∀ S, ¬ M'.Justified ∅ S := by
  refine ⟨⟨fun _ => ∅, fun _ => ∅, fun _ => {()}, fun _ _ => False⟩,
    ⟨fun t => if t then {()} else ∅, fun t => if t then ∅ else {()}, fun _ => {()}, fun _ _ => False⟩, ?_,
    ⟨_, (justified_iff_of_positive (by simp) (by simp)).1.2 rfl⟩, fun S hS => ?_⟩
  · intro X
    ext ⟨⟩
    rw [mem_emit, mem_emit]
    refine ⟨fun _ => ?_, fun _ => ⟨true, ⟨by simp, by simp⟩, rfl⟩⟩
    by_cases h : () ∈ X
    exacts [⟨true, ⟨by simpa using h, by simp⟩, rfl⟩, ⟨false, ⟨by simp, by simpa using h⟩, rfl⟩]
  · have mem t := Set.ext_iff.1 hS.1 t
    have hne : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
      have := mem false; subst h; simp [enabled, fires, emit] at this
    have hf : false ∉ S := fun h => by have := (mem false).2 h; simp [enabled, fires, emit, hne] at this
    obtain ⟨t, ht, htS, -⟩ := hS.2 ∅ (Set.empty_ssubset.2 hne)
    cases t
    exacts [hf htS, by simp [enabled, fires, emit] at ht]

end Transitions

/-- The self-triggering rule `f / f`. -/
def Selfish.rule : Transitions Unit Unit := ⟨fun _ => {()}, fun _ => ∅, fun _ => {()}, fun _ _ => False⟩

theorem Selfish.statuses_empty :
    (∀ X, Selfish.rule.emit (Selfish.rule.fires X X) = Selfish.F X) ∧ Selfish.rule.Justified ∅ ∅ ∧
      (Selfish.rule.statuses ∅).lfp = (∅, ∅) := by
  refine ⟨fun X => ?_, ⟨?_, fun S h => (h.2 (Set.empty_subset S)).elim⟩, ?_⟩
  · ext ⟨⟩; simp [rule, F, Transitions.emit, Transitions.fires]
  · simp [rule, Transitions.enabled, Transitions.emit, Transitions.fires]
  · exact Transitions.statuses_eq_bot_of_guarded (by simp [rule]) fun _ => ⟨(), rfl⟩

end Cascade.Dynamics.Reactions
