import Research.B005.RestrictionFutures
import Research.B003.Refinement

/-!
# B005 — compression of restriction futures

Research Lean (not adopted), commission B005, participant formalizer-5, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Builds on `Research/B005/RestrictionFutures.lean` (unchanged).
-/

namespace B005.Compression

open Inquiry.Resolution B004.OverlapResolution B005.RestrictionFutures

/-! ## K1. Partition issues: no compression -/

section K1

variable {W B : Type}

/-- **K1, key step.** An unresolved family is determined by its residual-pair catalogue: any family
with the same catalogue contains it. -/
theorem subset_of_Delta_subset (q : W → B) {Γ Γ' : Set W} (hΓ : Γ ∉ partIssue q)
    (hD : Delta q Γ ⊆ Delta q Γ') : Γ ⊆ Γ' := by
  intro z hz
  have : ∃ x ∈ Γ, q z ≠ q x := by
    by_contra h
    push Not at h
    exact hΓ ⟨q z, fun w hw => (h w hw).symm⟩
  obtain ⟨x, hx, hzx⟩ := this
  exact (hD (show (z, x) ∈ Delta q Γ from ⟨hz, hx, hzx⟩)).1

/-- **K1.** If `Γ` is unresolved and `Δ q Γ = Δ q Γ'`, then `Γ = Γ'`. -/
theorem eq_of_Delta_eq (q : W → B) {Γ Γ' : Set W} (hΓ : Γ ∉ partIssue q)
    (hD : Delta q Γ = Delta q Γ') : Γ = Γ' := by
  have hΓ' : Γ' ∉ partIssue q := fun h =>
    hΓ (((rfut_partIssue_iff q Γ Γ').2 hD).report.2 h)
  exact Set.Subset.antisymm (subset_of_Delta_subset q hΓ hD.subset)
    (subset_of_Delta_subset q hΓ' hD.symm.subset)

/-- **K1, classes.** The future classes of a partition issue under arbitrary evidence: each
unresolved family alone, and the class of all resolved families.  Exact, with no hypothesis on `W`,
`B` or the families (the empty family and empty `B` included). -/
theorem rfut_partIssue_iff_eq_or_resolved (q : W → B) (Γ Γ' : Set W) :
    RFut (partIssue q) Γ Γ' ↔ Γ = Γ' ∨ (Γ ∈ partIssue q ∧ Γ' ∈ partIssue q) := by
  constructor
  · intro h
    by_cases hΓ : Γ ∈ partIssue q
    · exact Or.inr ⟨hΓ, h.report.1 hΓ⟩
    · exact Or.inl (eq_of_Delta_eq q hΓ ((rfut_partIssue_iff q Γ Γ').1 h))
  · rintro (rfl | ⟨h1, h2⟩)
    · exact (rfut_equivalence _).refl _
    · rw [rfut_partIssue_iff, ((mem_partIssue_iff_Delta_general q Γ).1 h1).2,
        ((mem_partIssue_iff_Delta_general q Γ').1 h2).2]

/-- Boundary: with `B` empty, no family resolves, so every class is a singleton (here `W` is then
empty too, and the only family is `∅`). -/
theorem partIssue_empty_answers [IsEmpty B] (q : W → B) (Γ : Set W) : Γ ∉ partIssue q :=
  fun ⟨b, _⟩ => isEmptyElim b

/-- Boundary: with some answer, the empty family is resolved, so it lies in the resolved class. -/
theorem empty_mem_partIssue [Nonempty B] (q : W → B) : (∅ : Set W) ∈ partIssue q :=
  ⟨Classical.arbitrary B, fun _ h => h.elim⟩

end K1

/-! ## K2. Compression: redundant situations, the obstruction core -/

section K2

variable {W : Type}

/-- **K2, one situation, exact.** Adding a new situation `m` keeps the future iff it never changes
the report of a part of `Γ`. -/
theorem rfut_insert_iff {I : Issue W} {Γ : Set W} {m : W} (hm : m ∉ Γ) :
    RFut I Γ (insert m Γ) ↔ ∀ T ⊆ Γ, (T ∈ I ↔ insert m T ∈ I) := by
  constructor
  · intro h T hT
    have h1 : Γ ∩ insert m T = T := by
      ext w
      constructor
      · rintro ⟨hw, rfl | hw'⟩
        · exact absurd hw hm
        · exact hw'
      · intro hw; exact ⟨hT hw, Or.inr hw⟩
    have h2 : insert m Γ ∩ insert m T = insert m T :=
      Set.inter_eq_right.2 (Set.insert_subset_insert hT)
    have := h (insert m T)
    rwa [h1, h2] at this
  · intro h E
    by_cases hmE : m ∈ E
    · rw [Set.insert_inter_of_mem hmE]
      exact h _ Set.inter_subset_left
    · rw [Set.insert_inter_of_notMem hmE]

/-- **K2, mention-some.** A situation that has some acceptable response and accepts every response
acceptable somewhere in `Γ` is redundant: adding it to `Γ` does not change the future. -/
theorem rfut_mentionSome_insert_of_absorbs {A : Type} (R : W → A → Prop) {Γ : Set W} {m : W}
    (hm0 : ∃ a, R m a) (hm : ∀ a, (∃ w ∈ Γ, R w a) → R m a) :
    RFut (mentionSome R) Γ (insert m Γ) := by
  by_cases hmΓ : m ∈ Γ
  · rw [Set.insert_eq_of_mem hmΓ]; exact (rfut_equivalence _).refl _
  rw [rfut_insert_iff hmΓ]
  intro T hT
  constructor
  · rintro ⟨a, ha⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · obtain ⟨b, hb⟩ := hm0
      exact ⟨b, fun v hv => by rcases hv with rfl | hv; exacts [hb, hv.elim]⟩
    · exact ⟨a, fun v hv => by
        rcases hv with rfl | hv
        exacts [hm a ⟨w, hT hw, ha w hw⟩, ha v hv]⟩
  · exact mentionSome_down R _ _ (Set.subset_insert m T)

theorem Obs_mono {I : Issue W} {Γ Γ' : Set W} (h : Γ ⊆ Γ') : Obs I Γ ⊆ Obs I Γ' :=
  fun _ hS => ⟨hS.1.trans h, hS.2⟩

theorem obsComplete_mono {I : Issue W} {Γ Γ' : Set W} (hc : ObsComplete I Γ') (h : Γ ⊆ Γ') :
    ObsComplete I Γ :=
  fun T hT hTI => hc T (hT.trans h) hTI

/-- **K2, general compression.** For a downward-closed issue and an obstruction-complete `Γ`, any
`Γ₀ ⊆ Γ` containing every obstruction of `Γ` has the same future as `Γ`. -/
theorem rfut_of_subset_of_Obs {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ₀ Γ : Set W} (hsub : Γ₀ ⊆ Γ) (hc : ObsComplete I Γ) (hobs : ∀ S ∈ Obs I Γ, S ⊆ Γ₀) :
    RFut I Γ₀ Γ := by
  rw [rfut_iff_Obs_eq hdown (obsComplete_mono hc hsub) hc]
  exact Set.Subset.antisymm (Obs_mono hsub) fun S hS => ⟨hobs S hS, hS.2⟩

/-- **K2, one situation.** A situation lying in no obstruction inside `Γ` can be removed. -/
theorem rfut_diff_singleton {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ : Set W} {m : W} (hc : ObsComplete I Γ) (hm : ∀ S ∈ Obs I Γ, m ∉ S) :
    RFut I (Γ \ {m}) Γ :=
  rfut_of_subset_of_Obs hdown Set.sdiff_subset hc fun S hS _x hx =>
    ⟨hS.1 hx, fun e => hm S hS ((Set.mem_singleton_iff.1 e) ▸ hx)⟩

/-- The obstruction core of `Γ`: the union of the obstructions inside `Γ`. -/
def core (I : Issue W) (Γ : Set W) : Set W := ⋃₀ Obs I Γ

theorem core_subset (I : Issue W) (Γ : Set W) : core I Γ ⊆ Γ :=
  Set.sUnion_subset fun _ hS => hS.1

/-- **K2.** Every obstruction-complete family has the future of its obstruction core. -/
theorem rfut_core {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ : Set W}
    (hc : ObsComplete I Γ) : RFut I (core I Γ) Γ :=
  rfut_of_subset_of_Obs hdown (core_subset I Γ) hc fun _ hS => Set.subset_sUnion_of_mem hS

/-- The core is a future invariant (no hypothesis). -/
theorem core_eq_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') : core I Γ = core I Γ' := by
  unfold core; rw [Obs_eq_of_rfut h]

/-- **K2, least element.** The core is contained in every family of the future class (no
hypothesis); with downward closure and obstruction-completeness it lies in the class, so it is the
least element of the class. -/
theorem core_subset_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') : core I Γ ⊆ Γ' := by
  rw [core_eq_of_rfut h]; exact core_subset I Γ'

/-- **K2, singleton classes.** For a downward-closed finitary issue, the future class of `Γ` is
`{Γ}` iff (a) every situation of `Γ` lies in an obstruction inside `Γ`, and (b) every situation
outside `Γ` lies in an obstruction inside `insert w Γ` (so adding it changes the future).  Clause
(a) alone does not suffice: see `triStar_core_not_singleton`. -/
theorem rfut_class_singleton_iff {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hI : Finitary I) (Γ : Set W) :
    (∀ Γ', RFut I Γ Γ' → Γ' = Γ) ↔
      core I Γ = Γ ∧ ∀ w ∉ Γ, ∃ S ∈ Obs I (insert w Γ), w ∈ S := by
  constructor
  · intro h
    refine ⟨h _ ((rfut_equivalence I).symm (rfut_core hdown (obsComplete_of_finitary hI Γ))),
      fun w hw => ?_⟩
    by_contra hno
    push Not at hno
    have hr : RFut I Γ (insert w Γ) :=
      rfut_of_subset_of_Obs hdown (Set.subset_insert w Γ) (obsComplete_of_finitary hI _)
        fun S hS x hx => (hS.1 hx).resolve_left fun e => hno S hS (e ▸ hx)
    exact hw ((h _ hr) ▸ Set.mem_insert w Γ)
  · rintro ⟨hcore, hext⟩ Γ' h
    have hsub : Γ ⊆ Γ' := by have := core_subset_of_rfut h; rwa [hcore] at this
    refine Set.Subset.antisymm (fun w hw' => ?_) hsub
    by_contra hw
    obtain ⟨S, hS, hwS⟩ := hext w hw
    have hS' : S ∈ Obs I Γ' := ⟨hS.1.trans (Set.insert_subset hw' hsub), hS.2⟩
    rw [← Obs_eq_of_rfut h] at hS'
    exact hw (hS'.1 hwS)

/-- The `←` direction needs no finitarity. -/
theorem rfut_class_singleton_of {I : Issue W} {Γ : Set W} (hcore : core I Γ = Γ)
    (hext : ∀ w ∉ Γ, ∃ S ∈ Obs I (insert w Γ), w ∈ S) : ∀ Γ', RFut I Γ Γ' → Γ' = Γ := by
  intro Γ' h
  have hsub : Γ ⊆ Γ' := by have := core_subset_of_rfut h; rwa [hcore] at this
  refine Set.Subset.antisymm (fun w hw' => ?_) hsub
  by_contra hw
  obtain ⟨S, hS, hwS⟩ := hext w hw
  have hS' : S ∈ Obs I Γ' := ⟨hS.1.trans (Set.insert_subset hw' hsub), hS.2⟩
  rw [← Obs_eq_of_rfut h] at hS'
  exact hw (hS'.1 hwS)

end K2

/-! ### K2, the example: the triangle plus a universally acceptable situation -/

section K2Example

/-- Situations `0,1,2` form the triangle (`{0,1}`, `{1,2}`, `{2,0}`); situation `3` accepts every
response. -/
def TriStar (m : Fin 4) (a : Fin 3) : Prop := m = 3 ∨ a.val = m.val ∨ a.val = (m.val + 1) % 3

instance : DecidableRel TriStar := fun m a => by unfold TriStar; infer_instance

/-- The triangle family `{0,1,2}`. -/
def triΓ : Set (Fin 4) := {w | w ≠ 3}

theorem isIssue_TriStar : IsIssue (mentionSome TriStar) :=
  (isIssue_mentionSome_iff TriStar).2 ⟨⟨0⟩, by decide⟩

theorem triΓ_obstruction : IsObstruction (mentionSome TriStar) triΓ := by
  refine ⟨?_, fun T hT => ?_⟩
  · rintro ⟨a, ha⟩
    have key : ∀ a : Fin 3, ∃ w : Fin 4, w ≠ 3 ∧ ¬ TriStar w a := by decide
    obtain ⟨w, hw3, hw⟩ := key a
    exact hw (ha w hw3)
  · obtain ⟨z, hzΓ, hzT⟩ := Set.exists_of_ssubset hT
    have key : ∀ z : Fin 4, z ≠ 3 → ∃ a, ∀ w : Fin 4, w ≠ 3 → w ≠ z → TriStar w a := by decide
    obtain ⟨a, ha⟩ := key z hzΓ
    exact ⟨a, fun w hw => ha w (hT.1 hw) (fun e => hzT (e ▸ hw))⟩

theorem insert_triΓ : insert 3 triΓ = Set.univ := by
  ext w; by_cases h : w = 3 <;> simp [triΓ, h]

/-- **K2, example.** `{0,1,2}` and `{0,1,2,3}` are both unresolved, different, and have the same
future under arbitrary evidence. -/
theorem triStar_compresses :
    triΓ ∉ mentionSome TriStar ∧ (Set.univ : Set (Fin 4)) ∉ mentionSome TriStar ∧
      triΓ ≠ Set.univ ∧ RFut (mentionSome TriStar) triΓ Set.univ := by
  have hr : RFut (mentionSome TriStar) triΓ Set.univ := by
    rw [← insert_triΓ]
    exact rfut_mentionSome_insert_of_absorbs TriStar ⟨0, Or.inl rfl⟩ fun _ _ => Or.inl rfl
  refine ⟨triΓ_obstruction.1, fun h => triΓ_obstruction.1 (hr.report.2 h), fun h => ?_, hr⟩
  have : (3 : Fin 4) ∈ triΓ := h ▸ Set.mem_univ _
  exact this rfl

/-- **K2, the proposed converse fails.** Every situation of `{0,1,2}` lies in an obstruction inside
it (its core is itself), yet its future class is not a singleton. -/
theorem triStar_core_not_singleton :
    core (mentionSome TriStar) triΓ = triΓ ∧
      ¬ ∀ Γ', RFut (mentionSome TriStar) triΓ Γ' → Γ' = triΓ := by
  refine ⟨Set.Subset.antisymm (core_subset _ _) fun w hw =>
    Set.mem_sUnion_of_mem hw ⟨subset_rfl, triΓ_obstruction⟩, fun h => ?_⟩
  exact triStar_compresses.2.2.1 (h _ triStar_compresses.2.2.2).symm

end K2Example

/-! ## K3. A family of observations -/

section K3

variable {W ι O B : Type}

/-- The repertoire of all outcome cells of all observations `os i`. -/
def famCells (os : ι → W → O) : Set (Set W) := {E | ∃ i c, E = os i ⁻¹' {c}}

/-- A joint cell: the situations where each observation `i ∈ J` shows `c i`. -/
def jointCell (os : ι → W → O) (J : Finset ι) (c : ι → O) : Set W := {w | ∀ i ∈ J, os i w = c i}

/-- One observation: `famCells` is the original `cells`. -/
theorem famCells_unit (o : W → O) : famCells (fun _ : Unit => o) = cells o := by
  ext E
  constructor
  · rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨(), c, rfl⟩

theorem inter_jointCell [DecidableEq ι] (os : ι → W → O) (J : Finset ι) (c : ι → O) (i : ι)
    (d : O) (hc : i ∈ J → c i = d) :
    os i ⁻¹' {d} ∩ jointCell os J c = jointCell os (insert i J) (Function.update c i d) := by
  ext w
  change (os i w = d ∧ ∀ j ∈ J, os j w = c j) ↔ ∀ j ∈ insert i J, os j w = Function.update c i d j
  constructor
  · rintro ⟨hw, hJ⟩ j hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne hji]
      exact hJ j ((Finset.mem_insert.1 hj).resolve_left hji)
  · intro h
    have hw : os i w = d := by simpa using h i (Finset.mem_insert_self i J)
    refine ⟨hw, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; rw [hc hj]; exact hw
    · have := h j (Finset.mem_insert_of_mem hj); rwa [Function.update_of_ne hji] at this

/-- **K3, words.** A word of cells intersects to everything, a joint cell, or nothing. -/
theorem biInter_famCells (os : ι → W → O) (l : List (Set W)) (hl : ∀ E ∈ l, E ∈ famCells os) :
    (⋂ E ∈ l, E) = Set.univ ∨ (∃ J c, (⋂ E ∈ l, E) = jointCell os J c) ∨ (⋂ E ∈ l, E) = ∅ := by
  classical
  induction l with
  | nil => left; simp
  | cons E l ih =>
    obtain ⟨i, d, rfl⟩ := hl E List.mem_cons_self
    rw [biInter_cons]
    rcases ih (fun F hF => hl F (List.mem_cons_of_mem _ hF)) with h | ⟨J, c, h⟩ | h <;> rw [h]
    · refine Or.inr (Or.inl ⟨{i}, fun _ => d, ?_⟩)
      ext w; simp [jointCell]
    · by_cases hc : i ∈ J → c i = d
      · exact Or.inr (Or.inl ⟨_, _, inter_jointCell os J c i d hc⟩)
      · push Not at hc
        refine Or.inr (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun w hw => hc.2 ?_))
        exact (hw.2 i hc.1).symm.trans hw.1
    · exact Or.inr (Or.inr (Set.inter_empty _))

/-- **K3, words.** Every joint cell (over a finite set of observations) is the meet of a word. -/
theorem biInter_word_jointCell (os : ι → W → O) (J : Finset ι) (c : ι → O) :
    (⋂ E ∈ J.toList.map (fun i => os i ⁻¹' {c i}), E) = jointCell os J c := by
  ext w
  simp [jointCell]

/-- **K3, reduction.** Under the repertoire of all cells of a family of observations, futures are
exactly: the same whole report and the same report on every joint cell over finite `J`. -/
theorem rfutRep_famCells_iff (I : Issue W) (os : ι → W → O) (Γ Γ' : Set W) :
    RFutRep (famCells os) I Γ Γ' ↔ (Γ ∈ I ↔ Γ' ∈ I) ∧
      ∀ (J : Finset ι) (c : ι → O), (Γ ∩ jointCell os J c ∈ I ↔ Γ' ∩ jointCell os J c ∈ I) := by
  constructor
  · intro h
    refine ⟨by simpa [restrictWord] using h [] (by simp), fun J c => ?_⟩
    have := h (J.toList.map fun i => os i ⁻¹' {c i}) (by
      intro E hE
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hE
      exact ⟨i, c i, rfl⟩)
    rwa [restrictWord_eq, restrictWord_eq, biInter_word_jointCell] at this
  · rintro ⟨h0, hc⟩ l hl
    rw [restrictWord_eq, restrictWord_eq]
    rcases biInter_famCells os l hl with h | ⟨J, c, h⟩ | h <;> rw [h]
    · simpa using h0
    · exact hc J c
    · simp

/-- With some answer, a family is unresolved iff it contains two situations with different
answers. -/
theorem notMem_partIssue_iff_pair [Nonempty B] (q : W → B) (S : Set W) :
    S ∉ partIssue q ↔ ∃ x ∈ S, ∃ y ∈ S, q x ≠ q y := by
  constructor
  · intro hS
    by_contra h
    push Not at h
    apply hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary B, fun _ h => h.elim⟩
    · exact ⟨q x, fun y hy => h y hy x hx⟩
  · rintro ⟨x, hx, y, hy, hne⟩ ⟨b, hb⟩
    exact hne ((hb x hx).trans (hb y hy).symm)

/-- The valued agreement record of a pair: the observations on which `x` and `y` agree, with the
shared value. -/
def agreeGraph (os : ι → W → O) (x y : W) : Set (ι × O) := {p | os p.1 x = p.2 ∧ os p.1 y = p.2}

/-- The valued discernibility catalogue: the agreement records of the pairs of `Γ` with different
answers. -/
def VDC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set (ι × O)) :=
  {G | ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ G = agreeGraph os x y}

/-- The unvalued catalogue: only the set of observations on which the pair agrees. -/
def UVDC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set ι) :=
  {A | ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ A = {i | os i x = os i y}}

/-- The graph of `c` on `J`. -/
def graphOf (J : Finset ι) (c : ι → O) : Set (ι × O) := (fun i => (i, c i)) '' (J : Set ι)

theorem graphOf_finite (J : Finset ι) (c : ι → O) : (graphOf J c).Finite :=
  J.finite_toSet.image _

theorem graphOf_subset_agree (os : ι → W → O) (J : Finset ι) (c : ι → O) (x y : W) :
    graphOf J c ⊆ agreeGraph os x y ↔ x ∈ jointCell os J c ∧ y ∈ jointCell os J c := by
  constructor
  · intro h
    exact ⟨fun i hi => (h ⟨i, hi, rfl⟩).1, fun i hi => (h ⟨i, hi, rfl⟩).2⟩
  · rintro ⟨hx, hy⟩ _ ⟨i, hi, rfl⟩
    exact ⟨hx i hi, hy i hi⟩

/-- A joint cell is unresolved iff its graph lies inside some entry of the valued catalogue. -/
theorem unresolved_jointCell_iff [Nonempty B] (q : W → B) (os : ι → W → O) (Γ : Set W)
    (J : Finset ι) (c : ι → O) :
    Γ ∩ jointCell os J c ∉ partIssue q ↔ ∃ G ∈ VDC q os Γ, graphOf J c ⊆ G := by
  rw [notMem_partIssue_iff_pair]
  constructor
  · rintro ⟨x, ⟨hx, hxJ⟩, y, ⟨hy, hyJ⟩, hne⟩
    exact ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, (graphOf_subset_agree os J c x y).2 ⟨hxJ, hyJ⟩⟩
  · rintro ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, hG⟩
    obtain ⟨hxJ, hyJ⟩ := (graphOf_subset_agree os J c x y).1 hG
    exact ⟨x, ⟨hx, hxJ⟩, y, ⟨hy, hyJ⟩, hne⟩

/-- **K3, partition issues.** Cell-family futures of `q`-resolution: the same whole report, and for
every finite `J` and values `c`, the joint cell is unresolved for both or neither, i.e. its graph
lies under an entry of the valued catalogue for both or neither. -/
theorem rfutRep_famCells_partIssue_iff [Nonempty B] (q : W → B) (os : ι → W → O) (Γ Γ' : Set W) :
    RFutRep (famCells os) (partIssue q) Γ Γ' ↔
      (Γ ∈ partIssue q ↔ Γ' ∈ partIssue q) ∧
        ∀ (J : Finset ι) (c : ι → O),
          ((∃ G ∈ VDC q os Γ, graphOf J c ⊆ G) ↔ (∃ G ∈ VDC q os Γ', graphOf J c ⊆ G)) := by
  rw [rfutRep_famCells_iff]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun c => ?_)
  rw [← unresolved_jointCell_iff q os Γ J c, ← unresolved_jointCell_iff q os Γ' J c]
  exact not_iff_not.symm

/-- The finite parts of catalogue entries: the downward closure of the valued catalogue in the
finite subsets. -/
def DC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set (ι × O)) :=
  {F | F.Finite ∧ ∃ G ∈ VDC q os Γ, F ⊆ G}

theorem DC_subset_of (q : W → B) (os : ι → W → O) {Γ Γ' : Set W}
    (hc : ∀ (J : Finset ι) (c : ι → O),
      (∃ G ∈ VDC q os Γ, graphOf J c ⊆ G) → (∃ G ∈ VDC q os Γ', graphOf J c ⊆ G)) :
    DC q os Γ ⊆ DC q os Γ' := by
  classical
  rintro F ⟨hF, _, ⟨x, hx, y, hy, hne, rfl⟩, hFG⟩
  set J : Finset ι := hF.toFinset.image Prod.fst
  set c : ι → O := fun i => os i x
  have hJ : graphOf J c ⊆ agreeGraph os x y := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    have hpF := hFG (hF.mem_toFinset.1 hp)
    exact ⟨rfl, hpF.2.trans hpF.1.symm⟩
  obtain ⟨G', hG', hJG'⟩ := hc J c ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, hJ⟩
  refine ⟨hF, G', hG', fun p hp => hJG' ?_⟩
  refine ⟨p.1, Finset.mem_image.2 ⟨p, hF.mem_toFinset.2 hp, rfl⟩, ?_⟩
  exact Prod.ext rfl (hFG hp).1

theorem notMem_partIssue_iff_empty_mem_DC [Nonempty B] (q : W → B) (os : ι → W → O)
    (Γ : Set W) : Γ ∉ partIssue q ↔ (∅ : Set (ι × O)) ∈ DC q os Γ := by
  rw [notMem_partIssue_iff_pair]
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    exact ⟨Set.finite_empty, _, ⟨x, hx, y, hy, hne, rfl⟩, Set.empty_subset _⟩
  · rintro ⟨-, _, ⟨x, hx, y, hy, hne, rfl⟩, -⟩
    exact ⟨x, hx, y, hy, hne⟩

/-- **K3, complete invariant.** Under the repertoire of all cells of a family of observations,
`q`-resolution futures are equal iff the finite parts of the valued catalogue entries agree. -/
theorem rfutRep_famCells_partIssue_iff_DC [Nonempty B] (q : W → B) (os : ι → W → O)
    (Γ Γ' : Set W) :
    RFutRep (famCells os) (partIssue q) Γ Γ' ↔ DC q os Γ = DC q os Γ' := by
  rw [rfutRep_famCells_partIssue_iff]
  constructor
  · rintro ⟨-, hc⟩
    exact Set.Subset.antisymm (DC_subset_of q os fun J c => (hc J c).1)
      (DC_subset_of q os fun J c => (hc J c).2)
  · intro hD
    have hg : ∀ Γ (J : Finset ι) (c : ι → O),
        graphOf J c ∈ DC q os Γ ↔ ∃ G ∈ VDC q os Γ, graphOf J c ⊆ G :=
      fun _ J c => ⟨fun h => h.2, fun h => ⟨graphOf_finite J c, h⟩⟩
    refine ⟨?_, fun J c => ?_⟩
    · rw [← not_iff_not, notMem_partIssue_iff_empty_mem_DC q os,
        notMem_partIssue_iff_empty_mem_DC q os, hD]
    · rw [← hg, ← hg, hD]

/-- **K3, sufficiency.** Equal valued catalogues give equal futures. -/
theorem rfutRep_famCells_of_VDC_eq [Nonempty B] (q : W → B) (os : ι → W → O) {Γ Γ' : Set W}
    (h : VDC q os Γ = VDC q os Γ') : RFutRep (famCells os) (partIssue q) Γ Γ' := by
  rw [rfutRep_famCells_partIssue_iff_DC]
  unfold DC; rw [h]

end K3

/-! ### K3 examples -/

section K3Examples

/-- Librarian's example: `a,b,c,d = 0,1,2,3`; `o = 0` on `a,b`, `o = 1` on `c,d`. -/
def oL : Unit → Fin 4 → Bool := fun _ w => decide (2 ≤ w.val)
def ΓL : Set (Fin 4) := {w | w.val < 2}
def ΓL' : Set (Fin 4) := {w | 2 ≤ w.val}

theorem UVDC_eq_univ {W ι O B : Type} (q : W → B) (os : ι → W → O) (Γ : Set W)
    (hall : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ i, os i x = os i y) (hex : ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y) :
    UVDC q os Γ = {Set.univ} := by
  ext A
  constructor
  · rintro ⟨x, hx, y, hy, -, rfl⟩
    exact Set.eq_univ_of_forall fun i => hall x hx y hy i
  · rintro rfl
    obtain ⟨x, hx, y, hy, hne⟩ := hex
    exact ⟨x, hx, y, hy, hne, (Set.eq_univ_of_forall fun i => hall x hx y hy i).symm⟩

/-- **K3, librarian's counterexample to the unvalued catalogue.** `{a,b}` and `{c,d}` have the same
unvalued catalogue (`{univ}`), but the evidence `[o = 0]` separates them; hence their valued
catalogues differ. -/
theorem librarian_counterexample :
    UVDC B003.Refinement.FourPoint.q oL ΓL = UVDC B003.Refinement.FourPoint.q oL ΓL' ∧
      ¬ RFutRep (famCells oL) (partIssue B003.Refinement.FourPoint.q) ΓL ΓL' ∧
      ΓL ∩ oL () ⁻¹' {false} ∉ partIssue B003.Refinement.FourPoint.q ∧ ΓL' ∩ oL () ⁻¹' {false} ∈ partIssue B003.Refinement.FourPoint.q ∧
      VDC B003.Refinement.FourPoint.q oL ΓL ≠ VDC B003.Refinement.FourPoint.q oL ΓL' := by
  have h1 : ΓL ∩ oL () ⁻¹' {false} ∉ partIssue B003.Refinement.FourPoint.q := by
    rw [notMem_partIssue_iff_pair]
    refine ⟨0, ⟨?_, ?_⟩, 1, ⟨?_, ?_⟩, ?_⟩ <;> simp [ΓL, oL, B003.Refinement.FourPoint.q]
  have h2 : ΓL' ∩ oL () ⁻¹' {false} ∈ partIssue B003.Refinement.FourPoint.q := by
    refine ⟨false, fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hw
    simp only [ΓL', oL, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_false_iff_not] at hw1 hw2
    omega
  have hnr : ¬ RFutRep (famCells oL) (partIssue B003.Refinement.FourPoint.q) ΓL ΓL' := by
    intro h
    have := h [oL () ⁻¹' {false}] (by simpa using ⟨(), false, rfl⟩)
    simp only [restrictWord, List.foldl_cons, List.foldl_nil] at this
    exact h1 (this.2 h2)
  refine ⟨?_, hnr, h1, h2, fun h => hnr (rfutRep_famCells_of_VDC_eq B003.Refinement.FourPoint.q oL h)⟩
  rw [UVDC_eq_univ, UVDC_eq_univ]
  · intro x hx y hy i; simp only [ΓL', oL, Set.mem_ofPred_eq] at hx hy ⊢; simp [hx, hy]
  · exact ⟨2, by simp [ΓL'], 3, by simp [ΓL'], by simp [B003.Refinement.FourPoint.q]⟩
  · intro x hx y hy i; simp only [ΓL, oL, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [decide_eq_decide]; omega
  · exact ⟨0, by simp [ΓL], 1, by simp [ΓL], by simp [B003.Refinement.FourPoint.q]⟩

/-- Second example: `0,1,2` with `q = [w = 1]`, `o = [w = 2]`. -/
def qV : Fin 3 → Bool := fun w => decide (w = 1)
def oV : Unit → Fin 3 → Bool := fun _ w => decide (w = 2)
def ΓV' : Set (Fin 3) := {w | w ≠ 2}

/-- **K3, the valued catalogue is not necessary.** `univ` and `{0,1}` have the same futures under
all cells of `o`, but different valued catalogues: the pair `(1,2)` records the empty agreement,
which `{0,1}` lacks.  So the valued catalogue is a sufficient, not a complete, invariant; the
complete one is its finite downward closure `DC`. -/
theorem VDC_not_necessary :
    RFutRep (famCells oV) (partIssue qV) Set.univ ΓV' ∧
      VDC qV oV Set.univ ≠ VDC qV oV ΓV' := by
  have hempty : agreeGraph oV 1 2 = ∅ := by
    ext ⟨i, v⟩; simp only [agreeGraph, oV, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; rw [← h1] at h2; simp at h2
  have hne : (∅ : Set (Unit × Bool)) ∈ VDC qV oV Set.univ :=
    ⟨1, trivial, 2, trivial, by simp [qV], hempty.symm⟩
  have hnot : (∅ : Set (Unit × Bool)) ∉ VDC qV oV ΓV' := by
    rintro ⟨x, hx, y, hy, hq, hG⟩
    have key : ∀ x y : Fin 3, x ≠ 2 → y ≠ 2 → qV x ≠ qV y →
        oV () x = false ∧ oV () y = false := by decide
    have hm : ((), false) ∈ agreeGraph oV x y := key x y hx hy hq
    rw [← hG] at hm; exact hm
  refine ⟨?_, fun h => hnot (h ▸ hne)⟩
  rw [rfutRep_famCells_partIssue_iff_DC]
  apply Set.Subset.antisymm
  · rintro F ⟨hF, _, ⟨x, -, y, -, hq, rfl⟩, hFG⟩
    refine ⟨hF, agreeGraph oV 0 1, ⟨0, show (0 : Fin 3) ≠ 2 by decide, 1, show (1 : Fin 3) ≠ 2 by decide, by decide, rfl⟩, ?_⟩
    have key : ∀ x y : Fin 3, qV x ≠ qV y → agreeGraph oV x y ⊆ agreeGraph oV 0 1 := by
      intro x y hq ⟨i, v⟩ ⟨h1, h2⟩
      simp only [agreeGraph, Set.mem_ofPred_eq] at h1 h2 ⊢
      revert hq h1 h2; revert i x y v; decide
    exact hFG.trans (key x y hq)
  · rintro F ⟨hF, G, ⟨x, hx, y, hy, hq, rfl⟩, hFG⟩
    exact ⟨hF, _, ⟨x, trivial, y, trivial, hq, rfl⟩, hFG⟩

end K3Examples

/-! ## K4. Repertoire monotonicity -/

section K4

variable {W : Type}

/-- **K4.** A larger repertoire makes finer distinctions. -/
theorem rfutRep_mono {Rep₁ Rep₂ : Set (Set W)} (h : Rep₁ ⊆ Rep₂) (I : Issue W) :
    RFutRep Rep₂ I ≤ RFutRep Rep₁ I :=
  fun _ _ hr l hl => hr l fun E hE => h (hl E hE)

/-- Arbitrary evidence is the finest: `RFut ≤ RFutRep Rep` for every repertoire. -/
theorem rfut_le_rfutRep (Rep : Set (Set W)) (I : Issue W) : RFut I ≤ RFutRep Rep I :=
  fun Γ Γ' h => rfutRep_mono (Set.subset_univ Rep) I Γ Γ' ((rfutRep_univ I Γ Γ').2 h)

end K4

end B005.Compression
