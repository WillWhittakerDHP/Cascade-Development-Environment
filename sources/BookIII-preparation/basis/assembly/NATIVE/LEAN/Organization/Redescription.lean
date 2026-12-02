import Form.Pres
import Form.Witness
import Form.Identity

/-!
# Organization.Redescription — exposure, genuine split and a shared seam on presentations

One coarse presentation and two finer ones:

* `Pc` — a point `1` and an **open** holder `2`, with the known connection `1 — 2`;
* `Pe` — **exposure**: `2` stays open and gains declared parts `5`, `6` of *unsettled* existence;
* `Ps` — **genuine split**: `2` becomes a closed whole whose leaves are exactly those of its two
  open, *settled* parts `5`, `6`.

The redescription map on completions, `coarsen`, re-owns leaves of `5`, `6` to `2` and changes
nothing else.

## The three presentations

* **Soundness of the redescription** (`coarsen_completes`): every completion of either finer
  presentation coarsens to a completion of `Pc`.
* **Old-grain questions are preserved exactly** (`ans_coarsen`): a route question between the old
  referents has the same answer in a fine completion and in its coarsening — the old-grain
  statement is *translated*, not re-read on new names.
* **Exposure is identity-preserving** (`exposure_lifts`): every coarse completion is itself a
  completion of `Pe`, unchanged by coarsening, so the coarse family embeds in the exposed family.
* **A genuine split is conservative for route questions, not for counting.**
  `split_not_surjective`: a coarse completion with a single leaf in `2` has no fine preimage *with
  the same leaves*; on route questions nothing is lost (`coarsen_G1_routeEquiv_Gone`,
  `verdicts_agree` on a battery of 27 questions, and in general `split_route_conservative`,
  `route_fields_equal`).  What the split adds is a **count**: "`2` has two distinct leaves"
  (`Form.Pres.TwoLeaves`) is determined true over the split family (`split_two_leaves`) and open
  over the coarse family (`coarse_two_leaves_open`); it is transported by coarsening
  (`twoLeaves_coarsen`).  One isolated leaf flips the count without changing any route or
  existence answer (`isolated_leaf_flips_twoLeaves`): counting is an observation finer than routes
  (`Form.Pres.OneHolder.counting_separates`).
* **A new-grain question is not a function of the coarse completion** (`new_grain_not_coarse`): two
  completions of `Ps` with **the same** coarsening disagree on "a leaf of `1` connects to a leaf of
  `5`".  Preservation of old-grain claims does not assert any finer same-site truth.
* **A shared seam is not a presentation containment** (`seam_not_wellDeclared`, `seam_declined`):
  declaring one part in two wholes is malformed, and `Form.Pres.ask` declines it.  Declared
  containment in a presentation is a forest; a fine portion participating in two coarse regions
  must be carried by a relation-valued correspondence (`Organization.Correspondence`; no
  correspondence between presentations is constructed here) or by a Harel organization, whose `σ`
  is not a forest.
* **Scope of these instance results**: `Pc`, `Pe`, `Ps` have no closed boundary, no `possible` and
  no exclusion, so `lic` is trivially true there (`Pc_lic`, `Ps_lic`, `Pe_lic`).  The general theory
  below removes that restriction.

## The general theory (`Organization.Redescription.Gen`)

* **Coarsening** (`Coarsening P Pc`): a referent map under which holders go to holders, old
  referents contain a fine holder iff they contain its image, old settled referents stay settled,
  **every licensed fine connection is licensed at the coarse grain**, and old known connections
  were known.  All premises are certified by one executable check (`coarseningB`,
  `Coarsening.ofCheck`).  For every such coarsening: soundness (`Coarsening.coarsen_completes`),
  exact preservation of every old-grain route question (`Coarsening.ans_coarsen`), and **counting
  transport**: the leaves of every old referent are unchanged (`leavesOf_coarsen`,
  `twoLeaves_coarsen`, `exists_coarsen`).
* **Section** (`Section K`): a choice of fine holder per coarse holder and a list of fine holders
  receiving a fresh isolated leaf, with the converse licensing premise **every coarse-licensed
  connection is licensed between the chosen fine holders**, certified by `sectionB`.  Then every
  coarse completion lifts (`Section.lift_completes`) and the old-grain route fields of the two
  families coincide (`Section.route_conservative`, `Section.route_fields_equal`).  The split and
  exposure above are instances (`SplitExposure.Ss`, `SplitExposure.Se`).
* **Non-trivial licensing survives** under these premises: closed boundaries, scope declarations,
  an exclusion and an unsettled referent (`Licensed.K2`, `Licensed.S2`,
  `Licensed.route_fields_equal2`; exposure `Licensed.Se2`).
* **Part-level scope is new supply** (`PartScope`): a split whose parts carry closed boundaries with
  part-level scope is a sound coarsening (`K3`) that is **not** route-conservative: the coarse
  family has a route `1 ⇝ 3` through one leaf of `2` that no fine completion has
  (`not_route_conservative`), so no section exists (`no_section`).  The licensing premise of a
  section is therefore necessary in general.  A section is sufficient and not necessary
  (`Organization.Redescription.WithoutSection.conservative_without_section`).
* **Premise deletion** (`PartScope.lic_premise_needed`): without licensing transport a
  coarsening is unsound — a fine connection crosses a boundary the coarse presentation closes.
* **Completion identity up to isolated leaves** (`Form.Pres.IsoLeafEquiv`): every route question
  is invariant under it (`Form.Pres.ans_of_isoLeafEquiv`) and the counting question is not
  (`twoLeaves_not_invariant`).  Under it a coarsening with a section is conservative at the level of
  completions (`conservative_upto_isolated`, with the premise `ExtrasSettled`).
-/

namespace Organization.Redescription
open Form Form.Pres

/-- Coarse: point `1`, open holder `2`, known `1 — 2`. -/
def Pc : Pres := ⟨[1, 2], [], [2], [], [], [(1, 2)], [], []⟩
/-- Exposure: `2` open, parts `5`, `6` declared with unsettled existence. -/
def Pe : Pres := ⟨[1, 2, 5, 6], [(5, 2), (6, 2)], [2, 5, 6], [], [5, 6], [(1, 2)], [], []⟩
/-- Genuine split: `2` a closed whole of open, settled parts `5`, `6`. -/
def Ps : Pres := ⟨[1, 2, 5, 6], [(5, 2), (6, 2)], [5, 6], [], [], [(1, 2)], [], []⟩

theorem wd : Pc.wellDeclared = true ∧ Pe.wellDeclared = true ∧ Ps.wellDeclared = true := by
  decide

/-- The redescription on referents. -/
def cmap (o : Nat) : Nat := if o = 5 ∨ o = 6 then 2 else o

/-- The redescription on completions. -/
def coarsen (G : Comp) : Comp := ⟨G.leaves, fun a => (G.owner a).map cmap, G.E⟩

/-! ## Computations on the declarations -/

theorem Pc_ups (o : Nat) : Pc.ups o = [o] := by
  simp [Pres.ups, Pres.upsF, Pres.parentOf, Pc]

theorem Pc_lic (oa oc : Option Nat) : Pc.lic oa oc = true := by
  simp [Pres.lic, Pres.excl, Pc]

theorem Ps_lic (oa oc : Option Nat) : Ps.lic oa oc = true := by
  simp [Pres.lic, Pres.excl, Ps]

theorem Pe_lic (oa oc : Option Nat) : Pe.lic oa oc = true := by
  simp [Pres.lic, Pres.excl, Pe]

theorem Pc_holder {o : Nat} (h : Pc.isHolder o = true) : o = 1 ∨ o = 2 := by
  have := Pc.mem_refs_of_isHolder h; simpa [Pc] using this

theorem Ps_holder {o : Nat} (h : Ps.isHolder o = true) : o = 1 ∨ o = 5 ∨ o = 6 := by
  have hm := Ps.mem_refs_of_isHolder h
  simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Pe_holder {o : Nat} (h : Pe.isHolder o = true) : o = 1 ∨ o = 2 ∨ o = 5 ∨ o = 6 := by
  have hm := Pe.mem_refs_of_isHolder h
  simpa [Pe] using hm

/-- **The key lemma**: for a holder of either fine presentation, an old referent contains it
exactly when it is the coarse image. -/
theorem key {P : Pres} (hP : P = Ps ∨ P = Pe) {o x : Nat} (ho : P.isHolder o = true)
    (hx : x = 1 ∨ x = 2) : x ∈ P.ups o ↔ x = cmap o := by
  rcases hP with rfl | rfl
  · rcases Ps_holder ho with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
  · rcases Pe_holder ho with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide

theorem cmap_holder {P : Pres} (hP : P = Ps ∨ P = Pe) {o : Nat} (ho : P.isHolder o = true) :
    Pc.isHolder (cmap o) = true ∧ (Pc.isPoint (cmap o) = true → P.isPoint o = true ∧ cmap o = o) := by
  rcases hP with rfl | rfl
  · rcases Ps_holder ho with rfl | rfl | rfl <;> decide
  · rcases Pe_holder ho with rfl | rfl | rfl | rfl <;> decide

/-- Dens agree on leaves of a fine completion, for old referents. -/
theorem den_coarsen {P : Pres} (hP : P = Ps ∨ P = Pe) {G : Comp} (hG : P.Completes G) {a x : Nat}
    (ha : a ∈ G.leaves) (hx : x = 1 ∨ x = 2) : Pc.den (coarsen G) x a ↔ P.den G x a := by
  simp only [Pres.den, coarsen]
  constructor
  · rintro ⟨o', ho', hx'⟩
    cases hown : G.owner a with
    | none => rw [hown] at ho'; cases ho'
    | some o =>
      rw [hown] at ho'
      simp only [Option.map_some, Option.some.injEq] at ho'
      subst ho'
      rw [Pc_ups, List.mem_singleton] at hx'
      exact ⟨o, rfl, (key hP (hG.own a ha o hown).1 hx).2 hx'⟩
  · rintro ⟨o, ho, hx'⟩
    refine ⟨cmap o, by rw [ho]; rfl, ?_⟩
    rw [Pc_ups, List.mem_singleton]
    exact (key hP (hG.own a ha o ho).1 hx).1 hx'

/-! ## Soundness and preservation of old-grain questions -/

theorem coarsen_completes {P : Pres} (hP : P = Ps ∨ P = Pe) {G : Comp} (hG : P.Completes G) :
    Pc.Completes (coarsen G) where
  edges e he := hG.edges e he
  own a ha o' ho' := by
    simp only [coarsen] at ho'
    cases hown : G.owner a with
    | none => rw [hown] at ho'; cases ho'
    | some o =>
      rw [hown] at ho'
      simp only [Option.map_some, Option.some.injEq] at ho'
      subst ho'
      obtain ⟨hh, hp⟩ := hG.own a ha o hown
      obtain ⟨hh', hp'⟩ := cmap_holder hP hh
      refine ⟨hh', fun hpt => ?_⟩
      obtain ⟨hpo, he⟩ := hp' hpt
      rw [he]; exact hp hpo
  pres x hx _ := by
    have hx' : x = 1 ∨ x = 2 := by simpa [Pc] using hx
    have hxr : x ∈ P.refs := by rcases hP with rfl | rfl <;> rcases hx' with rfl | rfl <;> decide
    have hxu : x ∉ P.unsettled := by
      rcases hP with rfl | rfl <;> rcases hx' with rfl | rfl <;> decide
    obtain ⟨a, ha, hd⟩ := hG.pres x hxr hxu
    exact ⟨a, ha, (den_coarsen hP hG ha hx').2 hd⟩
  lic e _ := Pc_lic _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [Pc] using he
    subst he'
    have hk : ((1 : Nat), (2 : Nat)) ∈ P.known := by rcases hP with rfl | rfl <;> decide
    obtain ⟨f, hf, h1, h2⟩ := hG.kn _ hk
    have hl := hG.edges f hf
    exact ⟨f, hf, (den_coarsen hP hG hl.1 (Or.inl rfl)).2 h1, (den_coarsen hP hG hl.2 (Or.inr rfl)).2 h2⟩

/-- **Old-grain route questions are preserved exactly by the redescription.** -/
theorem ans_coarsen {P : Pres} (hP : P = Ps ∨ P = Pe) {G : Comp} (hG : P.Completes G)
    {S T : List Nat} (hS : ∀ x ∈ S, x = 1 ∨ x = 2) (hT : ∀ y ∈ T, y = 1 ∨ y = 2) (ℓ : Nat) :
    Pc.Ans (coarsen G) S T ℓ ↔ P.Ans G S T ℓ := by
  have hGc := coarsen_completes hP hG
  unfold Pres.Ans
  rw [Pc.RouteP_leaves hGc, P.RouteP_leaves hG]
  simp only [RouteP, coarsen]
  constructor
  · rintro ⟨a, c, k, ⟨⟨x, hx, hd⟩, ha⟩, ⟨⟨y, hy, hd'⟩, hc⟩, h1, h2, w⟩
    exact ⟨a, c, k, ⟨⟨x, hx, (den_coarsen hP hG ha (hS x hx)).1 hd⟩, ha⟩,
      ⟨⟨y, hy, (den_coarsen hP hG hc (hT y hy)).1 hd'⟩, hc⟩, h1, h2, w⟩
  · rintro ⟨a, c, k, ⟨⟨x, hx, hd⟩, ha⟩, ⟨⟨y, hy, hd'⟩, hc⟩, h1, h2, w⟩
    exact ⟨a, c, k, ⟨⟨x, hx, (den_coarsen hP hG ha (hS x hx)).2 hd⟩, ha⟩,
      ⟨⟨y, hy, (den_coarsen hP hG hc (hT y hy)).2 hd'⟩, hc⟩, h1, h2, w⟩

/-! ## Exposure embeds; a genuine split does not -/

/-- **Exposure is identity-preserving**: a coarse completion is a completion of `Pe`, and
coarsening leaves its owners on leaves unchanged. -/
theorem exposure_lifts {G : Comp} (hG : Pc.Completes G) :
    Pe.Completes G ∧ ∀ a ∈ G.leaves, (coarsen G).owner a = G.owner a := by
  have hown : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → o = 1 ∨ o = 2 :=
    fun a ha o ho => Pc_holder (hG.own a ha o ho).1
  have hups : ∀ o x, (o = 1 ∨ o = 2) → (x ∈ Pe.ups o ↔ x ∈ Pc.ups o) := by
    intro o x ho; rw [Pc_ups]; rcases ho with rfl | rfl <;> simp [Pres.ups, Pres.upsF, Pres.parentOf, Pe]
  have hden : ∀ a ∈ G.leaves, ∀ x, Pe.den G x a ↔ Pc.den G x a := by
    intro a ha x; simp only [Pres.den]
    constructor
    · rintro ⟨o, ho, hx⟩; exact ⟨o, ho, (hups o x (hown a ha o ho)).1 hx⟩
    · rintro ⟨o, ho, hx⟩; exact ⟨o, ho, (hups o x (hown a ha o ho)).2 hx⟩
  refine ⟨⟨hG.edges, fun a ha o ho => ?_, fun x hx hu => ?_, fun e _ => Pe_lic _ _, fun e he => ?_⟩,
    fun a ha => ?_⟩
  · have := hG.own a ha o ho
    rcases hown a ha o ho with rfl | rfl
    · exact ⟨by decide, fun _ => this.2 (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · have hx' : x = 1 ∨ x = 2 := by
      simp only [Pe, List.mem_cons, List.not_mem_nil, or_false] at hx hu
      omega
    have hxc : x ∈ Pc.refs := by rcases hx' with rfl | rfl <;> decide
    obtain ⟨a, ha, hd⟩ := hG.pres x hxc (by simp [Pc])
    exact ⟨a, ha, (hden a ha x).2 hd⟩
  · have he' : e = (1, 2) := by simpa [Pe] using he
    subst he'
    obtain ⟨f, hf, h1, h2⟩ := hG.kn (1, 2) (by decide)
    have hl := hG.edges f hf
    exact ⟨f, hf, (hden _ hl.1 1).2 h1, (hden _ hl.2 2).2 h2⟩
  · simp only [coarsen]
    cases ho : G.owner a with
    | none => rfl
    | some o => rcases hown a ha o ho with rfl | rfl <;> rfl

/-- A coarse completion with one leaf in `2`. -/
def Gone : Comp := ⟨[1, 7], fun a => if a = 1 then some 1 else if a = 7 then some 2 else none, [(1, 7)]⟩

theorem Gone_completes : Pc.Completes Gone where
  edges e he := by simp [Gone] at he; subst he; decide
  own a ha o ho := by
    simp only [Gone, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Gone] at ho <;> subst ho <;> decide
  pres x hx _ := by
    have hx' : x = 1 ∨ x = 2 := by simpa [Pc] using hx
    rcases hx' with rfl | rfl
    · exact ⟨1, by decide, 1, rfl, by decide⟩
    · exact ⟨7, by decide, 2, rfl, by decide⟩
  lic e _ := Pc_lic _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [Pc] using he
    subst he'
    exact ⟨(1, 7), by decide, ⟨1, rfl, by decide⟩, ⟨2, rfl, by decide⟩⟩

/-- **A genuine split is not a conservative expansion**: `Gone` has no preimage among the
completions of `Ps` (agreeing on leaves and on their coarse owners). -/
theorem split_not_surjective :
    ¬ ∃ G : Comp, Ps.Completes G ∧ G.leaves = Gone.leaves ∧
      ∀ a ∈ G.leaves, (coarsen G).owner a = Gone.owner a := by
  rintro ⟨G, hG, hl, ho⟩
  have leaf_of : ∀ p, p = 5 ∨ p = 6 → ∃ a ∈ G.leaves, G.owner a = some p := by
    intro p hp
    obtain ⟨a, ha, o, hoa, hpo⟩ := hG.pres p (by rcases hp with rfl | rfl <;> decide)
      (by rcases hp with rfl | rfl <;> decide)
    have hh := (hG.own a ha o hoa).1
    rcases Ps_holder hh with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
      first | exact ⟨a, ha, hoa⟩ | exact absurd hpo (by decide)
  have at7 : ∀ p, p = 5 ∨ p = 6 → G.owner 7 = some p := by
    intro p hp
    obtain ⟨a, ha, hoa⟩ := leaf_of p hp
    have ha' : a = 1 ∨ a = 7 := by rw [hl] at ha; simpa [Gone] using ha
    rcases ha' with rfl | rfl
    · have := ho 1 ha
      simp only [coarsen, hoa, Option.map_some, Gone, if_pos rfl, Option.some.injEq] at this
      rcases hp with rfl | rfl <;> exact absurd this (by decide)
    · exact hoa
  have h5 := at7 5 (Or.inl rfl)
  have h6 := at7 6 (Or.inr rfl)
  rw [h5] at h6; exact absurd (Option.some.inj h6) (by decide)

/-! ## A new-grain question is not determined by the coarse completion -/

def G₁ : Comp := ⟨[1, 7, 8], fun a => if a = 1 then some 1 else if a = 7 then some 5
  else if a = 8 then some 6 else none, [(1, 7)]⟩
def G₂ : Comp := ⟨[1, 7, 8], fun a => if a = 1 then some 1 else if a = 7 then some 6
  else if a = 8 then some 5 else none, [(1, 7)]⟩

theorem G_completes (G : Comp) (hG : G = G₁ ∨ G = G₂) : Ps.Completes G where
  edges e he := by rcases hG with rfl | rfl <;> simp [G₁, G₂] at he <;> subst he <;> decide
  own a ha o ho := by
    rcases hG with rfl | rfl <;>
    · simp only [G₁, G₂, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [G₁, G₂] at ho <;> subst ho <;> decide
  pres x hx _ := by
    have hx' : x = 1 ∨ x = 2 ∨ x = 5 ∨ x = 6 := by simpa [Ps] using hx
    rcases hG with rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, 1, rfl, by decide⟩
    · exact ⟨7, by decide, 5, rfl, by decide⟩
    · exact ⟨7, by decide, 5, rfl, by decide⟩
    · exact ⟨8, by decide, 6, rfl, by decide⟩
    · exact ⟨1, by decide, 1, rfl, by decide⟩
    · exact ⟨7, by decide, 6, rfl, by decide⟩
    · exact ⟨8, by decide, 5, rfl, by decide⟩
    · exact ⟨7, by decide, 6, rfl, by decide⟩
  lic e _ := Ps_lic _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [Ps] using he
    subst he'
    rcases hG with rfl | rfl
    · exact ⟨(1, 7), by decide, ⟨1, rfl, by decide⟩, ⟨5, rfl, by decide⟩⟩
    · exact ⟨(1, 7), by decide, ⟨1, rfl, by decide⟩, ⟨6, rfl, by decide⟩⟩

theorem same_coarsening : coarsen G₁ = coarsen G₂ := by
  simp only [coarsen, G₁, G₂, Comp.mk.injEq, true_and, and_true]
  funext a
  by_cases h1 : a = 1
  · simp [h1]
  · by_cases h7 : a = 7
    · simp [h7, cmap]
    · by_cases h8 : a = 8
      · simp [h8, cmap]
      · simp [h1, h7, h8]

/-- **The new-grain question is not a function of the coarse completion.** -/
theorem new_grain_not_coarse :
    coarsen G₁ = coarsen G₂ ∧ Ps.Ans G₁ [1] [5] 1 ∧ ¬ Ps.Ans G₂ [1] [5] 1 := by
  refine ⟨same_coarsening, ⟨1, 7, 1, ⟨1, by simp, 1, rfl, by decide⟩, ⟨5, by simp, 5, rfl, by decide⟩,
    le_rfl, le_rfl, .cons (by decide) (.nil _)⟩, ?_⟩
  rintro ⟨a, c, k, ⟨x, hx, hd⟩, ⟨y, hy, o, ho, hyo⟩, h1, h2, w⟩
  have hk : k = 1 := by omega
  subst hk
  have hy' : y = 5 := by simpa using hy
  subst hy'
  cases w with
  | cons he w' =>
    cases w'
    have he' : (a, c) = (1, 7) := by simpa [G₂] using he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    simp only [G₂] at ho
    simp at ho; subst ho
    exact absurd hyo (by decide)

/-! ## Route-conservativity of the split and a counting consequence -/

/-- **On route questions the split loses nothing**: `Gone` agrees with the coarsening of the split
completion `G₁` on every route question. -/
theorem coarsen_G1_routeEquiv_Gone (S T : List Nat) (ℓ : Nat) :
    Pc.Ans (coarsen G₁) S T ℓ ↔ Pc.Ans Gone S T ℓ := by
  apply ans_congr
  · rfl
  · intro e he
    simp only [coarsen, G₁, List.mem_singleton] at he
    subst he
    simp only [Gone]
    refine ⟨?_, ?_⟩ <;> simp [coarsen, G₁, cmap]

/-- The battery of old-grain route questions. -/
def battery : List (List Nat × List Nat × Nat) :=
  [[1], [2], [1, 2]].flatMap (fun S => [[1], [2], [1, 2]].flatMap (fun T =>
    [1, 2, 3].map (fun l => (S, T, l))))

/-- **Canonical verdicts of the coarse, split and exposed presentations agree** on all 27
battery questions. -/
theorem verdicts_agree :
    battery.all (fun q => Pc.askAlts 4 50 q.1 q.2.1 q.2.2 == Ps.askAlts 4 50 q.1 q.2.1 q.2.2 &&
      Pc.askAlts 4 50 q.1 q.2.1 q.2.2 == Pe.askAlts 4 50 q.1 q.2.1 q.2.2) = true := by
  decide

/-- **The split forces two leaves in `2`** in every completion. -/
theorem split_two_leaves {G : Comp} (hG : Ps.Completes G) : TwoLeaves Ps G 2 := by
  have leaf_of : ∀ p, p = 5 ∨ p = 6 → ∃ a ∈ G.leaves, G.owner a = some p := by
    intro p hp
    obtain ⟨a, ha, o, hoa, hpo⟩ := hG.pres p (by rcases hp with rfl | rfl <;> decide)
      (by rcases hp with rfl | rfl <;> decide)
    have hh := (hG.own a ha o hoa).1
    rcases Ps_holder hh with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
      first | exact ⟨a, ha, hoa⟩ | exact absurd hpo (by decide)
  obtain ⟨a, ha, h5⟩ := leaf_of 5 (Or.inl rfl)
  obtain ⟨b, hb, h6⟩ := leaf_of 6 (Or.inr rfl)
  refine ⟨a, ha, b, hb, fun e => ?_, ⟨5, h5, by decide⟩, ⟨6, h6, by decide⟩⟩
  subst e; rw [h5] at h6; exact absurd (Option.some.inj h6) (by decide)

/-- Counting is an old-grain question: it is transported by coarsening. -/
theorem twoLeaves_coarsen {P : Pres} (hP : P = Ps ∨ P = Pe) {G : Comp} (hG : P.Completes G) :
    TwoLeaves Pc (coarsen G) 2 ↔ TwoLeaves P G 2 := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, hda, hdb⟩
    exact ⟨a, ha, b, hb, hne, (den_coarsen hP hG ha (Or.inr rfl)).1 hda,
      (den_coarsen hP hG hb (Or.inr rfl)).1 hdb⟩
  · rintro ⟨a, ha, b, hb, hne, hda, hdb⟩
    exact ⟨a, ha, b, hb, hne, (den_coarsen hP hG ha (Or.inr rfl)).2 hda,
      (den_coarsen hP hG hb (Or.inr rfl)).2 hdb⟩

/-- **Over the coarse family the counting question is open**: `Gone` has one leaf in `2`, the
coarsening of `G₁` has two. -/
theorem coarse_two_leaves_open :
    Pc.Completes Gone ∧ ¬ TwoLeaves Pc Gone 2 ∧
      Pc.Completes (coarsen G₁) ∧ TwoLeaves Pc (coarsen G₁) 2 := by
  refine ⟨Gone_completes, ?_, coarsen_completes (Or.inl rfl) (G_completes G₁ (Or.inl rfl)),
    (twoLeaves_coarsen (Or.inl rfl) (G_completes G₁ (Or.inl rfl))).2
      (split_two_leaves (G_completes G₁ (Or.inl rfl)))⟩
  rintro ⟨a, ha, b, hb, hne, ⟨o, ho, h2⟩, ⟨o', ho', h2'⟩⟩
  simp only [Gone, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hne rfl
  · simp [Gone] at ho; subst ho; exact absurd h2 (by decide)
  · simp [Gone] at ho'; subst ho'; exact absurd h2' (by decide)
  · exact hne rfl

/-! ### General route-conservativity and what the count observes

`split_route_conservative` generalizes the instance `coarsen_G1_routeEquiv_Gone` and the bounded
battery `verdicts_agree`; `route_fields_equal` gives equal old-grain route fields; and
`isolated_leaf_flips_twoLeaves` shows that the counting question `TwoLeaves` is flipped by one
isolated leaf that changes no route answer and no `Exists` answer.  **`TwoLeaves` is not a
question of the route or existence language**: "two pieces" means two completion leaves.  Which
identification of completions a question language respects is `Form.Identity`. -/

theorem le_sum_of_mem' : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | b :: l, a, .tail _ h => by have := le_sum_of_mem' h; simp only [List.sum_cons]; omega

def fresh (G : Comp) : Nat := G.leaves.sum + 1

theorem fresh_not_mem (G : Comp) : fresh G ∉ G.leaves := fun h => by
  have := le_sum_of_mem' h; unfold fresh at this; omega

def sw (o : Nat) : Nat := if o = 2 then 5 else o

/-- The split preimage of a coarse completion: `2`'s leaves go to `5`, a fresh leaf to `6`. -/
def lift (G : Comp) : Comp :=
  ⟨fresh G :: G.leaves, fun a => if a = fresh G then some 6 else (G.owner a).map sw, G.E⟩

theorem owner_leaf {G : Comp} (hG : Pc.Completes G) {a o : Nat} (ha : a ∈ G.leaves)
    (ho : G.owner a = some o) : o = 1 ∨ o = 2 := Pc_holder (hG.own a ha o ho).1

theorem lift_owner {G : Comp} {a : Nat} (ha : a ∈ G.leaves) :
    (lift G).owner a = (G.owner a).map sw := by
  have : a ≠ fresh G := fun h => fresh_not_mem G (h ▸ ha)
  simp [lift, this]

theorem coarsen_lift_owner {G : Comp} (hG : Pc.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    (coarsen (lift G)).owner a = G.owner a := by
  simp only [coarsen]
  rw [lift_owner ha]
  cases ho : G.owner a with
  | none => rfl
  | some o => rcases owner_leaf hG ha ho with rfl | rfl <;> rfl

theorem pc_leaf_of {G : Comp} (hG : Pc.Completes G) (x : Nat) (hx : x = 1 ∨ x = 2) :
    ∃ a ∈ G.leaves, G.owner a = some x := by
  obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x (by rcases hx with rfl | rfl <;> decide)
    (by rcases hx with rfl | rfl <;> decide)
  rw [Pc_ups, List.mem_singleton] at hxo
  exact ⟨a, ha, hxo ▸ ho⟩

theorem lift_completes {G : Comp} (hG : Pc.Completes G) : Ps.Completes (lift G) where
  edges e he := by
    have := hG.edges e he
    exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
  own a ha o ho := by
    by_cases hf : a = fresh G
    · subst hf
      simp [lift] at ho
      subst ho; exact ⟨by decide, fun h => absurd h (by decide)⟩
    · have ha' : a ∈ G.leaves := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h hf
        · exact h
      rw [lift_owner ha'] at ho
      cases hG' : G.owner a with
      | none => rw [hG'] at ho; cases ho
      | some o' =>
        rw [hG'] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        have hp := (hG.own a ha' o' hG').2
        rcases owner_leaf hG ha' hG' with rfl | rfl
        · exact ⟨by decide, fun _ => hp (by decide)⟩
        · exact ⟨by decide, fun h => absurd h (by decide)⟩
  pres x hx _ := by
    have hx' : x = 1 ∨ x = 2 ∨ x = 5 ∨ x = 6 := by simpa [Ps] using hx
    obtain ⟨a1, ha1, ho1⟩ := pc_leaf_of hG 1 (Or.inl rfl)
    obtain ⟨a2, ha2, ho2⟩ := pc_leaf_of hG 2 (Or.inr rfl)
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨a1, List.mem_cons_of_mem _ ha1, 1, by rw [lift_owner ha1, ho1]; rfl, by decide⟩
    · exact ⟨a2, List.mem_cons_of_mem _ ha2, 5, by rw [lift_owner ha2, ho2]; rfl, by decide⟩
    · exact ⟨a2, List.mem_cons_of_mem _ ha2, 5, by rw [lift_owner ha2, ho2]; rfl, by decide⟩
    · exact ⟨fresh G, List.mem_cons_self .., 6, by simp [lift], by decide⟩
  lic e _ := Ps_lic _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [Ps] using he
    subst he'
    obtain ⟨f, hf, ⟨o1, h1, hx1⟩, ⟨o2, h2, hx2⟩⟩ := hG.kn (1, 2) (by decide)
    have hl := hG.edges f hf
    rw [Pc_ups, List.mem_singleton] at hx1 hx2
    subst hx1; subst hx2
    exact ⟨f, hf, ⟨1, by rw [lift_owner hl.1, h1]; rfl, by decide⟩,
      ⟨5, by rw [lift_owner hl.2, h2]; rfl, by decide⟩⟩

/-- **(a) The split is route-conservative, in general.** -/
theorem split_route_conservative {G : Comp} (hG : Pc.Completes G) :
    ∃ H, Ps.Completes H ∧ ∀ S T ℓ, Pc.Ans (coarsen H) S T ℓ ↔ Pc.Ans G S T ℓ := by
  refine ⟨lift G, lift_completes hG, fun S T ℓ =>
    ans_congr Pc (G := coarsen (lift G)) (H := G) rfl (fun e he => ?_) S T ℓ⟩
  have hl := hG.edges e he
  exact ⟨coarsen_lift_owner hG hl.1, coarsen_lift_owner hG hl.2⟩

/-- **The old-grain route fields of the coarse and split families coincide.** -/
theorem route_fields_equal {S T : List Nat} (hS : ∀ x ∈ S, x = 1 ∨ x = 2)
    (hT : ∀ y ∈ T, y = 1 ∨ y = 2) (ℓ : Nat) (b : Prop) :
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, Ps.Completes H ∧ (Ps.Ans H S T ℓ ↔ b)) := by
  constructor
  · rintro ⟨G, hG, hb⟩
    obtain ⟨H, hH, hr⟩ := split_route_conservative hG
    exact ⟨H, hH, by rw [← ans_coarsen (Or.inl rfl) hH hS hT, hr]; exact hb⟩
  · rintro ⟨H, hH, hb⟩
    exact ⟨coarsen H, coarsen_completes (Or.inl rfl) hH,
      by rw [ans_coarsen (Or.inl rfl) hH hS hT]; exact hb⟩

/-! (b) -/
/-- `Gone` with one more, isolated, leaf `8` in `2`. -/
def Gone2 : Comp :=
  ⟨[1, 7, 8], fun a => if a = 1 then some 1 else if a = 7 then some 2 else if a = 8 then some 2
    else none, [(1, 7)]⟩

theorem Gone2_completes : Pc.Completes Gone2 where
  edges e he := by simp [Gone2] at he; subst he; decide
  own a ha o ho := by
    simp only [Gone2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [Gone2] at ho <;> subst ho <;> decide
  pres x hx _ := by
    have hx' : x = 1 ∨ x = 2 := by simpa [Pc] using hx
    rcases hx' with rfl | rfl
    · exact ⟨1, by decide, 1, rfl, by decide⟩
    · exact ⟨7, by decide, 2, rfl, by decide⟩
  lic e _ := Pc_lic _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [Pc] using he
    subst he'
    exact ⟨(1, 7), by decide, ⟨1, rfl, by decide⟩, ⟨2, rfl, by decide⟩⟩

theorem pc_den_iff (G : Comp) (x a : Nat) : Pc.den G x a ↔ G.owner a = some x := by
  simp only [Pres.den, Pc_ups, List.mem_singleton]
  constructor
  · rintro ⟨o, ho, rfl⟩; exact ho
  · intro h; exact ⟨x, h, rfl⟩

theorem exists_Gone (x : Nat) : Pc.Exists Gone x ↔ x = 1 ∨ x = 2 := by
  simp only [Pres.Exists, pc_den_iff, Gone, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h⟩; rcases ha with rfl | rfl <;> simp at h <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨7, Or.inr rfl, rfl⟩

theorem exists_Gone2 (x : Nat) : Pc.Exists Gone2 x ↔ x = 1 ∨ x = 2 := by
  simp only [Pres.Exists, pc_den_iff, Gone2, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h⟩; rcases ha with rfl | rfl | rfl <;> simp at h <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨7, Or.inr (Or.inl rfl), rfl⟩

/-- **(b) An isolated leaf flips the counting question and nothing else.** -/
theorem isolated_leaf_flips_twoLeaves :
    Pc.Completes Gone ∧ Pc.Completes Gone2 ∧
      (∀ S T ℓ, Pc.Ans Gone2 S T ℓ ↔ Pc.Ans Gone S T ℓ) ∧
      (∀ x, Pc.Exists Gone2 x ↔ Pc.Exists Gone x) ∧
      TwoLeaves Pc Gone2 2 ∧ ¬ TwoLeaves Pc Gone 2 := by
  refine ⟨Gone_completes, Gone2_completes,
    fun S T ℓ => ans_congr Pc (G := Gone2) (H := Gone) rfl (fun e he => ?_) S T ℓ,
    fun x => by rw [exists_Gone, exists_Gone2], ⟨7, by decide, 8, by decide, by decide,
      ⟨2, rfl, by decide⟩, ⟨2, rfl, by decide⟩⟩, coarse_two_leaves_open.2.1⟩
  simp only [Gone2, List.mem_singleton] at he
  subst he
  exact ⟨rfl, rfl⟩

/-! ## Placement does not entail existence -/

/-- **Placement is not existence**: in the exposed presentation the part `5` is placed under `2` in every completion, yet
it exists in one admissible completion and not in another; placement adds no identity or count. -/
theorem placement_not_existence :
    (5, 2) ∈ Pe.parent ∧ Pe.Completes Gone ∧ ¬ Pe.Exists Gone 5 ∧
      ∃ G, Pe.Completes G ∧ Pe.Exists G 5 := by
  refine ⟨by decide, (exposure_lifts Gone_completes).1, ?_, ?_⟩
  · rintro ⟨a, ha, o, ho, h5⟩
    simp only [Gone, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Gone] at ho <;> subst ho <;> exact absurd h5 (by decide)
  · refine ⟨⟨[1, 7], fun a => if a = 1 then some 1 else if a = 7 then some 5 else none, [(1, 7)]⟩,
      ⟨?_, ?_, ?_, fun e _ => Pe_lic _ _, ?_⟩, 7, by decide, 5, rfl, by decide⟩
    · intro e he; simp at he; subst he; decide
    · intro a ha o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp at ho <;> subst ho <;> decide
    · intro x hx hu
      have hx' : x = 1 ∨ x = 2 := by
        simp only [Pe, List.mem_cons, List.not_mem_nil, or_false] at hx hu
        omega
      rcases hx' with rfl | rfl
      · exact ⟨1, by decide, 1, rfl, by decide⟩
      · exact ⟨7, by decide, 5, rfl, by decide⟩
    · intro e he
      have he' : e = (1, 2) := by simpa [Pe] using he
      subst he'
      exact ⟨(1, 7), by decide, ⟨1, rfl, by decide⟩, ⟨5, rfl, by decide⟩⟩

/-! ## A shared seam is not a declared containment -/

/-- Part `1` declared in two wholes `2` and `3`. -/
def Pseam : Pres := ⟨[1, 2, 3], [(1, 2), (1, 3)], [1], [], [], [], [], []⟩

theorem seam_not_wellDeclared : Pseam.wellDeclared = false := by decide

theorem seam_declined : Pseam.ask [1] [2] 1 = .unsupported msgMalformed := by
  have he : Pseam.endpointsOK [1] [2] = true := by decide
  simp [Pres.ask, he, seam_not_wellDeclared]

end Organization.Redescription

/-! # General coarsening

The results above are about three fixed presentations with trivial licensing.
The namespace below states them for **arbitrary** presentations, with closed boundaries,
`possible` declarations, exclusions and unsettled referents, under premises that are stated
semantically and certified by an executable check on the declarations (`Coarsening.ofCheck`,
`Section.ofCheck`). -/

namespace Organization.Redescription.Gen
open Form Form.Pres

/-- An owner option of a presentation's holders (`none` = exterior). -/
def HolderOpt (P : Pres) (oa : Option Nat) : Prop := ∀ o, oa = some o → P.isHolder o = true

/-- Quantification over the exterior and every holder, as a check. -/
def optsAll (P : Pres) (f : Option Nat → Bool) : Bool := f none && P.holders.all (fun o => f (some o))

theorem optsAll_iff {P : Pres} {f : Option Nat → Bool} :
    optsAll P f = true ↔ ∀ oa, HolderOpt P oa → f oa = true := by
  simp only [optsAll, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h0, h1⟩ oa hoa
    cases oa with
    | none => exact h0
    | some o => exact h1 o (P.mem_holders.2 (hoa o rfl))
  · intro h
    exact ⟨h none (fun _ h => by cases h), fun o ho => h (some o) (fun o' h' => by
      cases h'; exact P.mem_holders.1 ho)⟩

/-- **A coarsening of `P` by `Pc` along a referent map `cmap`.**  The premises: holders go to
holders (points to themselves); every *old* referent (a referent of `Pc`) contains a fine holder
exactly when it contains its image; old settled referents are settled fine referents; every licensed
fine connection is licensed at the coarse grain; and old known connections were known. -/
structure Coarsening (P Pc : Pres) where
  cmap : Nat → Nat
  holder : ∀ o, P.isHolder o = true → Pc.isHolder (cmap o) = true ∧
    (Pc.isPoint (cmap o) = true → P.isPoint o = true ∧ cmap o = o)
  ups : ∀ o, P.isHolder o = true → ∀ x ∈ Pc.refs, (x ∈ Pc.ups (cmap o) ↔ x ∈ P.ups o)
  pres : ∀ x ∈ Pc.refs, x ∉ Pc.unsettled → x ∈ P.refs ∧ x ∉ P.unsettled
  lic : ∀ oa oc, HolderOpt P oa → HolderOpt P oc → P.lic oa oc = true →
    Pc.lic (oa.map cmap) (oc.map cmap) = true
  kn : ∀ e ∈ Pc.known, e ∈ P.known ∧ e.1 ∈ Pc.refs ∧ e.2 ∈ Pc.refs

/-- The executable certificate of a coarsening. -/
def coarseningB (P Pc : Pres) (cmap : Nat → Nat) : Bool :=
  P.holders.all (fun o => Pc.isHolder (cmap o) && (!Pc.isPoint (cmap o) || (P.isPoint o && cmap o == o))) &&
  P.holders.all (fun o => Pc.refs.all (fun x => decide (x ∈ Pc.ups (cmap o)) == decide (x ∈ P.ups o))) &&
  Pc.refs.all (fun x => decide (x ∈ Pc.unsettled) || (decide (x ∈ P.refs) && !decide (x ∈ P.unsettled))) &&
  optsAll P (fun oa => optsAll P (fun oc => !P.lic oa oc || Pc.lic (oa.map cmap) (oc.map cmap))) &&
  Pc.known.all (fun e => decide (e ∈ P.known) && decide (e.1 ∈ Pc.refs) && decide (e.2 ∈ Pc.refs))

/-- **The certificate is sound.** -/
def Coarsening.ofCheck {P Pc : Pres} (cmap : Nat → Nat) (h : coarseningB P Pc cmap = true) :
    Coarsening P Pc where
  cmap := cmap
  holder o ho := by
    simp only [coarseningB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.1 o (P.mem_holders.2 ho)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    refine ⟨this.1, fun hp => ?_⟩
    rcases this.2 with h' | h'
    · rw [hp] at h'; cases h'
    · exact h'
  ups o ho x hx := by
    simp only [coarseningB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.2 o (P.mem_holders.2 ho) x hx
    simpa using this
  pres x hx hu := by
    simp only [coarseningB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.2 x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    rcases this with h' | h'
    · exact absurd h' hu
    · exact h'
  lic oa oc ha hc hl := by
    simp only [coarseningB, Bool.and_eq_true] at h
    have := (optsAll_iff.1 ((optsAll_iff.1 h.1.2) oa ha)) oc hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h' | h'
    · rw [hl] at h'; cases h'
    · exact h'
  kn e he := by
    simp only [coarseningB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

namespace Coarsening
variable {P Pc : Pres} (K : Coarsening P Pc)

/-- **The redescription on completions**: each leaf is re-owned by the image of its owner. -/
def coarsen (G : Comp) : Comp := ⟨G.leaves, fun a => (G.owner a).map K.cmap, G.E⟩

/-- Old referents denote the same leaves before and after coarsening. -/
theorem den_coarsen {G : Comp} (hG : P.Completes G) {a x : Nat} (ha : a ∈ G.leaves)
    (hx : x ∈ Pc.refs) : Pc.den (K.coarsen G) x a ↔ P.den G x a := by
  simp only [Pres.den, coarsen]
  constructor
  · rintro ⟨o', ho', hx'⟩
    cases hown : G.owner a with
    | none => rw [hown] at ho'; cases ho'
    | some o =>
      rw [hown] at ho'
      simp only [Option.map_some, Option.some.injEq] at ho'
      subst ho'
      exact ⟨o, rfl, (K.ups o (hG.own a ha o hown).1 x hx).1 hx'⟩
  · rintro ⟨o, ho, hx'⟩
    exact ⟨K.cmap o, by rw [ho]; rfl, (K.ups o (hG.own a ha o ho).1 x hx).2 hx'⟩

/-- **Soundness of coarsening**, for any presentations satisfying the premises. -/
theorem coarsen_completes {G : Comp} (hG : P.Completes G) : Pc.Completes (K.coarsen G) where
  edges e he := hG.edges e he
  own a ha o' ho' := by
    simp only [coarsen] at ho'
    cases hown : G.owner a with
    | none => rw [hown] at ho'; cases ho'
    | some o =>
      rw [hown] at ho'
      simp only [Option.map_some, Option.some.injEq] at ho'
      subst ho'
      obtain ⟨hh, hp⟩ := hG.own a ha o hown
      obtain ⟨hh', hp'⟩ := K.holder o hh
      refine ⟨hh', fun hpt => ?_⟩
      obtain ⟨hpo, he⟩ := hp' hpt
      rw [he]; exact hp hpo
  pres x hx hu := by
    obtain ⟨hxr, hxu⟩ := K.pres x hx hu
    obtain ⟨a, ha, hd⟩ := hG.pres x hxr hxu
    exact ⟨a, ha, (K.den_coarsen hG ha hx).2 hd⟩
  lic e he := by
    have hl := hG.edges e he
    have h1 : HolderOpt P (G.owner e.1) := fun o ho => (hG.own _ hl.1 o ho).1
    have h2 : HolderOpt P (G.owner e.2) := fun o ho => (hG.own _ hl.2 o ho).1
    exact K.lic _ _ h1 h2 (hG.lic e he)
  kn e he := by
    obtain ⟨hk, h1, h2⟩ := K.kn e he
    obtain ⟨f, hf, d1, d2⟩ := hG.kn e hk
    have hl := hG.edges f hf
    exact ⟨f, hf, (K.den_coarsen hG hl.1 h1).2 d1, (K.den_coarsen hG hl.2 h2).2 d2⟩

/-- **Old-grain route questions are preserved exactly**, for any coarsening. -/
theorem ans_coarsen {G : Comp} (hG : P.Completes G) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc.refs)
    (hT : ∀ y ∈ T, y ∈ Pc.refs) (ℓ : Nat) : Pc.Ans (K.coarsen G) S T ℓ ↔ P.Ans G S T ℓ := by
  unfold Pres.Ans
  exact RouteP.congr_on (L := G.leaves) hG.edges
    (fun a ha => ⟨fun ⟨x, hx, hd⟩ => ⟨x, hx, (K.den_coarsen hG ha (hS x hx)).1 hd⟩,
      fun ⟨x, hx, hd⟩ => ⟨x, hx, (K.den_coarsen hG ha (hS x hx)).2 hd⟩⟩)
    (fun c hc => ⟨fun ⟨y, hy, hd⟩ => ⟨y, hy, (K.den_coarsen hG hc (hT y hy)).1 hd⟩,
      fun ⟨y, hy, hd⟩ => ⟨y, hy, (K.den_coarsen hG hc (hT y hy)).2 hd⟩⟩)

/-- The leaves of `x` in `G`. -/
def leavesOf (P : Pres) (G : Comp) (x : Nat) : Set Nat := {a | a ∈ G.leaves ∧ P.den G x a}

/-- **Counting transport**: the leaves of every old referent are the
same before and after coarsening — so every counting question about old referents (in
particular `TwoLeaves`) is transported, for every coarsening. -/
theorem leavesOf_coarsen {G : Comp} (hG : P.Completes G) {x : Nat} (hx : x ∈ Pc.refs) :
    leavesOf Pc (K.coarsen G) x = leavesOf P G x := by
  ext a; simp only [leavesOf, Set.mem_setOf_eq, coarsen]
  constructor
  · rintro ⟨ha, hd⟩; exact ⟨ha, (K.den_coarsen hG ha hx).1 hd⟩
  · rintro ⟨ha, hd⟩; exact ⟨ha, (K.den_coarsen hG ha hx).2 hd⟩

theorem twoLeaves_coarsen {G : Comp} (hG : P.Completes G) {x : Nat} (hx : x ∈ Pc.refs) :
    TwoLeaves Pc (K.coarsen G) x ↔ TwoLeaves P G x := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, hda, hdb⟩
    exact ⟨a, ha, b, hb, hne, (K.den_coarsen hG ha hx).1 hda, (K.den_coarsen hG hb hx).1 hdb⟩
  · rintro ⟨a, ha, b, hb, hne, hda, hdb⟩
    exact ⟨a, ha, b, hb, hne, (K.den_coarsen hG ha hx).2 hda, (K.den_coarsen hG hb hx).2 hdb⟩

theorem exists_coarsen {G : Comp} (hG : P.Completes G) {x : Nat} (hx : x ∈ Pc.refs) :
    Pc.Exists (K.coarsen G) x ↔ P.Exists G x := by
  constructor
  · rintro ⟨a, ha, hd⟩; exact ⟨a, ha, (K.den_coarsen hG ha hx).1 hd⟩
  · rintro ⟨a, ha, hd⟩; exact ⟨a, ha, (K.den_coarsen hG ha hx).2 hd⟩

end Coarsening

/-! ## Route-conservativity: lifting coarse completions -/

/-- **A section of a coarsening**: a choice of fine holder for every coarse holder, and a list of
fine holders that each receive one fresh isolated leaf.  The premises: chosen holders map back;
fine points arise only from coarse points; every settled fine referent is covered (by an extra, or
by containing the chosen holder of every holder below some settled coarse referent); **every
coarse-licensed connection is fine-licensed between the chosen holders**; and every fine known
connection is realized by a coarse known connection between chosen holders. -/
structure Section {P Pc : Pres} (K : Coarsening P Pc) where
  sec : Nat → Nat
  extras : List Nat
  sec_holder : ∀ o, Pc.isHolder o = true → P.isHolder (sec o) = true ∧ K.cmap (sec o) = o ∧
    (P.isPoint (sec o) = true → Pc.isPoint o = true)
  extras_holder : ∀ h ∈ extras, P.isHolder h = true ∧ P.isPoint h = false
  pres : ∀ x ∈ P.refs, x ∉ P.unsettled → (∃ h ∈ extras, x ∈ P.ups h) ∨
    ∃ y ∈ Pc.refs, y ∉ Pc.unsettled ∧ ∀ o, Pc.isHolder o = true → y ∈ Pc.ups o → x ∈ P.ups (sec o)
  lic : ∀ oa oc, HolderOpt Pc oa → HolderOpt Pc oc → Pc.lic oa oc = true →
    P.lic (oa.map sec) (oc.map sec) = true
  kn : ∀ e ∈ P.known, ∃ e' ∈ Pc.known,
    (∀ o, Pc.isHolder o = true → e'.1 ∈ Pc.ups o → e.1 ∈ P.ups (sec o)) ∧
    (∀ o, Pc.isHolder o = true → e'.2 ∈ Pc.ups o → e.2 ∈ P.ups (sec o))

/-- The executable certificate of a section. -/
def sectionB {P Pc : Pres} (K : Coarsening P Pc) (sec : Nat → Nat) (extras : List Nat) : Bool :=
  Pc.holders.all (fun o => P.isHolder (sec o) && K.cmap (sec o) == o && (!P.isPoint (sec o) || Pc.isPoint o)) &&
  extras.all (fun h => P.isHolder h && !P.isPoint h) &&
  P.refs.all (fun x => decide (x ∈ P.unsettled) || extras.any (fun h => decide (x ∈ P.ups h)) ||
    Pc.refs.any (fun y => !decide (y ∈ Pc.unsettled) &&
      Pc.holders.all (fun o => !decide (y ∈ Pc.ups o) || decide (x ∈ P.ups (sec o))))) &&
  optsAll Pc (fun oa => optsAll Pc (fun oc => !Pc.lic oa oc || P.lic (oa.map sec) (oc.map sec))) &&
  P.known.all (fun e => Pc.known.any (fun e' => Pc.holders.all (fun o =>
    (!decide (e'.1 ∈ Pc.ups o) || decide (e.1 ∈ P.ups (sec o))) &&
    (!decide (e'.2 ∈ Pc.ups o) || decide (e.2 ∈ P.ups (sec o))))))

/-- **The section certificate is sound.** -/
def Section.ofCheck {P Pc : Pres} (K : Coarsening P Pc) (sec : Nat → Nat) (extras : List Nat)
    (h : sectionB K sec extras = true) : Section K where
  sec := sec
  extras := extras
  sec_holder o ho := by
    simp only [sectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.1 o (Pc.mem_holders.2 ho)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    refine ⟨this.1.1, this.1.2, fun hp => ?_⟩
    rcases this.2 with h' | h'
    · rw [hp] at h'; cases h'
    · exact h'
  extras_holder hh hm := by
    simp only [sectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.2 hh hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  pres x hx hu := by
    simp only [sectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.2 x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at this
    rcases this with (h' | h') | h'
    · exact absurd h' hu
    · exact Or.inl h'
    · obtain ⟨y, hy, hyu, hall⟩ := h'
      refine Or.inr ⟨y, hy, hyu, fun o ho hyo => ?_⟩
      rcases hall o (Pc.mem_holders.2 ho) with h'' | h''
      · exact absurd hyo h''
      · exact h''
  lic oa oc ha hc hl := by
    simp only [sectionB, Bool.and_eq_true] at h
    have := (optsAll_iff.1 ((optsAll_iff.1 h.1.2) oa ha)) oc hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h' | h'
    · rw [hl] at h'; cases h'
    · exact h'
  kn e he := by
    simp only [sectionB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨e', he', hall⟩ := h.2 e he
    refine ⟨e', he', fun o ho h1 => ?_, fun o ho h2 => ?_⟩
    · have := (hall o (Pc.mem_holders.2 ho))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      rcases this.1 with h' | h'
      · exact absurd h1 h'
      · exact h'
    · have := (hall o (Pc.mem_holders.2 ho))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      rcases this.2 with h' | h'
      · exact absurd h2 h'
      · exact h'

namespace Section
variable {P Pc : Pres} {K : Coarsening P Pc} (Sc : Section K)
include Sc

/-- **The lift of a coarse completion**: every leaf is re-owned by the chosen fine holder, and each
extra fine holder `h` receives the fresh isolated leaf `fresh G + h`. -/
def lift (G : Comp) : Comp :=
  ⟨Sc.extras.map (fun h => fresh G + h) ++ G.leaves,
    fun a => if fresh G ≤ a ∧ a - fresh G ∈ Sc.extras then some (a - fresh G) else (G.owner a).map Sc.sec,
    G.E⟩

theorem lt_fresh {G : Comp} {a : Nat} (ha : a ∈ G.leaves) : a < fresh G := by
  have := le_sum_of_mem' ha; unfold fresh; omega

theorem lift_owner_old {G : Comp} {a : Nat} (ha : a ∈ G.leaves) :
    (Sc.lift G).owner a = (G.owner a).map Sc.sec := by
  have : ¬ (fresh G ≤ a ∧ a - fresh G ∈ Sc.extras) := fun h => by have := Sc.lt_fresh ha; omega
  simp only [lift]; rw [if_neg this]

theorem lift_owner_extra {G : Comp} {h : Nat} (hh : h ∈ Sc.extras) :
    (Sc.lift G).owner (fresh G + h) = some h := by
  have : fresh G ≤ fresh G + h ∧ fresh G + h - fresh G ∈ Sc.extras := ⟨by omega, by simpa using hh⟩
  simp only [lift]; rw [if_pos this]; simp

/-- **Every coarse completion lifts to a fine completion.** -/
theorem lift_completes {G : Comp} (hG : Pc.Completes G) : P.Completes (Sc.lift G) where
  edges e he := by
    have := hG.edges e he
    exact ⟨List.mem_append_right _ this.1, List.mem_append_right _ this.2⟩
  own a ha o ho := by
    rcases List.mem_append.1 ha with hx | hx
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
      rw [Sc.lift_owner_extra hh] at ho
      have hoh : h = o := Option.some.inj ho
      subst hoh
      obtain ⟨h1, h2⟩ := Sc.extras_holder h hh
      exact ⟨h1, fun hp => by rw [hp] at h2; cases h2⟩
    · rw [Sc.lift_owner_old hx] at ho
      cases hG' : G.owner a with
      | none => rw [hG'] at ho; cases ho
      | some o' =>
        rw [hG'] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        have hown := hG.own a hx o' hG'
        obtain ⟨h1, h2, h3⟩ := Sc.sec_holder o' hown.1
        refine ⟨h1, fun hp => ?_⟩
        have hao : a = o' := hown.2 (h3 hp)
        -- a fine point maps to itself: `cmap (sec o') = o'` and the coarse point is the image
        have hpt := (K.holder (Sc.sec o') h1).2 (by rw [h2]; exact h3 hp)
        rw [hao]; exact h2.symm.trans hpt.2
  pres x hx hu := by
    rcases Sc.pres x hx hu with ⟨h, hh, hxh⟩ | ⟨y, hy, hyu, hall⟩
    · exact ⟨fresh G + h, List.mem_append_left _ (List.mem_map.2 ⟨h, hh, rfl⟩), h,
        Sc.lift_owner_extra hh, hxh⟩
    · obtain ⟨a, ha, o, ho, hyo⟩ := hG.pres y hy hyu
      exact ⟨a, List.mem_append_right _ ha, Sc.sec o, by rw [Sc.lift_owner_old ha, ho]; rfl,
        hall o (hG.own a ha o ho).1 hyo⟩
  lic e he := by
    have hl := hG.edges e he
    have h1 : HolderOpt Pc (G.owner e.1) := fun o ho => (hG.own _ hl.1 o ho).1
    have h2 : HolderOpt Pc (G.owner e.2) := fun o ho => (hG.own _ hl.2 o ho).1
    show P.lic ((Sc.lift G).owner e.1) ((Sc.lift G).owner e.2) = true
    rw [Sc.lift_owner_old hl.1, Sc.lift_owner_old hl.2]
    exact Sc.lic _ _ h1 h2 (hG.lic e he)
  kn e he := by
    obtain ⟨e', he', k1, k2⟩ := Sc.kn e he
    obtain ⟨f, hf, ⟨o1, ho1, hx1⟩, ⟨o2, ho2, hx2⟩⟩ := hG.kn e' he'
    have hl := hG.edges f hf
    exact ⟨f, hf, ⟨Sc.sec o1, by rw [Sc.lift_owner_old hl.1, ho1]; rfl,
        k1 o1 (hG.own _ hl.1 o1 ho1).1 hx1⟩,
      ⟨Sc.sec o2, by rw [Sc.lift_owner_old hl.2, ho2]; rfl, k2 o2 (hG.own _ hl.2 o2 ho2).1 hx2⟩⟩

/-- Coarsening a lift restores the owners of the old leaves. -/
theorem coarsen_lift_owner {G : Comp} (hG : Pc.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    (K.coarsen (Sc.lift G)).owner a = G.owner a := by
  simp only [Coarsening.coarsen]
  rw [Sc.lift_owner_old ha]
  cases ho : G.owner a with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    exact (Sc.sec_holder o (hG.own a ha o ho).1).2.1

/-- **General route-conservativity**: every coarse completion is route-equivalent to the
coarsening of a fine completion, for every coarsening with a section. -/
theorem route_conservative {G : Comp} (hG : Pc.Completes G) :
    ∃ H, P.Completes H ∧ ∀ S T ℓ, Pc.Ans (K.coarsen H) S T ℓ ↔ Pc.Ans G S T ℓ := by
  refine ⟨Sc.lift G, Sc.lift_completes hG, fun S T ℓ =>
    ans_congr Pc (G := K.coarsen (Sc.lift G)) (H := G) rfl (fun e he => ?_) S T ℓ⟩
  have hl := hG.edges e he
  exact ⟨Sc.coarsen_lift_owner hG hl.1, Sc.coarsen_lift_owner hG hl.2⟩

/-- **The old-grain route fields of the coarse and fine families coincide.** -/
theorem route_fields_equal {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc.refs) (hT : ∀ y ∈ T, y ∈ Pc.refs)
    (ℓ : Nat) (b : Prop) :
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, P.Completes H ∧ (P.Ans H S T ℓ ↔ b)) := by
  constructor
  · rintro ⟨G, hG, hb⟩
    obtain ⟨H, hH, hr⟩ := Sc.route_conservative hG
    exact ⟨H, hH, by rw [← K.ans_coarsen hH hS hT, hr]; exact hb⟩
  · rintro ⟨H, hH, hb⟩
    exact ⟨K.coarsen H, K.coarsen_completes hH, by rw [K.ans_coarsen hH hS hT]; exact hb⟩

end Section

/-! ## Identification up to isolated leaves (`Form.Pres.IsoLeafEquiv`) -/

/-- **The counting question is not invariant under the policy**: `Gone` and `Gone2` are equivalent
up to isolated leaves and differ on `TwoLeaves`.  Under this policy `TwoLeaves` is not a question
about completions at all. -/
theorem twoLeaves_not_invariant :
    IsoLeafEquiv Pc Gone2 Gone ∧ TwoLeaves Pc Gone2 2 ∧ ¬ TwoLeaves Pc Gone 2 := by
  obtain ⟨-, -, -, hex, h2, hn⟩ := isolated_leaf_flips_twoLeaves
  refine ⟨⟨fun e => by simp [Gone, Gone2], fun e he => ?_, hex⟩, h2, hn⟩
  simp only [Gone2, List.mem_singleton] at he
  subst he; exact ⟨rfl, rfl⟩

/-- Extras whose coarse images and their wholes are settled old referents (so the fresh leaves of a
lift create no new coarse presence). -/
def ExtrasSettled {P Pc : Pres} {K : Coarsening P Pc} (Sc : Section K) : Prop :=
  ∀ h ∈ Sc.extras, ∀ x ∈ Pc.ups (K.cmap h), x ∈ Pc.refs ∧ x ∉ Pc.unsettled

/-- **Under the policy a coarsening with a section is conservative at the level of completions**:
every coarse completion is, up to isolated leaves, the coarsening of a fine completion (and every
coarsened fine completion is a coarse completion, `Coarsening.coarsen_completes`). -/
theorem conservative_upto_isolated {P Pc : Pres} {K : Coarsening P Pc} (Sc : Section K)
    (hset : ExtrasSettled Sc) {G : Comp} (hG : Pc.Completes G) :
    P.Completes (Sc.lift G) ∧ IsoLeafEquiv Pc (K.coarsen (Sc.lift G)) G := by
  refine ⟨Sc.lift_completes hG, fun e => Iff.rfl, fun e he => ?_, fun x => ?_⟩
  · have hl := hG.edges e he
    exact ⟨Sc.coarsen_lift_owner hG hl.1, Sc.coarsen_lift_owner hG hl.2⟩
  · constructor
    · rintro ⟨a, ha, o, ho, hxo⟩
      rcases List.mem_append.1 ha with hx | hx
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        simp only [Coarsening.coarsen] at ho
        rw [Sc.lift_owner_extra hh] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        obtain ⟨hxr, hxu⟩ := hset h hh x hxo
        exact hG.pres x hxr hxu
      · refine ⟨a, hx, o, ?_, hxo⟩
        rw [← Sc.coarsen_lift_owner hG hx]; exact ho
    · rintro ⟨a, ha, o, ho, hxo⟩
      exact ⟨a, List.mem_append_right _ ha, o, by rw [Sc.coarsen_lift_owner hG ha]; exact ho, hxo⟩

/-! ## Instances with non-trivial licensing -/

/-! ### A coarsening with closed boundaries, scope declarations, an exclusion and an unsettled
referent, which is route-conservative.

Coarse `Pc2`: closed points `1`, `3` (`3` unsettled), an open holder `2` claimed closed; scope
`1 → 2`, `2 → 3`; exclusion `3 → 1`; known `1 — 2`.  Fine `Ps2`: `2` a closed whole of open,
settled parts `5`, `6` whose boundaries are open, with the same declarations at the whole level. -/
namespace Licensed

def Pc2 : Pres := ⟨[1, 2, 3], [], [2], [1, 2, 3], [3], [(1, 2)], [(1, 2), (2, 3)], [(3, 1)]⟩
def Ps2 : Pres :=
  ⟨[1, 2, 3, 5, 6], [(5, 2), (6, 2)], [5, 6], [1, 2, 3], [3], [(1, 2)], [(1, 2), (2, 3)], [(3, 1)]⟩

def cmap2 (o : Nat) : Nat := if o = 5 ∨ o = 6 then 2 else o
def sec2 (o : Nat) : Nat := if o = 2 then 5 else o

theorem wd2 : Pc2.wellDeclared = true ∧ Ps2.wellDeclared = true := by decide

/-- The licensing is non-trivial: some connections are refused at each grain. -/
theorem lic_nontrivial :
    Pc2.lic (some 1) (some 3) = false ∧ Pc2.lic (some 3) (some 1) = false ∧
      Pc2.lic (some 1) none = false ∧ Ps2.lic (some 1) (some 3) = false ∧
      Pc2.lic (some 1) (some 2) = true ∧ Ps2.lic (some 1) (some 5) = true := by decide

def K2 : Coarsening Ps2 Pc2 := Coarsening.ofCheck cmap2 (by decide)
def S2 : Section K2 := Section.ofCheck K2 sec2 [6] (by decide)

/-- **Route-conservativity survives this licensing.** -/
theorem route_fields_equal2 {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc2.refs)
    (hT : ∀ y ∈ T, y ∈ Pc2.refs) (ℓ : Nat) (b : Prop) :
    (∃ G, Pc2.Completes G ∧ (Pc2.Ans G S T ℓ ↔ b)) ↔
      (∃ H, Ps2.Completes H ∧ (Ps2.Ans H S T ℓ ↔ b)) :=
  S2.route_fields_equal hS hT ℓ b

theorem settled2 : ExtrasSettled S2 := by
  intro h hh x hx
  have : h = 6 := by simpa [S2, Section.ofCheck] using hh
  subst this
  have : x = 2 := by
    simpa [K2, Coarsening.ofCheck, cmap2, Pres.ups, Pres.upsF, Pres.parentOf, Pc2] using hx
  subst this; decide

end Licensed

/-! ### The split and exposure of `Pc` are instances of the general theory -/
namespace SplitExposure

/-- The split, as a general coarsening (certified). -/
def Ks : Coarsening Ps Pc := Coarsening.ofCheck cmap (by decide)
/-- The exposure, as a general coarsening (certified). -/
def Ke : Coarsening Pe Pc := Coarsening.ofCheck cmap (by decide)
/-- The lift (`2 ↦ 5`, a fresh leaf for `6`), as a general section. -/
def Ss : Section Ks := Section.ofCheck Ks sw [6] (by decide)
/-- Exposure is the identity section with no extra leaf. -/
def Se : Section Ke := Section.ofCheck Ke id [] (by decide)

/-- The general coarsening is `Organization.Redescription.coarsen`. -/
theorem coarsen_eq (G : Comp) : Ks.coarsen G = Organization.Redescription.coarsen G := rfl

/-- Equal old-grain route fields for the split, from the general theorem. -/
theorem split_fields {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc.refs) (hT : ∀ y ∈ T, y ∈ Pc.refs)
    (ℓ : Nat) (b : Prop) :
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, Ps.Completes H ∧ (Ps.Ans H S T ℓ ↔ b)) :=
  Ss.route_fields_equal hS hT ℓ b

/-- The same for exposure. -/
theorem exposure_fields {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc.refs) (hT : ∀ y ∈ T, y ∈ Pc.refs)
    (ℓ : Nat) (b : Prop) :
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, Pe.Completes H ∧ (Pe.Ans H S T ℓ ↔ b)) :=
  Se.route_fields_equal hS hT ℓ b

end SplitExposure

namespace Licensed
/-- **Exposure with non-trivial licensing**: `Pc2` with the parts `5`, `6` of `2` declared with
unsettled existence; the identity section certifies route-conservativity. -/
def Pe2 : Pres :=
  ⟨[1, 2, 3, 5, 6], [(5, 2), (6, 2)], [2, 5, 6], [1, 2, 3], [3, 5, 6], [(1, 2)], [(1, 2), (2, 3)],
    [(3, 1)]⟩

theorem wd_e2 : Pe2.wellDeclared = true := by decide

def Ke2 : Coarsening Pe2 Pc2 := Coarsening.ofCheck cmap2 (by decide)
def Se2 : Section Ke2 := Section.ofCheck Ke2 id [] (by decide)

theorem exposure_fields2 {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc2.refs) (hT : ∀ y ∈ T, y ∈ Pc2.refs)
    (ℓ : Nat) (b : Prop) :
    (∃ G, Pc2.Completes G ∧ (Pc2.Ans G S T ℓ ↔ b)) ↔
      (∃ H, Pe2.Completes H ∧ (Pe2.Ans H S T ℓ ↔ b)) :=
  Se2.route_fields_equal hS hT ℓ b

end Licensed

/-! ### The obstruction: fine licensing that no re-owning satisfies.

Coarse `Pc3`: closed points `1`, `3`, open holder `2`; scope `1 → 2`, `2 → 3`.  Fine `Ps3`: `2`
split into open settled parts `5`, `6` with **closed** boundaries, scope only `1 → 5` and `6 → 3`.
The coarsening is sound (`K3`), but the coarse family admits a route `1 ⇝ 3` (through a leaf of `2`
connected from `1` and to `3`) which **no** fine completion has: a fine leaf would have to lie in
`5` (to be entered from `1`) and in `6` (to leave towards `3`).  So the section premise on
licensing is necessary for route-conservativity in general. -/
namespace PartScope

def Pc3 : Pres := ⟨[1, 2, 3], [], [2], [1, 3], [], [], [(1, 2), (2, 3)], []⟩
def Ps3 : Pres := ⟨[1, 2, 3, 5, 6], [(5, 2), (6, 2)], [5, 6], [1, 3, 5, 6], [], [], [(1, 5), (6, 3)], []⟩

def cmap3 (o : Nat) : Nat := if o = 5 ∨ o = 6 then 2 else o

theorem wd3 : Pc3.wellDeclared = true ∧ Ps3.wellDeclared = true := by decide

/-- The coarsening is sound: every fine completion coarsens to a coarse one. -/
def K3 : Coarsening Ps3 Pc3 := Coarsening.ofCheck cmap3 (by decide)

/-- A coarse completion with the route `1 → 7 → 3`. -/
def Groute : Comp := ⟨[1, 7, 3], fun a => if a = 1 then some 1 else if a = 7 then some 2 else
  if a = 3 then some 3 else none, [(1, 7), (7, 3)]⟩

theorem Groute_completes : Pc3.Completes Groute := (Pc3.completesB_iff Groute).1 (by decide)

theorem Groute_route : Pc3.Ans Groute [1] [3] 2 :=
  ⟨1, 3, 2, ⟨1, by simp, 1, rfl, by decide⟩, ⟨3, by simp, 3, rfl, by decide⟩, by omega, le_rfl,
    .cons (m := 7) (by decide) (.cons (m := 3) (by decide) (.nil 3))⟩

/-- Every holder of the fine presentation. -/
theorem ps3_holder {o : Nat} (h : Ps3.isHolder o = true) : o = 1 ∨ o = 3 ∨ o = 5 ∨ o = 6 := by
  have hm := Ps3.mem_refs_of_isHolder h
  simp only [Ps3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- From the side of `1`, the licensed connections stay among owners `1` and `5`. -/
theorem stays {oa oc : Option Nat} (ha : oa = some 1 ∨ oa = some 5) (hc : HolderOpt Ps3 oc)
    (hl : Ps3.lic oa oc = true) : oc = some 1 ∨ oc = some 5 := by
  cases oc with
  | none => rcases ha with rfl | rfl <;> exact absurd hl (by decide)
  | some o =>
    rcases ps3_holder (hc o rfl) with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hl (by decide)

/-- **No fine completion has a route from `1` to `3`**, of any length. -/
theorem no_fine_route {H : Comp} (hH : Ps3.Completes H) (ℓ : Nat) : ¬ Ps3.Ans H [1] [3] ℓ := by
  rintro ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, -, w⟩
  simp only [List.mem_singleton] at hx hy
  subst hx; subst hy
  -- the source is owned by `1`, the target by `3`
  have hoa : H.owner a = some 1 ∨ H.owner a = some 5 := by
    have hpt : o = 1 := by
      obtain ⟨m, hm⟩ := (walk_ends w h1).1
      have hh := (hH.own a (hH.edges _ hm).1 o ho).1
      rcases ps3_holder hh with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hxo (by decide)
    subst hpt; exact Or.inl ho
  have inv : ∀ {j b d}, Walk H.E j b d → (H.owner b = some 1 ∨ H.owner b = some 5) →
      H.owner d = some 1 ∨ H.owner d = some 5 := by
    intro j b d w' hb
    induction w' with
    | nil _ => exact hb
    | @cons j b m d he _ ih =>
      apply ih
      have hl := hH.edges _ he
      exact stays hb (fun o ho => (hH.own _ hl.2 o ho).1) (hH.lic _ he)
  have hc := inv w hoa
  have hh := hc
  rw [ho'] at hh
  rcases hh with hh | hh <;> cases hh <;> exact absurd hyo (by decide)

/-- **Route-conservativity fails**: the coarse route field contains `True`, the fine route field
does not, although the coarsening is sound and preserves every old-grain route question per
completion (`K3.ans_coarsen`). -/
theorem not_route_conservative :
    (∃ G, Pc3.Completes G ∧ Pc3.Ans G [1] [3] 2) ∧ ¬ ∃ H, Ps3.Completes H ∧ Ps3.Ans H [1] [3] 2 :=
  ⟨⟨Groute, Groute_completes, Groute_route⟩, fun ⟨H, hH, h⟩ => no_fine_route hH 2 h⟩

/-- Hence no section of `K3` exists. -/
theorem no_section : Section K3 → False := by
  intro Sc
  obtain ⟨H, hH, hr⟩ := Sc.route_conservative Groute_completes
  have := (hr [1] [3] 2).2 Groute_route
  rw [K3.ans_coarsen hH (by decide) (by decide)] at this
  exact no_fine_route hH 2 this

/-- **Premise deletion: without licensing transport, coarsening is unsound.**  The coarse
presentation claims `1`'s boundary closed with no authorizing scope; the fine one claims nothing.
The certificate fails, and the fine completion with the connection `1 → 2` (re-owned along the
identity) is not a coarse completion. -/
def Pc4 : Pres := ⟨[1, 2], [], [], [1], [], [], [], []⟩
def Ps4 : Pres := ⟨[1, 2], [], [], [], [], [], [], []⟩
def G4 : Comp := ⟨[1, 2], fun a => if a = 1 then some 1 else if a = 2 then some 2 else none, [(1, 2)]⟩

theorem lic_premise_needed :
    coarseningB Ps4 Pc4 id = false ∧ Ps4.Completes G4 ∧ ¬ Pc4.Completes G4 := by
  refine ⟨by decide, (Ps4.completesB_iff G4).1 (by decide), fun h => ?_⟩
  have := (Pc4.completesB_iff G4).2 h
  exact absurd this (by decide)

end PartScope

end Organization.Redescription.Gen
