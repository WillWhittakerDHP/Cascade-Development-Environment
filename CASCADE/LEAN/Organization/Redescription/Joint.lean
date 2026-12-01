import Organization.Redescription.WithoutSection
import Form.Distance

/-!
# Organization.Redescription.Joint — joint and question-by-question route-conservativity

A coarsening `K : Coarsening P Pc` reads every fine completion as a coarse one (`Coarsening.coarsen`).
Route-conservativity can be asked of **one** old-grain route question at a time (`SingleConservative`:
every route question between old referents has the same field over the coarse family and over the fine
family) or **jointly** (`JointConservative`: the two families have the same image under the route view of
the coarse presentation, the fine family read through the coarsening).

* **Characterizations of joint conservativity.**  By `Cascade.Agreement.image_eq_iff_fields`, joint
  conservativity is equality of the fields of every question read through the route view
  (`jointConservative_iff_fields`).  By soundness of the coarsening it is the lifting condition: every
  coarse completion agrees on all route questions with the coarsening of some fine completion
  (`jointConservative_iff_lift`); by `Form.Pres.agree_route_iff_dist_refs` this says that **every coarse
  completion has a fine completion with the same old-grain distance profile**, for a coarse
  presentation with sound containment (`jointConservative_iff_profile`, with old-grain distances read
  through the coarsening, `dist_coarsen`).  This condition is therefore necessary and sufficient for joint conservativity.
* **The chain.**  A section gives joint conservativity (`Section.jointConservative`); joint
  conservativity gives question-by-question conservativity (`single_of_joint`).  Joint conservativity
  does not need a section (`WithoutSection.jointConservative` with `Organization.Redescription.WithoutSection.no_section`).
* **Question-by-question conservativity is decided at the extremes** (`single_iff_extremes`): when both
  presentations have sound containment and resolved known connections, it holds iff the two tops have the
  same old-grain distance profile and so do the two bottoms — two profile comparisons
  (`extremesAgreeB`, `single_iff_check`).  The executable test `extremesAgree?` checks those four
  conditions and declines outside them (`extremesAgree?_eq_some`, `extremesAgree?_eq_none`).
* **Question-by-question conservativity is strictly weaker** (`Atomic.single_not_joint`): forgetting that
  a referent `2` is atomic (a point at the fine grain, an open holder at the coarse grain) changes the
  field of no route question, yet the coarse completion entering `2` from `1` at one leaf and leaving to
  `3` from another has no fine counterpart: with a single leaf of `2`, the two one-step routes compose to
  a two-step route from `1` to `3` (`Atomic.no_fine_profile`).  Atomicity is a correlation between route
  questions, invisible to each of them.  So the lifting condition is sufficient and not necessary for
  question-by-question conservativity.
-/

namespace Organization.Redescription.Joint
open Form Form.Pres Organization.Redescription.Gen Cascade.Agreement Cascade.Answer

/-- The coarse family. -/
def coarseFam (Pc : Pres) : Set Comp := {G | Pc.Completes G}

/-- The fine family, read through the coarsening. -/
def coarsenedFam {P Pc : Pres} (K : Coarsening P Pc) : Set Comp := K.coarsen '' {H | P.Completes H}

/-- **Joint route-conservativity**: the coarse family and the coarsened fine family have the same image
under the route view of the coarse presentation. -/
def JointConservative {P Pc : Pres} (K : Coarsening P Pc) : Prop :=
  view (routeObs Pc) '' coarseFam Pc = view (routeObs Pc) '' coarsenedFam K

/-- **Question-by-question route-conservativity**: every route question between old referents has the
same field over the coarse and the fine family. -/
def SingleConservative {P Pc : Pres} (_K : Coarsening P Pc) : Prop :=
  ∀ S T : List Nat, (∀ x ∈ S, x ∈ Pc.refs) → (∀ y ∈ T, y ∈ Pc.refs) → ∀ (ℓ : Nat) (b : Prop),
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, P.Completes H ∧ (P.Ans H S T ℓ ↔ b))

section
variable {P Pc : Pres} (K : Coarsening P Pc)

theorem coarsenedFam_subset : coarsenedFam K ⊆ coarseFam Pc := by
  rintro _ ⟨H, hH, rfl⟩; exact K.coarsen_completes hH

/-- **Joint conservativity is equality of the fields of every question read through the route
view.** -/
theorem jointConservative_iff_fields :
    JointConservative K ↔ ∀ g : ((List Nat × List Nat × Nat) → Prop) → Prop,
      Field (coarseFam Pc) (g ∘ view (routeObs Pc)) = Field (coarsenedFam K) (g ∘ view (routeObs Pc)) :=
  image_eq_iff_fields _ _ _

/-- **Joint conservativity is the lifting of coarse completions up to route agreement.** -/
theorem jointConservative_iff_lift :
    JointConservative K ↔
      ∀ G, Pc.Completes G → ∃ H, P.Completes H ∧ Agree (routeObs Pc) (K.coarsen H) G := by
  constructor
  · intro h G hG
    have : view (routeObs Pc) G ∈ view (routeObs Pc) '' coarsenedFam K := h ▸ ⟨G, hG, rfl⟩
    obtain ⟨_, ⟨H, hH, rfl⟩, he⟩ := this
    exact ⟨H, hH, agree_iff_view.2 he⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨G, hG, rfl⟩
      obtain ⟨H, hH, ha⟩ := h G hG
      exact ⟨K.coarsen H, ⟨H, hH, rfl⟩, agree_iff_view.1 ha⟩
    · exact Set.image_mono (coarsenedFam_subset K)

/-- Old-grain distances are read through the coarsening. -/
theorem dist_coarsen {H : Comp} (hH : P.Completes H) {x y : Nat} (hx : x ∈ Pc.refs)
    (hy : y ∈ Pc.refs) : Pc.dist (K.coarsen H) x y = P.dist H x y := by
  apply option_eq_of_bounds
  intro ℓ
  rw [← pairRoute_iff_dist, ← pairRoute_iff_dist, pairRoute_iff_ans, pairRoute_iff_ans]
  exact K.ans_coarsen hH (by simpa using hx) (by simpa using hy) ℓ

/-- **Joint conservativity is the lifting of old-grain distance profiles**: every coarse completion has
a fine completion with the same distances between old referents (sound coarse containment). -/
theorem jointConservative_iff_profile (hs : Pc.struct = true) :
    JointConservative K ↔ ∀ G, Pc.Completes G →
      ∃ H, P.Completes H ∧ ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, P.dist H x y = Pc.dist G x y := by
  rw [jointConservative_iff_lift]
  refine forall_congr' fun G => imp_congr_right fun hG => exists_congr fun H => ?_
  constructor
  · rintro ⟨hH, ha⟩
    refine ⟨hH, fun x hx y hy => ?_⟩
    rw [← dist_coarsen K hH hx hy]
    exact (agree_route_iff_dist_refs hs (K.coarsen_completes hH) hG).1 ha x hx y hy
  · rintro ⟨hH, hd⟩
    refine ⟨hH, (agree_route_iff_dist_refs hs (K.coarsen_completes hH) hG).2 fun x hx y hy => ?_⟩
    rw [dist_coarsen K hH hx hy]; exact hd x hx y hy

/-- **Joint conservativity gives question-by-question conservativity.** -/
theorem single_of_joint (h : JointConservative K) : SingleConservative K := by
  intro S T hS hT ℓ b
  constructor
  · rintro ⟨G, hG, hb⟩
    obtain ⟨H, hH, ha⟩ := (jointConservative_iff_lift K).1 h G hG
    exact ⟨H, hH, by rw [← K.ans_coarsen hH hS hT, agree_route_iff.1 ha]; exact hb⟩
  · rintro ⟨H, hH, hb⟩
    exact ⟨K.coarsen H, K.coarsen_completes hH, by rw [K.ans_coarsen hH hS hT]; exact hb⟩

/-- **A section gives joint conservativity.** -/
theorem Section.jointConservative (Sc : Section K) : JointConservative K :=
  (jointConservative_iff_lift K).2 fun _ hG =>
    let ⟨H, hH, hr⟩ := Sc.route_conservative hG
    ⟨H, hH, agree_route_iff.2 hr⟩

end

/-! ## Question-by-question conservativity is decided at the extremes -/

/-- Equal distance profiles on a list of referents are equal answers to every route question between
them. -/
theorem profile_eq_iff_ans {P P' : Pres} {G G' : Comp} {A : List Nat} :
    (∀ x ∈ A, ∀ y ∈ A, P.dist G x y = P'.dist G' x y) ↔
      ∀ S T : List Nat, (∀ x ∈ S, x ∈ A) → (∀ y ∈ T, y ∈ A) → ∀ ℓ,
        (P.Ans G S T ℓ ↔ P'.Ans G' S T ℓ) := by
  constructor
  · intro h S T hS hT ℓ
    rw [ans_iff_dist, ans_iff_dist]
    constructor
    · rintro ⟨x, hx, y, hy, d, hd, hle⟩
      exact ⟨x, hx, y, hy, d, by rw [← h x (hS x hx) y (hT y hy)]; exact hd, hle⟩
    · rintro ⟨x, hx, y, hy, d, hd, hle⟩
      exact ⟨x, hx, y, hy, d, by rw [h x (hS x hx) y (hT y hy)]; exact hd, hle⟩
  · intro h x hx y hy
    apply option_eq_of_bounds
    intro ℓ
    rw [← pairRoute_iff_dist, ← pairRoute_iff_dist, pairRoute_iff_ans, pairRoute_iff_ans]
    exact h [x] [y] (by simpa using hx) (by simpa using hy) ℓ

/-- **Question-by-question conservativity is equality of the old-grain profiles of the two tops and of
the two bottoms** (both presentations with sound containment and resolved known connections): by the
sandwich, the field of a route question is read off the top and the bottom. -/
theorem single_iff_extremes {P Pc : Pres} (K : Coarsening P Pc) (hs : P.struct = true)
    (hr : P.resolved = true) (hsc : Pc.struct = true) (hrc : Pc.resolved = true) :
    SingleConservative K ↔
      (∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, Pc.dist Pc.top x y = P.dist P.top x y) ∧
      (∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, Pc.dist Pc.bot x y = P.dist P.bot x y) := by
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, P.bot_completes hr⟩
  obtain ⟨h1c, h2c⟩ := (Pc.nonempty_iff).1 ⟨_, Pc.bot_completes hrc⟩
  have yesC : ∀ S T ℓ, (∃ G, Pc.Completes G ∧ Pc.Ans G S T ℓ) ↔ Pc.Ans Pc.top S T ℓ := by
    intro S T ℓ; rw [Pc.possYes_iff]; simp [h1c, h2c]
  have yesF : ∀ S T ℓ, (∃ H, P.Completes H ∧ P.Ans H S T ℓ) ↔ P.Ans P.top S T ℓ := by
    intro S T ℓ; rw [P.possYes_iff]; simp [h1, h2]
  have noC := Pc.possNo_iff hsc hrc
  have noF := P.possNo_iff hs hr
  rw [profile_eq_iff_ans, profile_eq_iff_ans]
  constructor
  · intro h
    refine ⟨fun S T hS hT ℓ => ?_, fun S T hS hT ℓ => ?_⟩
    · have := h S T hS hT ℓ True
      simp only [iff_true] at this
      rwa [yesC, yesF] at this
    · have := h S T hS hT ℓ False
      simp only [iff_false] at this
      rw [noC, noF] at this
      exact not_iff_not.1 this
  · rintro ⟨ht, hb⟩ S T hS hT ℓ b
    by_cases hb' : b
    · simp only [hb', iff_true]; rw [yesC, yesF]; exact ht S T hS hT ℓ
    · simp only [hb', iff_false]; rw [noC, noF]; exact not_congr (hb S T hS hT ℓ)

/-- The executable comparison of the two tops and the two bottoms on the old referents.  It returns a
Boolean on every input; its meaning (`single_iff_check`) needs sound containment and resolved known
connections on both sides, which `extremesAgree?` checks. -/
def extremesAgreeB (P Pc : Pres) : Bool :=
  Pc.refs.all (fun x => Pc.refs.all (fun y =>
    Pc.distB Pc.top x y == P.distB P.top x y && Pc.distB Pc.bot x y == P.distB P.bot x y))

/-- **Question-by-question conservativity is decided by two profile comparisons.** -/
theorem single_iff_check {P Pc : Pres} (K : Coarsening P Pc) (hs : P.struct = true)
    (hr : P.resolved = true) (hsc : Pc.struct = true) (hrc : Pc.resolved = true) :
    SingleConservative K ↔ extremesAgreeB P Pc = true := by
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, P.bot_completes hr⟩
  obtain ⟨h1c, h2c⟩ := (Pc.nonempty_iff).1 ⟨_, Pc.bot_completes hrc⟩
  have tF := P.top_completes h1 h2
  have tC := Pc.top_completes h1c h2c
  have bF := P.bot_completes hr
  have bC := Pc.bot_completes hrc
  rw [single_iff_extremes K hs hr hsc hrc]
  simp only [extremesAgreeB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, distB_eq tF, distB_eq tC,
    distB_eq bF, distB_eq bC]
  constructor
  · rintro ⟨ht, hb⟩ x hx y hy; exact ⟨ht x hx y hy, hb x hx y hy⟩
  · intro h; exact ⟨fun x hx y hy => (h x hx y hy).1, fun x hx y hy => (h x hx y hy).2⟩

/-- **Deciding question-by-question conservativity**: `none` (declined) unless both presentations
have sound containment and resolved known connections; otherwise the comparison of the extremes. -/
def extremesAgree? (P Pc : Pres) : Option Bool :=
  if P.struct && P.resolved && Pc.struct && Pc.resolved then some (extremesAgreeB P Pc) else none

/-- **Correctness of the conservativity test**: it answers exactly on its class, and its answer is
question-by-question conservativity of the coarsening. -/
theorem extremesAgree?_eq_some {P Pc : Pres} (K : Coarsening P Pc) {b : Bool} :
    extremesAgree? P Pc = some b ↔
      P.struct = true ∧ P.resolved = true ∧ Pc.struct = true ∧ Pc.resolved = true ∧
        (b = true ↔ SingleConservative K) := by
  unfold extremesAgree?
  by_cases hc : (P.struct && P.resolved && Pc.struct && Pc.resolved) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hs, hr⟩, hsc⟩, hrc⟩ := hc
    rw [single_iff_check K hs hr hsc hrc]
    simp only [Option.some.injEq, hs, hr, hsc, hrc, true_and]
    cases b <;> cases extremesAgreeB P Pc <;> simp
  · rw [ite_eq_right hc]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hs, hr, hsc, hrc, -⟩
    exact hc (by simp [hs, hr, hsc, hrc])

/-- The conservativity test declines exactly outside its class. -/
theorem extremesAgree?_eq_none {P Pc : Pres} :
    extremesAgree? P Pc = none ↔
      ¬ (P.struct = true ∧ P.resolved = true ∧ Pc.struct = true ∧ Pc.resolved = true) := by
  unfold extremesAgree?
  by_cases hc : (P.struct && P.resolved && Pc.struct && Pc.resolved) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hs, hr⟩, hsc⟩, hrc⟩ := hc
    simp [hs, hr, hsc, hrc]
  · rw [ite_eq_right hc]
    simp only [Bool.and_eq_true, not_and] at hc
    simp only [true_iff, not_and]
    intro hs hr hsc hrc
    exact hc ⟨⟨hs, hr⟩, hsc⟩ hrc

/-- A structure without connections answers no to every route question. -/
theorem not_ans_of_no_edges {P : Pres} {G : Comp} (h : G.E = []) (S T : List Nat) (ℓ : Nat) :
    ¬ P.Ans G S T ℓ := by
  rintro ⟨a, c, k, -, -, h1, -, w⟩
  obtain ⟨⟨m, hm⟩, -⟩ := walk_ends w h1
  rw [h] at hm; cases hm

/-! ## Joint conservativity without a section -/

namespace WithoutSection
open Organization.Redescription.WithoutSection

/-- **The coarsening of `Organization.Redescription.WithoutSection` is jointly conservative** (and has
no section, `Organization.Redescription.WithoutSection.no_section`): one fine completion matches a
coarse completion on all route questions at once. -/
theorem jointConservative : JointConservative K := by
  refine (jointConservative_iff_lift K).2 fun G hG => ⟨up G, up_completes hG, ?_⟩
  have hok := renameOK hG
  have hG' := Form.Pres.rename_completes hG hok
  refine agree_route_iff.2 fun S T ℓ => ?_
  have own_eq : ∀ a ∈ (Form.Pres.rename ρ ι G).leaves,
      (K.coarsen (up G)).owner a = (Form.Pres.rename ρ ι G).owner a := by
    intro a ha
    have hne : a ≠ 9 := fun h => by have := ge10 ha; omega
    show ((up G).owner a).map K.cmap = _
    simp only [up]; rw [ite_eq_right hne]
    cases ho : (Form.Pres.rename ρ ι G).owner a with
    | none => rfl
    | some o =>
      have := Organization.Redescription.WithoutSection.Pc_holder (hG'.own a ha o ho).1
      subst this; rfl
  rw [Form.Pres.ans_congr Organization.Redescription.WithoutSection.Pc (G := K.coarsen (up G)) (H := Form.Pres.rename ρ ι G) rfl
    (fun e he => ⟨own_eq _ (hG'.edges e he).1, own_eq _ (hG'.edges e he).2⟩) S T ℓ,
    Form.Pres.ans_rename hG hok]

end WithoutSection

/-! ## Question-by-question conservativity is strictly weaker -/

namespace Atomic

/-- Coarse: points `1`, `3` and an open holder `2`. -/
def Pc : Pres := ⟨[1, 2, 3], [], [2], [], [], [], [], []⟩
/-- Fine: the same referents, `2` declared atomic. -/
def Pf : Pres := ⟨[1, 2, 3], [], [], [], [], [], [], []⟩

/-- Forgetting atomicity is a certified coarsening. -/
def K : Coarsening Pf Pc := Coarsening.ofCheck id (by decide)

theorem Pc_ups (o : Nat) : Pc.ups o = [o] := by simp [Pres.ups, Pres.upsF, Pres.parentOf, Pc]
theorem Pf_ups (o : Nat) : Pf.ups o = [o] := by simp [Pres.ups, Pres.upsF, Pres.parentOf, Pf]

/-- The two presentations read every structure alike. -/
theorem ans_eq (G : Comp) (S T : List Nat) (ℓ : Nat) : Pc.Ans G S T ℓ ↔ Pf.Ans G S T ℓ := by
  unfold Pres.Ans Pres.den; simp only [Pc_ups, Pf_ups]

/-- The two tops answer alike. -/
theorem top_ans (S T : List Nat) (ℓ : Nat) : Pc.Ans Pc.top S T ℓ ↔ Pf.Ans Pf.top S T ℓ := by
  rw [Pc.ans_top_iff, Pf.ans_top_iff]
  have hE : Pc.topE = Pf.topE := by decide
  have hh : Pc.holders = Pf.holders := by decide
  have hs : Pc.topSet = Pf.topSet := by
    funext S; simp only [Pres.topSet, hh, Pc_ups, Pf_ups]
  rw [hE, hs]

/-- A completion of both presentations without connections. -/
def G₀ : Comp := ⟨[1, 2, 3], fun a => if a = 1 ∨ a = 2 ∨ a = 3 then some a else none, []⟩

theorem G₀_coarse : Pc.Completes G₀ := (Pc.completesB_iff G₀).1 (by decide)
theorem G₀_fine : Pf.Completes G₀ := (Pf.completesB_iff G₀).1 (by decide)

/-- **Forgetting atomicity is question-by-question conservative.** -/
theorem single : SingleConservative K := by
  intro S T _ _ ℓ b
  by_cases hb : b
  · simp only [hb, iff_true]
    rw [Pc.possYes_iff, Pf.possYes_iff, top_ans]
    have h1 : Pc.presOK = true ∧ Pc.knownOK = true := by decide
    have h2 : Pf.presOK = true ∧ Pf.knownOK = true := by decide
    simp only [h1, h2, true_and]
  · simp only [hb, iff_false]
    exact ⟨fun _ => ⟨G₀, G₀_fine, not_ans_of_no_edges rfl S T ℓ⟩,
      fun _ => ⟨G₀, G₀_coarse, not_ans_of_no_edges rfl S T ℓ⟩⟩

/-- The same, decided by comparing the extremes. -/
theorem single_by_check : SingleConservative K :=
  (single_iff_check K (by decide) (by decide) (by decide) (by decide)).2 (by decide)

/-- The same, by the refusing test: it answers, and answers `true`. -/
theorem single_by_test : SingleConservative K :=
  ((extremesAgree?_eq_some K (b := true)).1 (by decide)).2.2.2.2.1 rfl

/-- A coarse completion entering `2` from `1` at the leaf `7` and leaving `2` to `3` from the leaf
`8`. -/
def Gs : Comp :=
  ⟨[1, 3, 7, 8], fun a => if a = 1 then some 1 else if a = 3 then some 3
    else if a = 7 ∨ a = 8 then some 2 else none, [(1, 7), (8, 3)]⟩

theorem Gs_completes : Pc.Completes Gs := (Pc.completesB_iff Gs).1 (by decide)

theorem Gs_profile : Pc.dist Gs 1 2 = some 1 ∧ Pc.dist Gs 2 3 = some 1 ∧ Pc.dist Gs 1 3 = none := by
  simp only [← distB_eq Gs_completes]; decide

/-- A one-step route between two points of the fine presentation is a connection between them. -/
theorem edge_of_dist_one {H : Comp} (hH : Pf.Completes H) {x y : Nat} (hx : Pf.isPoint x = true)
    (hy : Pf.isPoint y = true) (h : Pf.dist H x y = some 1) :
    (x, y) ∈ H.E ∧ Pf.den H x x ∧ Pf.den H y y := by
  obtain ⟨-, ⟨a, c, ha, hc, w⟩, -⟩ := dist_spec h
  cases w with
  | cons he w0 =>
    cases w0
    have hl := hH.edges _ he
    have hs : Pf.struct = true := by decide
    have e1 := Pf.point_leaf hs hH hx hl.1 ha
    have e2 := Pf.point_leaf hs hH hy hl.2 hc
    subst e1; subst e2
    exact ⟨he, ha, hc⟩

/-- **No fine completion has the profile of `Gs`**: the single leaf of `2` composes the two one-step
routes. -/
theorem no_fine_profile {H : Comp} (hH : Pf.Completes H) :
    ¬ (Pf.dist H 1 2 = some 1 ∧ Pf.dist H 2 3 = some 1 ∧ Pf.dist H 1 3 = none) := by
  rintro ⟨h12, h23, h13⟩
  obtain ⟨e1, d1, -⟩ := edge_of_dist_one hH (by decide) (by decide) h12
  obtain ⟨e2, -, d3⟩ := edge_of_dist_one hH (by decide) (by decide) h23
  rw [dist_eq_none] at h13
  exact h13 2 (by omega) ⟨1, 3, d1, d3, .cons e1 (.cons e2 (.nil 3))⟩

/-- **Question-by-question conservativity does not give joint conservativity.** -/
theorem single_not_joint : SingleConservative K ∧ ¬ JointConservative K := by
  refine ⟨single, fun h => ?_⟩
  obtain ⟨H, hH, hd⟩ := (jointConservative_iff_profile K (by decide)).1 h Gs Gs_completes
  obtain ⟨g12, g23, g13⟩ := Gs_profile
  exact no_fine_profile hH ⟨(hd 1 (by decide) 2 (by decide)).trans g12,
    (hd 2 (by decide) 3 (by decide)).trans g23, (hd 1 (by decide) 3 (by decide)).trans g13⟩

end Atomic

end Organization.Redescription.Joint
