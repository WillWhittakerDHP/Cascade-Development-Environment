import Form.OpenGlue.Excursion
import Cascade.Excursion.Seal
import Form.Witness

/-!
# Form.OpenGlue.Extremal — inside route questions decided by extremal excursion summaries

Across a sealed cut (`Form.Pres.Open.Cut`), an inside route question is read off the inside part
and the outside excursion summary of each completion (`Cut.ans_inside_iff`).  Over the family the
outside acts through the pair (interface value, excursion summary) of each admitted outside part
(`Cut.field_inside_route`); an open interface holder makes that set of pairs unbounded.  With **no
evidence beyond the presentation**, two pairs suffice, and each comes from **one** completion:

* `possYes_iff_top` — **yes is possible iff the family is nonempty and the inside part of the top
  completion, with the excursion summary of the top's outside part, has the route**;
* `possNo_iff_bot` — for a structurally sound, resolved presentation, **no is possible iff the inside
  part of the bottom completion, with the excursion summary of the bottom's outside part, lacks the
  route**;
* `top_pair_max` — every compatible pair (inside part of one completion, outside part of another,
  equal interface values) that has the route is dominated by the top pair; no naming discipline is
  needed;
* `bot_pair_min` — every compatible disciplined pair has the route when the bottom pair has it;
* `qVerdict_route`, `qVerdict_extremal` — **end to end**: the declarative verdict over all
  completions (`Form.Pres.qVerdict`) of the inside route question is the extremal reading, with
  *no admissible situation* exactly when the global guard (`presOK`, `knownOK`) fails;
  `inapplicable` never occurs (the route question has no presupposition).

Correlation is kept because each extremal pair is the pair of parts of one completion: the
excursions used come from one outside member (the top's, or the bottom's), never from a union or an
intersection over members (`Cascade.Excursion.Correlated.union_not_exact`,
`Cascade.Excursion.Disjunctive.inter_not_exact`).  The hypotheses are where the extremal members
come from: the presentation itself is the only evidence.

## Where the hypotheses are needed (countermodels on actual presentations)

* `Alternatives` — **disjunctive evidence destroys the top**: an outside known to be one of two
  scopes, each allowing one of two excursions.  Every completion of either scope answers *no*;
  both scopes are contained in the scope allowing both excursions, whose top answers *yes*
  (`top_destroyed`); the union of the alternatives' top excursions answers *yes* as well
  (`union_answers_yes`) — the presentation instance of `Correlated.union_not_exact`.
* `Unresolved` — **a known connection attached to a closed whole destroys the bottom**: the outside
  knows that the interface point `4` connects to the closed whole `7`, whose parts lead to
  different interface points.  No completion's outside excursion summary is contained in every
  completion's (`no_minimal_member`): there is no bottom.  Both "the route to `2`" and "the route
  to `3`" can fail, yet "the route to `2` or to `3`" is determined *yes* (`determined_yes_or`);
  `Form.Pres.ask` declines (`ask_declines`).
-/

namespace Form.Pres

open Classical in
/-- **The declarative verdict of a route question without presupposition**: yes is possible when
some completion has the route, no when some completion lacks it; `inapplicable` never occurs. -/
theorem qVerdict_route (P : Pres) (S T : List Nat) (ℓ : Nat) :
    P.qVerdict .tt (.atom (.route S T ℓ)) =
      Cascade.Verdict.ofPoss ⟨decide (∃ G, P.Completes G ∧ P.Ans G S T ℓ),
        decide (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ), false⟩ := by
  unfold qVerdict
  have h1 : P.QPossible .tt (.atom (.route S T ℓ)) .yes ↔ ∃ G, P.Completes G ∧ P.Ans G S T ℓ := by
    rw [P.qPossible_yes]
    simp only [Lf.holds, AHolds, true_and]
    constructor
    · rintro ⟨G, v, hG, h⟩; exact ⟨G, hG, h⟩
    · rintro ⟨G, hG, h⟩; exact ⟨G, val0, hG, h⟩
  have h2 : P.QPossible .tt (.atom (.route S T ℓ)) .no ↔ ∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ := by
    rw [P.qPossible_no]
    simp only [Lf.holds, AHolds, true_and]
    constructor
    · rintro ⟨G, v, hG, h⟩; exact ⟨G, hG, h⟩
    · rintro ⟨G, hG, h⟩; exact ⟨G, val0, hG, h⟩
  have h3 : ¬ P.QPossible .tt (.atom (.route S T ℓ)) .inapplicable := by
    rw [P.qPossible_inap]
    simp [Lf.holds]
  congr 2
  · exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff]; exact h1)
  · exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff]; exact h2)
  · simpa using h3

end Form.Pres

namespace Form.Pres.Open
open Cascade.Answer Cascade.Family Cascade.Excursion

namespace Cut
variable {R : Pres} (C : Cut R)

/-! ## The top carries every compatible pair -/

theorem toTop_of_owner {G : Comp} {a o : Nat} (h : G.owner a = some o) : R.toTop G a = o := by
  simp [Pres.toTop, h]

/-- The map into the top keeps the side of every leaf. -/
theorem cls_top_toTop {G : Comp} (hG : R.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    C.cls R.top (R.toTop G a) = C.cls G a := by
  have h := (R.toTop_spec hG ha).2
  simp only [cls, Pres.top]
  rw [h]

theorem inEdge_top_toTop {G : Comp} (hG : R.Completes G) {e : Edge} (he : e ∈ G.E) :
    C.InEdge R.top (R.toTop G e.1, R.toTop G e.2) ↔ C.InEdge G e := by
  have hl := hG.edges e he
  simp only [InEdge, C.cls_top_toTop hG hl.1, C.cls_top_toTop hG hl.2]

/-- Inside steps go to inside steps of the top. -/
theorem step_ins_top {G : Comp} (hG : R.Completes G) {x y : Nat} (h : step (C.ins G) x y) :
    step (C.ins R.top) (R.toTop G x) (R.toTop G y) := by
  obtain ⟨he, hin⟩ := h
  exact ⟨R.toTop_edge hG he, (C.inEdge_top_toTop hG he).2 hin⟩

/-- Outside steps go to outside steps of the top. -/
theorem step_out_top {G : Comp} (hG : R.Completes G) {x y : Nat} (h : step (C.out G) x y) :
    step (C.out R.top) (R.toTop G x) (R.toTop G y) := by
  obtain ⟨he, hin⟩ := h
  exact ⟨R.toTop_edge hG he, fun h' => hin ((C.inEdge_top_toTop hG he).1 h')⟩

/-- Interface leaves go to interface leaves of the top. -/
theorem faceLeaf_out_top {G : Comp} (hG : R.Completes G) {a : Nat} (h : C.FaceLeaf (C.out G) a) :
    C.FaceLeaf (C.out R.top) (R.toTop G a) := by
  obtain ⟨ha, hc⟩ := (C.faceLeaf_out_iff G a).1 h
  exact (C.faceLeaf_out_iff R.top _).2 ⟨(R.toTop_spec hG ha).1, by rw [C.cls_top_toTop hG ha, hc]⟩

/-- **Every excursion of a completion is carried to an excursion of the top.** -/
theorem exc_top {G : Comp} (hG : R.Completes G) {k a b : Nat} (h : C.exc (C.out G) k a b) :
    C.exc (C.out R.top) k (R.toTop G a) (R.toTop G b) := by
  obtain ⟨ha, hb, hk, w⟩ := h
  exact ⟨C.faceLeaf_out_top hG ha, C.faceLeaf_out_top hG hb, hk,
    w.map (R.toTop G) (fun x y h => C.step_out_top hG h)⟩

/-- Endpoints of inside referents go to endpoints in the top. -/
theorem denP_ins_top {G : Comp} (hG : R.Completes G) {s a : Nat} (h : denP R (C.ins G) s a) :
    denP R (C.ins R.top) s (R.toTop G a) := by
  obtain ⟨o, ho, hs⟩ := h
  have hl : C.InLeaf G a := by
    by_contra hn; simp only [ins, hn, ↓reduceIte] at ho; cases ho
  simp only [ins, hl, ↓reduceIte] at ho
  have hspec := R.toTop_spec hG hl.1
  have hlt : C.InLeaf R.top (R.toTop G a) := ⟨hspec.1, by rw [C.cls_top_toTop hG hl.1]; exact hl.2⟩
  refine ⟨o, ?_, hs⟩
  simp only [ins, hlt, ↓reduceIte]
  exact hspec.2.trans ho

/-- **The top pair dominates every compatible pair.**  If the inside part of one completion, with
the excursion summary of the outside part of another completion with the same interface value, has
an inside route, so has the top pair.  No naming discipline is assumed. -/
theorem top_pair_max {G₁ G₂ : Comp} (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂)
    (hf : C.faceOf G₁ = C.faceOf G₂) {S T : List Nat} {ℓ : Nat}
    (h : insideRoute R (C.ins G₁) (C.exc (C.out G₂)) S T ℓ) :
    insideRoute R (C.ins R.top) (C.exc (C.out R.top)) S T ℓ := by
  refine RouteW.map (R.toTop G₁) ?_ (fun a ⟨s, hs, hd⟩ => ⟨s, hs, C.denP_ins_top hG₁ hd⟩)
    (fun a ⟨s, hs, hd⟩ => ⟨s, hs, C.denP_ins_top hG₁ hd⟩) h
  rintro j x y (⟨rfl, hst⟩ | hx)
  · exact Or.inl ⟨rfl, C.step_ins_top hG₁ hst⟩
  · right
    -- the endpoints of an excursion of `G₂` are interface leaves of `G₁` with the same owners
    have same : ∀ a, C.FaceLeaf (C.out G₂) a → R.toTop G₂ a = R.toTop G₁ a := by
      intro a ha
      obtain ⟨ha2, hc⟩ := (C.faceLeaf_out_iff G₂ a).1 ha
      obtain ⟨o, ho, hs⟩ := C.owner_of_cls_face hc
      have hm : (a, o) ∈ C.faceOf G₁ := by rw [hf]; exact ⟨ha2, ho, hs⟩
      rw [toTop_of_owner ho, toTop_of_owner hm.2.1]
    have := C.exc_top hG₂ hx
    rwa [same x hx.1, same y hx.2.1] at this

/-! ## The extremal theorem -/

/-- **Possible yes, from the top pair and the global guard.** -/
theorem possYes_iff_top {S T : List Nat} (hS : ∀ s ∈ S, C.side s = .ins)
    (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    (∃ G, R.Completes G ∧ R.Ans G S T ℓ) ↔
      R.presOK = true ∧ R.knownOK = true ∧
        insideRoute R (C.ins R.top) (C.exc (C.out R.top)) S T ℓ := by
  rw [R.possYes_iff]
  constructor
  · rintro ⟨h1, h2, h⟩
    exact ⟨h1, h2, (C.ans_inside_iff (R.top_completes h1 h2) hS hT ℓ).1 h⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨h1, h2, (C.ans_inside_iff (R.top_completes h1 h2) hS hT ℓ).2 h⟩

/-- **Possible no, from the bottom pair** (structurally sound, resolved presentations; the family is
then nonempty). -/
theorem possNo_iff_bot (hs : R.struct = true) (hr : R.resolved = true) {S T : List Nat}
    (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ) ↔
      ¬ insideRoute R (C.ins R.bot) (C.exc (C.out R.bot)) S T ℓ := by
  rw [R.possNo_iff hs hr, C.ans_inside_iff (R.bot_completes hr) hS hT ℓ]

/-- **The bottom pair is below every compatible disciplined pair**: if the bottom pair has the
route, so has the inside part of any disciplined completion with the excursion summary of any
disciplined completion's outside part of the same interface value. -/
theorem bot_pair_min (hs : R.struct = true) (hr : R.resolved = true) {nm : Nat → Side}
    {G₁ G₂ : Comp} (h₁ : G₁ ∈ C.fam nm) (h₂ : G₂ ∈ C.fam nm) (hf : C.faceOf G₁ = C.faceOf G₂)
    {S T : List Nat} (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) {ℓ : Nat}
    (h : insideRoute R (C.ins R.bot) (C.exc (C.out R.bot)) S T ℓ) :
    insideRoute R (C.ins G₁) (C.exc (C.out G₂)) S T ℓ := by
  have hc := C.recomb_completes h₁.1 h₂.1 h₁.2 h₂.2 hf
  have hb := (C.ans_inside_iff (R.bot_completes hr) hS hT ℓ).2 h
  have hG := (C.ans_inside_iff hc hS hT ℓ).1 (R.bot_ans hs hr hc hb)
  rwa [C.ins_recomb h₁.1 h₂.1 h₁.2 h₂.2 hf, C.out_recomb h₁.1 h₂.1 h₁.2 h₂.2 hf] at hG

open Classical in
/-- **End to end**: the declarative verdict over all completions of an inside route question is
read off the global guard, the top pair and (for resolved presentations) the bottom pair. -/
theorem qVerdict_extremal {S T : List Nat} (hS : ∀ s ∈ S, C.side s = .ins)
    (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    R.qVerdict .tt (.atom (.route S T ℓ)) =
      Cascade.Verdict.ofPoss
        ⟨decide (R.presOK = true ∧ R.knownOK = true ∧
            insideRoute R (C.ins R.top) (C.exc (C.out R.top)) S T ℓ),
          decide (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ), false⟩ := by
  rw [R.qVerdict_route]
  congr 2
  exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff]; exact C.possYes_iff_top hS hT ℓ)

open Classical in
/-- **End to end, resolved case**: no admissible situation never occurs, and the verdict is read off
the two extremal pairs alone. -/
theorem qVerdict_extremal_resolved (hs : R.struct = true) (hr : R.resolved = true) {S T : List Nat}
    (hS : ∀ s ∈ S, C.side s = .ins) (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : Nat) :
    R.qVerdict .tt (.atom (.route S T ℓ)) =
      Cascade.Verdict.ofPoss
        ⟨decide (insideRoute R (C.ins R.top) (C.exc (C.out R.top)) S T ℓ),
          decide (¬ insideRoute R (C.ins R.bot) (C.exc (C.out R.bot)) S T ℓ), false⟩ := by
  have hne : ∃ G, R.Completes G := ⟨_, R.bot_completes hr⟩
  obtain ⟨h1, h2⟩ := (R.nonempty_iff).1 hne
  rw [C.qVerdict_extremal hS hT ℓ]
  congr 2
  · exact Bool.eq_iff_iff.2 (by simp [h1, h2])
  · exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff]; exact C.possNo_iff_bot hs hr hS hT ℓ)

end Cut

/-! ## Monotonicity of the family in the declared scope -/

/-- Enlarging the declared scope keeps every completion: licensing is monotone in `possible`. -/
theorem lic_of_scope {P P' : Pres} (hr : P'.refs = P.refs) (hp : P'.parent = P.parent)
    (hc : P'.closedB = P.closedB) (he : P'.excluded = P.excluded)
    (hpos : ∀ d ∈ P.possible, d ∈ P'.possible) {oa oc : Option Nat} (h : P.lic oa oc = true) :
    P'.lic oa oc = true := by
  have hups : ∀ o, P'.ups o = P.ups o := by
    intro o; unfold Pres.ups; rw [hr]
    exact Pres.upsF_congr P P' _ o (fun x _ => by simp only [Pres.parentOf, hp])
  have hupsO : ∀ oa, P'.upsO oa = P.upsO oa := by
    intro oa; cases oa <;> simp [Pres.upsO, hups]
  rw [Pres.lic_iff] at h ⊢
  rw [he, hc]
  simp only [hupsO, hups]
  exact ⟨h.1, fun x hx => (h.2 x hx).imp id (fun ⟨d, hd, h'⟩ => ⟨d, hpos d hd, h'⟩)⟩

theorem completes_of_scope {P P' : Pres} (hr : P'.refs = P.refs) (hp : P'.parent = P.parent)
    (ho : P'.openI = P.openI) (hc : P'.closedB = P.closedB) (hu : P'.unsettled = P.unsettled)
    (hk : P'.known = P.known) (he : P'.excluded = P.excluded)
    (hpos : ∀ d ∈ P.possible, d ∈ P'.possible) {G : Comp} (hG : P.Completes G) :
    P'.Completes G := by
  have hups : ∀ o, P'.ups o = P.ups o := by
    intro o; unfold Pres.ups; rw [hr]
    exact Pres.upsF_congr P P' _ o (fun x _ => by simp only [Pres.parentOf, hp])
  have hden : ∀ x a, P'.den G x a ↔ P.den G x a := by intro x a; simp only [Pres.den, hups]
  have hch : ∀ x, P'.hasChild x = P.hasChild x := by intro x; simp only [Pres.hasChild, hp]
  have hhold : ∀ x, P'.isHolder x = P.isHolder x := by intro x; simp only [Pres.isHolder, hr, ho, hch]
  have hpt : ∀ x, P'.isPoint x = P.isPoint x := by intro x; simp only [Pres.isPoint, hr, ho, hch]
  refine ⟨hG.edges, fun a ha o h => ?_, fun x hx hm => ?_, fun e h => ?_, fun e h => ?_⟩
  · rw [hhold, hpt]; exact hG.own a ha o h
  · rw [hr] at hx; rw [hu] at hm
    obtain ⟨a, ha, hd⟩ := hG.pres x hx hm
    exact ⟨a, ha, (hden x a).2 hd⟩
  · exact lic_of_scope hr hp hc he hpos (hG.lic e h)
  · rw [hk] at h
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e h
    exact ⟨f, hf, (hden _ _).2 h1, (hden _ _).2 h2⟩

/-! ## Disjunctive evidence destroys the top -/

namespace Alternatives

/-- Inside points `1`, `2`, `3`; interface points `4 … 7`; all boundaries closed.  Known inside
connections `1 → 4`, `5 → 2`, `2 → 6`, `7 → 3`.  The route `1 ⇝ 3` needs the excursions `4 ⇝ 5`
and `6 ⇝ 7`.  `RA` allows the first, `RB` the second, `RAB` both. -/
def base : List Edge := [(1, 4), (5, 2), (2, 6), (7, 3)]
def RA : Pres := ⟨[1, 2, 3, 4, 5, 6, 7], [], [], [1, 2, 3, 4, 5, 6, 7], [], base, base ++ [(4, 5)], []⟩
def RB : Pres := ⟨[1, 2, 3, 4, 5, 6, 7], [], [], [1, 2, 3, 4, 5, 6, 7], [], base, base ++ [(6, 7)], []⟩
def RAB : Pres :=
  ⟨[1, 2, 3, 4, 5, 6, 7], [], [], [1, 2, 3, 4, 5, 6, 7], [], base, base ++ [(4, 5), (6, 7)], []⟩

def side (x : Nat) : Side := if x ≤ 3 then .ins else .face

def CA : Cut RA where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

def CB : Cut RB where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

def CAB : Cut RAB where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

theorem noA : ¬ ∃ G, RA.Completes G ∧ RA.Ans G [1] [3] 6 := by
  rw [RA.possYes_iff, RA.ans_top_iff]; decide

theorem noB : ¬ ∃ G, RB.Completes G ∧ RB.Ans G [1] [3] 6 := by
  rw [RB.possYes_iff, RB.ans_top_iff]; decide

theorem yesAB : ∃ G, RAB.Completes G ∧ RAB.Ans G [1] [3] 6 := by
  rw [RAB.possYes_iff, RAB.ans_top_iff]; decide

/-- Both alternatives lie in the family of the scope allowing both excursions. -/
theorem alternatives_sub (G : Comp) (h : RA.Completes G ∨ RB.Completes G) : RAB.Completes G := by
  rcases h with h | h
  · exact completes_of_scope (P := RA) (P' := RAB) rfl rfl rfl rfl rfl rfl rfl (by decide) h
  · exact completes_of_scope (P := RB) (P' := RAB) rfl rfl rfl rfl rfl rfl rfl (by decide) h

/-- The top of each alternative supplies one of the two excursions. -/
theorem excursion_A : CAB.exc (CAB.out RA.top) 1 4 5 :=
  ⟨(CAB.faceLeaf_out_iff _ 4).2 ⟨by decide, by decide⟩, (CAB.faceLeaf_out_iff _ 5).2 ⟨by decide, by decide⟩,
    le_refl 1, .cons (m := 5) ⟨by decide, by decide⟩ (.nil 5)⟩

theorem excursion_B : CAB.exc (CAB.out RB.top) 1 6 7 :=
  ⟨(CAB.faceLeaf_out_iff _ 6).2 ⟨by decide, by decide⟩, (CAB.faceLeaf_out_iff _ 7).2 ⟨by decide, by decide⟩,
    le_refl 1, .cons (m := 7) ⟨by decide, by decide⟩ (.nil 7)⟩

/-- **Disjunctive evidence destroys the top.**  Under the evidence "the outside is one of the two
alternatives", every admitted completion answers *no*; every admitted completion is a completion of
the scope allowing both excursions, whose top answers *yes*; each alternative's top supplies one of
the two excursions, and the route needs both from one member. -/
theorem top_destroyed :
    (∀ G, (RA.Completes G ∨ RB.Completes G) → ¬ RAB.Ans G [1] [3] 6) ∧
      (∀ G, (RA.Completes G ∨ RB.Completes G) → RAB.Completes G) ∧
      RAB.Completes RAB.top ∧ RAB.Ans RAB.top [1] [3] 6 ∧
      CAB.exc (CAB.out RA.top) 1 4 5 ∧ CAB.exc (CAB.out RB.top) 1 6 7 := by
  refine ⟨fun G h hans => ?_, alternatives_sub, RAB.top_completes (by decide) (by decide),
    (RAB.ans_top_iff _ _ _).2 (by decide), excursion_A, excursion_B⟩
  rcases h with h | h
  · exact noA ⟨G, h, hans⟩
  · exact noB ⟨G, h, hans⟩

theorem inStep {x y : Nat} (h : (x, y) ∈ RAB.topE ∧ CAB.InEdge RAB.top (x, y)) :
    Cut.step (CAB.ins RAB.top) x y := h

/-- **The union of the alternatives' top excursions is the wrong summary**: with the inside part of
the top, it answers *yes*, while no completion of either alternative has the route. -/
theorem union_answers_yes :
    Cut.insideRoute RAB (CAB.ins RAB.top)
      (fun k a b => CAB.exc (CAB.out RA.top) k a b ∨ CAB.exc (CAB.out RB.top) k a b) [1] [3] 6 := by
  refine ⟨1, 3, 6, ⟨1, by simp, 1, by decide, by decide⟩, ⟨3, by simp, 3, by decide, by decide⟩,
    by omega, Nat.le_refl 6, ?_⟩
  exact .cons (j := 1) (m := 4) (Or.inl ⟨rfl, inStep (by decide)⟩)
    (.cons (j := 1) (m := 5) (Or.inr (Or.inl excursion_A))
      (.cons (j := 1) (m := 2) (Or.inl ⟨rfl, inStep (by decide)⟩)
        (.cons (j := 1) (m := 6) (Or.inl ⟨rfl, inStep (by decide)⟩)
          (.cons (j := 1) (m := 7) (Or.inr (Or.inr excursion_B))
            (.cons (j := 1) (m := 3) (Or.inl ⟨rfl, inStep (by decide)⟩) (.nil 3))))))

-- the global procedure on the three presentations
example : RA.ask [1] [3] 6 = .determined false := by decide
example : RB.ask [1] [3] 6 = .determined false := by decide
example : RAB.ask [1] [3] 6 = .underdetermined := by decide

end Alternatives

/-! ## A known connection attached to a closed whole destroys the bottom -/

namespace Unresolved

/-- Inside points `1`, `2`, `3`; interface points `4`, `5`, `6`; outside closed whole `7` with point
parts `8`, `9`.  Known: `1 → 4`, `5 → 2`, `6 → 3` (inside), `4 → 7`, `8 → 5`, `9 → 6` (outside).  The
attachment of `4 → 7` is unresolved: it is realized at `8` or at `9`. -/
def R : Pres :=
  ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], [(8, 7), (9, 7)], [], [1, 2, 3, 4, 5, 6, 7],  [],
    [(1, 4), (5, 2), (6, 3), (4, 7), (8, 5), (9, 6)],
    [(1, 4), (5, 2), (6, 3), (4, 7), (8, 5), (9, 6)], []⟩

def side (x : Nat) : Side := if x ≤ 3 then .ins else if x ≤ 6 then .face else .out

def C : Cut R where
  side := side
  ups_ins := by decide
  ups_out := by decide
  ups_face := by decide
  face_bottom := by decide
  sealed_ext := by decide
  sealed_out := by decide

def own (a : Nat) : Option Nat := if 1 ≤ a ∧ a ≤ 9 ∧ a ≠ 7 then some a else none

/-- The attachment realized at `8`. -/
def G1 : Comp := ⟨[1, 2, 3, 4, 5, 6, 8, 9], own, [(1, 4), (5, 2), (6, 3), (4, 8), (8, 5), (9, 6)]⟩
/-- The attachment realized at `9`. -/
def G2 : Comp := ⟨[1, 2, 3, 4, 5, 6, 8, 9], own, [(1, 4), (5, 2), (6, 3), (4, 9), (8, 5), (9, 6)]⟩

theorem G1_completes : R.Completes G1 := (R.completesB_iff G1).1 (by decide)
theorem G2_completes : R.Completes G2 := (R.completesB_iff G2).1 (by decide)

theorem not_resolved : R.resolved = false := by decide

/-- `Form.Pres.ask` declines the disjunctive question: the presentation is not resolved. -/
theorem ask_declines : R.ask [1] [2, 3] 4 = .unsupported msgUnresolved := by rfl

/-- Each single question can be answered *no*. -/
theorem no_to_2 : ¬ R.Ans G2 [1] [2] 4 := fun h =>
  absurd ((R.ansB_iff G2_completes _ _ _).2 h) (by decide)
theorem no_to_3 : ¬ R.Ans G1 [1] [3] 4 := fun h =>
  absurd ((R.ansB_iff G1_completes _ _ _).2 h) (by decide)

/-- Every holder of `R` is a point. -/
theorem all_points : ∀ o ∈ R.refs, R.isHolder o = true → R.isPoint o = true := by decide

/-- A holder below a declared referent is the referent itself, or a part of the whole `7`. -/
theorem holders_below : ∀ o ∈ R.refs, R.isHolder o = true → ∀ x ∈ R.refs, x ∈ R.ups o →
    o = x ∨ (x = 7 ∧ (o = 8 ∨ o = 9)) := by decide

/-- No holder among `4`, `8`, `9` is licensed to an inside holder. -/
theorem no_lic_in : ∀ o ∈ R.refs, ∀ o' ∈ R.refs, (o = 4 ∨ o = 8 ∨ o = 9) → side o' = .ins →
    R.lic (some o) (some o') = false := by decide

theorem owner_self {G : Comp} (hG : R.Completes G) {a o : Nat} (ha : a ∈ G.leaves)
    (ho : G.owner a = some o) : a = o :=
  (hG.own a ha o ho).2 (all_points o (R.mem_refs_of_isHolder (hG.own a ha o ho).1) (hG.own a ha o ho).1)

/-- A leaf of a referent other than `7` is the referent itself, owned by itself. -/
theorem den_pt {G : Comp} (hG : R.Completes G) {x a : Nat} (hxR : x ∈ R.refs) (hx : x ≠ 7)
    (ha : a ∈ G.leaves) (hd : R.den G x a) : a = x ∧ G.owner a = some x := by
  obtain ⟨o, ho, hxo⟩ := hd
  rcases holders_below o (R.mem_refs_of_isHolder (hG.own a ha o ho).1) (hG.own a ha o ho).1 x hxR hxo
    with rfl | ⟨h7, -⟩
  · exact ⟨owner_self hG ha ho, ho⟩
  · exact absurd h7 hx

/-- A leaf of the whole `7` is `8` or `9`. -/
theorem den_seven {G : Comp} (hG : R.Completes G) {a : Nat} (ha : a ∈ G.leaves) (hd : R.den G 7 a) :
    a = 8 ∨ a = 9 := by
  obtain ⟨o, ho, hxo⟩ := hd
  have e := owner_self hG ha ho
  rcases holders_below o (R.mem_refs_of_isHolder (hG.own a ha o ho).1) (hG.own a ha o ho).1 7
    (by decide) hxo with rfl | ⟨-, h | h⟩
  · exact absurd (hG.own a ha 7 ho).1 (by decide)
  · exact Or.inl (e.trans h)
  · exact Or.inr (e.trans h)

/-- Every referent other than `7` is present as its own leaf. -/
theorem present {G : Comp} (hG : R.Completes G) {x : Nat} (hxR : x ∈ R.refs) (hx : x ≠ 7) :
    x ∈ G.leaves ∧ G.owner x = some x := by
  obtain ⟨a, ha, hd⟩ := hG.pres x hxR (show x ∉ ([] : List Nat) from List.not_mem_nil)
  obtain ⟨rfl, ho⟩ := den_pt hG hxR hx ha hd
  exact ⟨ha, ho⟩

/-- A known connection between points other than `7` is a connection of every completion. -/
theorem known_pt {G : Comp} (hG : R.Completes G) {x y : Nat} (he : (x, y) ∈ R.known)
    (hx : x ≠ 7) (hy : y ≠ 7) : (x, y) ∈ G.E := by
  obtain ⟨f, hf, h1, h2⟩ := hG.kn (x, y) he
  have hl := hG.edges f hf
  have hm : ∀ e ∈ R.known, e.1 ∈ R.refs ∧ e.2 ∈ R.refs := by decide
  have hxR : x ∈ R.refs := (hm _ he).1
  have hyR : y ∈ R.refs := (hm _ he).2
  rw [show f = (x, y) from Prod.ext (den_pt hG hxR hx hl.1 h1).1 (den_pt hG hyR hy hl.2 h2).1] at hf
  exact hf

/-- The attachment of `4 → 7` is realized at `8` or at `9`. -/
theorem attach {G : Comp} (hG : R.Completes G) : (4, 8) ∈ G.E ∨ (4, 9) ∈ G.E := by
  obtain ⟨f, hf, h1, h2⟩ := hG.kn (4, 7) (by decide)
  have hl := hG.edges f hf
  have e1 : f.1 = 4 := (den_pt hG (by decide) (by decide) hl.1 h1).1
  rcases den_seven hG hl.2 h2 with h | h
  · left; rw [show f = (4, 8) from Prod.ext e1 h] at hf; exact hf
  · right; rw [show f = (4, 9) from Prod.ext e1 h] at hf; exact hf

/-- **The disjunctive question is determined yes**, although each disjunct can fail. -/
theorem determined_yes_or : ∀ G, R.Completes G → R.Ans G [1] [2, 3] 4 := by
  intro G hG
  have h14 := known_pt hG (x := 1) (y := 4) (by decide) (by decide) (by decide)
  have h52 := known_pt hG (x := 5) (y := 2) (by decide) (by decide) (by decide)
  have h63 := known_pt hG (x := 6) (y := 3) (by decide) (by decide) (by decide)
  have h85 := known_pt hG (x := 8) (y := 5) (by decide) (by decide) (by decide)
  have h96 := known_pt hG (x := 9) (y := 6) (by decide) (by decide) (by decide)
  have o1 := (present hG (x := 1) (by decide) (by decide)).2
  have o2 := (present hG (x := 2) (by decide) (by decide)).2
  have o3 := (present hG (x := 3) (by decide) (by decide)).2
  rcases attach hG with h48 | h49
  · exact ⟨1, 2, 4, ⟨1, by simp, 1, o1, R.self_mem_ups 1⟩, ⟨2, by simp, 2, o2, R.self_mem_ups 2⟩,
      by omega, Nat.le_refl 4, .cons h14 (.cons h48 (.cons h85 (.cons h52 (.nil 2))))⟩
  · exact ⟨1, 3, 4, ⟨1, by simp, 1, o1, R.self_mem_ups 1⟩, ⟨3, by simp, 3, o3, R.self_mem_ups 3⟩,
      by omega, Nat.le_refl 4, .cons h14 (.cons h49 (.cons h96 (.cons h63 (.nil 3))))⟩

theorem exc_G1_no : ¬ C.exc (C.out G1) 2 4 6 := by
  rintro ⟨-, -, -, w⟩
  cases w with
  | cons h1 w =>
    cases w with
    | cons h2 w =>
      cases w
      obtain ⟨he1, -⟩ := h1; obtain ⟨he2, -⟩ := h2
      simp only [G1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he1 he2
      omega

theorem exc_G2_no : ¬ C.exc (C.out G2) 2 4 5 := by
  rintro ⟨-, -, -, w⟩
  cases w with
  | cons h1 w =>
    cases w with
    | cons h2 w =>
      cases w
      obtain ⟨he1, -⟩ := h1; obtain ⟨he2, -⟩ := h2
      simp only [G2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he1 he2
      omega

/-- An interface point is an interface leaf of the outside part of every completion. -/
theorem faceLeaf_pt {G : Comp} (hG : R.Completes G) {x : Nat} (hx : x = 4 ∨ x = 5 ∨ x = 6) :
    C.FaceLeaf (C.out G) x := by
  have hxR : x ∈ R.refs := by rcases hx with rfl | rfl | rfl <;> decide
  obtain ⟨hl, ho⟩ := present hG hxR (by omega)
  refine (C.faceLeaf_out_iff G x).2 ⟨hl, ?_⟩
  rw [C.cls_some ho]
  rcases hx with rfl | rfl | rfl <;> decide

/-- A connection leaving `4`, `8` or `9` is an outside step. -/
theorem outStep {G : Comp} (hG : R.Completes G) {x y : Nat} (he : (x, y) ∈ G.E)
    (hx : x = 4 ∨ x = 8 ∨ x = 9) : Cut.step (C.out G) x y := by
  refine ⟨he, ?_⟩
  have hl := hG.edges _ he
  have hxR : x ∈ R.refs := by rcases hx with rfl | rfl | rfl <;> decide
  have ox := (present hG hxR (by omega)).2
  rintro (h | h)
  · rw [C.cls_some ox] at h
    rcases hx with rfl | rfl | rfl <;> exact absurd h (by decide)
  · obtain ⟨o, ho, hs⟩ := C.owner_of_cls_ins h
    have hoR := R.mem_refs_of_isHolder (hG.own _ hl.2 o ho).1
    have hlic := hG.lic _ he
    simp only at hlic
    rw [ox, ho, no_lic_in x hxR o hoR hx hs] at hlic
    exact absurd hlic (by decide)

/-- **No minimal member**: no completion's outside excursion summary is contained in every
completion's, so there is no bottom to read *no* from. -/
theorem no_minimal_member :
    ¬ ∃ G₀, R.Completes G₀ ∧ ∀ G, R.Completes G → ∀ k a b,
      C.exc (C.out G₀) k a b → C.exc (C.out G) k a b := by
  rintro ⟨G₀, hG₀, hmin⟩
  have h85 := known_pt hG₀ (x := 8) (y := 5) (by decide) (by decide) (by decide)
  have h96 := known_pt hG₀ (x := 9) (y := 6) (by decide) (by decide) (by decide)
  rcases attach hG₀ with h48 | h49
  · have hx : C.exc (C.out G₀) 2 4 5 :=
      ⟨faceLeaf_pt hG₀ (Or.inl rfl), faceLeaf_pt hG₀ (Or.inr (Or.inl rfl)), by omega,
        .cons (outStep hG₀ h48 (Or.inl rfl)) (.cons (outStep hG₀ h85 (Or.inr (Or.inl rfl))) (.nil 5))⟩
    exact exc_G2_no (hmin G2 G2_completes 2 4 5 hx)
  · have hx : C.exc (C.out G₀) 2 4 6 :=
      ⟨faceLeaf_pt hG₀ (Or.inl rfl), faceLeaf_pt hG₀ (Or.inr (Or.inr rfl)), by omega,
        .cons (outStep hG₀ h49 (Or.inl rfl)) (.cons (outStep hG₀ h96 (Or.inr (Or.inr rfl))) (.nil 6))⟩
    exact exc_G1_no (hmin G1 G1_completes 2 4 6 hx)

end Unresolved

end Form.Pres.Open
