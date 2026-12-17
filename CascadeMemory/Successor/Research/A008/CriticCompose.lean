import Research.A008.Compose

/-!
# A008 critic-1: what the union-of-halves assumption does in `j8f9c3fc`

Research Lean (critic-1, commission A008). Generalizes `AdmW` to an arbitrary whole violation
map `viol : W → Set C` and asks which results need `viol w = vL (rL w) ∪ vR (rR w)`.

* `sound_of_superset`: soundness needs only `vL (rL w) ∪ vR (rR w) ⊆ viol w`.
* `complete_iff_glueCondV`: the exactness theorem holds verbatim for arbitrary `viol`.
* `sound_fails_of_repair`: if a whole can violate less than its halves, soundness fails.
* `joint_overadmits`: a requirement on `(x1, x2, x3)` jointly (all three equal) breaks completeness
  even though every matched pair is a whole witness.
* `filter_compose`: extra violations depending only on the reading pair factor out as a filter
  (`tri_compose` is the instance `g = vE e13`).
-/

namespace Research.A008.Compose.Critic

open Set Research.A008.Compose

section
variable {XL XR W T U V C : Type*}
variable (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
variable (σR : XR → T) (qR : XR → V) (vR : XR → Set C)

/-- Whole admission with an arbitrary whole violation map. -/
def AdmV (rL : W → XL) (rR : W → XR) (viol : W → Set C) (u : U) (v : V) (D : Set C) : Prop :=
  ∃ w, qL (rL w) = u ∧ qR (rR w) = v ∧ viol w ⊆ D

theorem admV_union (rL : W → XL) (rR : W → XR) (u : U) (v : V) (D : Set C) :
    AdmV qL qR rL rR (fun w => vL (rL w) ∪ vR (rR w)) u v D ↔ AdmW qL vL qR vR rL rR u v D :=
  Iff.rfl

theorem sound_of_superset (rL : W → XL) (rR : W → XR) (viol : W → Set C)
    (hσ : ∀ w, σL (rL w) = σR (rR w)) (hv : ∀ w, vL (rL w) ∪ vR (rR w) ⊆ viol w)
    {u : U} {v : V} {D : Set C} :
    AdmV qL qR rL rR viol u v D → Composed σL qL vL σR qR vR u v D := by
  rintro ⟨w, h1, h2, h3⟩
  exact admW_sound σL qL vL σR qR vR rL rR hσ ⟨w, h1, h2, (hv w).trans h3⟩

def GlueCondV (rL : W → XL) (rR : W → XR) (viol : W → Set C) : Prop :=
  ∀ x y, σL x = σR y → ∃ w, qL (rL w) = qL x ∧ qR (rR w) = qR y ∧ viol w ⊆ vL x ∪ vR y

theorem complete_iff_glueCondV (rL : W → XL) (rR : W → XR) (viol : W → Set C) :
    (∀ u v D, Composed σL qL vL σR qR vR u v D → AdmV qL qR rL rR viol u v D) ↔
      GlueCondV σL qL vL σR qR vR rL rR viol := by
  constructor
  · intro h x y hxy
    exact h (qL x) (qR y) (vL x ∪ vR y)
      ⟨σL x, ⟨x, rfl, rfl, subset_union_left⟩, ⟨y, hxy.symm, rfl, subset_union_right⟩⟩
  · rintro hg u v D ⟨t, ⟨x, hx, rfl, hxD⟩, ⟨y, hy, rfl, hyD⟩⟩
    obtain ⟨w, h1, h2, h3⟩ := hg x y (hx.trans hy.symm)
    exact ⟨w, h1, h2, h3.trans (union_subset hxD hyD)⟩

/-- Extra violations depending only on the reading pair factor out as a filter. -/
theorem filter_compose (rL : W → XL) (rR : W → XR) (g : U → V → Set C) (u : U) (v : V)
    (D : Set C) :
    AdmV qL qR rL rR (fun w => vL (rL w) ∪ vR (rR w) ∪ g (qL (rL w)) (qR (rR w))) u v D ↔
      g u v ⊆ D ∧ AdmW qL vL qR vR rL rR u v D := by
  constructor
  · rintro ⟨w, rfl, rfl, h⟩
    exact ⟨subset_union_right.trans h, w, rfl, rfl, subset_union_left.trans h⟩
  · rintro ⟨hg, w, rfl, rfl, h⟩
    exact ⟨w, rfl, rfl, union_subset h hg⟩
end

/-- **Soundness fails when a whole may violate less than its halves.** -/
theorem sound_fails_of_repair :
    AdmV (W := Unit) (C := Unit) (fun _ : Unit => ()) (fun _ : Unit => ()) id id (fun _ => ∅)
        () () ∅ ∧
      ¬ Composed (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => (univ : Set Unit))
        (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => (∅ : Set Unit)) () () ∅ := by
  refine ⟨⟨(), rfl, rfl, subset_rfl⟩, ?_⟩
  rintro ⟨_, ⟨_, -, -, h⟩, -⟩
  exact h (mem_univ ())

inductive Req | e12 | e23 | c
  deriving DecidableEq

/-- **A jointly violated requirement breaks completeness.** -/
theorem joint_overadmits :
    let vL : Bool × Bool → Set Req := fun p => if p.1 = p.2 then ∅ else {Req.e12}
    let vR : Bool × Bool → Set Req := fun p => if p.1 = p.2 then ∅ else {Req.e23}
    let viol : Bool × Bool × Bool → Set Req := fun w =>
      vL (w.1, w.2.1) ∪ vR (w.2.1, w.2.2) ∪
        (if w.1 = w.2.1 ∧ w.2.1 = w.2.2 then {Req.c} else ∅)
    Composed (fun p : Bool × Bool => p.2) (fun p => p.1) vL (fun p : Bool × Bool => p.1)
        (fun p => p.2) vR false false ∅ ∧
      ¬ AdmV (fun p : Bool × Bool => p.1) (fun p : Bool × Bool => p.2)
        (fun w : Bool × Bool × Bool => (w.1, w.2.1)) (fun w => (w.2.1, w.2.2)) viol
        false false ∅ := by
  intro vL vR viol
  refine ⟨⟨false, ⟨(false, false), rfl, rfl, by simp [vL]⟩, ⟨(false, false), rfl, rfl, by simp [vR]⟩⟩, ?_⟩
  rintro ⟨⟨a, b, c⟩, h1, h2, h3⟩
  simp only at h1 h2
  subst h1 h2
  cases b <;> simp [viol, vL, vR, subset_def] at h3
  exact (h3 Req.e12).2 rfl

end Research.A008.Compose.Critic
