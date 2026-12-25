import CascadeMemory.Histories.Time.BoundedRates
import CascadeMemory.Histories.Time.RampDurations
import CascadeMemory.Histories.Time.ResponseReadouts

/-!
# Rate bounds on a level that is a function of a constitution and a load

The values are pairs `(b, u)` of a constitution `b`, which no segment changes, and a load `u`, which follows a law `J`.
They stay in a set `C`, and the level `f b u` follows a law `M` (`SegmentLaw.responding`).  The function `f b` need not
be monotone, injective or onto.

The segments lift along the load and a readout `k` of the constitution exactly when each course of the load that is
possible with one constitution is possible with every other one of its class that has the first load in `C`
(`segLifts_responding_iff`).

Let `C` depend on the constitution through `k` alone.

* Let the loads change at most at the rate `Λ`, and let the level be allowed to change at most at the rate `ρ ≥ 0`.
  It is sufficient that every constitution `b` has the property that `Λ * |f b t - f b s| ≤ ρ * (t - s)` for `s ≤ t`
  whenever `C` allows all loads from `s` to `t` with `b` (`segLifts_responding_of_rate`).  If the law of the loads is
  that their slopes lie between `lo ≤ hi`, with `Λ = max |lo| |hi|`, and each class has a member with the property, it
  is also necessary (`segLifts_rate_iff`).
* An operation relates constitutions by `R` and keeps the load (`editKeepingLoad`).  Its steps lift exactly when, if it
  takes `b` to `b₁` at some load, it takes every constitution of the class of `b` to one of the class of `b₁`
  (`stepLifts_editKeepingLoad_iff`).
* Under the hypotheses of `segLifts_rate_iff`, all histories can be repeated from every start with the same load and the
  same class, with the same loads and classes at every instant, exactly when all constitutions have the property and
  the operations respect the classes in this sense (`hist_replay_rate_iff`).
* If the level too depends on the constitution through `k` alone, the segments lift for all laws `J` and `M`.  All
  histories can then be repeated with the same loads, classes and levels exactly when the operations respect the classes
  (`hist_replay_level_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u v w

section Lifting
variable {T : Type u} [LinearOrder T] {U : Type v} {B : Type w} {K A O : Type*}

/-- No segment changes the constitution `x.1`, the load `x.2` follows `J`, the values stay in `C`, and the level
`f x.1 x.2` follows `M`. -/
def SegmentLaw.responding (J : SegmentLaw T U) (C : B × U → Prop) (f : B → U → A) (M : IntervalLaw T A)
    (hM : ∀ a y, M.Adm a a fun _ => y) : SegmentLaw T (B × U) where
  L := ((J.driven B).confine C).L.inf (M.comap fun x => f x.1 x.2)
  Φ := ((J.driven B).confine C).Φ
  formed h := ((J.driven B).confine C).formed h.1
  unit a x hx := ⟨((J.driven B).confine C).unit a x hx, hM a _⟩

/-- The operation `o` relates the constitutions by `R o` and keeps the load; both values are formed. -/
def editKeepingLoad (Φ : B × U → Prop) (R : O → B → B → Prop) (o : O) (x y : B × U) : Prop :=
  Φ x ∧ Φ y ∧ R o x.1 y.1 ∧ y.2 = x.2

variable {J : SegmentLaw T U} {C : B × U → Prop} {f : B → U → A} {M : IntervalLaw T A} {k : B → K}
  {hM : ∀ a y, M.Adm a a fun _ => y}

theorem responding_adm_pair {a c : T} {b : B} {q : T → U} :
    (J.responding C f M hM).L.Adm a c (fun t => (b, q t)) ↔
      J.L.Adm a c q ∧ (∀ t, a ≤ t → t ≤ c → C (b, q t)) ∧ M.Adm a c fun t => f b (q t) :=
  ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨driven_adm_pair.2 h.1, h.2.1⟩, h.2.2⟩⟩

theorem segLifts_responding_iff :
    SegLifts (J.responding C f M hM).Φ (J.responding C f M hM).L.Adm (fun x => (k x.1, x.2)) ↔
      ∀ b b', k b = k b' → ∀ a c q, a ≤ c → J.L.Adm a c q → (∀ t, a ≤ t → t ≤ c → C (b, q t)) →
        (M.Adm a c fun t => f b (q t)) → C (b', q a) →
          (∀ t, a ≤ t → t ≤ c → C (b', q t)) ∧ M.Adm a c fun t => f b' (q t) := by
  constructor
  · intro H b b' hk a c q hac hq hC hf h
    obtain ⟨p, hp, h0, he⟩ := H (p := fun t => (b, q t)) hac (responding_adm_pair.2 ⟨hq, hC, hf⟩) (b', q a)
      ⟨J.formed hq a le_rfl hac, h⟩ (by simp only [hk])
    have e t (h1 : a ≤ t) (h2 : t ≤ c) : p t = (b', q t) :=
      Prod.ext ((hp.1.1.1 t h1 h2).trans (by rw [h0])) (congrArg Prod.snd (he t h1 h2) :)
    exact (responding_adm_pair.1 ((J.responding C f M hM).L.ext e hp)).2
  · rintro H a c p hac hp ⟨b', u'⟩ hx h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have e t (h1 : a ≤ t) (h2 : t ≤ c) : p t = ((p a).1, (p t).2) := Prod.ext (hp.1.1.1 t h1 h2) rfl
    obtain ⟨h2, h3, h4⟩ := responding_adm_pair.1 ((J.responding C f M hM).L.ext e hp)
    refine ⟨fun t => (b', (p t).2), responding_adm_pair.2 ⟨h2, H _ _ h1.symm a c _ hac h2 h3 h4 hx.2⟩, rfl,
      fun t h5 h6 => ?_⟩
    simp only [hp.1.1.1 t h5 h6, h1]

theorem stepLifts_editKeepingLoad_iff {Φ : B × U → Prop} (hΦ : ∀ b b' u, k b = k b' → Φ (b, u) → Φ (b', u))
    {R : O → B → B → Prop} {o : O} :
    StepLifts Φ (editKeepingLoad Φ R o) (fun x => (k x.1, x.2)) ↔
      ∀ b b₁, R o b b₁ → (∃ u, Φ (b, u) ∧ Φ (b₁, u)) → ∀ b', k b' = k b → ∃ b₁', R o b' b₁' ∧ k b₁' = k b₁ := by
  constructor
  · rintro H b b₁ hR ⟨u, h1, h2⟩ b' hk
    obtain ⟨y, ⟨-, -, h3, -⟩, -, h4⟩ := H (x := (b, u)) (y := (b₁, u)) ⟨h1, h2, hR, rfl⟩ (b', u)
      (hΦ _ _ _ hk.symm h1) (by simp only [hk])
    exact ⟨y.1, h3, congrArg Prod.fst h4⟩
  · rintro H ⟨b, u⟩ ⟨b₁, _⟩ ⟨h1, h2, hR, rfl⟩ ⟨b', u'⟩ hx h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, rfl⟩ := h
    obtain ⟨b₁', h3, h4⟩ := H b b₁ hR ⟨u', h1, h2⟩ b' hk
    have h5 := hΦ _ _ _ h4.symm h2
    exact ⟨(b₁', u'), ⟨hx, h5, h3, rfl⟩, h5, by simp only [h4]⟩

theorem SegLifts.congr {V : Type*} {K' : Type*} {Φ : V → Prop} {L : T → T → (T → V) → Prop} {π : V → K} {π' : V → K'}
    (hL : ∀ a c p, L a c p → ∀ t, a ≤ t → t ≤ c → Φ (p t)) (h : ∀ x y, Φ x → Φ y → (π x = π y ↔ π' x = π' y)) :
    SegLifts Φ L π ↔ SegLifts Φ L π' := by
  refine forall₂_congr fun a c => forall₃_congr fun p hac hp => forall₂_congr fun x' hx' => ?_
  refine imp_congr (h _ _ hx' (hL _ _ _ hp a le_rfl hac)) (exists_congr fun p' => and_congr_right fun hp' =>
    and_congr_right fun _ => forall₃_congr fun t h1 h2 => h _ _ (hL _ _ _ hp' t h1 h2) (hL _ _ _ hp t h1 h2))

theorem StepLifts.congr {V : Type*} {K' : Type*} {Φ : V → Prop} {R : V → V → Prop} {π : V → K} {π' : V → K'}
    (hR : ∀ x y, R x y → Φ x ∧ Φ y) (h : ∀ x y, Φ x → Φ y → (π x = π y ↔ π' x = π' y)) :
    StepLifts Φ R π ↔ StepLifts Φ R π' := by
  refine forall₂_congr fun x y => forall₃_congr fun hxy x' hx' => imp_congr (h _ _ hx' (hR _ _ hxy).1)
    (exists_congr fun y' => and_congr_right fun _ => and_congr_right fun hy' => h _ _ hy' (hR _ _ hxy).2)

theorem hist_replay_level_iff [Nonempty T] {R : O → B → B → Prop} (hC : ∀ b b' u, k b = k b' → C (b, u) → C (b', u))
    (hf : ∀ b b' u, k b = k b' → C (b, u) → f b u = f b' u) :
    let π (x : B × U) : K × U × A := (k x.1, x.2, f x.1 x.2)
    let D := J.responding C f M hM
    (∀ (a c : T) (x y : B × U) (h : Hist D (editKeepingLoad D.Φ R) a c x y) (x' : B × U), D.Φ x' → π x' = π x →
      ∃ y', ∃ h' : Hist D (editKeepingLoad D.Φ R) a c x' y',
        h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
        (∀ t j, (∃ v, h'.Visits t v ∧ π v = j) ↔ ∃ v, h.Visits t v ∧ π v = j) ∧ π y' = π y) ↔
      ∀ o b b₁, R o b b₁ → (∃ u, D.Φ (b, u) ∧ D.Φ (b₁, u)) → ∀ b', k b' = k b → ∃ b₁', R o b' b₁' ∧ k b₁' = k b₁ := by
  intro π D
  have hπ (x y : B × U) (hx : D.Φ x) (_ : D.Φ y) : π x = π y ↔ (k x.1, x.2) = (k y.1, y.2) := by
    obtain ⟨b, u⟩ := x
    obtain ⟨b', u'⟩ := y
    simp only [π, Prod.mk.injEq]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
    rintro ⟨h, rfl⟩
    exact ⟨h, rfl, hf _ _ _ h hx.2⟩
  have hs : SegLifts D.Φ D.L.Adm π :=
    (SegLifts.congr (fun _ _ _ h => D.formed h) hπ).2 <| segLifts_responding_iff.2 fun b b' hk a c q _ _ hq hfq _ =>
      ⟨fun t h1 h2 => hC _ _ _ hk (hq t h1 h2), M.ext (fun t h1 h2 => hf _ _ _ hk (hq t h1 h2)) hfq⟩
  refine (hist_replay_iff_lifts (D := D) (Ev := editKeepingLoad D.Φ R) (π := π) fun _ _ _ h => h.2.1).trans
    ((and_iff_right hs).trans (forall_congr' fun o => ?_))
  exact (StepLifts.congr (fun _ _ h => ⟨h.1, h.2.1⟩) hπ).trans
    (stepLifts_editKeepingLoad_iff fun b b' u hk h => ⟨h.1, hC _ _ _ hk h.2⟩)

end Lifting

section Loads
variable {B : Type w} {K O : Type*} {Λ ρ lo hi : ℝ} {C : B × ℝ → Prop} {f : B → ℝ → ℝ} {k : B → K}

/-- The loads whose slopes lie between `lo` and `hi`. -/
noncomputable def loadLaw (lo hi : ℝ) : SegmentLaw ℝ ℝ :=
  .ofFormed (fun _ => True) (slopeLaw id (fun _ => lo) fun _ => hi) fun a y _ => slopeLaw_instant id lo hi a y

/-- The loads follow `J`, the values stay in `C`, and the level changes at most at the rate `ρ`. -/
noncomputable abbrev ratedLaw (J : SegmentLaw ℝ ℝ) (C : B × ℝ → Prop) (f : B → ℝ → ℝ) (ρ : ℝ) :
    SegmentLaw ℝ (B × ℝ) :=
  J.responding C f (rateAtMost ρ) (slopeLaw_instant id (-ρ) ρ)

theorem segLifts_responding_of_rate {J : SegmentLaw ℝ ℝ} (hρ : 0 ≤ ρ)
    (hJ : ∀ a c q, J.L.Adm a c q → (rateAtMost Λ).Adm a c q) (hC : ∀ b b' u, k b = k b' → C (b, u) → C (b', u))
    (H : ∀ b s t, s ≤ t → (∀ u ∈ Icc s t, C (b, u)) → Λ * |f b t - f b s| ≤ ρ * (t - s)) :
    SegLifts (ratedLaw J C f ρ).Φ (ratedLaw J C f ρ).L.Adm (fun x => (k x.1, x.2)) :=
  segLifts_responding_iff.2 fun _ b' hk a c q _ hq hCq _ _ =>
    have h t (h1 : a ≤ t) (h2 : t ≤ c) : C (b', q t) := hC _ _ _ hk (hCq t h1 h2)
    ⟨h, rate_comp (S := {u | C (b', u)}) hρ (H b') (fun t ht => h t ht.1 ht.2) (hJ a c q hq)⟩

theorem segLifts_rate_iff (hlo : lo ≤ hi) (hρ : 0 ≤ ρ) (hC : ∀ b b' u, k b = k b' → C (b, u) → C (b', u))
    (hk : ∀ b, ∃ b₀, k b₀ = k b ∧ ∀ s t, s ≤ t → (∀ u ∈ Icc s t, C (b₀, u)) →
      max |lo| |hi| * |f b₀ t - f b₀ s| ≤ ρ * (t - s)) :
    SegLifts (ratedLaw (loadLaw lo hi) C f ρ).Φ (ratedLaw (loadLaw lo hi) C f ρ).L.Adm (fun x => (k x.1, x.2)) ↔
      ∀ b s t, s ≤ t → (∀ u ∈ Icc s t, C (b, u)) → max |lo| |hi| * |f b t - f b s| ≤ ρ * (t - s) := by
  refine ⟨fun H b => ?_, segLifts_responding_of_rate hρ (fun a c q hq => rate_of_slopes hq.2) hC⟩
  obtain ⟨b₀, hb, h₀⟩ := hk b
  refine (rate_on_iff (S := {u | C (b, u)}) hlo hρ).1 fun a c q hac hS hq => ?_
  have hS₀ t (ht : t ∈ Icc a c) : C (b₀, q t) := hC _ _ _ hb.symm (hS t ht)
  exact (segLifts_responding_iff.1 H b₀ b hb a c q hac ⟨fun _ _ _ => trivial, hq⟩ (fun t h1 h2 => hS₀ t ⟨h1, h2⟩)
    ((rate_on_iff (S := {u | C (b₀, u)}) hlo hρ).2 h₀ a c q hac hS₀ hq) (hS a ⟨le_rfl, hac⟩)).2

theorem hist_replay_rate_iff {R : O → B → B → Prop} (hlo : lo ≤ hi) (hρ : 0 ≤ ρ)
    (hC : ∀ b b' u, k b = k b' → C (b, u) → C (b', u))
    (hk : ∀ b, ∃ b₀, k b₀ = k b ∧ ∀ s t, s ≤ t → (∀ u ∈ Icc s t, C (b₀, u)) →
      max |lo| |hi| * |f b₀ t - f b₀ s| ≤ ρ * (t - s)) :
    let π (x : B × ℝ) : K × ℝ := (k x.1, x.2)
    let D := ratedLaw (loadLaw lo hi) C f ρ
    (∀ (a c : ℝ) (x y : B × ℝ) (h : Hist D (editKeepingLoad C R) a c x y) (x' : B × ℝ), C x' → π x' = π x →
      ∃ y', ∃ h' : Hist D (editKeepingLoad C R) a c x' y',
        h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
        (∀ t j, (∃ v, h'.Visits t v ∧ π v = j) ↔ ∃ v, h.Visits t v ∧ π v = j) ∧ π y' = π y) ↔
      (∀ b s t, s ≤ t → (∀ u ∈ Icc s t, C (b, u)) → max |lo| |hi| * |f b t - f b s| ≤ ρ * (t - s)) ∧
        ∀ o b b₁, R o b b₁ → (∃ u, C (b, u) ∧ C (b₁, u)) → ∀ b', k b' = k b → ∃ b₁', R o b' b₁' ∧ k b₁' = k b₁ := by
  intro π D
  have hΦ : D.Φ = C := funext fun x => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have key := hist_replay_iff_lifts (D := D) (Ev := editKeepingLoad C R) (π := π) fun _ _ _ h => hΦ ▸ h.2.1
  have h1 := segLifts_rate_iff hlo hρ hC hk
  rw [show (ratedLaw (loadLaw lo hi) C f ρ).Φ = C from hΦ] at h1
  rw [hΦ, h1] at key
  exact key.trans (and_congr_right' (forall_congr' fun o => stepLifts_editKeepingLoad_iff hC))

end Loads

end Cascade.Histories.Time
