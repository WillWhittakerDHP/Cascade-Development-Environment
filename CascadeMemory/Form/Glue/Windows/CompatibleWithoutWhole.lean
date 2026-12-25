import Mathlib

/-!
# Lamps in countably many rows: compatible windows without a whole

Lamps are `ℕ × ℕ` (row, column). An inspection `I = (F, ℓ)` sees every lamp of a row
`r ∈ F` and, in a row `r ∉ F`, the lamps of column `< ℓ r`.

A reading of a window is represented by a total assignment `z : ℕ × ℕ → Bool` of which only the
values on the window matter: `Allowed I z` depends only on `z` restricted to `window I`
(`allowed_congr`). Restricting a reading keeps the function, and `z'` extends `z` when
`∀ x ∈ window I, z' x = z x`.

For `window I ⊆ window I'` the allowed readings on `I'` restrict to allowed readings on `I`
(`allowed_restrict`), and every allowed reading on `I` is such a restriction (`allowed_extend`).
No assignment is allowed on every inspection (`no_whole`), though every sequence of inspections
has a common one (`countable_passes`, in `LampFamilies`). An assignment with exactly one light in each row, at column
`p r`, is allowed on `(F, ℓ)` iff `ℓ ≤ p` eventually (`allowed_iff_eventuallyLE`). So a
family has a common allowed assignment of this form iff its `ℓ`'s have a common eventual bound
(`exists_oneLight_common_iff`).

With a master switch that allows all lamps to be dark, a whole exists (`whole_existsS`), and no
reading with the switch on extends to one (`switchOn_not_restriction`). With at most one light in
full rows in place of exactly one, every allowed reading extends to a whole (`allowedLe_whole`).
-/

namespace Cascade.Form.Glue.Windows.CompatibleWithoutWhole

open Filter

/-- An inspection: rows seen in full, and in every other row `r` the columns `< ℓ r`. -/
structure Inspection where
  F : Finset ℕ
  ℓ : ℕ → ℕ

/-- The lamp `x` is seen by the inspection `I`. -/
def Visible (I : Inspection) (x : ℕ × ℕ) : Prop := x.1 ∈ I.F ∨ x.2 < I.ℓ x.1

/-- The window of an inspection: its visible lamps. -/
def window (I : Inspection) : Set (ℕ × ℕ) := {x | Visible I x}

/-- A reading is allowed on `I` when (a) finitely many visible lamps are lit, (b) at most one
visible lamp is lit in each row, (c) every fully seen row has a lit lamp (with (b): exactly one). -/
def Allowed (I : Inspection) (z : ℕ × ℕ → Bool) : Prop :=
  {x | Visible I x ∧ z x = true}.Finite ∧
  (∀ r c c', Visible I (r, c) → Visible I (r, c') → z (r, c) = true → z (r, c') = true → c = c') ∧
  (∀ r ∈ I.F, ∃ c, z (r, c) = true)

lemma visible_of_mem_F {I : Inspection} {r c : ℕ} (h : r ∈ I.F) : Visible I (r, c) := Or.inl h

lemma not_visible_of_le {I : Inspection} {r c : ℕ} (hF : r ∉ I.F) (h : I.ℓ r ≤ c) :
    ¬ Visible I (r, c) := by
  rintro (h1 | h1)
  · exact hF h1
  · exact absurd h1 (not_lt.2 h)

theorem allowed_congr {I : Inspection} {z z' : ℕ × ℕ → Bool}
    (h : ∀ x ∈ window I, z x = z' x) : Allowed I z ↔ Allowed I z' := by
  have key : ∀ {z z' : ℕ × ℕ → Bool}, (∀ x ∈ window I, z x = z' x) → Allowed I z → Allowed I z' := by
    intro z z' h hz
    obtain ⟨ha, hb, hc⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · refine ha.subset ?_
      rintro x ⟨hv, hx⟩
      exact ⟨hv, by rw [h x hv]; exact hx⟩
    · intro r c c' hv hv' h1 h2
      exact hb r c c' hv hv' (by rw [h _ hv]; exact h1) (by rw [h _ hv']; exact h2)
    · intro r hr
      obtain ⟨c, hc⟩ := hc r hr
      exact ⟨c, by rw [← h _ (visible_of_mem_F hr)]; exact hc⟩
  exact ⟨key h, key (fun x hx => (h x hx).symm)⟩

theorem exists_allowed (I : Inspection) :
    Allowed I (fun x => decide (x.1 ∈ I.F ∧ x.2 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((I.F.finite_toSet).image (fun r => (r, 0))).subset ?_
    rintro ⟨r, c⟩ ⟨_, hx⟩
    simp only [decide_eq_true_eq] at hx
    exact ⟨r, hx.1, by simp [hx.2]⟩
  · intro r c c' _ _ h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    omega
  · intro r hr
    exact ⟨0, by simp [hr]⟩

/-! ## Compatibility -/

lemma F_subset_of_window_subset {I I' : Inspection} (h : window I ⊆ window I') :
    I.F ⊆ I'.F := by
  intro r hr
  have h1 : (r, I'.ℓ r) ∈ window I' := h (visible_of_mem_F hr)
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1 (lt_irrefl _)

theorem allowed_restrict {I I' : Inspection} (h : window I ⊆ window I') {z : ℕ × ℕ → Bool}
    (hz : Allowed I' z) : Allowed I z := by
  obtain ⟨ha, hb, hc⟩ := hz
  refine ⟨ha.subset ?_, ?_, ?_⟩
  · rintro x ⟨hv, hx⟩
    exact ⟨h hv, hx⟩
  · intro r c c' hv hv' h1 h2
    exact hb r c c' (h hv) (h hv') h1 h2
  · intro r hr
    exact hc r (F_subset_of_window_subset h hr)

open Classical in
/-- Keep `z` on the window of `I`; outside it, in each row `r ∈ R` that has no lit visible
lamp, light the single lamp at column `q r`. -/
noncomputable def fill (I : Inspection) (z : ℕ × ℕ → Bool) (R : Set ℕ) (q : ℕ → ℕ) :
    ℕ × ℕ → Bool := fun x =>
  if Visible I x then z x
  else decide (x.1 ∈ R ∧ x.2 = q x.1 ∧ ¬ ∃ c, Visible I (x.1, c) ∧ z (x.1, c) = true)

lemma fill_agree {I : Inspection} {z : ℕ × ℕ → Bool} {R : Set ℕ} {q : ℕ → ℕ} {x : ℕ × ℕ}
    (hx : x ∈ window I) : fill I z R q x = z x := by
  have hx' : Visible I x := hx
  simp [fill, hx']

lemma fill_true_iff {I : Inspection} {z : ℕ × ℕ → Bool} {R : Set ℕ} {q : ℕ → ℕ} {x : ℕ × ℕ} :
    fill I z R q x = true ↔ (Visible I x ∧ z x = true) ∨
      (¬ Visible I x ∧ x.1 ∈ R ∧ x.2 = q x.1 ∧ ¬ ∃ c, Visible I (x.1, c) ∧ z (x.1, c) = true) := by
  unfold fill
  by_cases h : Visible I x
  · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false]
  · simp only [h, ite_false, decide_eq_true_eq, false_and, false_or, not_false_eq_true, true_and]

lemma fill_lit_subset (I : Inspection) (z : ℕ × ℕ → Bool) (R : Set ℕ) (q : ℕ → ℕ) :
    {x | fill I z R q x = true} ⊆
      {x | Visible I x ∧ z x = true} ∪ (fun r => (r, q r)) '' R := by
  intro x hx
  rcases (fill_true_iff.1 hx) with ⟨hv, hz⟩ | ⟨_, hR, hc, _⟩
  · exact Or.inl ⟨hv, hz⟩
  · exact Or.inr ⟨x.1, hR, Prod.ext rfl hc.symm⟩

lemma fill_atMostOne {I : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I z) (R : Set ℕ)
    (q : ℕ → ℕ) (r c c' : ℕ) (h1 : fill I z R q (r, c) = true)
    (h2 : fill I z R q (r, c') = true) : c = c' := by
  rcases fill_true_iff.1 h1 with ⟨hv1, hz1⟩ | ⟨_, _, hc1, hn1⟩ <;>
    rcases fill_true_iff.1 h2 with ⟨hv2, hz2⟩ | ⟨_, _, hc2, hn2⟩
  · exact hz.2.1 r c c' hv1 hv2 hz1 hz2
  · exact absurd ⟨c, hv1, hz1⟩ hn2
  · exact absurd ⟨c', hv2, hz2⟩ hn1
  · simp only at hc1 hc2
    omega

lemma fill_row_lit {I : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I z) {R : Set ℕ}
    {q : ℕ → ℕ} (hq : ∀ r, I.ℓ r ≤ q r) {r : ℕ} (hr : r ∈ R) :
    ∃ c, fill I z R q (r, c) = true := by
  by_cases hex : ∃ c, Visible I (r, c) ∧ z (r, c) = true
  · obtain ⟨c, hv, hc⟩ := hex
    exact ⟨c, by rw [fill_agree hv]; exact hc⟩
  · have hF : r ∉ I.F := by
      intro hF
      obtain ⟨c, hc⟩ := hz.2.2 r hF
      exact hex ⟨c, visible_of_mem_F hF, hc⟩
    refine ⟨q r, fill_true_iff.2 (Or.inr ⟨not_visible_of_le hF (hq r), hr, rfl, hex⟩)⟩

theorem allowed_extend {I : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I z)
    (I' : Inspection) : Allowed I' (fill I z (I'.F : Set ℕ) I.ℓ) ∧
      ∀ x ∈ window I, fill I z (I'.F : Set ℕ) I.ℓ x = z x := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => fill_agree hx⟩
  · refine ((hz.1.union ((I'.F.finite_toSet).image (fun r => (r, I.ℓ r))))).subset ?_
    rintro x ⟨_, hx⟩
    exact fill_lit_subset I z _ _ hx
  · intro r c c' _ _ h1 h2
    exact fill_atMostOne hz _ _ r c c' h1 h2
  · intro r hr
    exact fill_row_lit hz (fun _ => le_refl _) hr

/-! ## One light per row -/

/-- `g` has exactly one lit lamp in each row `r`, at column `p r`. -/
def OneLightAt (g : ℕ × ℕ → Bool) (p : ℕ → ℕ) : Prop := ∀ r c, g (r, c) = true ↔ c = p r

/-- The assignment lighting exactly `(r, p r)` in each row. -/
def lightAt (p : ℕ → ℕ) : ℕ × ℕ → Bool := fun x => decide (x.2 = p x.1)

lemma oneLightAt_lightAt (p : ℕ → ℕ) : OneLightAt (lightAt p) p := by
  intro r c; simp [lightAt]

theorem eventuallyLE_of_allowed {g : ℕ × ℕ → Bool} {p : ℕ → ℕ} (hp : ∀ r, g (r, p r) = true)
    {I : Inspection} (h : Allowed I g) : I.ℓ ≤ᶠ[atTop] p := by
  show ∀ᶠ r in atTop, I.ℓ r ≤ p r
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine (h.1.image Prod.fst).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq, not_le] at hr
  exact ⟨(r, p r), ⟨Or.inr hr, hp r⟩, rfl⟩

theorem allowed_iff_finite {g : ℕ × ℕ → Bool} {p : ℕ → ℕ} (hg : OneLightAt g p)
    (I : Inspection) : Allowed I g ↔ {r | r ∉ I.F ∧ p r < I.ℓ r}.Finite := by
  constructor
  · intro h
    refine (h.1.image Prod.fst).subset ?_
    rintro r ⟨_, hr⟩
    exact ⟨(r, p r), ⟨Or.inr hr, (hg r (p r)).2 rfl⟩, rfl⟩
  · intro hS
    refine ⟨?_, ?_, ?_⟩
    · refine ((I.F.finite_toSet.union hS).image (fun r => (r, p r))).subset ?_
      rintro ⟨r, c⟩ ⟨hv, hx⟩
      have hc : c = p r := (hg r c).1 hx
      subst hc
      refine ⟨r, ?_, rfl⟩
      by_cases hF : r ∈ I.F
      · exact Or.inl hF
      · rcases hv with hv | hv
        · exact absurd hv hF
        · exact Or.inr ⟨hF, hv⟩
    · intro r c c' _ _ h1 h2
      rw [(hg r c).1 h1, (hg r c').1 h2]
    · intro r _
      exact ⟨p r, (hg r (p r)).2 rfl⟩

theorem allowed_iff_eventuallyLE {g : ℕ × ℕ → Bool} {p : ℕ → ℕ} (hg : OneLightAt g p)
    (I : Inspection) : Allowed I g ↔ I.ℓ ≤ᶠ[atTop] p := by
  rw [allowed_iff_finite hg]
  show _ ↔ ∀ᶠ r in atTop, I.ℓ r ≤ p r
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  constructor
  · intro hS
    refine (hS.union I.F.finite_toSet).subset ?_
    intro r hr
    simp only [Set.mem_ofPred_eq, not_le] at hr
    by_cases hF : r ∈ I.F
    · exact Or.inr hF
    · exact Or.inl ⟨hF, hr⟩
  · intro hT
    refine hT.subset ?_
    rintro r ⟨_, hr⟩
    simpa using hr

theorem exists_oneLight_common_iff (J : Set Inspection) :
    (∃ g p, OneLightAt g p ∧ ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p := by
  constructor
  · rintro ⟨g, p, hg, hJ⟩
    exact ⟨p, fun I hI => (allowed_iff_eventuallyLE hg I).1 (hJ I hI)⟩
  · rintro ⟨p, hp⟩
    exact ⟨lightAt p, p, oneLightAt_lightAt p,
      fun I hI => (allowed_iff_eventuallyLE (oneLightAt_lightAt p) I).2 (hp I hI)⟩

/-! ## No whole -/

theorem no_whole : ¬ ∃ g : ℕ × ℕ → Bool, ∀ I, Allowed I g := by
  rintro ⟨g, hg⟩
  have hrow : ∀ r, ∃ c, g (r, c) = true := fun r =>
    (hg ⟨{r}, fun _ => 0⟩).2.2 r (Finset.mem_singleton_self r)
  choose p hp using hrow
  have h := eventuallyLE_of_allowed hp (hg ⟨∅, fun r => p r + 1⟩)
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

/-! ## Sequences of inspections -/

lemma le_diag (W : ℕ → Inspection) (I₀ : Inspection) {k r : ℕ} (hkr : k ≤ r) :
    (W k).ℓ r ≤ I₀.ℓ r + ∑ j ∈ Finset.range (r + 1), (W j).ℓ r := by
  have : (W k).ℓ r ≤ ∑ j ∈ Finset.range (r + 1), (W j).ℓ r :=
    Finset.single_le_sum (f := fun j => (W j).ℓ r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

/-! ## Master switch variant -/

/-- Lamps plus a master switch (`none`), visible to every inspection. -/
def VisibleS (I : Inspection) : Option (ℕ × ℕ) → Prop
  | none => True
  | some x => Visible I x

def windowS (I : Inspection) : Set (Option (ℕ × ℕ)) := {o | VisibleS I o}

/-- Switch off: all visible lamps dark. Switch on: the three rules. -/
def AllowedS (I : Inspection) (g : Option (ℕ × ℕ) → Bool) : Prop :=
  (g none = false ∧ ∀ x, Visible I x → g (some x) = false) ∨
  (g none = true ∧ Allowed I (fun x => g (some x)))

open Classical in
theorem compatibleS {I I' : Inspection} (h : window I ⊆ window I') :
    (∀ g, AllowedS I' g → AllowedS I g) ∧
    (∀ g, AllowedS I g → ∃ g', AllowedS I' g' ∧ ∀ o ∈ windowS I, g' o = g o) := by
  refine ⟨?_, ?_⟩
  · rintro g (⟨h0, hx⟩ | ⟨h0, hA⟩)
    · exact Or.inl ⟨h0, fun x hv => hx x (h hv)⟩
    · exact Or.inr ⟨h0, allowed_restrict h hA⟩
  · rintro g (⟨h0, hx⟩ | ⟨h0, hA⟩)
    · refine ⟨fun o => if VisibleS I o then g o else false, Or.inl ⟨?_, ?_⟩, ?_⟩
      · simp [VisibleS, h0]
      · intro x _
        by_cases hv : Visible I x
        · simp [VisibleS, hv, hx x hv]
        · simp [VisibleS, hv]
      · intro o ho
        have ho' : VisibleS I o := ho
        simp [ho']
    · refine ⟨fun o => Option.elim o true (fill I (fun x => g (some x)) (I'.F : Set ℕ) I.ℓ),
        Or.inr ⟨rfl, (allowed_extend hA I').1⟩, ?_⟩
      intro o ho
      cases o with
      | none => simp [h0]
      | some x =>
        simp only [Option.elim_some]
        exact fill_agree (I := I) (z := fun x => g (some x)) ho

theorem whole_existsS : ∃ g : Option (ℕ × ℕ) → Bool, ∀ I, AllowedS I g :=
  ⟨fun _ => false, fun _ => Or.inl ⟨rfl, fun _ _ => rfl⟩⟩

theorem exists_switchOn (I : Inspection) :
    ∃ g : Option (ℕ × ℕ) → Bool, g none = true ∧ AllowedS I g :=
  ⟨fun o => Option.elim o true (fun x => decide (x.1 ∈ I.F ∧ x.2 = 0)), rfl,
    Or.inr ⟨rfl, exists_allowed I⟩⟩

theorem switchOn_not_restriction (I : Inspection) (g : Option (ℕ × ℕ) → Bool)
    (hon : g none = true) :
    ¬ ∃ G : Option (ℕ × ℕ) → Bool, (∀ I', AllowedS I' G) ∧ ∀ o ∈ windowS I, G o = g o := by
  rintro ⟨G, hG, hres⟩
  have hGon : G none = true := by
    rw [hres none (show VisibleS I none from trivial)]; exact hon
  apply no_whole
  refine ⟨fun x => G (some x), fun I' => ?_⟩
  rcases hG I' with ⟨h0, _⟩ | ⟨_, hA⟩
  · rw [hGon] at h0; exact absurd h0 (by decide)
  · exact hA

/-! ## Variant: at most one light in full rows -/

/-- Rules (a) and (b) only: a full row may be dark. -/
def AllowedLe (I : Inspection) (z : ℕ × ℕ → Bool) : Prop :=
  {x | Visible I x ∧ z x = true}.Finite ∧
  (∀ r c c', Visible I (r, c) → Visible I (r, c') → z (r, c) = true → z (r, c') = true → c = c')

theorem allowedLe_restrict {I I' : Inspection} (h : window I ⊆ window I') {z : ℕ × ℕ → Bool}
    (hz : AllowedLe I' z) : AllowedLe I z :=
  ⟨hz.1.subset (fun _ hx => ⟨h hx.1, hx.2⟩),
    fun r c c' hv hv' h1 h2 => hz.2 r c c' (h hv) (h hv') h1 h2⟩

open Classical in
theorem allowedLe_whole {I : Inspection} {z : ℕ × ℕ → Bool} (hz : AllowedLe I z) :
    (∀ x ∈ window I, (fun x => if Visible I x then z x else false) x = z x) ∧
    ∀ I', AllowedLe I' (fun x => if Visible I x then z x else false) := by
  refine ⟨fun x hx => by have hx' : Visible I x := hx; simp [hx'], fun I' => ⟨?_, ?_⟩⟩
  · refine hz.1.subset ?_
    rintro x ⟨_, hx⟩
    by_cases hv : Visible I x
    · simp only [hv, ite_true] at hx; exact ⟨hv, hx⟩
    · simp [hv] at hx
  · intro r c c' _ _ h1 h2
    by_cases hv1 : Visible I (r, c)
    · by_cases hv2 : Visible I (r, c')
      · simp only [hv1, hv2, ite_true] at h1 h2
        exact hz.2 r c c' hv1 hv2 h1 h2
      · simp [hv2] at h2
    · simp [hv1] at h1

/-! ## Small and boundary cases -/

/-- The light at column `p r` is invisible to `ℓ = p` (strict `<`), so `lightAt p` passes `(∅, p)`. -/
example (p : ℕ → ℕ) : Allowed ⟨∅, p⟩ (lightAt p) :=
  (allowed_iff_eventuallyLE (oneLightAt_lightAt p) _).2
    (Filter.Eventually.of_forall fun _ => le_refl _)

/-- `lightAt p` fails `(∅, p + 1)`, where every light is seen. -/
example (p : ℕ → ℕ) : ¬ Allowed ⟨∅, fun r => p r + 1⟩ (lightAt p) := by
  rw [allowed_iff_eventuallyLE (oneLightAt_lightAt p)]
  intro h
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

/-- Lights in column 0 pass `ℓ = 1` on the finitely many rows `< 5`. -/
example : Allowed ⟨∅, fun r => if r < 5 then 1 else 0⟩ (lightAt fun _ => 0) := by
  rw [allowed_iff_eventuallyLE (oneLightAt_lightAt _)]
  refine Filter.eventually_atTop.2 ⟨5, fun r hr => ?_⟩
  simp [show ¬ r < 5 by omega]

/-- A full row with no light is refused (rule (c)). -/
example : ¬ Allowed ⟨{0}, fun _ => 0⟩ (fun _ => false) := by
  rintro ⟨_, _, hc⟩
  obtain ⟨c, hc⟩ := hc 0 (by simp)
  simp at hc

/-- Two lights in one visible row are refused (rule (b)). -/
example : ¬ Allowed ⟨∅, fun _ => 2⟩ (fun x => decide (x.1 = 0 ∧ x.2 < 2)) := by
  rintro ⟨_, hb, _⟩
  have := hb 0 0 1 (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide)
  omega

end Cascade.Form.Glue.Windows.CompatibleWithoutWhole
