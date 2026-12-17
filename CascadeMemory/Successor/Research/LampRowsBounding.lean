import Mathlib

/-!
# B065: a countable lamp-row installation (compatible windows without a whole)

Lamps are `ℕ × ℕ` (row, column). An inspection `I = (F, ℓ)` sees every lamp of a row
`r ∈ F` and, in a row `r ∉ F`, the lamps of column `< ℓ r`.

Representation of readings. A reading of a window is modelled by a total assignment
`z : ℕ × ℕ → Bool` of which only the values on the window matter: `allowed_congr`
proves that `Allowed I z` depends only on `z` restricted to `window I`. "Restriction of a
reading on `W'` to `W`" is then the same function read on `W`, and "`z'` extends `z`"
means `∀ x ∈ window I, z' x = z x`.
-/

namespace B065.LampRows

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

/-- Allowedness depends only on the reading's values on the window. -/
lemma allowed_of_agree {I : Inspection} {z z' : ℕ × ℕ → Bool}
    (h : ∀ x ∈ window I, z x = z' x) (hz : Allowed I z) : Allowed I z' := by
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

theorem allowed_congr {I : Inspection} {z z' : ℕ × ℕ → Bool}
    (h : ∀ x ∈ window I, z x = z' x) : Allowed I z ↔ Allowed I z' :=
  ⟨allowed_of_agree h, allowed_of_agree (fun x hx => (h x hx).symm)⟩

/-- In a fully seen row an allowed reading has exactly one lit lamp. -/
theorem allowed_full_row_exactly_one {I : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I z)
    {r : ℕ} (hr : r ∈ I.F) : ∃! c, z (r, c) = true := by
  obtain ⟨c, hc⟩ := hz.2.2 r hr
  exact ⟨c, hc, fun c' hc' =>
    hz.2.1 r c' c (visible_of_mem_F hr) (visible_of_mem_F hr) hc' hc⟩

/-- Every window has an allowed reading (light column 0 of each full row). -/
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

/-! ## (1) Compatibility -/

lemma F_subset_of_window_subset {I I' : Inspection} (h : window I ⊆ window I') :
    I.F ⊆ I'.F := by
  intro r hr
  have h1 : (r, I'.ℓ r) ∈ window I' := h (visible_of_mem_F hr)
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1 (lt_irrefl _)

/-- Restriction preserves allowedness. -/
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

/-- Every allowed reading on `I` extends to an allowed reading on any `I'`
(in particular on any larger window). -/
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

/-- **(1) Compatibility.** For windows `window I ⊆ window I'`, the allowed readings on `I'`
restrict to allowed readings on `I`, and every allowed reading on `I` is such a restriction. -/
theorem compatible {I I' : Inspection} (h : window I ⊆ window I') :
    (∀ z, Allowed I' z → Allowed I z) ∧
    (∀ z, Allowed I z → ∃ z', Allowed I' z' ∧ ∀ x ∈ window I, z' x = z x) :=
  ⟨fun _ hz => allowed_restrict h hz, fun _ hz => ⟨_, allowed_extend hz I'⟩⟩

/-! ## (4) The sharp criterion: one light per row -/

/-- `g` has exactly one lit lamp in each row `r`, at column `p r`. -/
def OneLightAt (g : ℕ × ℕ → Bool) (p : ℕ → ℕ) : Prop := ∀ r c, g (r, c) = true ↔ c = p r

/-- The assignment lighting exactly `(r, p r)` in each row. -/
def lightAt (p : ℕ → ℕ) : ℕ × ℕ → Bool := fun x => decide (x.2 = p x.1)

lemma oneLightAt_lightAt (p : ℕ → ℕ) : OneLightAt (lightAt p) p := by
  intro r c; simp [lightAt]

/-- If `g` lights `(r, p r)` in every row and is allowed on `I`, then `ℓ ≤ p` eventually. -/
theorem eventuallyLE_of_allowed {g : ℕ × ℕ → Bool} {p : ℕ → ℕ} (hp : ∀ r, g (r, p r) = true)
    {I : Inspection} (h : Allowed I g) : I.ℓ ≤ᶠ[atTop] p := by
  show ∀ᶠ r in atTop, I.ℓ r ≤ p r
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine (h.1.image Prod.fst).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq, not_le] at hr
  exact ⟨(r, p r), ⟨Or.inr hr, hp r⟩, rfl⟩

/-- **(4) Sharp form.** For `g` with exactly one light per row, at column `p r`, `g` passes `I`
iff only finitely many rows outside `F` have their light inside the window. -/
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

/-- **(4) Sharp form, filter version.** For `g` with exactly one light per row at column `p r`,
`g` passes `(F, ℓ)` iff `ℓ ≤ p` eventually (`F` plays no role). -/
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

/-- **(4) Families.** A family `J` of inspections admits a common assignment with exactly one
light per row, allowed in every member, iff the `ℓ`'s of `J` are bounded in eventual domination. -/
theorem exists_oneLight_common_iff (J : Set Inspection) :
    (∃ g p, OneLightAt g p ∧ ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p := by
  constructor
  · rintro ⟨g, p, hg, hJ⟩
    exact ⟨p, fun I hI => (allowed_iff_eventuallyLE hg I).1 (hJ I hI)⟩
  · rintro ⟨p, hp⟩
    exact ⟨lightAt p, p, oneLightAt_lightAt p,
      fun I hI => (allowed_iff_eventuallyLE (oneLightAt_lightAt p) I).2 (hp I hI)⟩

/-- **(4) Families, any assignment.** If every row is seen in full by some member of `J`,
then `J` admits a common allowed assignment iff its `ℓ`'s are bounded in eventual domination.
(`J` refutes the existence of a whole iff its `ℓ`'s are unbounded.) -/
theorem exists_common_iff_bounded (J : Set Inspection) (hJ : ∀ r, ∃ I ∈ J, r ∈ I.F) :
    (∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p := by
  constructor
  · rintro ⟨g, hg⟩
    have hrow : ∀ r, ∃ c, g (r, c) = true := by
      intro r
      obtain ⟨I, hI, hr⟩ := hJ r
      exact (hg I hI).2.2 r hr
    choose p hp using hrow
    exact ⟨p, fun I hI => eventuallyLE_of_allowed hp (hg I hI)⟩
  · rintro ⟨p, hp⟩
    exact ⟨lightAt p, fun I hI =>
      (allowed_iff_eventuallyLE (oneLightAt_lightAt p) I).2 (hp I hI)⟩

/-! ## (2) No whole -/

/-- **(2) No whole.** No assignment is allowed on every inspection. -/
theorem no_whole : ¬ ∃ g : ℕ × ℕ → Bool, ∀ I, Allowed I g := by
  rintro ⟨g, hg⟩
  have hrow : ∀ r, ∃ c, g (r, c) = true := fun r =>
    (hg ⟨{r}, fun _ => 0⟩).2.2 r (Finset.mem_singleton_self r)
  choose p hp using hrow
  have h := eventuallyLE_of_allowed hp (hg ⟨∅, fun r => p r + 1⟩)
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

/-! ## (3) Countable lists pass -/

lemma le_diag (W : ℕ → Inspection) (I₀ : Inspection) {k r : ℕ} (hkr : k ≤ r) :
    (W k).ℓ r ≤ I₀.ℓ r + ∑ j ∈ Finset.range (r + 1), (W j).ℓ r := by
  have : (W k).ℓ r ≤ ∑ j ∈ Finset.range (r + 1), (W j).ℓ r :=
    Finset.single_le_sum (f := fun j => (W j).ℓ r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

/-- **(3) Countable lists pass.** For any sequence of inspections and any allowed reading `z`
on any inspection `I₀`, some assignment extends `z` and is allowed on every member. -/
theorem countable_passes (W : ℕ → Inspection) (I₀ : Inspection) (z : ℕ × ℕ → Bool)
    (hz : Allowed I₀ z) :
    ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ k, Allowed (W k) g := by
  set q : ℕ → ℕ := fun r => I₀.ℓ r + ∑ j ∈ Finset.range (r + 1), (W j).ℓ r with hqdef
  have hq : ∀ r, I₀.ℓ r ≤ q r := fun r => Nat.le_add_right _ _
  refine ⟨fill I₀ z Set.univ q, fun x hx => fill_agree hx, fun k => ⟨?_, ?_, ?_⟩⟩
  · refine (hz.1.union (((W k).F.finite_toSet.union
      (Finset.range k).finite_toSet).image (fun r => (r, q r)))).subset ?_
    rintro x ⟨hv, hx⟩
    rcases fill_true_iff.1 hx with ⟨hv0, hz0⟩ | ⟨_, _, hc, _⟩
    · exact Or.inl ⟨hv0, hz0⟩
    · refine Or.inr ⟨x.1, ?_, Prod.ext rfl hc.symm⟩
      rcases hv with hv | hv
      · exact Or.inl hv
      · right
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hk
        have := le_diag W I₀ (k := k) (r := x.1) (by omega)
        rw [hc] at hv
        simp only [hqdef] at hv
        omega
  · intro r c c' _ _ h1 h2
    exact fill_atMostOne hz _ _ r c c' h1 h2
  · intro r _
    exact fill_row_lit hz hq (Set.mem_univ r)

/-! ## (5) Master switch variant -/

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
/-- **(5) Compatibility** of the switched system. -/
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

/-- **(5)** A whole exists: switch off, all dark. -/
theorem whole_existsS : ∃ g : Option (ℕ × ℕ) → Bool, ∀ I, AllowedS I g :=
  ⟨fun _ => false, fun _ => Or.inl ⟨rfl, fun _ _ => rfl⟩⟩

/-- **(5)** Every window has a switch-on allowed reading. -/
theorem exists_switchOn (I : Inspection) :
    ∃ g : Option (ℕ × ℕ) → Bool, g none = true ∧ AllowedS I g :=
  ⟨fun o => Option.elim o true (fun x => decide (x.1 ∈ I.F ∧ x.2 = 0)), rfl,
    Or.inr ⟨rfl, exists_allowed I⟩⟩

/-- **(5)** A switch-on reading at any window is never the restriction of a whole. -/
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

/-! ## (6) Variant: at most one light in full rows -/

/-- Rules (a) and (b) only; (c) weakened to "at most one", which (b) already says. -/
def AllowedLe (I : Inspection) (z : ℕ × ℕ → Bool) : Prop :=
  {x | Visible I x ∧ z x = true}.Finite ∧
  (∀ r c c', Visible I (r, c) → Visible I (r, c') → z (r, c) = true → z (r, c') = true → c = c')

theorem allowedLe_restrict {I I' : Inspection} (h : window I ⊆ window I') {z : ℕ × ℕ → Bool}
    (hz : AllowedLe I' z) : AllowedLe I z :=
  ⟨hz.1.subset (fun _ hx => ⟨h hx.1, hx.2⟩),
    fun r c c' hv hv' h1 h2 => hz.2 r c c' (h hv) (h hv') h1 h2⟩

open Classical in
/-- **(6) Exact realization.** Every allowed reading extends to a whole by leaving every other
lamp dark. -/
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

/-- Boundary of the sharp criterion: the light at column `p r` is invisible to `ℓ = p`
(strict `<`), so `lightAt p` passes `(∅, p)`. -/
example (p : ℕ → ℕ) : Allowed ⟨∅, p⟩ (lightAt p) :=
  (allowed_iff_eventuallyLE (oneLightAt_lightAt p) _).2
    (Filter.Eventually.of_forall fun _ => le_refl _)

/-- ... but fails `(∅, p + 1)`: every light is seen. -/
example (p : ℕ → ℕ) : ¬ Allowed ⟨∅, fun r => p r + 1⟩ (lightAt p) := by
  rw [allowed_iff_eventuallyLE (oneLightAt_lightAt p)]
  intro h
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

/-- Finitely many exceptions are tolerated: lights in column 0 pass `ℓ = 1` on rows `< 5`. -/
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

end B065.LampRows
