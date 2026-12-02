import ASIMath.TimedInput.Joint

/-!
# ASIMath.TimedInput.JointWords — component words back from joint realizations; joint cuts

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation (repair of review R3a findings B1–B3, C1, D3).  Real time; generic; no physics.

* `krun_end_unique`, `treal_of_flat` (**the word layer back from pieces**): a realization of the concatenated supplied
  pieces of an admissible scheduled history, from a present carrying the declared start description, IS a timed
  realization of that history (`TReal`): the junction descriptions are forced by the step interface.  With
  `TReal.realizes_flat` this is an equivalence at the declared start.
* `JEvChange m`: every joint event of the supplied joint pieces changes the joint retained value (true for admissions,
  which change the organization).  `pair_unalign` (**projection of a joint realization**): under an alignment and
  `JEvChange`, a joint realization of the aligned joint pieces IS a pair of component realizations of the component
  pieces, through the same presents.  Without `JEvChange` an idle event of one component could be mistaken for an
  event of the other; the hypothesis is what separates them.
* `joint_lift_words` (**word-carrying, environment-kept lifting**): a joint realization of aligned component histories
  transfers to EVERY formed first-component start with the declared description, keeping the second component's start
  and end presents exactly, AND the first component's transferred realization is a timed realization of its SAME
  input word and schedule.
* `flat_append`, `joint_cut_words` (**prefix cut through ONE joint present**): for histories cut at word boundaries
  whose pieces are aligned part by part, a joint realization over the whole splits through one joint present, and each
  part is a timed realization of each component's word part.
* `pair_seg_cut`: a cut inside a common segment keeps both components' supplied values and the clock (no command is
  split).  The supplied alignment must place common segment boundaries at every command boundary of both components;
  cuts inside commands are realization cuts, not alignment refinements.
* `hidden_independent_not_hrun`: the adverse case at the level of hidden boundary relations: both components have
  boundary runs `0 → 1` over `[0, 1]` with compatible endpoints, yet the hidden joint relation `HRun` has none.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

section Words

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K}

/-- The end description of a `KRun` of given pieces is determined by its start description. -/
theorem krun_end_unique :
    ∀ (ms : List (KPiece ℝ K)) (k k' l l' : K), KRun D π ms k l → KRun D π ms k' l' → k = k' → l = l'
  | [], _, _, _, _, h, h', e => h.1.symm.trans (e.trans h'.1)
  | KPiece.seg _ _ q :: ms, _, _, l, l', h, h', _ =>
      krun_end_unique ms _ _ l l' h.2.2.2 h'.2.2.2 rfl
  | KPiece.evt _ _ l₁ :: ms, _, _, l, l', h, h', _ =>
      krun_end_unique ms l₁ l₁ l l' h.2.2 h'.2.2 rfl

/-- The supplied pieces of a history over `r₁ ++ r₂` are those of `r₁` followed by those of `r₂`. -/
theorem flat_append (P : Plan A D π) :
    ∀ (r₁ r₂ : List (X × A.S)) (ds₁ ds₂ : List ℝ) (t : ℝ) (s : A.S), r₁.length = ds₁.length →
      flat P t s (r₁ ++ r₂) (ds₁ ++ ds₂) = flat P t s r₁ ds₁ ++ flat P (t + ds₁.sum) (endOf s r₁) r₂ ds₂
  | [], r₂, [], ds₂, t, s, _ => by simp [flat, endOf]
  | (u, s') :: r₁, r₂, d :: ds₁, ds₂, t, s, hl => by
      have hl' : r₁.length = ds₁.length := by simpa using hl
      have e : t + (d :: ds₁).sum = t + d + ds₁.sum := by simp [add_assoc]
      simp only [List.cons_append, flat, endOf, e, List.append_assoc]
      rw [flat_append P r₁ r₂ ds₁ ds₂ (t + d) s' hl']
  | [], _, _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, _, hl => by simp at hl

/-- **The word layer back from pieces.** -/
theorem treal_of_flat (P : Plan A D π) :
    ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S) (x y : V), Hist A s r → Sched P t s r ds →
      Realizes D π (flat P t s r ds) x y → π x = P.enc s → TReal P t s r ds x y
  | [], [], _, _, x, y, _, _, h, hk => ⟨h.1, h.2, hk⟩
  | (u, s') :: r, d :: ds, t, s, x, y, hh, hsch, h, hk => by
      obtain ⟨has, hst, hr⟩ := (hist_cons A s u s' r).1 hh
      obtain ⟨z, hz, hrest⟩ := (realizes_append _ _ x y).1 h
      have hkr := realizes_krun _ x z hz
      have hplan := P.krun has hst (hist_adm_start hr) hsch.1
      have hzk : π z = P.enc s' := krun_end_unique _ _ _ _ _ hkr hplan hk
      exact ⟨hk, z, hz, treal_of_flat P r ds (t + d) s' z y hr hsch.2 hrest hzk⟩
  | [], _ :: _, _, _, _, _, _, hsch, _, _ => hsch.elim
  | _ :: _, [], _, _, _, _, _, hsch, _, _ => hsch.elim

end Words

section Unalign

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- Every joint event of the supplied joint pieces changes the joint retained value. -/
def JEvChange : List (KPiece ℝ (K₁ × K₂)) → Prop
  | [] => True
  | KPiece.seg _ _ _ :: m => JEvChange m
  | KPiece.evt _ k l :: m => k ≠ l ∧ JEvChange m

/-- **Projection of a joint realization to component realizations** under an alignment, through the same presents. -/
theorem pair_unalign :
    ∀ {k₁ : K₁} {k₂ : K₂} {l₁ : K₁} {l₂ : K₂} {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)}
      {m : List (KPiece ℝ (K₁ × K₂))}, Align k₁ k₂ l₁ l₂ m₁ m₂ m → JEvChange m →
      ∀ {x y : V₁ × V₂}, Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m x y →
        π₁ x.1 = k₁ → π₂ x.2 = k₂ → Realizes D₁ π₁ m₁ x.1 y.1 ∧ Realizes D₂ π₂ m₂ x.2 y.2
  | _, _, _, _, _, _, _, Align.nil _ _, _, x, y, h, _, _ => by
      obtain ⟨rfl, hx⟩ := h
      exact ⟨⟨rfl, hx.1⟩, ⟨rfl, hx.2.1⟩⟩
  | _, _, _, _, _, _, _, @Align.seg _ _ k₁ k₂ l₁ l₂ a b a' b' q₁ q₂ m₁ m₂ m ha hb _ _ hal, hc, x, y, h,
      hk₁, hk₂ => by
      subst a' b'
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      obtain ⟨h1, h2⟩ := pair_unalign hal hc hR (congrArg Prod.fst (hag b hab (le_refl b)))
        (congrArg Prod.snd (hag b hab (le_refl b)))
      exact ⟨⟨fun t => (p t).1, hab, hp.1, by show (p a).1 = x.1; rw [hpa], fun t h1 h2 => congrArg Prod.fst (hag t h1 h2), h1⟩,
        ⟨fun t => (p t).2, hab, hp.2.1, by show (p a).2 = x.2; rw [hpa], fun t h1 h2 => congrArg Prod.snd (hag t h1 h2), h2⟩⟩
  | _, _, _, _, _, _, _, @Align.ev₁ _ _ k₀ k₁ k₁' k₂ l₁ l₂ a m₁ m₂ m h0 hal, hc, x, y, h, hk₁, hk₂ => by
      subst h0
      obtain ⟨z, hE, hx, hz, hR⟩ := h
      obtain ⟨hne, hc'⟩ := hc
      obtain ⟨hcase, -, -⟩ := hE
      have hz1 : π₁ z.1 = k₁' := congrArg Prod.fst hz
      have hz2 : π₂ z.2 = k₂ := congrArg Prod.snd hz
      rcases hcase with ⟨h1, h2⟩ | ⟨_, h2⟩
      · obtain ⟨r1, r2⟩ := pair_unalign hal hc' hR hz1 hz2
        exact ⟨⟨z.1, h1, hk₁, hz1, r1⟩, by rw [← h2]; exact r2⟩
      · exfalso
        apply hne
        have : k₀ = k₁' := by rw [← hk₁, ← hz1, h2]
        rw [this]
  | _, _, _, _, _, _, _, @Align.ev₂ _ _ k₁ k₀ k₂ k₂' l₁ l₂ a m₁ m₂ m h0 hal, hc, x, y, h, hk₁, hk₂ => by
      subst h0
      obtain ⟨z, hE, hx, hz, hR⟩ := h
      obtain ⟨hne, hc'⟩ := hc
      obtain ⟨hcase, -, -⟩ := hE
      have hz1 : π₁ z.1 = k₁ := congrArg Prod.fst hz
      have hz2 : π₂ z.2 = k₂' := congrArg Prod.snd hz
      rcases hcase with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exfalso
        apply hne
        have : k₀ = k₂' := by rw [← hk₂, ← hz2, h2]
        rw [this]
      · obtain ⟨r1, r2⟩ := pair_unalign hal hc' hR hz1 hz2
        exact ⟨by rw [← h2]; exact r1, ⟨z.2, h1, hk₂, hz2, r2⟩⟩

variable {X₁ Y₁ X₂ Y₂ : Type} {A₁ : RMoore X₁ Y₁} {A₂ : RMoore X₂ Y₂}

/-- **Word-carrying, environment-kept lifting.**  A joint realization of aligned component histories transfers to
every formed first-component start carrying the declared start description: the second component's start and end
presents are kept exactly, and the first component's transferred realization is a timed realization of its SAME
word and schedule. -/
theorem joint_lift_words (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁)
    {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {ds₁ ds₂ : List ℝ} {t : ℝ} {s₁ : A₁.S} {s₂ : A₂.S}
    (hh₁ : Hist A₁ s₁ r₁) (hsch₁ : Sched P₁ t s₁ r₁ ds₁) {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m) (hev : JEvChange m) {x y : V₁ × V₂}
    (hJ : Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m x y) (hk₁ : π₁ x.1 = P₁.enc s₁)
    (hk₂ : π₂ x.2 = P₂.enc s₂) (x₁' : V₁) (hx' : D₁.Φ x₁') (hk' : π₁ x₁' = P₁.enc s₁) :
    ∃ y₁' : V₁, TReal P₁ t s₁ r₁ ds₁ x₁' y₁' ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m (x₁', x.2) (y₁', y.2) ∧ π₁ y₁' = π₁ y.1 := by
  obtain ⟨y₁', hJ', hy⟩ := realizes_lift_left hs₁ he₁ m x y hJ x₁' hx' (hk'.trans hk₁.symm)
  obtain ⟨r1, -⟩ := pair_unalign hal hev hJ' hk' hk₂
  exact ⟨y₁', treal_of_flat P₁ r₁ ds₁ t s₁ x₁' y₁' hh₁ hsch₁ r1 hk', hJ', hy⟩

/-- **Prefix cut through ONE joint present.**  For component histories cut at word boundaries whose pieces are aligned
part by part, a joint realization over the whole splits through one joint present `z`; each part is a timed
realization of each component's word part, through the components of `z`. -/
theorem joint_cut_words (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂)
    {r₁ r₁' : List (X₁ × A₁.S)} {r₂ r₂' : List (X₂ × A₂.S)} {ds₁ ds₁' ds₂ ds₂' : List ℝ} {t : ℝ}
    {s₁ : A₁.S} {s₂ : A₂.S} (hh₁ : Hist A₁ s₁ (r₁ ++ r₁')) (hh₂ : Hist A₂ s₂ (r₂ ++ r₂'))
    (hsch₁ : Sched P₁ t s₁ (r₁ ++ r₁') (ds₁ ++ ds₁')) (hsch₂ : Sched P₂ t s₂ (r₂ ++ r₂') (ds₂ ++ ds₂'))
    (hl₁ : r₁.length = ds₁.length) (hl₂ : r₂.length = ds₂.length)
    {m n : List (KPiece ℝ (K₁ × K₂))} {l₁ : K₁} {l₂ : K₂}
    (halm : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m)
    (haln : Align (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂)) l₁ l₂
      (flat P₁ (t + ds₁.sum) (endOf s₁ r₁) r₁' ds₁') (flat P₂ (t + ds₂.sum) (endOf s₂ r₂) r₂' ds₂') n)
    (hevm : JEvChange m) (hevn : JEvChange n) {x y : V₁ × V₂}
    (hJ : Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (m ++ n) x y)
    (hk₁ : π₁ x.1 = P₁.enc s₁) (hk₂ : π₂ x.2 = P₂.enc s₂) :
    ∃ z : V₁ × V₂, Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m x z ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) n z y ∧
      TReal P₁ t s₁ r₁ ds₁ x.1 z.1 ∧ TReal P₁ (t + ds₁.sum) (endOf s₁ r₁) r₁' ds₁' z.1 y.1 ∧
      TReal P₂ t s₂ r₂ ds₂ x.2 z.2 ∧ TReal P₂ (t + ds₂.sum) (endOf s₂ r₂) r₂' ds₂' z.2 y.2 := by
  obtain ⟨z, hm, hn⟩ := (realizes_append _ _ x y).1 hJ
  obtain ⟨hh₁a, hh₁b⟩ := (hist_append_iff A₁ r₁ r₁' s₁).1 hh₁
  obtain ⟨hh₂a, hh₂b⟩ := (hist_append_iff A₂ r₂ r₂' s₂).1 hh₂
  obtain ⟨hs₁a, hs₁b⟩ := (sched_append_iff P₁ r₁ r₁' ds₁ ds₁' t s₁ hl₁).1 hsch₁
  obtain ⟨hs₂a, hs₂b⟩ := (sched_append_iff P₂ r₂ r₂' ds₂ ds₂' t s₂ hl₂).1 hsch₂
  obtain ⟨u₁, u₂⟩ := pair_unalign halm hevm hm hk₁ hk₂
  have t₁ := treal_of_flat P₁ r₁ ds₁ t s₁ x.1 z.1 hh₁a hs₁a u₁ hk₁
  have t₂ := treal_of_flat P₂ r₂ ds₂ t s₂ x.2 z.2 hh₂a hs₂a u₂ hk₂
  obtain ⟨-, -, -, hz₁⟩ := TReal.ends P₁ t₁
  obtain ⟨-, -, -, hz₂⟩ := TReal.ends P₂ t₂
  obtain ⟨v₁, v₂⟩ := pair_unalign haln hevn hn hz₁ hz₂
  exact ⟨z, hm, hn, t₁, treal_of_flat P₁ r₁' ds₁' _ _ z.1 y.1 hh₁b hs₁b v₁ hz₁, t₂,
    treal_of_flat P₂ r₂' ds₂' _ _ z.2 y.2 hh₂b hs₂b v₂ hz₂⟩

/-- **A cut inside a common segment** of a joint realization keeps both components' supplied values and the clock. -/
theorem pair_seg_cut {a b : ℝ} {q : ℝ → K₁ × K₂} {ms : List (KPiece ℝ (K₁ × K₂))} {x y : V₁ × V₂}
    (h : Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (KPiece.seg a b q :: ms) x y) {τ : ℝ}
    (h1 : a ≤ τ) (h2 : τ ≤ b) :
    ∃ w : V₁ × V₂, π₁ w.1 = (q τ).1 ∧ π₂ w.2 = (q τ).2 ∧ Run (pairDyn D₁ D₂ π₁ π₂ C) a τ x w ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (KPiece.seg τ b q :: ms) w y := by
  obtain ⟨w, hw, hr, hR⟩ := realizes_seg_cut h h1 h2
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw, hr, hR⟩

end Unalign

/-- **The adverse case at the level of hidden boundary relations.**  Both components have boundary runs `0 → 1` over
`[0, 1]` with compatible (equal) endpoints, yet the hidden joint relation has none. -/
theorem hidden_independent_not_hrun :
    BRun (trackDyn id) id 0 1 0 1 ∧ BRun (trackDyn (fun t => t ^ 2)) id 0 1 0 1 ∧
      ¬ HRun (trackDyn id) (trackDyn (fun t => t ^ 2)) id id (fun a b => a = b) 0 1 0 1 := by
  obtain ⟨r1, r2, -, -, hno⟩ := hidden_independent_not_joint
  refine ⟨⟨0, 1, rfl, rfl, r1⟩, ⟨0, 1, rfl, rfl, r2⟩, ?_⟩
  rintro ⟨x, y, hx, -, r⟩
  have hC : x.1 = x.2 := (Run.valid r).1.2.2
  have hx0 : x = (0, 0) := Prod.ext hx (hC.symm.trans hx)
  subst hx0
  exact hno ⟨y, r⟩

end

end ASIMath.TimedInput
