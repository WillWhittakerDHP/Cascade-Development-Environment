import ASIMath.TimedInput.Plan

/-!
# ASIMath.TimedInput.Joint — two components on one clock: joint realization from component histories

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Real time; generic over two dynamics `D₁ : Dyn ℝ V₁`, `D₂ : Dyn ℝ V₂` with typed retained
boundaries `π₁ : V₁ → K₁`, `π₂ : V₂ → K₂` and a supplied **compatibility relation** `C : K₁ → K₂ → Prop`.  No physics.

## The joint dynamics `pairDyn D₁ D₂ π₁ π₂ C`

* presents `V₁ × V₂`; formed iff both components are formed and their boundaries are compatible;
* a segment is a pair of component segments over the SAME interval whose boundaries are compatible **at every
  instant** of it (`pairL`), not merely at its endpoints;
* an event is an event of ONE component while the other **idles** (its present is kept and stays formed): the idle
  component makes no event of its own — its projection is a zero-span unit run (`pair_run_proj`); no reflexive
  event is asserted for a component that lacks one.  Distinct events at the same time stay ordered, and since both
  ends of every joint event are formed joint presents, compatibility holds between consecutive same-time events too.

## Results

* `segFit_pair`, `evFit_pair`: specified-trace fitting of the joint key `(π₁, π₂)` from the components' fitting.
* `pair_run_proj`: a joint run projects to component runs over the same span.
* `Align k₁ k₂ l₁ l₂ m₁ m₂ m`: the **supplied finite piece alignment** — common segment intervals, and component events
  interleaved with the other component idling (its current boundary repeated).  `JCompat C m`: the supplied profiles
  are compatible throughout.  `pair_assemble` (**converse assembly**): component realizations of aligned pieces,
  started compatibly, ARE a joint realization of the aligned joint pieces through the same presents.
* `joint_of_hists` (**joint timed history**): admissible component histories with `Ok` schedules whose supplied
  pieces align compatibly, from a formed compatible joint start, give component timed realizations (words,
  junctions, profiles retained) whose presents form ONE joint realization and one joint run over the common span.
  The joint run is constructed, not assumed.
* `align_append`, `KChain` and realization append: composition through joint witnesses; `realizes_seg_cut` on the
  joint dynamics cuts inside a common segment keeping both profiles and the clock.
* `realizes_lift_left` (**replacement of the first component, environment kept**): a joint realization of supplied
  pieces transfers to EVERY formed first-component start with the same key, keeping the second component's start and
  end presents EXACTLY (its segments are reused, not refitted).  The component's input word is carried by
  `JointWords.joint_lift_words` (through `pair_unalign` and `treal_of_flat`).
* `HRun`, `hrun_sound` and the adverse `hidden_independent_not_joint`: hiding the second component after joining is
  sound for the first component's boundary runs, but independently realizable, endpoint-compatible component runs
  need not have ANY joint run (compatibility can fail strictly inside the interval).

Scope.  Supplied: dynamics, keys, `C`, alignment, fitting.  No scheduler discovers an alignment; no asynchronous
or continuous-feedback coupling beyond `C` read on the retained boundaries is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

section Pair

variable {V₁ V₂ K₁ K₂ : Type}

/-- The joint segment law: component segments over the same interval, compatible throughout. -/
def pairL (L₁ : ILaw ℝ V₁) (L₂ : ILaw ℝ V₂) (cp : V₁ × V₂ → Prop) : ILaw ℝ (V₁ × V₂) where
  Adm a b p := L₁.Adm a b (fun t => (p t).1) ∧ L₂.Adm a b (fun t => (p t).2) ∧
    ∀ t, a ≤ t → t ≤ b → cp (p t)
  ext := by
    intro a b p q h hp
    refine ⟨L₁.ext (fun t h1 h2 => by rw [h t h1 h2]) hp.1, L₂.ext (fun t h1 h2 => by rw [h t h1 h2]) hp.2.1,
      fun t h1 h2 => by rw [← h t h1 h2]; exact hp.2.2 t h1 h2⟩
  glue := by
    intro a b c p hab hbc h₁ h₂
    refine ⟨L₁.glue hab hbc h₁.1 h₂.1, L₂.glue hab hbc h₁.2.1 h₂.2.1, fun t h1 h2 => ?_⟩
    by_cases ht : t ≤ b
    · exact h₁.2.2 t h1 ht
    · exact h₂.2.2 t (le_of_not_ge ht) h2
  mono := by
    intro a b a' b' p h1 h2 h3 hp
    exact ⟨L₁.mono h1 h2 h3 hp.1, L₂.mono h1 h2 h3 hp.2.1,
      fun t t1 t2 => hp.2.2 t (le_trans h1 t1) (le_trans t2 h3)⟩

/-- **The joint dynamics of two components with compatible boundaries.** -/
def pairDyn (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop) :
    Dyn ℝ (V₁ × V₂) where
  L := pairL D₁.L D₂.L (fun x => C (π₁ x.1) (π₂ x.2))
  Φ := fun x => D₁.Φ x.1 ∧ D₂.Φ x.2 ∧ C (π₁ x.1) (π₂ x.2)
  E := fun x y => ((D₁.E x.1 y.1 ∧ y.2 = x.2) ∨ (D₂.E x.2 y.2 ∧ y.1 = x.1)) ∧
    (D₁.Φ x.1 ∧ D₂.Φ x.2 ∧ C (π₁ x.1) (π₂ x.2)) ∧ (D₁.Φ y.1 ∧ D₂.Φ y.2 ∧ C (π₁ y.1) (π₂ y.2))
  formed := fun h t h1 h2 => ⟨D₁.formed h.1 t h1 h2, D₂.formed h.2.1 t h1 h2, h.2.2 t h1 h2⟩
  unit := fun a x hx => ⟨D₁.unit a x.1 hx.1, D₂.unit a x.2 hx.2.1, fun t h1 h2 => hx.2.2⟩
  ev_valid := fun h => ⟨h.2.1, h.2.2⟩

/-- The joint key. -/
abbrev pairKey (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (x : V₁ × V₂) : K₁ × K₂ := (π₁ x.1, π₂ x.2)

variable {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂} {C : K₁ → K₂ → Prop}

/-- **Joint segment fitting from component fitting.**  The transferred joint segment pairs the components'
transferred segments; compatibility throughout is kept because it reads only the retained boundaries. -/
theorem segFit_pair (hs₁ : SegFit D₁ π₁) (hs₂ : SegFit D₂ π₂) :
    SegFit (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) := by
  intro a c p hac hp x' hx' hπ
  obtain ⟨p₁, hp₁, e₁, g₁⟩ := hs₁ hac hp.1 x'.1 hx'.1 (congrArg Prod.fst hπ)
  obtain ⟨p₂, hp₂, e₂, g₂⟩ := hs₂ hac hp.2.1 x'.2 hx'.2.1 (congrArg Prod.snd hπ)
  refine ⟨fun t => (p₁ t, p₂ t), ⟨hp₁, hp₂, fun t h1 h2 => ?_⟩, Prod.ext e₁ e₂,
    fun t h1 h2 => Prod.ext (g₁ t h1 h2) (g₂ t h1 h2)⟩
  have e1 : π₁ (p₁ t) = π₁ (p t).1 := g₁ t h1 h2
  have e2 : π₂ (p₂ t) = π₂ (p t).2 := g₂ t h1 h2
  show C (π₁ (p₁ t)) (π₂ (p₂ t))
  rw [e1, e2]
  exact hp.2.2 t h1 h2

/-- **Joint event fitting from component event fitting**; the idle component keeps the new start's present. -/
theorem evFit_pair (he₁ : EvFit D₁ π₁) (he₂ : EvFit D₂ π₂) :
    EvFit (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) := by
  intro x y x' hE hx' hπ
  have hπ1 : π₁ x'.1 = π₁ x.1 := congrArg Prod.fst hπ
  have hπ2 : π₂ x'.2 = π₂ x.2 := congrArg Prod.snd hπ
  obtain ⟨hcase, -, hy⟩ := hE
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨y₁, hE₁, hy₁⟩ := he₁ h1 hx'.1 hπ1
    refine ⟨(y₁, x'.2), ⟨Or.inl ⟨hE₁, rfl⟩, hx', (D₁.ev_valid hE₁).2, hx'.2.1, ?_⟩, ?_⟩
    · show C (π₁ y₁) (π₂ x'.2)
      rw [hy₁, hπ2, ← h2]; exact hy.2.2
    · exact Prod.ext hy₁ (by show π₂ x'.2 = π₂ y.2; rw [hπ2, h2])
  · obtain ⟨y₂, hE₂, hy₂⟩ := he₂ h1 hx'.2.1 hπ2
    refine ⟨(x'.1, y₂), ⟨Or.inr ⟨hE₂, rfl⟩, hx', hx'.1, (D₂.ev_valid hE₂).2, ?_⟩, ?_⟩
    · show C (π₁ x'.1) (π₂ y₂)
      rw [hy₂, hπ1, ← h2]; exact hy.2.2
    · exact Prod.ext (by show π₁ x'.1 = π₁ y.1; rw [hπ1, h2]) hy₂

/-- **Projection to the components** over the same span; an event of one component is a zero-span unit run of the
other (no event of its own). -/
theorem pair_run_proj {a c : ℝ} {x y : V₁ × V₂} (r : Run (pairDyn D₁ D₂ π₁ π₂ C) a c x y) :
    Run D₁ a c x.1 y.1 ∧ Run D₂ a c x.2 y.2 := by
  induction r with
  | @seg a b p hab hp =>
      exact ⟨Run.seg (p := fun t => (p t).1) hab hp.1, Run.seg (p := fun t => (p t).2) hab hp.2.1⟩
  | @ev a x y hp =>
      obtain ⟨hcase, hx, -⟩ := hp
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Run.ev h1, by rw [h2]; exact Run.unit_of_valid hx.2.1 a⟩
      · exact ⟨by rw [h2]; exact Run.unit_of_valid hx.1 a, Run.ev h1⟩
  | seq _ _ ih₁ ih₂ => exact ⟨Run.seq ih₁.1 ih₂.1, Run.seq ih₁.2 ih₂.2⟩

/-! ## Supplied alignment and converse assembly -/

/-- **A supplied finite piece alignment** from boundary values `(k₁, k₂)` to `(l₁, l₂)`: common segment intervals
(paired profiles; the components' interval endpoints are equal reals, stated as hypotheses), and events of one
component with the other's current boundary repeated (it idles).  Key agreements are explicit equalities. -/
inductive Align : K₁ → K₂ → K₁ → K₂ → List (KPiece ℝ K₁) → List (KPiece ℝ K₂) → List (KPiece ℝ (K₁ × K₂)) → Prop
  | nil {k₁ l₁ : K₁} {k₂ l₂ : K₂} : k₁ = l₁ → k₂ = l₂ → Align k₁ k₂ l₁ l₂ [] [] []
  | seg {k₁ : K₁} {k₂ : K₂} {l₁ : K₁} {l₂ : K₂} {a b a' b' : ℝ} {q₁ : ℝ → K₁} {q₂ : ℝ → K₂}
      {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)} {m : List (KPiece ℝ (K₁ × K₂))} :
      a' = a → b' = b → q₁ a = k₁ → q₂ a = k₂ → Align (q₁ b) (q₂ b) l₁ l₂ m₁ m₂ m →
      Align k₁ k₂ l₁ l₂ (KPiece.seg a b q₁ :: m₁) (KPiece.seg a' b' q₂ :: m₂)
        (KPiece.seg a b (fun t => (q₁ t, q₂ t)) :: m)
  | ev₁ {k₀ k₁ k₁' : K₁} {k₂ : K₂} {l₁ : K₁} {l₂ : K₂} {a : ℝ}
      {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)} {m : List (KPiece ℝ (K₁ × K₂))} :
      k₀ = k₁ → Align k₁' k₂ l₁ l₂ m₁ m₂ m →
      Align k₁ k₂ l₁ l₂ (KPiece.evt a k₀ k₁' :: m₁) m₂ (KPiece.evt a (k₁, k₂) (k₁', k₂) :: m)
  | ev₂ {k₁ : K₁} {k₀ k₂ k₂' : K₂} {l₁ : K₁} {l₂ : K₂} {a : ℝ}
      {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)} {m : List (KPiece ℝ (K₁ × K₂))} :
      k₀ = k₂ → Align k₁ k₂' l₁ l₂ m₁ m₂ m →
      Align k₁ k₂ l₁ l₂ m₁ (KPiece.evt a k₀ k₂' :: m₂) (KPiece.evt a (k₁, k₂) (k₁, k₂') :: m)

/-- **The supplied joint pieces are compatible throughout**: at every instant of every segment and on both sides of
every event. -/
def JCompat (C : K₁ → K₂ → Prop) : List (KPiece ℝ (K₁ × K₂)) → Prop
  | [] => True
  | KPiece.seg a b q :: m => (∀ t, a ≤ t → t ≤ b → C (q t).1 (q t).2) ∧ JCompat C m
  | KPiece.evt _ k l :: m => C k.1 k.2 ∧ C l.1 l.2 ∧ JCompat C m

/-- **Converse assembly.**  Component realizations of aligned pieces from compatible starts are one joint
realization of the aligned joint pieces, through the same presents. -/
theorem pair_assemble :
    ∀ {k₁ : K₁} {k₂ : K₂} {l₁ : K₁} {l₂ : K₂} {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)}
      {m : List (KPiece ℝ (K₁ × K₂))}, Align k₁ k₂ l₁ l₂ m₁ m₂ m → JCompat C m →
      ∀ {x₁ y₁ : V₁} {x₂ y₂ : V₂}, Realizes D₁ π₁ m₁ x₁ y₁ → Realizes D₂ π₂ m₂ x₂ y₂ →
        π₁ x₁ = k₁ → π₂ x₂ = k₂ → C k₁ k₂ →
        Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m (x₁, x₂) (y₁, y₂)
  | _, _, _, _, _, _, _, Align.nil _ _, _, x₁, y₁, x₂, y₂, h₁, h₂, hk₁, hk₂, hC => by
      obtain ⟨rfl, hx₁⟩ := h₁
      obtain ⟨rfl, hx₂⟩ := h₂
      exact ⟨rfl, hx₁, hx₂, by rw [hk₁, hk₂]; exact hC⟩
  | _, _, _, _, _, _, _, @Align.seg _ _ k₁ k₂ l₁ l₂ a b a' b' q₁ q₂ m₁ m₂ m ha hb hq₁ hq₂ hal, hc, x₁, y₁, x₂,
      y₂, h₁, h₂, hk₁, hk₂, hC => by
      subst a' b'
      obtain ⟨p₁, hab, hp₁, hpa₁, hag₁, hR₁⟩ := h₁
      obtain ⟨p₂, -, hp₂, hpa₂, hag₂, hR₂⟩ := h₂
      obtain ⟨hcs, hcm⟩ := hc
      refine ⟨fun t => (p₁ t, p₂ t), hab, ⟨hp₁, hp₂, fun t h1 h2 => ?_⟩, Prod.ext hpa₁ hpa₂,
        fun t h1 h2 => Prod.ext (hag₁ t h1 h2) (hag₂ t h1 h2), ?_⟩
      · have e1 : π₁ (p₁ t) = q₁ t := hag₁ t h1 h2
        have e2 : π₂ (p₂ t) = q₂ t := hag₂ t h1 h2
        show C (π₁ (p₁ t)) (π₂ (p₂ t))
        rw [e1, e2]; exact hcs t h1 h2
      · exact pair_assemble hal hcm hR₁ hR₂ (hag₁ b hab (le_refl b)) (hag₂ b hab (le_refl b))
          (hcs b hab (le_refl b))
  | _, _, _, _, _, _, _, @Align.ev₁ _ _ k₀ k₁ k₁' k₂ l₁ l₂ a m₁ m₂ m h0 hal, hc, x₁, y₁, x₂, y₂, h₁, h₂,
      hk₁, hk₂, hC => by
      subst h0
      obtain ⟨z₁, hE, hx, hz, hR₁⟩ := h₁
      obtain ⟨-, hC', hcm⟩ := hc
      have hx₂ : D₂.Φ x₂ := Realizes.valid_start h₂
      refine ⟨(z₁, x₂), ⟨Or.inl ⟨hE, rfl⟩, ⟨(D₁.ev_valid hE).1, hx₂, by rw [hk₁, hk₂]; exact hC⟩,
        ⟨(D₁.ev_valid hE).2, hx₂, by rw [hz, hk₂]; exact hC'⟩⟩, Prod.ext hx hk₂, Prod.ext hz hk₂, ?_⟩
      exact pair_assemble hal hcm hR₁ h₂ hz hk₂ hC'
  | _, _, _, _, _, _, _, @Align.ev₂ _ _ k₁ k₀ k₂ k₂' l₁ l₂ a m₁ m₂ m h0 hal, hc, x₁, y₁, x₂, y₂, h₁, h₂,
      hk₁, hk₂, hC => by
      subst h0
      obtain ⟨z₂, hE, hx, hz, hR₂⟩ := h₂
      obtain ⟨-, hC', hcm⟩ := hc
      have hx₁ : D₁.Φ x₁ := Realizes.valid_start h₁
      refine ⟨(x₁, z₂), ⟨Or.inr ⟨hE, rfl⟩, ⟨hx₁, (D₂.ev_valid hE).1, by rw [hk₁, hk₂]; exact hC⟩,
        ⟨hx₁, (D₂.ev_valid hE).2, by rw [hk₁, hz]; exact hC'⟩⟩, Prod.ext hk₁ hx, Prod.ext hk₁ hz, ?_⟩
      exact pair_assemble hal hcm h₁ hR₂ hk₁ hz hC'

/-! ## Time chains and composition through joint witnesses -/

theorem kchain_append {K : Type} :
    ∀ (m n : List (KPiece ℝ K)) (a b c : ℝ), KChain a m b → KChain b n c → KChain a (m ++ n) c
  | [], n, a, b, c, h₁, h₂ => by
      have : a = b := h₁
      subst this; exact h₂
  | KPiece.seg a' b' q :: m, n, a, b, c, h₁, h₂ => ⟨h₁.1, kchain_append m n b' b c h₁.2 h₂⟩
  | KPiece.evt a' k l :: m, n, a, b, c, h₁, h₂ => ⟨h₁.1, kchain_append m n a b c h₁.2 h₂⟩

/-- The supplied pieces of an `Ok` schedule are chained in time over the declared span. -/
theorem flat_chain {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π) :
    ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S}, Sched P t s r ds →
      KChain t (flat P t s r ds) (t + ds.sum)
  | [], [], t, _, _ => by show t = t + 0; ring
  | (u, s') :: r, d :: ds, t, s, hsch => by
      have e : t + (d :: ds).sum = t + d + ds.sum := by simp [add_assoc]
      rw [e]
      exact kchain_append _ _ t (t + d) _ (P.chain hsch.1) (flat_chain P hsch.2)
  | [], _ :: _, _, _, hsch => hsch.elim
  | _ :: _, [], _, _, hsch => hsch.elim

/-- **An alignment is chained** whenever both component piece lists are chained over the same span. -/
theorem align_chain :
    ∀ {k₁ : K₁} {k₂ : K₂} {l₁ : K₁} {l₂ : K₂} {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)}
      {m : List (KPiece ℝ (K₁ × K₂))}, Align k₁ k₂ l₁ l₂ m₁ m₂ m →
      ∀ {a c : ℝ}, KChain a m₁ c → KChain a m₂ c → KChain a m c
  | _, _, _, _, _, _, _, Align.nil _ _, _, _, h₁, _ => h₁
  | _, _, _, _, _, _, _, Align.seg ha hb _ _ hal, _, _, h₁, h₂ => by
      subst ha hb; exact ⟨h₁.1, align_chain hal h₁.2 h₂.2⟩
  | _, _, _, _, _, _, _, Align.ev₁ _ hal, _, _, h₁, h₂ => ⟨h₁.1, align_chain hal h₁.2 h₂⟩
  | _, _, _, _, _, _, _, Align.ev₂ _ hal, _, _, h₁, h₂ => ⟨h₂.1, align_chain hal h₁ h₂.2⟩

/-- **Alignments compose** at the shared intermediate boundary values. -/
theorem align_append :
    ∀ {k₁ : K₁} {k₂ : K₂} {j₁ : K₁} {j₂ : K₂} {m₁ : List (KPiece ℝ K₁)} {m₂ : List (KPiece ℝ K₂)}
      {m : List (KPiece ℝ (K₁ × K₂))}, Align k₁ k₂ j₁ j₂ m₁ m₂ m →
      ∀ {l₁ : K₁} {l₂ : K₂} {n₁ : List (KPiece ℝ K₁)} {n₂ : List (KPiece ℝ K₂)}
        {n : List (KPiece ℝ (K₁ × K₂))}, Align j₁ j₂ l₁ l₂ n₁ n₂ n →
        Align k₁ k₂ l₁ l₂ (m₁ ++ n₁) (m₂ ++ n₂) (m ++ n)
  | _, _, _, _, _, _, _, Align.nil e₁ e₂, _, _, _, _, _, h => by subst e₁ e₂; exact h
  | _, _, _, _, _, _, _, Align.seg ha hb hq₁ hq₂ hal, _, _, _, _, _, h =>
      Align.seg ha hb hq₁ hq₂ (align_append hal h)
  | _, _, _, _, _, _, _, Align.ev₁ h0 hal, _, _, _, _, _, h => Align.ev₁ h0 (align_append hal h)
  | _, _, _, _, _, _, _, Align.ev₂ h0 hal, _, _, _, _, _, h => Align.ev₂ h0 (align_append hal h)

theorem jcompat_append (C : K₁ → K₂ → Prop) :
    ∀ (m n : List (KPiece ℝ (K₁ × K₂))), JCompat C m → JCompat C n → JCompat C (m ++ n)
  | [], _, _, h => h
  | KPiece.seg a b q :: m, n, h, h' => ⟨h.1, jcompat_append C m n h.2 h'⟩
  | KPiece.evt a k l :: m, n, h, h' => ⟨h.1, h.2.1, jcompat_append C m n h.2.2 h'⟩

/-! ## Joint timed histories from component histories -/

variable {X₁ Y₁ X₂ Y₂ : Type} {A₁ : RMoore X₁ Y₁} {A₂ : RMoore X₂ Y₂}

/-- **The joint timed history.**  Admissible component histories with `Ok` schedules over the same span, whose
supplied pieces align compatibly (`Align`, `JCompat`), are realized from a formed compatible joint start whose
components carry the declared start descriptions: each component gets a timed realization (its word, schedule,
junction presents and supplied profiles retained), and the SAME end presents form ONE joint realization of the
aligned joint pieces and one joint run over the common span `[t, t + Σds₁]`. -/
theorem joint_of_hists (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁)
    (hs₂ : SegFit D₂ π₂) (he₂ : EvFit D₂ π₂)
    {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {ds₁ ds₂ : List ℝ} {t : ℝ} {s₁ : A₁.S} {s₂ : A₂.S}
    (hh₁ : Hist A₁ s₁ r₁) (hh₂ : Hist A₂ s₂ r₂) (hsch₁ : Sched P₁ t s₁ r₁ ds₁)
    (hsch₂ : Sched P₂ t s₂ r₂ ds₂) (hspan : ds₁.sum = ds₂.sum)
    {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m)
    (hc : JCompat C m) (x : V₁ × V₂) (hx : (pairDyn D₁ D₂ π₁ π₂ C).Φ x)
    (hk₁ : π₁ x.1 = P₁.enc s₁) (hk₂ : π₂ x.2 = P₂.enc s₂) :
    ∃ y : V₁ × V₂, TReal P₁ t s₁ r₁ ds₁ x.1 y.1 ∧ TReal P₂ t s₂ r₂ ds₂ x.2 y.2 ∧
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m x y ∧
      Run (pairDyn D₁ D₂ π₁ π₂ C) t (t + ds₁.sum) x y ∧
      pairKey π₁ π₂ y = (P₁.enc (endOf s₁ r₁), P₂.enc (endOf s₂ r₂)) := by
  obtain ⟨y₁, hy₁⟩ := treal_of_hist P₁ hs₁ he₁ r₁ ds₁ t s₁ hh₁ hsch₁ x.1 hx.1 hk₁
  obtain ⟨y₂, hy₂⟩ := treal_of_hist P₂ hs₂ he₂ r₂ ds₂ t s₂ hh₂ hsch₂ x.2 hx.2.1 hk₂
  have hC : C (P₁.enc s₁) (P₂.enc s₂) := by rw [← hk₁, ← hk₂]; exact hx.2.2
  have hJ := pair_assemble hal hc (TReal.realizes_flat P₁ hy₁) (TReal.realizes_flat P₂ hy₂) hk₁ hk₂ hC
  have hch : KChain t m (t + ds₁.sum) :=
    align_chain hal (flat_chain P₁ hsch₁) (by rw [hspan]; exact flat_chain P₂ hsch₂)
  obtain ⟨-, -, -, he₁'⟩ := TReal.ends P₁ hy₁
  obtain ⟨-, -, -, he₂'⟩ := TReal.ends P₂ hy₂
  exact ⟨(y₁, y₂), hy₁, hy₂, hJ, realizes_run m t (t + ds₁.sum) x (y₁, y₂) hch hJ, Prod.ext he₁' he₂'⟩

/-! ## Input-respecting replacement of the first component, environment kept -/

/-- **Lifting a joint realization to a new first-component start, keeping the second component exactly.**  The
first component's pieces are refitted (`SegFit D₁`, `EvFit D₁`); the second component's segments and events are
reused as they are, so its start and end presents are unchanged. -/
theorem realizes_lift_left (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) :
    ∀ (m : List (KPiece ℝ (K₁ × K₂))) (x y : V₁ × V₂),
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m x y →
      ∀ x₁' : V₁, D₁.Φ x₁' → π₁ x₁' = π₁ x.1 →
        ∃ y₁' : V₁, Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) m (x₁', x.2) (y₁', y.2) ∧
          π₁ y₁' = π₁ y.1
  | [], x, y, h, x₁', hx', hπ => by
      obtain ⟨rfl, hx⟩ := h
      exact ⟨x₁', ⟨rfl, hx', hx.2.1, by rw [hπ]; exact hx.2.2⟩, hπ⟩
  | KPiece.seg a b q :: m, x, y, h, x₁', hx', hπ => by
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      have hπa : π₁ x₁' = π₁ (p a).1 := by rw [hπ, hpa]
      obtain ⟨p₁, hp₁, e₁, g₁⟩ := hs₁ hab hp.1 x₁' hx' hπa
      obtain ⟨y₁', hR', hy'⟩ := realizes_lift_left hs₁ he₁ m (p b) y hR (p₁ b)
        (D₁.formed hp₁ b hab (le_refl b)) (g₁ b hab (le_refl b))
      refine ⟨y₁', ⟨fun t => (p₁ t, (p t).2), hab, ⟨hp₁, hp.2.1, fun t h1 h2 => ?_⟩,
        Prod.ext e₁ (by show (p a).2 = x.2; rw [hpa]), fun t h1 h2 => ?_, hR'⟩, hy'⟩
      · have e1 : π₁ (p₁ t) = π₁ (p t).1 := g₁ t h1 h2
        show C (π₁ (p₁ t)) (π₂ (p t).2)
        rw [e1]; exact hp.2.2 t h1 h2
      · have e1 : π₁ (p₁ t) = π₁ (p t).1 := g₁ t h1 h2
        show (π₁ (p₁ t), π₂ (p t).2) = q t
        rw [e1]; exact hag t h1 h2
  | KPiece.evt a k l :: m, x, y, h, x₁', hx', hπ => by
      obtain ⟨z, hE, hk, hl, hR⟩ := h
      obtain ⟨hcase, hxΦ, hzΦ⟩ := hE
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨z₁, hE₁, hz₁⟩ := he₁ h1 hx' hπ
        obtain ⟨y₁', hR', hy'⟩ := realizes_lift_left hs₁ he₁ m z y hR z₁ (D₁.ev_valid hE₁).2 hz₁
        refine ⟨y₁', ⟨(z₁, x.2), ⟨Or.inl ⟨hE₁, rfl⟩, ⟨hx', hxΦ.2.1, by rw [hπ]; exact hxΦ.2.2⟩,
          ⟨(D₁.ev_valid hE₁).2, hxΦ.2.1, ?_⟩⟩, ?_, ?_, ?_⟩, hy'⟩
        · show C (π₁ z₁) (π₂ x.2)
          rw [hz₁, ← h2]; exact hzΦ.2.2
        · show (π₁ x₁', π₂ x.2) = k
          rw [hπ]; exact hk
        · show (π₁ z₁, π₂ x.2) = l
          rw [hz₁, ← h2]; exact hl
        · rw [← h2]; exact hR'
      · obtain ⟨y₁', hR', hy'⟩ := realizes_lift_left hs₁ he₁ m z y hR x₁'
          hx' (by rw [hπ, h2])
        refine ⟨y₁', ⟨(x₁', z.2), ⟨Or.inr ⟨h1, rfl⟩, ⟨hx', hxΦ.2.1, by rw [hπ]; exact hxΦ.2.2⟩,
          ⟨hx', hzΦ.2.1, ?_⟩⟩, ?_, ?_, hR'⟩, hy'⟩
        · show C (π₁ x₁') (π₂ z.2)
          rw [hπ, ← h2]; exact hzΦ.2.2
        · show (π₁ x₁', π₂ x.2) = k
          rw [hπ]; exact hk
        · show (π₁ x₁', π₂ z.2) = l
          rw [hπ, ← h2]; exact hl

/-! ## Hiding after joining, and why independent hiding is not joint compatibility -/

/-- **The first component's boundary runs inside the joint** (the second component hidden AFTER joining: its
compatible behavior is an existential witness of the joint run). -/
def HRun (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop)
    (a c : ℝ) (k l : K₁) : Prop :=
  ∃ x y : V₁ × V₂, π₁ x.1 = k ∧ π₁ y.1 = l ∧ Run (pairDyn D₁ D₂ π₁ π₂ C) a c x y

/-- Hiding after joining is sound for the first component's boundary runs. -/
theorem hrun_sound {a c : ℝ} {k l : K₁} (h : HRun D₁ D₂ π₁ π₂ C a c k l) : BRun D₁ π₁ a c k l := by
  obtain ⟨x, y, hx, hy, r⟩ := h
  exact ⟨x.1, y.1, hx, hy, (pair_run_proj r).1⟩

end Pair

/-! ### The adverse case -/

/-- A component whose increments follow a fixed profile `g` (any start value; no events). -/
def trackDyn (g : ℝ → ℝ) : Dyn ℝ ℝ where
  L := { Adm := fun a b p => ∀ s t, a ≤ s → s ≤ t → t ≤ b → p t - p s = g t - g s
         ext := by
           intro a b p q h hp s t hs hst ht
           rw [← h s hs (le_trans hst ht), ← h t (le_trans hs hst) ht]
           exact hp s t hs hst ht
         glue := by
           intro a b c p hab hbc h₁ h₂ s t hs hst ht
           by_cases htb : t ≤ b
           · exact h₁ s t hs hst htb
           · by_cases hbs : b ≤ s
             · exact h₂ s t hbs hst ht
             · have x₁ := h₁ s b hs (le_of_not_ge hbs) (le_refl b)
               have x₂ := h₂ b t (le_refl b) (le_of_not_ge htb) ht
               linarith
         mono := by
           intro a b a' b' p h1 h2 h3 hp s t hs hst ht
           exact hp s t (le_trans h1 hs) hst (le_trans ht h3) }
  Φ := fun _ => True
  E := fun _ _ => False
  formed := fun _ _ _ _ => trivial
  unit := fun a x _ s t hs hst ht => by
    have e1 : s = a := le_antisymm (le_trans hst ht) hs
    have e2 : t = a := le_antisymm ht (le_trans hs hst)
    subst e1; subst e2; simp
  ev_valid := fun h => h.elim

theorem trackDyn_run {g : ℝ → ℝ} {a c : ℝ} {x y : ℝ} (r : Run (trackDyn g) a c x y) :
    y - x = g c - g a := by
  induction r with
  | @seg a b p hab hp => exact hp a b (le_refl a) hab (le_refl b)
  | ev h => exact h.elim
  | seq _ _ ih₁ ih₂ => linarith

/-- **Independent hiding is not joint compatibility.**  Two components whose values follow `t` and `t²` both run from
`0` to `1` over `[0, 1]`, and their boundaries are compatible (equal) at both ends — a cut-only or independently
hidden interface accepts the pair.  Yet NO joint run with compatibility `=` exists from `(0, 0)` at time `0` to time
`1`: at the cut `t = 1/2` the components are at `1/2` and `1/4`. -/
theorem hidden_independent_not_joint :
    Run (trackDyn id) 0 1 0 1 ∧ Run (trackDyn (fun t => t ^ 2)) 0 1 0 1 ∧ (0 : ℝ) = 0 ∧ (1 : ℝ) = 1 ∧
      ¬ ∃ y : ℝ × ℝ, Run (pairDyn (trackDyn id) (trackDyn (fun t => t ^ 2)) id id (fun a b => a = b))
        0 1 (0, 0) y := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · have := Run.seg (D := trackDyn id) (p := id) (by norm_num : (0 : ℝ) ≤ 1)
      (fun s t _ _ _ => rfl)
    simpa using this
  · have := Run.seg (D := trackDyn (fun t => t ^ 2)) (p := fun t => t ^ 2) (by norm_num : (0 : ℝ) ≤ 1)
      (fun s t _ _ _ => rfl)
    simpa using this
  · rintro ⟨y, r⟩
    obtain ⟨w, hw, r₁, -⟩ := r.cut_witness (t := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨h1, h2⟩ := pair_run_proj r₁
    have e1 := trackDyn_run h1
    have e2 := trackDyn_run h2
    have hC : w.1 = w.2 := hw.2.2
    simp only [id] at e1 e2
    rw [hC] at e1
    norm_num at e1 e2
    linarith

end

end ASIMath.TimedInput
