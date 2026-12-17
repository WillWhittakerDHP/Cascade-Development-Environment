import Mathlib

/-!
# Certificates for order-d joint records

Standalone model (no Cascade imports), generalizing `PoolingChoices` of
workspace `pooling-choices-8fb31b` from Boolean cases to `Case I V := I → V`.

* `invariant_certain_iff`: a claim's certainty is invariant under agreement of
  order-d joint records, among subfamilies of a background `B`, exactly when every
  background case where the claim fails is refuted, against all background cases
  where it holds, by a pattern on at most `d` bays.
* `invariant_possible_iff`: the dual for possibility.
* `wins_iff`: plan-winning (adaptive reads) is preserved at order `k + 1`, as a corollary.
* `sUnion_pooling_iff`, `iUnion_pooling_iff`: unrestricted pooling boundary for set predicates.
* `menu_wins_iff`, `Mark.*`: observation menus with supports, and the four-bay mark example.
-/

namespace PoolingCertificates

universe u v w z

section Records

variable {I : Type u} {V : Type v}

abbrev Case (I : Type u) (V : Type v) := I → V
abbrev Family (I : Type u) (V : Type v) := Case I V → Prop

def Covers (d : ℕ) (F G : Family I V) : Prop :=
  ∀ x, F x → ∀ s : Finset I, s.card ≤ d →
    ∃ y, G y ∧ ∀ i ∈ s, x i = y i

def Same (d : ℕ) (F G : Family I V) : Prop :=
  Covers d F G ∧ Covers d G F

def Certain (F : Family I V) (C : Case I V → Prop) : Prop := ∀ x, F x → C x

def Possible (F : Family I V) (C : Case I V → Prop) : Prop := ∃ x, F x ∧ C x

/-- Every background case where `C` fails is separated from every background case
where `C` holds by its own pattern on at most `d` bays. -/
def LocallyRefutable (d : ℕ) (B : Family I V) (C : Case I V → Prop) : Prop :=
  ∀ x, B x → ¬ C x → ∃ s : Finset I, s.card ≤ d ∧
    ∀ y, B y → C y → ¬ (∀ i ∈ s, x i = y i)

/-- Dual: every background case where `C` holds is separated from every background
case where `C` fails by its own pattern on at most `d` bays. -/
def LocallyConfirmable (d : ℕ) (B : Family I V) (C : Case I V → Prop) : Prop :=
  ∀ x, B x → C x → ∃ s : Finset I, s.card ≤ d ∧
    ∀ y, B y → ¬ C y → ¬ (∀ i ∈ s, x i = y i)

/-- A property of families is invariant under agreement of order-`d` records
among subfamilies of `B` (the empty family included). -/
def Invariant (d : ℕ) (B : Family I V) (Q : Family I V → Prop) : Prop :=
  ∀ F G : Family I V, F ≤ B → G ≤ B → Same d F G → (Q F ↔ Q G)

theorem certain_of_covers {d : ℕ} {B F G : Family I V} {C : Case I V → Prop}
    (h : LocallyRefutable d B C) (hF : F ≤ B) (hG : G ≤ B)
    (hc : Covers d G F) (cert : Certain F C) : Certain G C := by
  intro x hx
  by_contra hn
  obtain ⟨s, hs, ref⟩ := h x (hG x hx) hn
  obtain ⟨y, hy, ha⟩ := hc x hx s hs
  exact ref y (hF y hy) (cert y hy) ha

/-- **Certificate criterion.** -/
theorem invariant_certain_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    Invariant d B (fun F => Certain F C) ↔ LocallyRefutable d B C := by
  constructor
  · intro hinv x hBx hCx
    by_contra hno
    push Not at hno
    have hsame : Same d (fun z => B z ∧ C z) (fun z => (B z ∧ C z) ∨ z = x) := by
      refine ⟨fun z hz s _ => ⟨z, Or.inl hz, fun _ _ => rfl⟩, ?_⟩
      intro z hz s hs
      rcases hz with hz | hz
      · exact ⟨z, hz, fun _ _ => rfl⟩
      · rw [hz]
        obtain ⟨y, hBy, hCy, ha⟩ := hno s hs
        exact ⟨y, ⟨hBy, hCy⟩, ha⟩
    have hG : (fun z => (B z ∧ C z) ∨ z = x) ≤ B := by
      intro z hz
      rcases hz with hz | hz
      · exact hz.1
      · rw [hz]; exact hBx
    have key := (hinv _ _ (fun z hz => hz.1) hG hsame).mp (fun z hz => hz.2)
    exact hCx (key x (Or.inr rfl))
  · intro h F G hF hG hs
    exact ⟨certain_of_covers h hF hG hs.2, certain_of_covers h hG hF hs.1⟩

/-- The criterion in the explicit form of the commission. -/
theorem certificate_criterion (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    (∀ F G : Family I V, F ≤ B → G ≤ B → Same d F G → (Certain F C ↔ Certain G C)) ↔
    (∀ x, B x → ¬ C x → ∃ s : Finset I, s.card ≤ d ∧
      ∀ y, B y → C y → ¬ (∀ i ∈ s, x i = y i)) :=
  invariant_certain_iff d B C

theorem possible_iff_not_certain (F : Family I V) (C : Case I V → Prop) :
    Possible F C ↔ ¬ Certain F (fun x => ¬ C x) := by
  simp [Possible, Certain]

theorem locallyConfirmable_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    LocallyConfirmable d B C ↔ LocallyRefutable d B (fun x => ¬ C x) := by
  simp only [LocallyConfirmable, LocallyRefutable, not_not]

/-- **Dual criterion, for possibility.** -/
theorem invariant_possible_iff (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    Invariant d B (fun F => Possible F C) ↔ LocallyConfirmable d B C := by
  rw [locallyConfirmable_iff, ← invariant_certain_iff]
  unfold Invariant
  simp only [possible_iff_not_certain, not_iff_not]

end Records

/-! ## Plans and the corollary `wins_iff` -/

section Plans

variable {I : Type u} {V : Type v}

inductive Plan (I : Type u) (V : Type v) : ℕ → Type (max u v)
  | name {k : ℕ} (i : I) : Plan I V k
  | read {k : ℕ} (i : I) (next : V → Plan I V k) : Plan I V (k + 1)

def run {k : ℕ} (p : Plan I V k) (x : Case I V) : I :=
  match p with
  | .name i => i
  | .read i next => run (next (x i)) x

/-- The read bays along the path, plus the named bay, fix the named bay. -/
theorem path_certificate {k : ℕ} (p : Plan I V k) (x : Case I V) :
    ∃ s : Finset I, s.card ≤ k + 1 ∧ run p x ∈ s ∧
      ∀ y : Case I V, (∀ i ∈ s, x i = y i) → run p y = run p x := by
  classical
  induction p with
  | name i =>
    exact ⟨{i}, by simp, by simp [run], fun y _ => rfl⟩
  | @read k i next ih =>
    obtain ⟨s, hs, hmem, cert⟩ := ih (x i)
    refine ⟨insert i s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),
      Finset.mem_insert_of_mem hmem, ?_⟩
    intro y agree
    have he := agree i (Finset.mem_insert_self i s)
    simp only [run, ← he]
    exact cert y (fun j hj => agree j (Finset.mem_insert_of_mem hj))

/-- The claim "the plan names a bay whose value is good". -/
def Succeeds {k : ℕ} (good : V → Prop) (p : Plan I V k) : Case I V → Prop :=
  fun x => good (x (run p x))

theorem succeeds_locallyRefutable {k : ℕ} (good : V → Prop) (p : Plan I V k)
    (B : Family I V) : LocallyRefutable (k + 1) B (Succeeds good p) := by
  intro x _ hx
  obtain ⟨s, hs, hmem, cert⟩ := path_certificate p x
  refine ⟨s, hs, fun y _ hy ha => hx ?_⟩
  simp only [Succeeds, cert y ha, ← ha _ hmem] at hy ⊢
  exact hy

theorem succeeds_locallyConfirmable {k : ℕ} (good : V → Prop) (p : Plan I V k)
    (B : Family I V) : LocallyConfirmable (k + 1) B (Succeeds good p) := by
  rw [locallyConfirmable_iff]
  have := succeeds_locallyRefutable (fun v => ¬ good v) p B
  exact this

/-- Boolean winning, as in `PoolingChoices`. -/
def Wins {k : ℕ} (p : Plan I Bool k) (F : Family I Bool) : Prop :=
  Certain F (Succeeds (· = true) p)

/-- `wins_iff`, restricted to subfamilies of an arbitrary background. -/
theorem wins_iff_of_le {k : ℕ} {B F G : Family I Bool} (hF : F ≤ B) (hG : G ≤ B)
    (h : Same (k + 1) F G) (p : Plan I Bool k) : Wins p F ↔ Wins p G :=
  (invariant_certain_iff (k + 1) B _).mpr (succeeds_locallyRefutable _ p B) F G hF hG h

/-- `wins_iff` of `PoolingChoices`, re-derived from the certificate criterion
(background: all cases). -/
theorem wins_iff {k : ℕ} {F G : Family I Bool} (h : Same (k + 1) F G)
    (p : Plan I Bool k) : Wins p F ↔ Wins p G :=
  wins_iff_of_le (B := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) h p

end Plans

/-! ## Unrestricted pooling boundary, set version -/

section Pooling

variable {α : Type u}

/-- Pooling over families of nonempty sets, indexed by a set of sets
(no universe issue). -/
theorem sUnion_pooling_iff (Φ : Set α → Prop) :
    (∀ S : Set (Set α), S.Nonempty → (∀ J ∈ S, J.Nonempty) →
        (Φ (⋃₀ S) ↔ ∀ J ∈ S, Φ J)) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∀ e ∈ J, Φ {e})) := by
  constructor
  · intro h J hJ
    have hS : (Set.range fun e : J => ({(e : α)} : Set α)).Nonempty := by
      obtain ⟨e, he⟩ := hJ
      exact ⟨{e}, ⟨⟨e, he⟩, rfl⟩⟩
    have hu : ⋃₀ (Set.range fun e : J => ({(e : α)} : Set α)) = J := by
      ext a; simp
    have := h _ hS (by rintro _ ⟨e, rfl⟩; exact Set.singleton_nonempty _)
    rw [hu] at this
    rw [this]
    simp
  · intro h S hS hne
    obtain ⟨J0, hJ0⟩ := hS
    obtain ⟨a, ha⟩ := hne J0 hJ0
    rw [h _ ⟨a, Set.mem_sUnion.mpr ⟨J0, hJ0, ha⟩⟩]
    constructor
    · intro hall J hJ
      rw [h J (hne J hJ)]
      exact fun e he => hall e (Set.mem_sUnion.mpr ⟨J, hJ, he⟩)
    · intro hall e he
      obtain ⟨J, hJ, heJ⟩ := Set.mem_sUnion.mp he
      exact (h J (hne J hJ)).mp (hall J hJ) e heJ

/-- Indexed version: the index type lives in the universe of `α`. -/
theorem iUnion_pooling_iff (Φ : Set α → Prop) :
    (∀ (ι : Type u) (J : ι → Set α), Nonempty ι → (∀ r, (J r).Nonempty) →
        (Φ (⋃ r, J r) ↔ ∀ r, Φ (J r))) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∀ e ∈ J, Φ {e})) := by
  constructor
  · intro h J hJ
    obtain ⟨e0, he0⟩ := hJ
    have := h J (fun e => ({(e : α)} : Set α)) ⟨⟨e0, he0⟩⟩ (fun _ => Set.singleton_nonempty _)
    have hu : (⋃ e : J, ({(e : α)} : Set α)) = J := by ext a; simp
    rw [hu] at this
    rw [this]
    simp
  · intro h ι J hι hne
    obtain ⟨r0⟩ := hι
    obtain ⟨a, ha⟩ := hne r0
    rw [h _ ⟨a, Set.mem_iUnion.mpr ⟨r0, ha⟩⟩]
    constructor
    · intro hall r
      rw [h (J r) (hne r)]
      exact fun e he => hall e (Set.mem_iUnion.mpr ⟨r, he⟩)
    · intro hall e he
      obtain ⟨r, her⟩ := Set.mem_iUnion.mp he
      exact (h (J r) (hne r)).mp (hall r) e her

/-- The pointwise form is "inclusion in a fixed set" on nonempty sets. -/
theorem pointwise_iff_subset (Φ : Set α → Prop) :
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∀ e ∈ J, Φ {e})) ↔
    (∃ P : Set α, ∀ J : Set α, J.Nonempty → (Φ J ↔ J ⊆ P)) := by
  constructor
  · intro h
    exact ⟨{e | Φ {e}}, fun J hJ => (h J hJ).trans Iff.rfl⟩
  · rintro ⟨P, hP⟩ J hJ
    rw [hP J hJ]
    have hs : ∀ e, Φ {e} ↔ e ∈ P := fun e => by
      rw [hP {e} (Set.singleton_nonempty e)]; simp
    simp only [hs]
    rfl

/-- Existential pooling. -/
theorem sUnion_pooling_exists_iff (Φ : Set α → Prop) :
    (∀ S : Set (Set α), S.Nonempty → (∀ J ∈ S, J.Nonempty) →
        (Φ (⋃₀ S) ↔ ∃ J ∈ S, Φ J)) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∃ e ∈ J, Φ {e})) := by
  have key := sUnion_pooling_iff (fun J => ¬ Φ J)
  constructor
  · intro h J hJ
    have := key.mp (fun S hS hne => by
      rw [h S hS hne]; simp) J hJ
    rw [← not_iff_not, this]; simp
  · intro h S hS hne
    have := key.mpr (fun J hJ => by rw [h J hJ]; simp) S hS hne
    rw [← not_iff_not, this]; simp

theorem iUnion_pooling_exists_iff (Φ : Set α → Prop) :
    (∀ (ι : Type u) (J : ι → Set α), Nonempty ι → (∀ r, (J r).Nonempty) →
        (Φ (⋃ r, J r) ↔ ∃ r, Φ (J r))) ↔
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∃ e ∈ J, Φ {e})) := by
  have key := iUnion_pooling_iff (fun J => ¬ Φ J)
  constructor
  · intro h J hJ
    have := key.mp (fun ι K hι hne => by
      rw [h ι K hι hne]; simp) J hJ
    rw [← not_iff_not, this]; simp
  · intro h ι K hι hne
    have := key.mpr (fun J hJ => by rw [h J hJ]; simp) ι K hι hne
    rw [← not_iff_not, this]; simp

theorem pointwise_exists_iff_meets (Φ : Set α → Prop) :
    (∀ J : Set α, J.Nonempty → (Φ J ↔ ∃ e ∈ J, Φ {e})) ↔
    (∃ P : Set α, ∀ J : Set α, J.Nonempty → (Φ J ↔ (J ∩ P).Nonempty)) := by
  constructor
  · intro h
    refine ⟨{e | Φ {e}}, fun J hJ => (h J hJ).trans ?_⟩
    rfl
  · rintro ⟨P, hP⟩ J hJ
    rw [hP J hJ]
    have hs : ∀ e, Φ {e} ↔ e ∈ P := fun e => by
      rw [hP {e} (Set.singleton_nonempty e)]; simp
    simp only [hs]
    rfl

end Pooling

/-! ## Observation menus with supports -/

section Menu

variable {I : Type u} {V : Type v} {O : Type w} {W : Type z}

inductive MPlan (I : Type u) (O : Type w) (W : Type z) : ℕ → Type (max u w z)
  | name {k : ℕ} (i : I) : MPlan I O W k
  | ask {k : ℕ} (o : O) (next : W → MPlan I O W k) : MPlan I O W (k + 1)

def mrun {k : ℕ} (ev : O → Case I V → W) (p : MPlan I O W k) (x : Case I V) : I :=
  match p with
  | .name i => i
  | .ask o next => mrun ev (next (ev o x)) x

/-- `f` depends only on the bays in `s`, among background cases. -/
def Supported {β : Sort*} (B : Family I V) (f : Case I V → β) (s : Finset I) : Prop :=
  ∀ x y, B x → B y → (∀ i ∈ s, x i = y i) → f x = f y

/-- Union of supports along the path plus the named bay. -/
theorem menu_path_certificate {B : Family I V} {ev : O → Case I V → W}
    {supp : O → Finset I} {m : ℕ} (hsupp : ∀ o, Supported B (ev o) (supp o))
    (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} (p : MPlan I O W k) (x : Case I V)
    (hx : B x) :
    ∃ s : Finset I, s.card ≤ k * m + 1 ∧ mrun ev p x ∈ s ∧
      ∀ y, B y → (∀ i ∈ s, x i = y i) → mrun ev p y = mrun ev p x := by
  classical
  induction p with
  | name i => exact ⟨{i}, by simp, by simp [mrun], fun _ _ _ => rfl⟩
  | @ask k o next ih =>
    obtain ⟨s, hs, hmem, cert⟩ := ih (ev o x)
    refine ⟨supp o ∪ s, ?_, Finset.mem_union_right _ hmem, ?_⟩
    · calc (supp o ∪ s).card ≤ (supp o).card + s.card := Finset.card_union_le _ _
        _ ≤ m + (k * m + 1) := Nat.add_le_add (hcard o) hs
        _ = (k + 1) * m + 1 := by ring
    · intro y hy agree
      have he : ev o x = ev o y :=
        hsupp o x y hx hy (fun i hi => agree i (Finset.mem_union_left _ hi))
      simp only [mrun, ← he]
      exact cert y hy (fun j hj => agree j (Finset.mem_union_right _ hj))

def MWins {k : ℕ} (ev : O → Case I Bool → W) (p : MPlan I O W k) (F : Family I Bool) : Prop :=
  Certain F (fun x => x (mrun ev p x) = true)

theorem menu_locallyRefutable {B : Family I Bool} {ev : O → Case I Bool → W}
    {supp : O → Finset I} {m : ℕ} (hsupp : ∀ o, Supported B (ev o) (supp o))
    (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} (p : MPlan I O W k) :
    LocallyRefutable (k * m + 1) B (fun x => x (mrun ev p x) = true) := by
  intro x hx hn
  obtain ⟨s, hs, hmem, cert⟩ := menu_path_certificate hsupp hcard p x hx
  refine ⟨s, hs, fun y hy hwin ha => hn ?_⟩
  simp only at hwin ⊢
  rw [cert y hy ha, ← ha _ hmem] at hwin
  exact hwin

/-- Winning over a menu is preserved by agreement of order-`(k m + 1)` records
among subfamilies of the background relative to which supports are computed. -/
theorem menu_wins_iff {B F G : Family I Bool} {ev : O → Case I Bool → W}
    {supp : O → Finset I} {m : ℕ} (hsupp : ∀ o, Supported B (ev o) (supp o))
    (hcard : ∀ o, (supp o).card ≤ m) {k : ℕ} (hF : F ≤ B) (hG : G ≤ B)
    (h : Same (k * m + 1) F G) (p : MPlan I O W k) : MWins ev p F ↔ MWins ev p G :=
  (invariant_certain_iff _ B _).mpr (menu_locallyRefutable hsupp hcard p) F G hF hG h

end Menu

/-! ## The mark menu: four bays, exactly one survivor -/

namespace Mark

/-- `none` is the mark (survivor among bays 0, 1); `some i` reads bay `i`. -/
abbrev Obs := Option (Fin 4)

def ev : Obs → Case (Fin 4) Bool → Bool
  | none, x => x 0 || x 1
  | some i, x => x i

def ExactlyOne : Family (Fin 4) Bool := fun x => ∃! i, x i = true

/-- The case whose only survivor is `j`. -/
def e (j : Fin 4) : Case (Fin 4) Bool := fun i => decide (i = j)

theorem exactlyOne_eq {x : Case (Fin 4) Bool} (hx : ExactlyOne x) : ∃ j, x = e j := by
  obtain ⟨j, hj, hu⟩ := hx
  refine ⟨j, funext fun i => ?_⟩
  by_cases h : i = j
  · subst h; simp [e, hj]
  · simp only [e, h, decide_false]
    cases hxi : x i
    · rfl
    · exact absurd (hu i hxi) h

theorem exactlyOne_e (j : Fin 4) : ExactlyOne (e j) := ⟨j, by simp [e], fun i h => by simpa [e] using h⟩

/-- Ask the mark; then read bay 0 or bay 2; name accordingly. -/
def plan : MPlan (Fin 4) Obs Bool 2 :=
  .ask none fun b =>
    if b then .ask (some 0) fun c => if c then .name 0 else .name 1
    else .ask (some 2) fun c => if c then .name 2 else .name 3

/-- An adaptive two-observation plan names the survivor (proof: case split on the
survivor, each case closed by `decide`). -/
theorem plan_wins : MWins ev plan ExactlyOne := by
  unfold MWins Certain
  intro x hx
  obtain ⟨j, rfl⟩ := exactlyOne_eq hx
  fin_cases j <;> decide

/-- Computed by `decide` over the 25 observation pairs and 16 survivor pairs. -/
theorem pair_confuses : ∀ o₁ o₂ : Obs, ∃ j j' : Fin 4, j ≠ j' ∧
    ev o₁ (e j) = ev o₁ (e j') ∧ ev o₂ (e j) = ev o₂ (e j') := by
  decide

/-- No pair of observations fixed in advance, with any naming rule on their two
replies, names the survivor in every exactly-one case. -/
theorem no_fixed_pair :
    ¬ ∃ (o₁ o₂ : Obs) (f : Bool → Bool → Fin 4),
      ∀ x, ExactlyOne x → x (f (ev o₁ x) (ev o₂ x)) = true := by
  rintro ⟨o₁, o₂, f, hf⟩
  obtain ⟨j, j', hne, h1, h2⟩ := pair_confuses o₁ o₂
  have a := hf (e j) (exactlyOne_e j)
  have b := hf (e j') (exactlyOne_e j')
  rw [← h1, ← h2] at b
  simp only [e, decide_eq_true_eq] at a b
  exact hne (a.symm.trans b)

/-- Supports of the menu (relative to all cases): the mark depends on bays 0, 1. -/
def supp : Obs → Finset (Fin 4)
  | none => {0, 1}
  | some i => {i}

theorem supp_supported (o : Obs) : Supported (fun _ => True) (ev o) (supp o) := by
  intro x y _ _ h
  cases o with
  | none => simp [ev, h 0 (by simp [supp]), h 1 (by simp [supp])]
  | some i => exact h i (by simp [supp])

theorem supp_card (o : Obs) : (supp o).card ≤ 2 := by
  cases o with
  | none => decide
  | some i => simp [supp]

end Mark

end PoolingCertificates
