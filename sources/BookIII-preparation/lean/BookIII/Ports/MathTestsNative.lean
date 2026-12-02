import BookIII.Time.CutBridge
import BookI.Families
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# MathTests_native — native Book III ports of the Gen9 MathTest Lean (rows M02d, M05, M07d)

STATUS: no `sorry`, no new axiom.  Checked in the Book III project (second assembly + Mathlib + `BookIII.*`):
`cd current/lean && lake env lean MathTests_native.lean`.

This file is a NATIVE PORT, not a replay and not a repair.  The historical files
(`MathTest02.lean` 52470332…, `MathTest05.lean` a9c5b70d…, `SecondDraftFull.lean` 156a6f37…,
`MathTest07.lean` 9075fbad…) elaborate UNCHANGED against the pinned monolith `Cascade.lean` 2b7e2310…
(see `findings/mathtest_build_log.txt`); nothing here replaces that result.  What is new here:

* §1  determination on a family in the second assembly's vocabulary (`Cascade.Sufficiency.SuffOn`), and the
      seven MathTest02 correspondences restated there.  They ASSUME the key / the conflating pair, exactly as
      the source does.
* §2  the same W3 shape with the factorization DERIVED: on levels monotone between the cuts the cut record
      determines "reached θ" (from `Cascade.Time.suffOn_cuts`), while the outer-endpoint record, a coarsening
      of the cut record, does not — on an explicit two-member family.  No key is a hypothesis.
* §2b the X1 shape with the key DERIVED: side-tagged readout suffices by an explicit proved key; the
      side-forgotten readout conflates damage exactly on the band `V < x ≤ 2V`.
* §3  MathTest05's grain transport (the lemmas MathTest06 consumes: `entailed_of_imp`, `entailed_coarse`) and
      its two non-transport witnesses, on `Cascade.Answer.Field`.
* §4  SecondDraftFull's `ForcedWalk` / MathTest07's `forced_of_forcedWalk_observed`, and the point-versus-region
      registration pair (`point_registration_forces`, `region_registration_mixed`), Mathlib only.
* §5  MathTest07's `settled_of_factor` without excluded middle and with the answer named.
-/

set_option autoImplicit false

namespace Cascade.MathTests

open Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## 1. Determination on a family; MathTest02 as stated (key and witnesses ASSUMED) -/

section Determination
variable {M V W A : Type}

/-- The record `α` determines the question `q` on the family `Γ`: equal records give equal answers.
(The monolith's `Cascade.Determination.Determines ι ρ q` with `Γ = Set.range ι`.) -/
def DeterminesOn (Γ : Set M) (α : M → V) (q : M → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, α m = α m' → q m = q m'

/-- An answer key on the family gives determination (`determines_of_factors`, family form). -/
theorem determinesOn_of_suffOn {Γ : Set M} {α : M → V} {q : M → A} {q' : V → A}
    (h : SuffOn Γ q α q') : DeterminesOn Γ α q :=
  fun m hm m' hm' e => (h m hm).trans ((congrArg q' e).trans (h m' hm').symm)

/-- A conflated pair refutes determination (`not_determines_of_conflates`). -/
theorem not_determinesOn_of_pair {Γ : Set M} {α : M → V} {q : M → A} {m m' : M}
    (hm : m ∈ Γ) (hm' : m' ∈ Γ) (e : α m = α m') (hne : q m ≠ q m') : ¬ DeterminesOn Γ α q :=
  fun h => hne (h m hm m' hm' e)

/-- An injective record determines every question (`determines_of_record_injective`). -/
theorem determinesOn_of_injOn {Γ : Set M} {α : M → V} (q : M → A) (h : Set.InjOn α Γ) :
    DeterminesOn Γ α q :=
  fun _ hm _ hm' e => congrArg q (h hm hm' e)

/-- Determination by a coarser record ascends to the finer one (`determines_of_coarser`). -/
theorem determinesOn_of_coarser {Γ : Set M} {α : M → V} {q : M → A} (σ : V → W)
    (h : DeterminesOn Γ (fun m => σ (α m)) q) : DeterminesOn Γ α q :=
  fun m hm m' hm' e => h m hm m' hm' (congrArg σ e)

/-- MathTest02 `w3_outer_not_determines`: the pair `A`, `C` is a HYPOTHESIS. -/
theorem w3_outer_not_determines {S B : Type} (outer : S → B) (reach : S → Bool) (A C : S)
    (hrec : outer A = outer C) (hA : reach A = true) (hC : reach C = false) :
    ¬ DeterminesOn (Set.univ : Set S) outer reach :=
  not_determinesOn_of_pair trivial trivial hrec (by rw [hA, hC]; exact Bool.noConfusion)

/-- MathTest02 `w3_cuts_determine`: the key `hkey` is a HYPOTHESIS (the factorization is assumed). -/
theorem w3_cuts_determine {S C : Type} (cuts : S → C) (reach : S → Bool) (g : C → Bool)
    (hkey : ∀ s, reach s = g (cuts s)) : DeterminesOn (Set.univ : Set S) cuts reach :=
  determinesOn_of_suffOn (q' := g) fun s _ => hkey s

/-- MathTest02 `w3_cuts_injective_determine`: injectivity of the record is a HYPOTHESIS. -/
theorem w3_cuts_injective_determine {S C : Type} (Γ : Set S) (cuts : S → C) (q : S → A)
    (hinj : Set.InjOn cuts Γ) : DeterminesOn Γ cuts q :=
  determinesOn_of_injOn q hinj

/-- MathTest02 `w3_capped_cuts_not_determine_time`. -/
theorem w3_capped_cuts_not_determine_time {S C T : Type} (cuts : S → C) (first : S → T) (P Q : S)
    (hrec : cuts P = cuts Q) (hne : first P ≠ first Q) : ¬ DeterminesOn (Set.univ : Set S) cuts first :=
  not_determinesOn_of_pair trivial trivial hrec hne

/-- MathTest02 `w3_coarser_fails`: key and pair both HYPOTHESES. -/
theorem w3_coarser_fails {S C B : Type} (cuts : S → C) (σ : C → B) (reach : S → Bool) (g : C → Bool)
    (hkey : ∀ s, reach s = g (cuts s)) (A Cc : S) (hrec : σ (cuts A) = σ (cuts Cc))
    (hA : reach A = true) (hC : reach Cc = false) :
    DeterminesOn (Set.univ : Set S) cuts reach ∧
      ¬ DeterminesOn (Set.univ : Set S) (fun s => σ (cuts s)) reach :=
  ⟨w3_cuts_determine cuts reach g hkey, w3_outer_not_determines _ reach A Cc hrec hA hC⟩

/-- MathTest02 `x1_forgotten_not_determines` (a readout is a history and the side of the injection). -/
theorem x1_forgotten_not_determines {H R : Type} (val : H × Bool → R) (dmg : H → Bool)
    (w₁ w₂ : H × Bool) (hval : val w₁ = val w₂) (h₁ : dmg w₁.1 = false) (h₂ : dmg w₂.1 = true) :
    ¬ DeterminesOn (Set.univ : Set (H × Bool)) val (fun w => dmg w.1) :=
  not_determinesOn_of_pair trivial trivial hval
    (by show dmg w₁.1 ≠ dmg w₂.1; rw [h₁, h₂]; exact Bool.noConfusion)

/-- MathTest02 `x1_tagged_determines`: the key is a HYPOTHESIS. -/
theorem x1_tagged_determines {H R : Type} (val : H × Bool → R) (dmg : H → Bool) (g : Bool × R → Bool)
    (hkey : ∀ w : H × Bool, dmg w.1 = g (w.2, val w)) :
    DeterminesOn (Set.univ : Set (H × Bool)) (fun w => (w.2, val w)) (fun w => dmg w.1) :=
  determinesOn_of_suffOn (q' := g) fun w _ => hkey w

end Determination

/-! ## 2. The W3 shape with the factorization DERIVED -/

section Derived
open Cascade.Time

/-- **Derived, not assumed.**  On any family of levels monotone between consecutive cuts, the cut record
determines "the level reached `θ` somewhere in the span".  The key `fun r => ∃ v ∈ r, θ ≤ v` is produced by
`Cascade.Time.suffOn_cuts`; it is not a hypothesis. -/
theorem cuts_determine_reach {T L : Type} [LinearOrder T] [LinearOrder L] (c : T) (l : List T) (θ : L)
    (Γ : Set (T → L)) (hΓ : ∀ ℓ ∈ Γ, MonoBetween ℓ (c :: l)) :
    DeterminesOn Γ (cutRecord c l) (reached c l θ) :=
  determinesOn_of_suffOn (suffOn_cuts c l θ Γ hΓ)

/-- A level that rises to `1` at the middle cut and returns. -/
def bump : ℕ → ℕ := fun t => if t = 1 then 1 else 0

/-- The level that stays at `0`. -/
def flat : ℕ → ℕ := fun _ => 0

/-- The outer-endpoint record, as a coarsening of the cut record. -/
def outerOf (r : List ℕ) : Option ℕ × Option ℕ := (r.head?, r.getLast?)

theorem bump_monoBetween : MonoBetween bump [0, 1, 2] := by
  refine ⟨by decide, Or.inl ?_, by decide, Or.inr ?_, trivial⟩
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    obtain ⟨-, ha2⟩ := ha
    obtain ⟨-, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> simp_all [bump]
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> simp_all [bump]

theorem flat_monoBetween : MonoBetween flat [0, 1, 2] :=
  ⟨by decide, Or.inl fun _ _ _ _ _ => le_rfl, by decide, Or.inl fun _ _ _ _ _ => le_rfl, trivial⟩

theorem bump_reached : reached 0 [1, 2] 1 bump :=
  (reach_iff_cut bump 0 [1, 2] bump_monoBetween 1).2 ⟨1, by simp, by simp [bump]⟩

theorem flat_not_reached : ¬ reached 0 [1, 2] 1 flat := by
  rintro ⟨t, -, -, h⟩
  exact Nat.not_succ_le_zero 0 h

/-- **A derived instance of the failed converse of `determines_of_coarser` (MathTest02's W3 pair).**
On the two-member family `{bump, flat}`, each monotone between the cuts `0, 1, 2`: the cut record determines
"reached 1" (derived from monotonicity), and the outer-endpoint record — a coarsening of the cut record —
does not: both members read `0` at both ends and they answer differently. -/
theorem w3_coarser_fails_derived :
    DeterminesOn ({bump, flat} : Set (ℕ → ℕ)) (cutRecord 0 [1, 2]) (reached 0 [1, 2] 1) ∧
      ¬ DeterminesOn ({bump, flat} : Set (ℕ → ℕ)) (fun ℓ => outerOf (cutRecord 0 [1, 2] ℓ))
          (reached 0 [1, 2] 1) := by
  refine ⟨cuts_determine_reach 0 [1, 2] 1 _ ?_, ?_⟩
  · rintro ℓ (rfl | rfl)
    · exact bump_monoBetween
    · exact flat_monoBetween
  · refine not_determinesOn_of_pair (m := bump) (m' := flat) (Or.inl rfl) (Or.inr rfl) ?_ ?_
    · simp [outerOf, cutRecord, bump, flat]
    · intro e
      exact flat_not_reached (e.mp bump_reached)

end Derived

/-! ## 2b. The X1 shape with the key DERIVED

A periodic leak history is abstracted to what the damage question reads of it: its steady peak `p` (the
stored value just after an injection of size `V`).  The instrument reads the stored value at an injection
instant: `p` just after, `p - V` just before.  The closed form `p = V / (1 - q)` of the peak is NOT derived
here (it is the fixed point of `x ↦ q x + V`, MathTest01/02); everything below holds for every real `p`. -/

section X1

/-- A readout: the steady peak of the history, and the side of the injection (`true` = just after). -/
abbrev Readout := ℝ × Bool

/-- The value the instrument returns. -/
noncomputable def readVal (V : ℝ) (w : Readout) : ℝ := if w.2 then w.1 else w.1 - V

/-- The fixed damage question: the steady peak exceeds `2 V`.  It reads the history only. -/
def damaging (V : ℝ) (w : Readout) : Prop := 2 * V < w.1

theorem readVal_post (V p : ℝ) : readVal V (p, true) = p := rfl
theorem readVal_pre (V p : ℝ) : readVal V (p, false) = p - V := rfl
theorem damaging_iff (V p : ℝ) (s : Bool) : damaging V (p, s) ↔ 2 * V < p := Iff.rfl

/-- **Derived key (MathTest02 X1-2).**  The side-tagged record answers the damage question by the explicit
key "after: `x > 2V`; before: `x > V`".  The key is proved correct, not assumed. -/
theorem x1_tagged_suff (V : ℝ) :
    SuffOn (Set.univ : Set Readout) (damaging V) (fun w => (w.2, readVal V w))
      (fun r => if r.1 then 2 * V < r.2 else V < r.2) := by
  rintro ⟨p, s⟩ -
  cases s
  · show (2 * V < p) = (V < p - V)
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · rfl

theorem x1_tagged_determines_derived (V : ℝ) :
    DeterminesOn (Set.univ : Set Readout) (fun w => (w.2, readVal V w)) (damaging V) :=
  determinesOn_of_suffOn (x1_tagged_suff V)

/-- **Derived conflation (MathTest02 X1-1).**  With the side forgotten, the readouts "peak `1.5 V`, read
after" and "peak `2.5 V`, read before" return the same value `1.5 V` and differ on damage. -/
theorem x1_forgotten_not_determines_derived (V : ℝ) (hV : 0 < V) :
    ¬ DeterminesOn (Set.univ : Set Readout) (readVal V) (damaging V) := by
  refine not_determinesOn_of_pair (m := (3 / 2 * V, true)) (m' := (5 / 2 * V, false)) trivial trivial ?_ ?_
  · rw [readVal_post, readVal_pre]; ring
  · intro e
    have h1 : ¬ damaging V (3 / 2 * V, true) := by rw [damaging_iff]; exact not_lt.2 (by linarith)
    have h2 : damaging V (5 / 2 * V, false) := by rw [damaging_iff]; linarith
    exact h1 (e.mpr h2)

/-- **The open band (the independent review's fibre analysis of X1-1).**  A returned value `x` is shared by
a damaging and a non-damaging readout exactly when `V < x ≤ 2V`. -/
theorem x1_open_band (V : ℝ) (hV : 0 < V) (x : ℝ) :
    (∃ w₁ w₂ : Readout, readVal V w₁ = x ∧ readVal V w₂ = x ∧ damaging V w₁ ∧ ¬ damaging V w₂) ↔
      (V < x ∧ x ≤ 2 * V) := by
  constructor
  · rintro ⟨⟨p₁, s₁⟩, ⟨p₂, s₂⟩, e₁, e₂, d₁, d₂⟩
    rw [damaging_iff] at d₁ d₂
    have d₂' := not_lt.1 d₂
    cases s₁ <;> cases s₂ <;>
      simp only [readVal_post, readVal_pre] at e₁ e₂ <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(x + V, false), (x, true), ?_, readVal_post V x, ?_, ?_⟩
    · rw [readVal_pre]; ring
    · rw [damaging_iff]; linarith
    · rw [damaging_iff]; exact not_lt.2 h2

end X1

/-! ## 3. MathTest05: grain transport of sameness, on answer fields -/

section Grain
variable {W X Y : Type}

/-- The sameness question: in alternative `w` the two records have one subject (MathTest05 `Same`). -/
def Same (s₁ s₂ : W → X) : W → Prop := fun w => s₁ w = s₂ w

/-- MathTest05 `entailed_of_imp`: a "yes" moves along an implication between questions on a fixed family. -/
theorem determined_true_of_imp {Γ : Set W} {φ ψ : W → Prop} (hle : ∀ w ∈ Γ, φ w → ψ w)
    (h : Field.Determined Γ φ True) : Field.Determined Γ ψ True :=
  ⟨h.1, fun w hw => eq_true (hle w hw (of_eq_true (h.2 w hw)))⟩

/-- MathTest05 `excluded_of_imp`: a "no" moves backwards along it. -/
theorem determined_false_of_imp {Γ : Set W} {φ ψ : W → Prop} (hle : ∀ w ∈ Γ, φ w → ψ w)
    (h : Field.Determined Γ ψ False) : Field.Determined Γ φ False :=
  ⟨h.1, fun w hw => eq_false fun hφ => of_eq_false (h.2 w hw) (hle w hw hφ)⟩

/-- MathTest05 `entailed_coarse`: fine sameness entailed gives coarse sameness entailed, for a grain map
`π` that does not depend on the alternative. -/
theorem same_coarse_of_fine (π : X → Y) {Γ : Set W} {s₁ s₂ : W → X}
    (h : Field.Determined Γ (Same s₁ s₂) True) : Field.Determined Γ (Same (π ∘ s₁) (π ∘ s₂)) True :=
  determined_true_of_imp (fun _ _ hw => congrArg π hw) h

/-- MathTest05 `excluded_fine`. -/
theorem same_fine_excluded_of_coarse (π : X → Y) {Γ : Set W} {s₁ s₂ : W → X}
    (h : Field.Determined Γ (Same (π ∘ s₁) (π ∘ s₂)) False) : Field.Determined Γ (Same s₁ s₂) False :=
  determined_false_of_imp (fun _ _ hw => congrArg π hw) h

/-- MathTest05 `mixed_coarse`: mixed at the coarse grain is never entailed at the fine grain. -/
theorem not_fine_entailed_of_coarse_mixed (π : X → Y) {Γ : Set W} {s₁ s₂ : W → X}
    (h : Field.Underdetermined Γ (Same (π ∘ s₁) (π ∘ s₂))) : ¬ Field.Determined Γ (Same s₁ s₂) True := by
  obtain ⟨m₁, h₁, m₂, h₂, hne⟩ := h
  intro hf
  have hc := same_coarse_of_fine π hf
  exact hne ((hc.2 m₁ h₁).trans (hc.2 m₂ h₂).symm)

/-- MathTest05 `coarse_entailed_fine_excluded`: the converse transport fails — one bay, two sheets. -/
theorem coarse_entailed_fine_excluded :
    Field.Determined (Set.univ : Set Unit)
        (Same ((fun _ : Bool => ()) ∘ fun _ : Unit => true) ((fun _ : Bool => ()) ∘ fun _ : Unit => false)) True ∧
      Field.Determined (Set.univ : Set Unit) (Same (fun _ : Unit => true) (fun _ : Unit => false)) False :=
  ⟨⟨⟨(), trivial⟩, fun _ _ => eq_true rfl⟩,
    ⟨⟨(), trivial⟩, fun _ _ => eq_false fun h : (true : Bool) = false => Bool.noConfusion h⟩⟩

/-- MathTest05 `sameOpen_not_coarsened`, the part that matters: coarsening can close an open identity.
At the fine grain the common subject takes two values over the family; at the coarse grain one. -/
theorem open_identity_closed_by_coarsening :
    Field.Underdetermined (Set.univ : Set Bool) (id : Bool → Bool) ∧
      ¬ Field.Underdetermined (Set.univ : Set Bool) ((fun _ : Bool => ()) ∘ (id : Bool → Bool)) :=
  ⟨⟨true, trivial, false, trivial, Bool.noConfusion⟩, fun ⟨_, _, _, _, hne⟩ => hne rfl⟩

end Grain

/-! ## 4. Registration grain: forced walks, point against region (SecondDraftFull G-1; MathTest07 §2) -/

section Registration
variable {X Y : Type}

/-- Coarse walks of length at least one whose internal labels have one-point fibres
(`Cascade.SecondDraft.ForcedWalk`). -/
inductive ForcedWalk (r : X → Y) (T : Y → Y → Prop) : Y → Y → Prop
  | single {b b' : Y} (h : T b b') : ForcedWalk r T b b'
  | tail {b m b' : Y} (hw : ForcedWalk r T b m)
      (hm : ∀ a a' : X, r a = m → r a' = m → a = a') (h : T m b') : ForcedWalk r T b b'

/-- MathTest07 `forced_of_forcedWalk_observed`: if every observed coarse arrow is realized by a fine step,
a forced walk is realized by a fine chain.  Only the observed direction of the record is used. -/
theorem forced_of_forcedWalk_observed (r : X → Y) (R : X → X → Prop) (T : Y → Y → Prop)
    (hR : ∀ b b', T b b' → Relation.Map R r r b b') {b b' : Y} (h : ForcedWalk r T b b') :
    Relation.Map (Relation.ReflTransGen R) r r b b' := by
  induction h with
  | single h =>
    obtain ⟨a, a', hs, ha, ha'⟩ := hR _ _ h
    exact ⟨a, a', Relation.ReflTransGen.single hs, ha, ha'⟩
  | tail _ hm h ih =>
    obtain ⟨a, a', hc, ha, ha'⟩ := ih
    obtain ⟨c, c', hs, hc1, hc2⟩ := hR _ _ h
    have e : a' = c := hm a' c ha' hc1
    subst e
    exact ⟨a, c', hc.tail hs, ha, hc2⟩

end Registration

/-- Fine bearers: bathroom outlet, junction fitting, two chase fittings, inlet (MathTest07 `Fine`). -/
inductive Fine | t | u | v₁ | v₂ | i
  deriving DecidableEq

/-- Registered places (MathTest07 `Place`). -/
inductive Place | bath | junction | chase | stack
  deriving DecidableEq

def regPoint : Fine → Place
  | .t => .bath | .u => .junction | .v₁ => .chase | .v₂ => .chase | .i => .stack

def Tpoint : Place → Place → Prop := fun a b =>
  (a = .bath ∧ b = .junction) ∨ (a = .junction ∧ b = .stack)

theorem junction_point (a a' : Fine) (ha : regPoint a = .junction) (ha' : regPoint a' = .junction) :
    a = a' := by
  cases a <;> cases a' <;> simp_all [regPoint]

/-- MathTest07 `point_registration_forces`: every fine organization realizing the two observed traces
joins the bathroom to the stack, because the junction place has one fine bearer. -/
theorem point_registration_forces (R : Fine → Fine → Prop)
    (hR : ∀ b b', Tpoint b b' → Relation.Map R regPoint regPoint b b') :
    Relation.Map (Relation.ReflTransGen R) regPoint regPoint .bath .stack := by
  apply forced_of_forcedWalk_observed regPoint R Tpoint hR
  exact ForcedWalk.tail (ForcedWalk.single (Or.inl ⟨rfl, rfl⟩)) junction_point (Or.inr ⟨rfl, rfl⟩)

def regRegion : Fine → Place
  | .t => .bath | .u => .chase | .v₁ => .chase | .v₂ => .chase | .i => .stack

def Tregion : Place → Place → Prop := fun a b =>
  (a = .bath ∧ b = .chase) ∨ (a = .chase ∧ b = .stack)

def Rsplit : Fine → Fine → Prop := fun a b => (a = .t ∧ b = .v₁) ∨ (a = .v₂ ∧ b = .i)
def Rjoined : Fine → Fine → Prop := fun a b => (a = .t ∧ b = .v₁) ∨ (a = .v₁ ∧ b = .i)

theorem Rsplit_record (b b' : Place) :
    Relation.Map Rsplit regRegion regRegion b b' ↔ Tregion b b' := by
  constructor
  · rintro ⟨a, a', h, rfl, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Tregion, regRegion]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.t, .v₁, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨.v₂, .i, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩

theorem Rjoined_record (b b' : Place) :
    Relation.Map Rjoined regRegion regRegion b b' ↔ Tregion b b' := by
  constructor
  · rintro ⟨a, a', h, rfl, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Tregion, regRegion]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.t, .v₁, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨.v₁, .i, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩

theorem Rsplit_not_reach : ¬ Relation.ReflTransGen Rsplit .t .i := by
  intro h
  have key : ∀ y, Relation.ReflTransGen Rsplit .t y → y = .t ∨ y = .v₁ := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | rfl <;> rcases hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all
  rcases key _ h with h' | h' <;> cases h'

theorem Rsplit_no_bath_stack :
    ¬ Relation.Map (Relation.ReflTransGen Rsplit) regRegion regRegion .bath .stack := by
  rintro ⟨a, a', h, ha, ha'⟩
  cases a <;> cases a' <;> simp [regRegion] at ha ha'
  exact Rsplit_not_reach h

theorem Rjoined_bath_stack :
    Relation.Map (Relation.ReflTransGen Rjoined) regRegion regRegion .bath .stack :=
  ⟨.t, .i, Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩

/-- MathTest07 `region_registration_mixed`, on the answer field: over the fine organizations with the
observed region-grain record, "the bathroom reaches the stack" has two answers. -/
theorem region_registration_underdetermined :
    Field.Underdetermined
      {R : Fine → Fine → Prop | ∀ b b', Relation.Map R regRegion regRegion b b' ↔ Tregion b b'}
      (fun R => Relation.Map (Relation.ReflTransGen R) regRegion regRegion .bath .stack) :=
  ⟨Rjoined, Rjoined_record, Rsplit, Rsplit_record, fun e => Rsplit_no_bath_stack (e.mp Rjoined_bath_stack)⟩

/-- The same two traces at point grain: the answer field is the single answer "yes" over every fine
organization realizing the observed traces (the family is nonempty: `Rpoint` realizes them). -/
theorem point_registration_determined :
    Field.Determined
      {R : Fine → Fine → Prop | ∀ b b', Tpoint b b' → Relation.Map R regPoint regPoint b b'}
      (fun R => Relation.Map (Relation.ReflTransGen R) regPoint regPoint .bath .stack) True := by
  refine ⟨⟨fun a b => (a = .t ∧ b = .u) ∨ (a = .u ∧ b = .i), ?_⟩, fun R hR =>
    eq_true (point_registration_forces R hR)⟩
  rintro b b' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨.t, .u, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨.u, .i, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## 5. MathTest07 `settled_of_factor`, constructively -/

/-- If the question is a function of the observation map, the fibre of an attained observed value has the
single answer `g o`.  (MathTest07's `settled_of_factor` is the polar case and uses excluded middle to say
"entailed or excluded"; here the answer is named and no case split is needed.) -/
theorem fibre_determined_of_factor {H O A : Type} (obs : H → O) (o : O) (q : H → A) (g : O → A)
    (hq : ∀ h, q h = g (obs h)) (hne : ∃ h, obs h = o) :
    Field.Determined {h | obs h = o} q (g o) :=
  ⟨hne, fun h hh => (hq h).trans (congrArg g hh)⟩

/-- MathTest07 `mixed_of_two` on the answer field. -/
theorem fibre_underdetermined_of_two {H O A : Type} (obs : H → O) (o : O) (q : H → A) (h₁ h₂ : H)
    (e₁ : obs h₁ = o) (e₂ : obs h₂ = o) (hne : q h₁ ≠ q h₂) : Field.Underdetermined {h | obs h = o} q :=
  ⟨h₁, e₁, h₂, e₂, hne⟩

end Cascade.MathTests
