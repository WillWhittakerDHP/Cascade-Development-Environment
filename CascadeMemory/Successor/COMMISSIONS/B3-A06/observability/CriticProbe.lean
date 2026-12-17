import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critic probe for B3-A06 (independent; on locked N-r2; nothing adopted)

Imports only N-r2 and Mathlib.  Investigator definitions that are reused are copied under this
namespace (`post`), not imported.

1. **The composed view filter has an exact criterion, and neither of `view_filter_of`'s two
   hypotheses is necessary.**  `view_filter_iff`: an exact one-step filter of a view exists iff the
   view is lumpable for the *observation-conditioned* step `R m m' ∧ Obs m' y`.  Two compiled
   failed converses: `exA_*` (exact filter, lumpability holds, recognition of the reading fails on
   every admissible `D'`) and `exB_*` (exact filter, recognition holds, lumpability fails).
2. **Bertsekas–Rhodes energy case.**  `sublevel_determines`: a one-dimensional sublevel set
   `{ξ | (ξ - c)² / σ + d ≤ 1}` with *known* `σ > 0` determines `(c, d)` when it is nonempty.
   This is the mechanism by which B–R's exact ellipsoid `X(t|t)` (with data-independent `Σ(t)`)
   already encodes `δ²(t)`.
3. **Interface criterion without amalgamation.**  `iface_converse_iff_zigzag`: exterior resolution
   of every inside target implies interface factorization iff matching interface values are joined
   by a zigzag of shared-inside / shared-outside links.  `amalg_zigzag`: `Amalg` implies it.
   `ell_*`: a three-point family where the converse holds and `Amalg` fails.
4. **PRR Definition 3's quantifier.**  For `ẋ = 0`, `y = x²`, `g = x`, Eq. 18 holds on a
   neighbourhood of every `x₀ ≠ 0`; local functional observability holds when the competing state is
   restricted to the neighbourhood, and fails when it is not (`prr_local_vs_literal`).
-/

namespace B3A06.Critic

open Cascade.Family Cascade.Sufficiency Cascade.Observation Cascade.Assembly

/-! ## 1. The exact criterion for a one-step view filter -/

section ViewFilter

variable {M O V : Type}

/-- Successor family (copied from the investigator's `Filter.post`). -/
def post (R : M → M → Prop) (Γ : Set M) : Set M := {m' | ∃ m ∈ Γ, R m m'}

/-- Lumpability ⇔ exact image prediction (re-proved here; same statement as the investigator's
`post_image_update_iff`). -/
theorem post_image_update_iff (D : Set M) (R : M → M → Prop) (α : M → V) :
    (∃ Φ : Set V → Set V, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' post R Γ) ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → α '' post R {m} = α '' post R {m'} := by
  constructor
  · rintro ⟨Φ, hΦ⟩ m hm m' hm' hα
    rw [← hΦ {m} (Set.singleton_subset_iff.2 hm), ← hΦ {m'} (Set.singleton_subset_iff.2 hm'),
      Set.image_singleton, Set.image_singleton, hα]
  · intro h
    refine ⟨fun S => {v' | ∃ m ∈ D, α m ∈ S ∧ v' ∈ α '' post R {m}}, fun Γ hΓ => ?_⟩
    ext v'; constructor
    · rintro ⟨m, hm, ⟨m₀, hm₀, hα⟩, hv⟩
      rw [h m hm m₀ (hΓ hm₀) hα.symm] at hv
      obtain ⟨n, ⟨p, hp, hr⟩, rfl⟩ := hv
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact ⟨n, ⟨p, hm₀, hr⟩, rfl⟩
    · rintro ⟨n, ⟨m, hm, hr⟩, rfl⟩
      exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, n, ⟨m, rfl, hr⟩, rfl⟩

theorem restrict_post (R : M → M → Prop) (Obs : M → O → Prop) (Γ : Set M) (y : O) :
    restrict (post R Γ) (fun m => Obs m y) = post (fun m m' => R m m' ∧ Obs m' y) Γ := by
  ext m'; constructor
  · rintro ⟨⟨m, hm, hr⟩, ho⟩; exact ⟨m, hm, hr, ho⟩
  · rintro ⟨m, hm, hr, ho⟩; exact ⟨⟨m, hm, hr⟩, ho⟩

/-- **Exact criterion for the composed step.**  A one-step filter of the view (predict, then
restrict by the reading) exists iff the view is lumpable for each observation-conditioned step.
Neither ordinary lumpability nor recognition of the reading is required. -/
theorem view_filter_iff (D : Set M) (R : M → M → Prop) (Obs : M → O → Prop) (α : M → V) :
    (∃ Ψ : Set V → O → Set V, ∀ Γ ⊆ D, ∀ y,
        Ψ (α '' Γ) y = α '' restrict (post R Γ) (fun m => Obs m y)) ↔
      ∀ y, ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
        α '' restrict (post R {m}) (fun m => Obs m y) =
          α '' restrict (post R {m'}) (fun m => Obs m y) := by
  simp only [restrict_post]
  constructor
  · rintro ⟨Ψ, hΨ⟩ y
    exact (post_image_update_iff D _ α).1 ⟨fun S => Ψ S y, fun Γ hΓ => hΨ Γ hΓ y⟩
  · intro h
    have hΦ := fun y => (post_image_update_iff D (fun m m' => R m m' ∧ Obs m' y) α).2 (h y)
    exact ⟨fun S y => Classical.choose (hΦ y) S,
      fun Γ hΓ y => Classical.choose_spec (hΦ y) Γ hΓ⟩

/-! ### Example A: exact filter, recognition fails everywhere it could be asked

States `0,1` now; `0 ↦ 2`, `1 ↦ 3`; the view merges `2` and `3`; the reading excludes `3`.
The *past* view already separates `0` from `1`, so the reading need not be recognized from the
view at the next time. -/

def αA : Fin 4 → Fin 3 := ![0, 1, 2, 2]
def RA (m m' : Fin 4) : Prop := (m = 0 ∧ m' = 2) ∨ (m = 1 ∧ m' = 3)
def ObsAB (m : Fin 4) (_ : Unit) : Prop := m ≠ 3
def DAB : Set (Fin 4) := {0, 1}

theorem exA_filter_exists :
    ∃ Ψ : Set (Fin 3) → Unit → Set (Fin 3), ∀ Γ ⊆ DAB, ∀ y,
      Ψ (αA '' Γ) y = αA '' restrict (post RA Γ) (fun m => ObsAB m y) := by
  refine (view_filter_iff DAB RA ObsAB αA).2 ?_
  intro y m hm m' hm' hα
  simp only [DAB, Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm'
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;>
    first | rfl | exact absurd hα (by decide)

theorem exA_lumpable : ∀ m ∈ DAB, ∀ m' ∈ DAB, αA m = αA m' →
    αA '' post RA {m} = αA '' post RA {m'} := by
  intro m hm m' hm' hα
  simp only [DAB, Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm'
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;>
    first | rfl | exact absurd hα (by decide)

/-- No admissible `D'` makes the reading recognizable from the view: `view_filter_of`'s `hrec`
fails although the exact filter exists. -/
theorem exA_not_recognized (D' : Set (Fin 4)) (hD : post RA DAB ⊆ D') :
    ¬ Recognizes D' αA (fun m => ObsAB m ()) := by
  intro h
  have h2 : (2 : Fin 4) ∈ D' := hD ⟨0, by simp [DAB], Or.inl ⟨rfl, rfl⟩⟩
  have h3 : (3 : Fin 4) ∈ D' := hD ⟨1, by simp [DAB], Or.inr ⟨rfl, rfl⟩⟩
  have := (h 2 h2 3 h3 rfl).1 (show (2 : Fin 4) ≠ 3 by decide)
  exact this rfl

/-! ### Example B: exact filter, recognition holds, lumpability fails

States `0,1` share a view; `0 ↦ 2`, `1 ↦ 2 or 3`; `2` and `3` have different views; the reading
always excludes `3`. -/

def αB : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def RB (m m' : Fin 4) : Prop := (m = 0 ∧ m' = 2) ∨ (m = 1 ∧ (m' = 2 ∨ m' = 3))

theorem exB_cond (m : Fin 4) (hm : m ∈ DAB) (y : Unit) :
    αB '' restrict (post RB {m}) (fun m => ObsAB m y) = {1} := by
  simp only [DAB, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  ext v
  simp only [Set.mem_image, restrict, post, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    exists_eq_left, RB, ObsAB]
  revert v
  rcases hm with rfl | rfl <;> decide

theorem exB_filter_exists :
    ∃ Ψ : Set (Fin 3) → Unit → Set (Fin 3), ∀ Γ ⊆ DAB, ∀ y,
      Ψ (αB '' Γ) y = αB '' restrict (post RB Γ) (fun m => ObsAB m y) :=
  (view_filter_iff DAB RB ObsAB αB).2 fun y m hm m' hm' _ => by
    rw [exB_cond m hm y, exB_cond m' hm' y]

theorem exB_not_lumpable : ¬ ∀ m ∈ DAB, ∀ m' ∈ DAB, αB m = αB m' →
    αB '' post RB {m} = αB '' post RB {m'} := by
  intro h
  have := h 0 (by simp [DAB]) 1 (by simp [DAB]) rfl
  have h2 : (2 : Fin 3) ∈ αB '' post RB {1} := ⟨3, ⟨1, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩, rfl⟩
  rw [← this] at h2
  obtain ⟨x, ⟨m, hm, hr⟩, hx⟩ := h2
  rw [Set.mem_singleton_iff] at hm; subst hm
  rcases hr with ⟨-, rfl⟩ | ⟨h, -⟩
  · exact absurd hx (by decide)
  · exact absurd h (by decide)

theorem exB_recognized : ∀ y, Recognizes {2, 3} αB (fun m => ObsAB m y) := by
  intro y m hm m' hm' hα
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm'
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;>
    first | exact Iff.rfl | exact absurd hα (by decide)

theorem exB_post_sub : post RB DAB ⊆ {2, 3} := by
  rintro m' ⟨m, hm, hr⟩
  simp only [DAB, Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
  rcases hm with rfl | rfl <;> simp only [RB] at hr <;> omega

end ViewFilter

/-! ## 2. Bertsekas–Rhodes energy case: the exact set already encodes `δ²` -/

/-- With a known (data-independent) scale `σ > 0`, the nonempty sublevel set
`{ξ | (ξ - c)² / σ + d ≤ 1}` determines both its centre `c` and the offset `d`.  In B–R's energy
case `X(t|t) = {ξ | (ξ - x̂)ᵀ Σ⁻¹ (ξ - x̂) ≤ 1 - δ²}` with `Σ(t)` precomputable from the Riccati
equation, so the set (with the clock) recovers `(x̂, δ²)`; one-dimensional instance. -/
theorem sublevel_determines {σ c d c' d' : ℝ} (hσ : 0 < σ) (hd : d ≤ 1) (hd' : d' ≤ 1)
    (h : {ξ : ℝ | (ξ - c) ^ 2 / σ + d ≤ 1} = {ξ : ℝ | (ξ - c') ^ 2 / σ + d' ≤ 1}) :
    c = c' ∧ d = d' := by
  have key : ∀ c d : ℝ, d ≤ 1 → {ξ : ℝ | (ξ - c) ^ 2 / σ + d ≤ 1} =
      Set.Icc (c - √(σ * (1 - d))) (c + √(σ * (1 - d))) := by
    intro c d hd
    have hs : 0 ≤ σ * (1 - d) := mul_nonneg hσ.le (by linarith)
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    have e : (ξ - c) ^ 2 / σ + d ≤ 1 ↔ (ξ - c) ^ 2 ≤ σ * (1 - d) := by
      rw [div_add' _ _ _ hσ.ne', div_le_one hσ]; constructor <;> intro <;> nlinarith
    rw [e, Real.sq_le hs]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [key c d hd, key c' d' hd'] at h
  have hle : c - √(σ * (1 - d)) ≤ c + √(σ * (1 - d)) := by
    have := Real.sqrt_nonneg (σ * (1 - d)); linarith
  obtain ⟨e1, e2⟩ := (Set.Icc_eq_Icc_iff hle).1 h
  have hc : c = c' := by linarith
  refine ⟨hc, ?_⟩
  have hr : √(σ * (1 - d)) = √(σ * (1 - d')) := by linarith
  rw [Real.sqrt_inj (mul_nonneg hσ.le (by linarith)) (mul_nonneg hσ.le (by linarith))] at hr
  have := mul_left_cancel₀ hσ.ne' hr
  linarith

/-! ## 3. Exterior resolution and interface factorization without amalgamation -/

section Zigzag

variable {M X Y I : Type} {Γ : Set M}

/-- Two members of the family share their inside or their outside readout. -/
def Link (S : PreSurgery Γ X Y I) (m m' : M) : Prop :=
  m ∈ Γ ∧ m' ∈ Γ ∧ (S.ins m = S.ins m' ∨ S.out m = S.out m')

/-- Matching interface values are joined by a zigzag of links. -/
def Zigzag (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → Relation.EqvGen (Link S) m m'

def IfaceFactor (S : PreSurgery Γ X Y I) {A : Type} (q : X → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → q (S.ins m) = q (S.ins m')

theorem const_of_eqvGen (S : PreSurgery Γ X Y I) {A : Type} (q : X → A)
    (hres : Resolves Γ S.out (q ∘ S.ins)) {a b : M} (h : Relation.EqvGen (Link S) a b) :
    q (S.ins a) = q (S.ins b) := by
  induction h with
  | rel a b hl =>
    obtain ⟨ha, hb, hi | ho⟩ := hl
    · rw [hi]
    · exact hres a ha b hb ho
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Exact condition for the converse.**  For every inside target, exterior resolution implies
interface factorization iff matching interface values are zigzag-connected. -/
theorem iface_converse_iff_zigzag (S : PreSurgery Γ X Y I) :
    (∀ q : X → Prop, Resolves Γ S.out (q ∘ S.ins) → IfaceFactor S q) ↔ Zigzag S := by
  constructor
  · intro H m hm m' hm' hι
    let q : X → Prop := fun x => ∃ m₀ ∈ Γ, S.ins m₀ = x ∧ Relation.EqvGen (Link S) m m₀
    have hres : Resolves Γ S.out (q ∘ S.ins) := by
      have one : ∀ a ∈ Γ, ∀ b ∈ Γ, S.out a = S.out b → q (S.ins a) → q (S.ins b) := by
        rintro a ha b hb ho ⟨m₀, hm₀, hi, hg⟩
        refine ⟨b, hb, rfl, hg.trans _ _ _ (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨hm₀, ha, Or.inl hi⟩)
          (Relation.EqvGen.rel _ _ ⟨ha, hb, Or.inr ho⟩))⟩
      intro a ha b hb ho
      exact propext ⟨one a ha b hb ho, one b hb a ha ho.symm⟩
    have hq : q (S.ins m) = q (S.ins m') := H q hres m hm m' hm' hι
    have hm0 : q (S.ins m) := ⟨m, hm, rfl, Relation.EqvGen.refl _⟩
    rw [hq] at hm0
    obtain ⟨m₀, hm₀, hi, hg⟩ := hm0
    exact hg.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hm₀, hm', Or.inl hi⟩)
  · intro hz q hres m hm m' hm' hι
    exact const_of_eqvGen S q hres (hz m hm m' hm' hι)

/-- The same condition gives the converse for targets of any type. -/
theorem iface_of_resolves_zigzag (S : PreSurgery Γ X Y I) (hz : Zigzag S) {A : Type}
    (q : X → A) (hres : Resolves Γ S.out (q ∘ S.ins)) : IfaceFactor S q :=
  fun m hm m' hm' hι => const_of_eqvGen S q hres (hz m hm m' hm' hι)

/-- `Amalg` gives a zigzag of length two. -/
theorem amalg_zigzag (S : PreSurgery Γ X Y I) (hA : Amalg S) : Zigzag S := by
  intro m hm m' hm' hι
  obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' (hι.trans (S.compat m' hm'))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hm, hm'', Or.inl e1.symm⟩)
    (Relation.EqvGen.rel _ _ ⟨hm'', hm', Or.inr e2⟩)

end Zigzag

/-! ### The "ell" family: converse holds, `Amalg` fails -/

def ell : Set (Bool × Bool) := {(false, false), (true, false), (true, true)}

def ellS : PreSurgery ell Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem ell_link_hub (m : Bool × Bool) (hm : m ∈ ell) :
    Relation.EqvGen (Link ellS) m (true, false) := by
  simp only [ell, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hub : (true, false) ∈ ell := by simp [ell]
  rcases hm with rfl | rfl | rfl
  · exact Relation.EqvGen.rel _ _ ⟨by simp [ell], hub, Or.inr rfl⟩
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨by simp [ell], hub, Or.inl rfl⟩

theorem ell_zigzag : Zigzag ellS := fun m hm m' hm' _ =>
  (ell_link_hub m hm).trans _ _ _ (Relation.EqvGen.symm _ _ (ell_link_hub m' hm'))

theorem ell_not_amalg : ¬ Amalg ellS := by
  intro hA
  obtain ⟨m, hm, e1, e2⟩ := hA (false, false) (by simp [ell]) (true, true) (by simp [ell]) rfl
  simp only [ellS] at e1 e2
  simp only [ell, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl <;> simp_all

/-- Hence on `ell` exterior resolution of an inside target is exactly interface factorization
(both sides say "the target is constant"), while `Amalg` fails. -/
theorem ell_converse_without_amalg :
    (∀ {A : Type} (q : Bool → A), Resolves ell ellS.out (q ∘ ellS.ins) → IfaceFactor ellS q) ∧
      ¬ Amalg ellS :=
  ⟨fun q h => iface_of_resolves_zigzag ellS ell_zigzag q h, ell_not_amalg⟩

/-! ## 4. PRR (2022) Definition 3: the competing state must be restricted to the neighbourhood

`ẋ = 0`, so the flow is the identity and the output trajectory from `x` is the constant `x²`. -/

/-- Output at time `t` from initial state `x` (flow of `ẋ = 0`). -/
def yTraj (x : ℝ) (_t : ℝ) : ℝ := x ^ 2

/-- Eq. 18 for `g = id` on a neighbourhood: `∇g = 1` lies in the span of `∇h(x) = 2x`. -/
def Eq18Near (x₀ : ℝ) : Prop := ∃ U ∈ nhds x₀, ∀ x ∈ U, ∃ c : ℝ, (1 : ℝ) = c * (2 * x)

/-- Definition 3 with the competing state restricted to `U` (as in Definition 1). -/
def LocFOinU (x₀ : ℝ) : Prop :=
  ∃ U ∈ nhds x₀, ∀ x₁ ∈ U, x₀ ≠ x₁ → ∃ T > 0, ∃ t ∈ Set.Icc 0 T, yTraj x₀ t ≠ yTraj x₁ t

/-- Definition 3 read literally (`x₁` unrestricted; `U` then plays no role). -/
def LocFOLiteral (x₀ : ℝ) : Prop :=
  ∃ U ∈ nhds x₀, ∀ x₁ : ℝ, x₀ ≠ x₁ → ∃ T > 0, ∃ t ∈ Set.Icc 0 T, yTraj x₀ t ≠ yTraj x₁ t

theorem prr_local_vs_literal (x₀ : ℝ) (h0 : x₀ ≠ 0) :
    Eq18Near x₀ ∧ LocFOinU x₀ ∧ ¬ LocFOLiteral x₀ := by
  have hU : {x : ℝ | 0 < x * x₀} ∈ nhds x₀ := by
    have hc : Continuous fun x : ℝ => x * x₀ := continuous_id.mul continuous_const
    exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using mul_self_pos.2 h0)
  refine ⟨⟨_, hU, fun x hx => ⟨(2 * x)⁻¹, ?_⟩⟩, ⟨_, hU, fun x₁ hx₁ hne => ⟨1, one_pos, 0,
    ⟨le_rfl, zero_le_one⟩, ?_⟩⟩, ?_⟩
  · have : x ≠ 0 := by rintro rfl; simp at hx
    field_simp
  · simp only [yTraj]
    intro hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact hne h
    · simp only [Set.mem_ofPred_eq] at hx₁
      rw [h] at hx₁
      nlinarith [mul_self_pos.2 h0]
  · rintro ⟨U, -, hU⟩
    obtain ⟨T, -, t, -, ht⟩ := hU (-x₀) (fun h => h0 (by linarith))
    exact ht (by simp [yTraj])

end B3A06.Critic
