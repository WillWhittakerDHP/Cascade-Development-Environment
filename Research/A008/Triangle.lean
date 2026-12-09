import Research.A008.Compose
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# A008 item 5: the starred triangle, cut at `x2`

Coordinates `x1 x2 x3 ∈ {0, 1, ★}`; requirements `e12`, `e23`, `e13` each allow `01`, `10`, `★★`.
Cut at `x2`: left side = `(x1, x2)` with `e12` (separator `x2`, reading `x1`); right side `(x2, x3)`
with `e23` (separator `x2`, reading `x3`); `e13` is a filter on the endpoint reading `(x1, x3)`.

`tri_compose` ties whole-witness admission to the composition (via the general model and
`admW_iff_composed`); `minAdm_*` compute the minimal admitting withdrawals by `decide`;
`minimal_tri_iff` ties the finite computation to the semantic `minSet` on `Set Edge`.
-/

namespace Research.A008.Compose.Triangle

open Research.A008.Compose Set

inductive Val | z | o | s
  deriving DecidableEq, Repr

inductive Edge | e12 | e23 | e13
  deriving DecidableEq, Repr

open Val Edge

instance : Fintype Val := ⟨{z, o, s}, by intro x; cases x <;> decide⟩
instance : Fintype Edge := ⟨{e12, e23, e13}, by intro x; cases x <;> decide⟩

/-- The allowed pairs `01`, `10`, `★★`. -/
def ok : Val → Val → Bool
  | z, o => true
  | o, z => true
  | s, s => true
  | _, _ => false

/-- Violations of one requirement `e` reading the pair `(a, b)`. -/
def vE (e : Edge) (a b : Val) : Finset Edge := if ok a b then ∅ else {e}

/-- Left half `(x1, x2)`: separator `x2`, reading `x1`, violates `e12` or nothing. -/
def vL (p : Val × Val) : Set Edge := ↑(vE e12 p.1 p.2)
/-- Right half `(x2, x3)`: separator `x2`, reading `x3`, violates `e23` or nothing. -/
def vR (p : Val × Val) : Set Edge := ↑(vE e23 p.1 p.2)

/-- Whole violations of `(x1, x2, x3)`, as a finite set. -/
def violF (w : Val × Val × Val) : Finset Edge :=
  vE e12 w.1 w.2.1 ∪ vE e23 w.2.1 w.2.2 ∪ vE e13 w.1 w.2.2

/-- Whole admission of the endpoint reading `(a, c)` (semantic, on `Set Edge`). -/
def AdmTri (a c : Val) (D : Set Edge) : Prop :=
  ∃ w : Val × Val × Val, w.1 = a ∧ w.2.2 = c ∧ (↑(violF w) : Set Edge) ⊆ D

/-- **The triangle decomposes at the cut.** Whole admission = the `e13` filter on the endpoints and
the composition of the two halves over the separator `x2`. -/
theorem tri_compose (a c : Val) (D : Set Edge) :
    AdmTri a c D ↔ (↑(vE e13 a c) : Set Edge) ⊆ D ∧
      Composed (fun p : Val × Val => p.2) (fun p => p.1) vL (fun p : Val × Val => p.1)
        (fun p => p.2) vR a c D := by
  have hW := admW_iff_composed (fun p : Val × Val => p.2) (fun p => p.1) vL
    (fun p : Val × Val => p.1) (fun p => p.2) vR
    (W := Val × Val × Val) (fun w => (w.1, w.2.1)) (fun w => (w.2.1, w.2.2)) (fun _ => rfl)
    (fun x y hxy => ⟨(x.1, x.2, y.2), rfl, rfl, by
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only at hxy
      subst hxy
      exact subset_rfl⟩) a c D
  rw [← hW]
  constructor
  · rintro ⟨w, rfl, rfl, h⟩
    simp only [violF, Finset.coe_union] at h
    exact ⟨subset_union_right.trans h, w, rfl, rfl, subset_union_left.trans h⟩
  · rintro ⟨h13, w, rfl, rfl, h⟩
    refine ⟨w, rfl, rfl, ?_⟩
    simp only [violF, Finset.coe_union]
    exact union_subset h h13

/-- Decidable form on finite withdrawals. -/
def admF (a c : Val) (F : Finset Edge) : Prop := ∃ w : Val × Val × Val, w.1 = a ∧ w.2.2 = c ∧ violF w ⊆ F

instance (a c : Val) (F : Finset Edge) : Decidable (admF a c F) :=
  inferInstanceAs (Decidable (∃ w : Val × Val × Val, w.1 = a ∧ w.2.2 = c ∧ violF w ⊆ F))

theorem admTri_coe (a c : Val) (F : Finset Edge) : AdmTri a c ↑F ↔ admF a c F := by
  simp only [AdmTri, admF, Finset.coe_subset]

/-- The minimal admitting withdrawals, computed over all `2^3` finite withdrawals. -/
def minAdm (a c : Val) : Finset (Finset Edge) :=
  (Finset.univ : Finset Edge).powerset.filter
    (fun F => admF a c F ∧ ∀ G ∈ F.powerset, admF a c G → G = F)

/-- **Tie to the semantics.** `↑F` is a minimal admitting withdrawal (Mathlib `Minimal` on
`Set Edge`) iff `F ∈ minAdm a c`; and every set of edges is some `↑F`. -/
theorem minimal_tri_iff (a c : Val) (F : Finset Edge) :
    ↑F ∈ minSet {D | AdmTri a c D} ↔ F ∈ minAdm a c := by
  simp only [minSet, minAdm, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hF, hmin⟩
    refine ⟨(admTri_coe a c F).1 hF, fun G hGF hG => ?_⟩
    have := hmin (show (↑G : Set Edge) ∈ {D | AdmTri a c D} from (admTri_coe a c G).2 hG)
      (Finset.coe_subset.2 hGF)
    exact Finset.Subset.antisymm hGF (Finset.coe_subset.1 this)
  · rintro ⟨hF, hmin⟩
    refine ⟨(admTri_coe a c F).2 hF, fun D hD hDF => ?_⟩
    obtain ⟨G, rfl⟩ : ∃ G : Finset Edge, (↑G : Set Edge) = D :=
      ⟨_, Set.Finite.coe_toFinset (Set.toFinite D)⟩
    rw [hmin _ (Finset.coe_subset.1 hDF) ((admTri_coe a c _).1 hD)]

theorem minSet_tri_eq (a c : Val) :
    minSet {D | AdmTri a c D} = (fun F : Finset Edge => (↑F : Set Edge)) '' ↑(minAdm a c) := by
  ext D
  constructor
  · intro h
    obtain ⟨G, rfl⟩ : ∃ G : Finset Edge, (↑G : Set Edge) = D :=
      ⟨_, Set.Finite.coe_toFinset (Set.toFinite D)⟩
    exact ⟨G, (minimal_tri_iff a c G).1 h, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact (minimal_tri_iff a c F).2 hF

/-! ### The computed table (endpoint reading `(x1, x3)`) -/

theorem minAdm_zz : minAdm z z = {{e13}} := by decide
theorem minAdm_zo : minAdm z o = {{e12}, {e23}} := by decide
theorem minAdm_oo : minAdm o o = {{e13}} := by decide
theorem minAdm_oz : minAdm o z = {{e12}, {e23}} := by decide
theorem minAdm_ss : minAdm s s = {∅} := by decide
theorem minAdm_sz : minAdm s z = {{e12, e13}, {e23, e13}} := by decide
theorem minAdm_so : minAdm s o = {{e12, e13}, {e23, e13}} := by decide
theorem minAdm_zs : minAdm z s = {{e12, e13}, {e23, e13}} := by decide
theorem minAdm_os : minAdm o s = {{e12, e13}, {e23, e13}} := by decide

/-- The two required cases, stated semantically. -/
theorem minSet_zz : minSet {D | AdmTri z z D} = {{e13}} := by
  rw [minSet_tri_eq, minAdm_zz]
  simp

theorem minSet_zo : minSet {D | AdmTri z o D} = {{e12}, {e23}} := by
  rw [minSet_tri_eq, minAdm_zo]
  simp [Set.image_insert_eq]

/-! ### The composed computation agrees with the direct one -/

/-- Composed admission, decidable form: `e13` filter and some separator value `t` admitted by both
halves. -/
def admComp (a c : Val) (F : Finset Edge) : Prop :=
  vE e13 a c ⊆ F ∧ ∃ t : Val, vE e12 a t ⊆ F ∧ vE e23 t c ⊆ F

instance (a c : Val) (F : Finset Edge) : Decidable (admComp a c F) :=
  inferInstanceAs (Decidable (vE e13 a c ⊆ F ∧ ∃ t : Val, vE e12 a t ⊆ F ∧ vE e23 t c ⊆ F))

/-- Computed: the composed and direct admissions agree on all `9 × 8` inputs. -/
theorem admComp_iff_admF : ∀ a c F, admComp a c F ↔ admF a c F := by decide

/-- Proved: the same agreement from `tri_compose`, for every finite withdrawal. -/
theorem admComp_iff_admF' (a c : Val) (F : Finset Edge) : admComp a c F ↔ admF a c F := by
  rw [← admTri_coe, tri_compose]
  simp only [admComp, Composed, AdmS, vL, vR, Finset.coe_subset, Prod.exists]
  constructor
  · rintro ⟨h13, t, h12, h23⟩
    exact ⟨h13, t, ⟨a, t, rfl, rfl, h12⟩, ⟨t, c, rfl, rfl, h23⟩⟩
  · rintro ⟨h13, t, ⟨a', t', h1, h2, h12⟩, ⟨t'', c', h3, h4, h23⟩⟩
    subst h1 h2 h3 h4
    exact ⟨h13, _, h12, h23⟩

end Research.A008.Compose.Triangle
