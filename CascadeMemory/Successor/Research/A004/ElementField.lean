import Organization.Laws
import Organization.Integrated
import Organization.IntegratedLaws
import Organization.Indispensable

/-!
# The field of an answer read through element constraints over bearer-separable laws (A004, part A)

Bearers `X`; a value type `V` (a bearer's joint classification); per-bearer admissible sets
`A : X → Set V`; a licensing predicate `Lic : X → Prop` on the answer; a record predicate
`R : V → Prop` that the assembled outside evidence imposes on the value **at the answer**.

  `elementFamily A Lic R = {(l, v) | Lic l ∧ R (v l) ∧ ∀ x, v x ∈ A x}`

* `field_elementFamily` (A1): if every `A x` is nonempty, the field of the answer is
  `{x | Lic x ∧ ∃ a ∈ A x, R a}` (`reachSet`); `determined_iff_reachSet` its corollary;
  `field_elementFamily_subset` (no hypothesis) and `elementFamily_empty_of_empty` (boundary).
* `field_congr_reach`, `field_fst_projection` (A2): only `fun x => ∃ a ∈ A x, R a` matters; when
  `R` reads only the first coordinate of `V₁ × V₂`, the second coordinate is eliminable.
* `field_rectangular` (A3): for `A x = A₁ x ×ˢ A₂ x`, `R = R₁ ⊗ R₂`, the field is `Lic ∩ F₁ ∩ F₂`;
  `nonrectangular_counterexample`: it fails for a non-rectangular `A` (two bearers).
* `Integrated.landField_eq_elementField`, `Organization.Integrated.land_field_eq` (A4 i) and
  `Indispensable.landField_eq_elementField`, `Indispensable.landField_by_formula` (A4 ii).
* `field_local` (A5): changing one `A y` changes the field at most at `y`.
-/

namespace Organization.ElementField
open Cascade.Answer

section General
variable {X V : Type}

/-- The family of (answer, per-bearer value assignment) pairs under element constraints. -/
def elementFamily (A : X → Set V) (Lic : X → Prop) (R : V → Prop) : Set (X × (X → V)) :=
  {p | Lic p.1 ∧ R (p.2 p.1) ∧ ∀ x, p.2 x ∈ A x}

/-- The bearers at which some admissible value meets the record. -/
def reachSet (A : X → Set V) (R : V → Prop) : Set X := {x | ∃ a ∈ A x, R a}

/-- The field is always inside the licensed reach set (no nonemptiness needed). -/
theorem field_elementFamily_subset (A : X → Set V) (Lic : X → Prop) (R : V → Prop) :
    Field (elementFamily A Lic R) Prod.fst ⊆ {x | Lic x ∧ x ∈ reachSet A R} := by
  rintro _ ⟨⟨l, v⟩, ⟨hl, hr, hv⟩, rfl⟩
  exact ⟨hl, v l, hv l, hr⟩

/-- Boundary: one bearer with no admissible value empties the family (whatever `Lic`, `R`). -/
theorem elementFamily_empty_of_empty (A : X → Set V) (Lic : X → Prop) (R : V → Prop) {y : X}
    (hy : A y = ∅) : elementFamily A Lic R = ∅ := by
  ext ⟨l, v⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hv⟩
  have := hv y; rw [hy] at this; exact this

/-- **A1, the field formula.** -/
theorem field_elementFamily (A : X → Set V) (Lic : X → Prop) (R : V → Prop)
    (hA : ∀ x, (A x).Nonempty) :
    Field (elementFamily A Lic R) Prod.fst = {x | Lic x ∧ x ∈ reachSet A R} := by
  classical
  refine Set.Subset.antisymm (field_elementFamily_subset A Lic R) ?_
  rintro x ⟨hl, a, ha, hr⟩
  let v : X → V := fun y => if y = x then a else (hA y).some
  refine ⟨(x, v), ⟨hl, by simp [v, hr], fun y => ?_⟩, rfl⟩
  by_cases h : y = x
  · subst h; simp [v, ha]
  · simp only [v, h, ite_false]; exact (hA y).some_mem

/-- The same with finitely many records (a list), read conjunctively. -/
theorem field_elementFamily_list (A : X → Set V) (Lic : X → Prop) (Rs : List (V → Prop))
    (hA : ∀ x, (A x).Nonempty) :
    Field (elementFamily A Lic (fun a => ∀ r ∈ Rs, r a)) Prod.fst =
      {x | Lic x ∧ ∃ a ∈ A x, ∀ r ∈ Rs, r a} :=
  field_elementFamily A Lic _ hA

/-- **A1, corollary**: the answer is determined at `x₀` iff the licensed reach set is `{x₀}`. -/
theorem determined_iff_reachSet (A : X → Set V) (Lic : X → Prop) (R : V → Prop)
    (hA : ∀ x, (A x).Nonempty) (x₀ : X) :
    Field.Determined (elementFamily A Lic R) Prod.fst x₀ ↔
      {x | Lic x ∧ x ∈ reachSet A R} = {x₀} := by
  rw [Field.determined_iff, field_elementFamily A Lic R hA]

/-- **A2**: the field depends on `(A, R)` only through the reach predicate. -/
theorem field_congr_reach {V' : Type} (A : X → Set V) (A' : X → Set V') (Lic : X → Prop)
    (R : V → Prop) (R' : V' → Prop) (hA : ∀ x, (A x).Nonempty) (hA' : ∀ x, (A' x).Nonempty)
    (h : ∀ x, (∃ a ∈ A x, R a) ↔ (∃ a ∈ A' x, R' a)) :
    Field (elementFamily A Lic R) Prod.fst = Field (elementFamily A' Lic R') Prod.fst := by
  rw [field_elementFamily A Lic R hA, field_elementFamily A' Lic R' hA']
  ext x; exact and_congr_right fun _ => h x

/-- **A2, the read projection**: if the record reads only `V₁` of `V₁ × V₂`, replacing each
admissible set by its projection onto `V₁` leaves the field unchanged (`V₂` is eliminable). -/
theorem field_fst_projection {V₁ V₂ : Type} (A : X → Set (V₁ × V₂)) (Lic : X → Prop)
    (R₁ : V₁ → Prop) (hA : ∀ x, (A x).Nonempty) :
    Field (elementFamily A Lic (fun a => R₁ a.1)) Prod.fst =
      Field (elementFamily (fun x => Prod.fst '' A x) Lic R₁) Prod.fst := by
  refine field_congr_reach _ _ Lic _ _ hA (fun x => (hA x).image _) (fun x => ?_)
  constructor
  · rintro ⟨a, ha, hr⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, hr⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hr⟩; exact ⟨a, ha, hr⟩

/-- **A3, the rectangular case**: field `= Lic ∩ F₁ ∩ F₂`. -/
theorem field_rectangular {V₁ V₂ : Type} (A₁ : X → Set V₁) (A₂ : X → Set V₂) (Lic : X → Prop)
    (R₁ : V₁ → Prop) (R₂ : V₂ → Prop) (h₁ : ∀ x, (A₁ x).Nonempty) (h₂ : ∀ x, (A₂ x).Nonempty) :
    Field (elementFamily (fun x => A₁ x ×ˢ A₂ x) Lic (fun a => R₁ a.1 ∧ R₂ a.2)) Prod.fst =
      {x | Lic x ∧ x ∈ reachSet A₁ R₁ ∧ x ∈ reachSet A₂ R₂} := by
  rw [field_elementFamily _ Lic _ (fun x => (h₁ x).prod (h₂ x))]
  ext x
  simp only [reachSet, Set.mem_setOf_eq, Set.mem_prod]
  constructor
  · rintro ⟨hl, ⟨a, b⟩, ⟨ha, hb⟩, hr₁, hr₂⟩; exact ⟨hl, ⟨a, ha, hr₁⟩, ⟨b, hb, hr₂⟩⟩
  · rintro ⟨hl, ⟨a, ha, hr₁⟩, ⟨b, hb, hr₂⟩⟩; exact ⟨hl, (a, b), ⟨ha, hb⟩, hr₁, hr₂⟩

/-- **A5, monotonicity**: enlarging admissible sets enlarges the field (nonempty sets). -/
theorem field_mono (A A' : X → Set V) (Lic : X → Prop) (R : V → Prop)
    (hA : ∀ x, (A x).Nonempty) (hA' : ∀ x, (A' x).Nonempty) (h : ∀ x, A x ⊆ A' x) :
    Field (elementFamily A Lic R) Prod.fst ⊆ Field (elementFamily A' Lic R) Prod.fst := by
  rw [field_elementFamily A Lic R hA, field_elementFamily A' Lic R hA']
  rintro x ⟨hl, a, ha, hr⟩; exact ⟨hl, a, h x ha, hr⟩

/-- **A5, locality**: if `A` and `A'` agree at every bearer except `y`, the two fields agree at
every bearer except `y` (the field is computed bearer by bearer).  Both families must have every
admissible set nonempty, **including the changed `A' y`**: emptying one bearer's set empties the
family and changes the field everywhere (critic-1, `Critic.field_local_needs_new_nonempty`). -/
theorem field_local (A A' : X → Set V) (Lic : X → Prop) (R : V → Prop)
    (hA : ∀ x, (A x).Nonempty) (hA' : ∀ x, (A' x).Nonempty) (y : X)
    (h : ∀ x, x ≠ y → A x = A' x) (x : X) (hx : x ≠ y) :
    x ∈ Field (elementFamily A Lic R) Prod.fst ↔ x ∈ Field (elementFamily A' Lic R) Prod.fst := by
  rw [field_elementFamily A Lic R hA, field_elementFamily A' Lic R hA']
  simp only [reachSet, Set.mem_setOf_eq, h x hx]

/-- A bridge: a family whose answer-preserving encodings into and out of an element family exist
has the same field. -/
theorem field_eq_of_codes {M : Type} (Γ : Set M) (q : M → X) (A : X → Set V) (Lic : X → Prop)
    (R : V → Prop) (enc : M → X × (X → V)) (dec : X × (X → V) → M)
    (henc : ∀ s ∈ Γ, enc s ∈ elementFamily A Lic R ∧ (enc s).1 = q s)
    (hdec : ∀ p ∈ elementFamily A Lic R, dec p ∈ Γ ∧ q (dec p) = p.1) :
    Field Γ q = Field (elementFamily A Lic R) Prod.fst := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨enc s, (henc s hs).1, (henc s hs).2⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨dec p, (hdec p hp).1, (hdec p hp).2⟩

end General

/-! ## A3: non-rectangular admissible sets break the factorization -/

namespace NonRect

/-- Bearer `false`: the values `(true,false)` and `(false,true)` only (not a rectangle); bearer
`true`: `(true,true)`. -/
def A : Bool → Set (Bool × Bool)
  | false => {(true, false), (false, true)}
  | true => {(true, true)}

def R : Bool × Bool → Prop := fun a => a.1 = true ∧ a.2 = true

theorem A_nonempty : ∀ x, (A x).Nonempty
  | false => ⟨(true, false), Or.inl rfl⟩
  | true => ⟨(true, true), rfl⟩

/-- **The counterexample**: both coordinate reach sets are everything, but the joint reach set,
which is the field, is `{true}`. -/
theorem nonrectangular_counterexample :
    reachSet (fun x => Prod.fst '' A x) (· = true) ∩ reachSet (fun x => Prod.snd '' A x) (· = true)
        = Set.univ ∧
      Field (elementFamily A (fun _ => True) R) Prod.fst = {true} ∧
      reachSet A R = {true} := by
  have hj : reachSet A R = {true} := by
    ext x; cases x <;> simp [reachSet, A, R]
  refine ⟨?_, ?_, hj⟩
  · ext x; cases x <;> simp [reachSet, A]
  · rw [field_elementFamily _ _ _ A_nonempty]
    ext x; rw [← hj]; simp

end NonRect

/-! ## A4: two released families are instances -/

/-- The licence of both released instances below: every landing but `3`. -/
abbrev LicX (x : ℕ) : Prop := x ≠ 3

/-! ## A4 (i): `Organization.Integrated.Γ` is an instance -/

namespace Integrated
open Organization.Integrated

/-- The per-bearer admissible (supply bit, assembly class) pairs: `CrossLaw` (everywhere),
`Interior` (at unnamed bearers) and, when `persp` holds, `Persp` (at `0`).  `A True` is the
instance for `Γ` (all three laws); `A False` is the same instance with `Persp` withdrawn, which
enlarges the admissible set only at bearer `0` (`noPersp_agrees_off_zero`, `noPersp_field`). -/
def A (persp : Prop) (x : ℕ) : Set (Bool × AClass) :=
  {a | Cross a.2 a.1 ∧ (¬ Named x → a.2 = .liner) ∧ (persp → x = 0 → a.1 = false)}

/-- The record at the landing (`CompatS` + `OutEv`): the landing is in `S`. -/
def R : Bool × AClass → Prop := fun a => a.1 = true

theorem A_nonempty (persp : Prop) (x : ℕ) : (A persp x).Nonempty :=
  ⟨(false, .liner), by simp [A, Cross]⟩

/-- Encoding a situation: its landing and its per-portion classification (readout, record and leak
are dropped; `readout` is the idle `CompatR` coordinate). -/
def enc (s : Sit) : ℕ × (ℕ → Bool × AClass) := (s.land, fun x => (s.inS x, s.cls x))

/-- Decoding: readout `= land`, record bit `true`, no leak. -/
def dec (p : ℕ × (ℕ → Bool × AClass)) : Sit :=
  ⟨p.1, p.1, true, fun x => (p.2 x).1, fun x => (p.2 x).2, fun _ => false⟩

/-- **The landing field of `Γ` is the field of the element family**: the cross-check with the
released computation through the interface. -/
theorem landField_eq_elementField :
    Field Γ Sit.land = Field (elementFamily (A True) LicX R) Prod.fst := by
  refine field_eq_of_codes Γ Sit.land (A True) LicX R enc dec ?_ ?_
  · rintro s ⟨hl, ⟨-, hc⟩, ho, hp, hi, hx⟩
    refine ⟨⟨hl, ?_, fun x => ⟨hx x, hi x, ?_⟩⟩, rfl⟩
    · show s.inS s.land = true; rw [← hc]; exact ho
    · rintro - rfl; exact hp
  · rintro ⟨l, v⟩ ⟨hl, hr, hv⟩
    refine ⟨⟨hl, ⟨rfl, hr.symm⟩, rfl, (hv 0).2.2 trivial rfl, fun n hn => (hv n).2.1 hn,
      fun x => (hv x).1⟩, rfl⟩

/-- The licensed reach set, evaluated. -/
theorem reach_eq : {x | LicX x ∧ x ∈ reachSet (A True) R} = {1} := by
  ext x
  simp only [LicX, reachSet, A, R, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h3, ⟨b, c⟩, ⟨hx, hi, hp⟩, hb⟩
    simp only at hx hi hp hb
    subst hb
    by_cases hn : Named x
    · rcases hn with h | h | h
      · exact absurd (hp trivial h) (by decide)
      · exact h
      · exact absurd h h3
    · rw [hi hn] at hx; exact absurd hx (by simp [Cross])
  · rintro rfl
    exact ⟨by decide, (true, .body), ⟨trivial, fun h => absurd (Or.inr (Or.inl rfl)) h,
      fun _ h => absurd h (by decide)⟩, rfl⟩

/-! ### A2 on this instance: the assembly perspective is the eliminable coordinate -/

/-- The projection of the admissible pairs onto the supply bit, which is all the record reads. -/
def AS (x : ℕ) : Set Bool := {b | (x = 0 → b = false) ∧ (¬ Named x → b = false)}

theorem proj_A_eq (x : ℕ) : Prod.fst '' A True x = AS x := by
  ext b; constructor
  · rintro ⟨⟨b, c⟩, ⟨hx, hi, hp⟩, rfl⟩
    refine ⟨hp trivial, fun hn => ?_⟩
    simp only at hi hx ⊢; rw [hi hn] at hx; exact hx
  · rintro ⟨hp, hn⟩
    by_cases h : Named x
    · exact ⟨(b, .body), ⟨trivial, fun h' => absurd h h', fun _ => hp⟩, rfl⟩
    · exact ⟨(b, .liner), ⟨hn h, fun _ => rfl, fun _ => hp⟩, rfl⟩

/-- `Organization.Integrated.ΓS` (one perspective and one fact) is the element family over the
projected sets `AS`. -/
theorem landField_ΓS_eq :
    Field ΓS Sit.land = Field (elementFamily AS LicX (· = true)) Prod.fst := by
  refine field_eq_of_codes ΓS Sit.land AS LicX _ (fun s => (s.land, s.inS))
    (fun p => ⟨p.1, p.1, true, p.2, fun _ => .liner, fun _ => false⟩) ?_ ?_
  · rintro s ⟨hl, ⟨-, hc⟩, ho, hp, ha⟩
    refine ⟨⟨hl, ?_, fun x => ⟨?_, ha x⟩⟩, rfl⟩
    · show s.inS s.land = true; rw [← hc]; exact ho
    · rintro rfl; exact hp
  · rintro ⟨l, v⟩ ⟨hl, hr, hv⟩
    exact ⟨⟨hl, ⟨rfl, hr.symm⟩, rfl, (hv 0).1 rfl, fun n hn => (hv n).2 hn⟩, rfl⟩

/-- **A2 recovers the elimination of the assembly perspective**: the landing fields of `Γ` and of
`ΓS` agree, because `AS` is the projection of `A` onto what the record reads. -/
theorem landField_Γ_eq_ΓS : Field Γ Sit.land = Field ΓS Sit.land := by
  rw [landField_eq_elementField, landField_ΓS_eq]
  have h := field_fst_projection (A True) LicX (· = true) (A_nonempty True)
  have e : (fun x => Prod.fst '' A True x) = AS := funext proj_A_eq
  rw [e] at h
  exact h

/-- Withdrawing `Persp` (`A False` for `A True`) enlarges the admissible set only at bearer `0`. -/
theorem noPersp_agrees_off_zero (x : ℕ) (hx : x ≠ 0) : A True x = A False x := by
  ext a; simp [A, hx]

/-- With `Persp` withdrawn the field changes, by A5, only at `0`, where it reopens: `{0, 1}`
against `reach_eq`'s `{1}`. -/
theorem noPersp_field :
    Field (elementFamily (A False) LicX R) Prod.fst = {0, 1} := by
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [field_elementFamily _ _ _ (A_nonempty False)]
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, true_or, iff_true]
    exact ⟨by decide, (true, .body), ⟨trivial, fun h => absurd (Or.inl rfl) h, False.elim⟩, rfl⟩
  · rw [← field_local (A True) (A False) LicX R (A_nonempty True) (A_nonempty False) 0
        noPersp_agrees_off_zero x hx,
      field_elementFamily (A True) LicX R (A_nonempty True), reach_eq]
    simp [hx]

end Integrated

/-! ## A4 (ii): `Organization.Indispensable.Γ` is a rectangular instance -/

namespace Indispensable
open Organization.Indispensable

/-- Perspective A (supply bit): `PerspA` at `p₃ = 2` and `LawA` at unnamed bearers. -/
def A₁ (x : ℕ) : Set Bool := {b | (x = 2 → b = false) ∧ (¬ Named x → b = false)}
/-- Perspective B (body bit): `PerspB` at `p₁ = 0`. -/
def A₂ (x : ℕ) : Set Bool := {b | x = 0 → b = false}

def R₁ : Bool → Prop := (· = true)
def R₂ : Bool → Prop := (· = true)

def enc (s : Sit) : ℕ × (ℕ → Bool × Bool) := (s.land, fun x => (s.inS x, s.body x))
def dec (p : ℕ × (ℕ → Bool × Bool)) : Sit :=
  ⟨p.1, fun x => (p.2 x).1, fun x => (p.2 x).2, true, true⟩

theorem landField_eq_elementField :
    Field Γ Sit.land =
      Field (elementFamily (fun x => A₁ x ×ˢ A₂ x) LicX (fun a => R₁ a.1 ∧ R₂ a.2)) Prod.fst := by
  refine field_eq_of_codes Γ Sit.land _ LicX _ enc dec ?_ ?_
  · rintro s ⟨hl, ⟨hca, hea, hpa, hla⟩, ⟨hcb, heb, hpb⟩⟩
    refine ⟨⟨hl, ⟨?_, ?_⟩, fun x => ⟨⟨?_, hla x⟩, ?_⟩⟩, rfl⟩
    · show s.inS s.land = true; rw [← hca]; exact hea
    · show s.body s.land = true; rw [← hcb]; exact heb
    · rintro rfl; exact hpa
    · rintro rfl; exact hpb
  · rintro ⟨l, v⟩ ⟨hl, ⟨hr₁, hr₂⟩, hv⟩
    exact ⟨⟨hl, ⟨hr₁.symm, rfl, (hv 2).1.1 rfl, fun n hn => (hv n).1.2 hn⟩,
      ⟨hr₂.symm, rfl, (hv 0).2 rfl⟩⟩, rfl⟩

/-- `F_A`: named portions other than `p₃`. -/
theorem reachA : reachSet A₁ R₁ = {x | Named x ∧ x ≠ 2} := by
  ext x
  simp only [reachSet, A₁, R₁, Set.mem_setOf_eq]
  constructor
  · rintro ⟨b, ⟨h2, hn⟩, rfl⟩
    refine ⟨by_contra fun h => absurd (hn h) (by decide), fun h => absurd (h2 h) (by decide)⟩
  · rintro ⟨hn, h2⟩; exact ⟨true, ⟨fun h => absurd h h2, fun h => absurd hn h⟩, rfl⟩

/-- `F_B`: every portion but `p₁`. -/
theorem reachB : reachSet A₂ R₂ = {x | x ≠ 0} := by
  ext x
  simp only [reachSet, A₂, R₂, Set.mem_setOf_eq]
  constructor
  · rintro ⟨b, h0, rfl⟩ h; exact absurd (h0 h) (by decide)
  · intro h; exact ⟨true, fun h' => absurd h' h, rfl⟩

/-- **The landing field is `Lic ∩ F_A ∩ F_B`** (A3). -/
theorem landField_rect :
    Field Γ Sit.land = {x | LicX x ∧ x ∈ reachSet A₁ R₁ ∧ x ∈ reachSet A₂ R₂} := by
  rw [landField_eq_elementField]
  exact field_rectangular A₁ A₂ LicX R₁ R₂ (fun _ => ⟨false, by simp [A₁]⟩)
    (fun _ => ⟨false, by simp [A₂]⟩)

/-- **…which is `{1}`**, recomputing `Organization.Indispensable.landing_determined`. -/
theorem landField_by_formula : Field Γ Sit.land = {1} := by
  rw [landField_rect, reachA, reachB]
  ext x
  simp only [LicX, Named, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h3, ⟨h | h | h | h, h2⟩, h0⟩
    · exact absurd h h0
    · exact h
    · exact absurd h h2
    · exact absurd h h3
  · rintro rfl; decide

/-- The formula agrees with the release: `Organization.Indispensable.landing_determined`, proved
again from `landField_by_formula`. -/
example : Field.Determined Γ Sit.land 1 :=
  Field.determined_iff.2 landField_by_formula

end Indispensable

end Organization.ElementField
