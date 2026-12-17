import Cascade.Assembly
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# A007: relational interface at a cut, withdrawal, reduced summaries (generic part)

Research Lean, commission A007 (formalizer-1). Not part of any release.
The starred triangle is in `Research/A007/Triangle.lean`.
This file holds the whole generic part: the relational interface at a cut; windows and withdrawal
(`J`, `J_mono`, `IsSupport`); reduced summaries and their withdrawal lemmas; the violated-window
characterization of `J`; and the hitting forms of "`r` extends in `J(D)`". (Critic-1's copy from
workspace a007-joint, sha256 23d871b9..., held section Interface and `J`, `J_mono`, `IsSupport`, so
that the critic's witnesses in `Research/A007/Critic.lean` use the same `J` and `IsSupport`; the
reduced summaries, the witness characterization and the supports come from the `lab/a007-joint`
version of this file.)
-/

namespace Research.A007

/-! ## 1. Relational interface at a cut (generic) -/

section Interface

variable {L L' R T U V : Type}

/-- Matched pairs at the cut: `Cascade.Assembly.join` with the interface-agreement predicate. -/
def matched (σL : L → T) (σR : R → T) (AL : Set L) (AR : Set R) : Set (L × R) :=
  Cascade.Assembly.join AL AR (fun l r => σL l = σR r)

/-- The interface relation of one side: image of `(σ, q)` on `A`, a subset of `T × U`. -/
def rel (σ : L → T) (q : L → U) (A : Set L) : Set (T × U) :=
  (fun l => (σ l, q l)) '' A

/-- The composed field: image of the matched pairs under `(qL, qR)`. -/
def field (σL : L → T) (σR : R → T) (qL : L → U) (qR : R → V) (AL : Set L) (AR : Set R) :
    Set (U × V) :=
  (fun p : L × R => (qL p.1, qR p.2)) '' matched σL σR AL AR

/-- Relational composition through the interface `T`. -/
def comp (RL : Set (T × U)) (RR : Set (T × V)) : Set (U × V) :=
  {uv | ∃ t, (t, uv.1) ∈ RL ∧ (t, uv.2) ∈ RR}

/-- (1a) The composed field is the relational composition of the two interface relations. -/
theorem field_eq_comp (σL : L → T) (σR : R → T) (qL : L → U) (qR : R → V)
    (AL : Set L) (AR : Set R) :
    field σL σR qL qR AL AR = comp (rel σL qL AL) (rel σR qR AR) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨l, r⟩, ⟨hl, hr, he⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨σL l, ⟨l, hl, rfl⟩, ⟨r, hr, by simp [he]⟩⟩
  · rintro ⟨t, ⟨l, hl, hlt⟩, ⟨r, hr, hrt⟩⟩
    simp only [Prod.mk.injEq] at hlt hrt
    exact ⟨⟨l, r⟩, ⟨hl, hr, hlt.1.trans hrt.1.symm⟩, by simp [hlt.2, hrt.2]⟩

theorem mem_comp_rel_singleton (RL : Set (T × U)) (σR : R → T) (qR : R → V) (r : R)
    (u : U) (v : V) :
    (u, v) ∈ comp RL (rel σR qR {r}) ↔ (σR r, u) ∈ RL ∧ v = qR r := by
  constructor
  · rintro ⟨t, h1, r', hr', h2⟩
    rw [Set.mem_singleton_iff] at hr'
    subst hr'
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨h1, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨σR r, h, r, rfl, rfl⟩

/-- (1b) Minimality, singleton right sides: if every interface value `t` is carried by some
right point (`σR` surjective), two left sides give the same composed field against every
singleton right side iff their interface relations coincide. -/
theorem fields_singleton_eq_iff_rel_eq (σL : L → T) (qL : L → U) (AL : Set L)
    (σL' : L' → T) (qL' : L' → U) (AL' : Set L')
    (σR : R → T) (qR : R → V) (hσR : Function.Surjective σR) :
    (∀ r : R, field σL σR qL qR AL {r} = field σL' σR qL' qR AL' {r}) ↔
      rel σL qL AL = rel σL' qL' AL' := by
  constructor
  · intro h
    ext ⟨t, u⟩
    obtain ⟨r, rfl⟩ := hσR t
    have h1 := h r
    rw [field_eq_comp, field_eq_comp] at h1
    have h2 := congrArg (fun S => (u, qR r) ∈ S) h1
    simp only [mem_comp_rel_singleton, and_true, eq_iff_iff] at h2
    exact h2
  · intro h r
    rw [field_eq_comp, field_eq_comp, h]

/-- (1b) Minimality, all right sides (general right type, `σR` surjective). -/
theorem fields_eq_iff_rel_eq (σL : L → T) (qL : L → U) (AL : Set L)
    (σL' : L' → T) (qL' : L' → U) (AL' : Set L')
    (σR : R → T) (qR : R → V) (hσR : Function.Surjective σR) :
    (∀ AR : Set R, field σL σR qL qR AL AR = field σL' σR qL' qR AL' AR) ↔
      rel σL qL AL = rel σL' qL' AL' := by
  constructor
  · intro h
    exact (fields_singleton_eq_iff_rel_eq σL qL AL σL' qL' AL' σR qR hσR).1 (fun r => h {r})
  · intro h AR
    rw [field_eq_comp, field_eq_comp, h]

/-- (1b) Minimality with the canonical right type `R := T × V` (projections), `V` nonempty. -/
theorem fields_eq_iff_rel_eq_canonical [Nonempty V] (σL : L → T) (qL : L → U) (AL : Set L)
    (σL' : L' → T) (qL' : L' → U) (AL' : Set L') :
    (∀ AR : Set (T × V),
        field σL Prod.fst qL Prod.snd AL AR = field σL' Prod.fst qL' Prod.snd AL' AR) ↔
      rel σL qL AL = rel σL' qL' AL' :=
  fields_eq_iff_rel_eq σL qL AL σL' qL' AL' Prod.fst Prod.snd Prod.fst_surjective

/-- The nonemptiness of `V` is needed: with `V := Empty` every field is empty, so all right sides
agree, while the left relations differ (`L := Unit`, all vs nothing). -/
theorem fields_eq_without_right_points :
    (∀ AR : Set (Unit × Empty),
        field (fun _ : Unit => ()) Prod.fst (fun _ => ()) Prod.snd Set.univ AR =
          field (fun _ : Unit => ()) Prod.fst (fun _ => ()) Prod.snd ∅ AR) ∧
      rel (fun _ : Unit => ()) (fun _ : Unit => ()) Set.univ ≠
        rel (fun _ : Unit => ()) (fun _ : Unit => ()) ∅ := by
  refine ⟨fun AR => ?_, ?_⟩
  · ext ⟨_, v⟩; exact v.elim
  · intro h
    have : ((), ()) ∈ rel (fun _ : Unit => ()) (fun _ : Unit => ()) (Set.univ : Set Unit) :=
      ⟨(), trivial, rfl⟩
    rw [h] at this
    obtain ⟨_, h', _⟩ := this
    exact h'

/-- (1c) Coarseness: the diagonal and anti-diagonal left relations on `Bool` have the same
feasible interface values (first marginal = `σL[AL]`) and the same `qL`-marginal (second
marginal); against the same right side (`R := Bool`, identities, all points) they compose to
different fields. -/
theorem coarseness :
    Prod.fst '' rel (id : Bool → Bool) id Set.univ =
      Prod.fst '' rel (id : Bool → Bool) not Set.univ ∧
    Prod.snd '' rel (id : Bool → Bool) id Set.univ =
      Prod.snd '' rel (id : Bool → Bool) not Set.univ ∧
    field (id : Bool → Bool) (id : Bool → Bool) id id Set.univ Set.univ ≠
      field (id : Bool → Bool) (id : Bool → Bool) not id Set.univ Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · ext b; simp [rel]
  · ext b
    constructor <;> rintro ⟨_, ⟨y, -, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨!y, trivial, rfl⟩, by simp⟩
  · intro h
    have : ((true, true) : Bool × Bool) ∈
        field (id : Bool → Bool) (id : Bool → Bool) id id Set.univ Set.univ := by
      rw [field_eq_comp]; exact ⟨true, ⟨true, trivial, rfl⟩, ⟨true, trivial, rfl⟩⟩
    rw [h, field_eq_comp] at this
    obtain ⟨t, ⟨l, _, hl⟩, ⟨r, _, hr⟩⟩ := this
    simp only [id, Prod.mk.injEq] at hl hr
    obtain ⟨rfl, h1⟩ := hl
    obtain ⟨rfl, rfl⟩ := hr
    simp at h1

end Interface

/-! ## Windows and withdrawal (generic) -/

section Withdraw

variable {X ι W Y : Type}

/-- Configurations of `Γ` satisfying every window not withdrawn (`D` = withdrawn windows). -/
def J (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) : Set X :=
  {x | x ∈ Γ ∧ ∀ i, i ∉ D → π i x ∈ E i}

theorem J_mono (Γ : Set X) (π : ι → X → W) (E : ι → Set W) {D D' : Set ι} (h : D ⊆ D') :
    J Γ π E D ⊆ J Γ π E D' :=
  fun _ ⟨hx, hE⟩ => ⟨hx, fun i hi => hE i (fun hD => hi (h hD))⟩

/-- `C` is a support (obstruction) for reading `r`: enforcing just the windows in `C` already
excludes `r`. -/
def IsSupport (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y) (C : Set ι) :
    Prop :=
  r ∉ ρ '' {x | x ∈ Γ ∧ ∀ i ∈ C, π i x ∈ E i}

/-! ### 3. Reduced summaries -/

/-- Globally reduced windows: `E'_i := π_i[J(∅)]`. -/
def reduced (Γ : Set X) (π : ι → X → W) (E : ι → Set W) : ι → Set W :=
  fun i => π i '' J Γ π E ∅

theorem reduced_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (i : ι) :
    reduced Γ π E i ⊆ E i := by
  rintro _ ⟨x, ⟨_, hE⟩, rfl⟩
  exact hE i (Set.notMem_empty i)

/-- Reduction can only lose configurations under withdrawal: `J'(D) ⊆ J(D)`. -/
theorem reduced_withdraw_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) :
    J Γ π (reduced Γ π E) D ⊆ J Γ π E D :=
  fun _ ⟨hx, hE⟩ => ⟨hx, fun i hi => reduced_sub Γ π E i (hE i hi)⟩

/-- Reduction preserves the unwithdrawn solution set: `J'(∅) = J(∅)`. -/
theorem reduced_empty (Γ : Set X) (π : ι → X → W) (E : ι → Set W) :
    J Γ π (reduced Γ π E) ∅ = J Γ π E ∅ := by
  apply le_antisymm (reduced_withdraw_sub Γ π E ∅)
  intro x hx
  exact ⟨hx.1, fun i _ => ⟨x, hx, rfl⟩⟩

/-! ### 4. Witness characterization -/

/-- Windows violated by `x`. -/
def viol (π : ι → X → W) (E : ι → Set W) (x : X) : Set ι :=
  {i | π i x ∉ E i}

theorem mem_J_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) (x : X) :
    x ∈ J Γ π E D ↔ x ∈ Γ ∧ viol π E x ⊆ D := by
  simp only [J, viol, Set.mem_ofPred_eq, Set.subset_def]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hi => by_contra fun hD => hi (h i hD)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hD => by_contra fun hi => hD (h i hi)⟩

/-- A reading `r` of `ρ` (e.g. the projection to a coordinate set `S`) extends in `J(D)` iff some
configuration of `Γ` with that reading violates only withdrawn windows. -/
theorem extends_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∃ x ∈ Γ, ρ x = r ∧ viol π E x ⊆ D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ((mem_J_iff_viol Γ π E D x).1 hx).1, rfl, ((mem_J_iff_viol Γ π E D x).1 hx).2⟩
  · rintro ⟨x, hx, rfl, hv⟩
    exact ⟨x, (mem_J_iff_viol Γ π E D x).2 ⟨hx, hv⟩, rfl⟩

theorem isSupport_iff (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y)
    (C : Set ι) :
    IsSupport Γ π E ρ r C ↔ r ∉ ρ '' J Γ π E Cᶜ := by
  simp only [IsSupport, J, Set.mem_compl_iff, not_not]

theorem isSupport_mono (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y)
    {C C' : Set ι} (h : C ⊆ C') (hC : IsSupport Γ π E ρ r C) : IsSupport Γ π E ρ r C' := by
  rw [isSupport_iff] at hC ⊢
  exact fun hr => hC (Set.image_mono (J_mono Γ π E (Set.compl_subset_compl.2 h)) hr)

/-- Hitting form (no finiteness needed): `r` extends in `J(D)` iff `D` meets every support. -/
theorem extends_iff_hits (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∀ C, IsSupport Γ π E ρ r C → (D ∩ C).Nonempty := by
  constructor
  · intro hr C hC
    rw [isSupport_iff] at hC
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : D ⊆ Cᶜ := fun i hD hC' => (hne ▸ (⟨hD, hC'⟩ : i ∈ D ∩ C) : i ∈ (∅ : Set ι))
    exact hC (Set.image_mono (J_mono Γ π E hsub) hr)
  · intro h
    by_contra hr
    have hC : IsSupport Γ π E ρ r Dᶜ := by rwa [isSupport_iff, compl_compl]
    obtain ⟨i, hD, hDc⟩ := h Dᶜ hC
    exact hDc hD

/-- Minimal-support form, for finitely many windows: `r` extends in `J(D)` iff `D` meets every
inclusion-minimal support. -/
theorem extends_iff_hits_minimal [Finite ι] (Γ : Set X) (π : ι → X → W) (E : ι → Set W)
    (D : Set ι) (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔
      ∀ C, Minimal (IsSupport Γ π E ρ r) C → (D ∩ C).Nonempty := by
  constructor
  · intro hr C hC
    exact (extends_iff_hits Γ π E D ρ r).1 hr C hC.prop
  · intro h
    by_contra hr
    have hC : IsSupport Γ π E ρ r Dᶜ := by rwa [isSupport_iff, compl_compl]
    obtain ⟨C, hCD, hmin⟩ :=
      (Set.toFinite {C : Set ι | IsSupport Γ π E ρ r C}).exists_le_minimal hC
    obtain ⟨i, hD, hCi⟩ := h C hmin
    exact hCD hCi hD

end Withdraw

end Research.A007
