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
(Copy by critic-1 from workspace a007-joint, sha256 23d871b9...: section Interface and the
definitions `J`, `J_mono`, `IsSupport` verbatim; the remaining withdrawal lemmas are omitted. Kept
so that the critic's witnesses in `Research/A007/Critic.lean` use the same `J` and `IsSupport`.)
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

end Withdraw

end Research.A007
