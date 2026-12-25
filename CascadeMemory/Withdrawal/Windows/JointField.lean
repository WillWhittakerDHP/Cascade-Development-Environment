import Cascade.Assembly
import Cascade.Support
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# The relation at a cut, and windows that are withdrawn

**A cut.**  Two sides are joined where their interface values agree.  The field of the joined pairs is the composite of
the two relations between interface values and readings (`field_eq_comp`).  Two left sides give the same field against
every right side iff these relations agree at the interface values that some right point carries
(`fields_eq_iff_on_range`; right sides of one point are enough, `fields_singleton_eq_iff_on_range`), and so, if every
interface value is carried, iff they are equal (`fields_eq_iff_rel_eq`).  When the right points
are all pairs of an interface value and a reading, this needs at least one right reading
(`fields_eq_iff_rel_eq_canonical`, `fields_eq_without_right_points`).  The feasible interface values and the readings,
each by themselves, do not determine the field (`coarseness`).

**Windows.** `J Γ π E D` are the configurations of `Γ` that every window outside `D` allows. A configuration is in it
iff the windows it violates are all withdrawn (`mem_J_iff_viol`). A reading is taken by some member of it iff `D`
meets every set of windows that excludes the reading (`extends_iff_hits`). The minimal such sets are enough on a
minimal-ground complete catalogue (`Cascade.Withdrawal.extends_iff_hits_minimal_of_minComplete`), so for finitely many
windows (`Cascade.Withdrawal.minComplete_of_finite`), and not in general (`Limits.minimal_form_needs_finite`).

**Reduced windows.**  Cutting each window down to what the joint set shows there changes nothing while no window is
withdrawn (`reduced_empty`) and can only lose configurations afterwards (`reduced_withdraw_sub`), strictly on the
starred triangle (`Examples.StarredTriangle.reduced_withdraw_ssub`).
-/

namespace Cascade.Withdrawal.Windows

/-! ## The relation at a cut -/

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

theorem fields_singleton_eq_iff_on_range {σL : L → T} {qL : L → U} {AL : Set L} {σL' : L' → T} {qL' : L' → U}
    {AL' : Set L'} {σR : R → T} {qR : R → V} :
    (∀ r, field σL σR qL qR AL {r} = field σL' σR qL' qR AL' {r}) ↔
      ∀ r u, (σR r, u) ∈ rel σL qL AL ↔ (σR r, u) ∈ rel σL' qL' AL' := by
  simp only [field_eq_comp, Set.ext_iff, Prod.forall, mem_comp_rel_singleton]
  exact forall₂_congr fun r u => ⟨fun h => by simpa using h (qR r), fun h v => and_congr_left fun _ => h⟩

theorem fields_eq_iff_on_range {σL : L → T} {qL : L → U} {AL : Set L} {σL' : L' → T} {qL' : L' → U}
    {AL' : Set L'} {σR : R → T} {qR : R → V} :
    (∀ AR, field σL σR qL qR AL AR = field σL' σR qL' qR AL' AR) ↔
      ∀ r u, (σR r, u) ∈ rel σL qL AL ↔ (σR r, u) ∈ rel σL' qL' AL' := by
  refine ⟨fun h => fields_singleton_eq_iff_on_range.1 fun r => h {r}, fun h AR => ?_⟩
  rw [field_eq_comp, field_eq_comp]
  ext ⟨u, v⟩
  constructor <;> rintro ⟨_, hl, r, hr, e⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  · exact ⟨_, (h r u).1 hl, r, hr, rfl⟩
  · exact ⟨_, (h r u).2 hl, r, hr, rfl⟩

theorem fields_eq_iff_rel_eq (σL : L → T) (qL : L → U) (AL : Set L)
    (σL' : L' → T) (qL' : L' → U) (AL' : Set L')
    (σR : R → T) (qR : R → V) (hσR : Function.Surjective σR) :
    (∀ AR : Set R, field σL σR qL qR AL AR = field σL' σR qL' qR AL' AR) ↔
      rel σL qL AL = rel σL' qL' AL' := by
  rw [fields_eq_iff_on_range, Set.ext_iff, Prod.forall, hσR.forall]

theorem fields_eq_iff_rel_eq_canonical [Nonempty V] (σL : L → T) (qL : L → U) (AL : Set L)
    (σL' : L' → T) (qL' : L' → U) (AL' : Set L') :
    (∀ AR : Set (T × V),
        field σL Prod.fst qL Prod.snd AL AR = field σL' Prod.fst qL' Prod.snd AL' AR) ↔
      rel σL qL AL = rel σL' qL' AL' :=
  fields_eq_iff_rel_eq σL qL AL σL' qL' AL' Prod.fst Prod.snd Prod.fst_surjective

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

/-! ## Windows and withdrawal -/

section Withdraw

open Cascade.Support (Excludes)

variable {X ι W Y : Type}

/-- Configurations of `Γ` satisfying every window not withdrawn (`D` = withdrawn windows): the family
`Cascade.Support.fam` of the requirements `π i x ∈ E i` at the windows outside `D`. -/
def J (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) : Set X :=
  {x | x ∈ Γ ∧ ∀ i, i ∉ D → π i x ∈ E i}

theorem J_mono (Γ : Set X) (π : ι → X → W) (E : ι → Set W) {D D' : Set ι} (h : D ⊆ D') :
    J Γ π E D ⊆ J Γ π E D' :=
  fun _ ⟨hx, hE⟩ => ⟨hx, fun i hi => hE i (fun hD => hi (h hD))⟩

/-! ### Reduced windows -/

/-- What the joint set shows at each window, `π_i[J(∅)]`.  Used after a withdrawal `D`, they model a derived condition
that was computed once, with nothing withdrawn, and stored; a condition that is computed again after the withdrawal is
`π_i[J(D)]`. -/
def reduced (Γ : Set X) (π : ι → X → W) (E : ι → Set W) : ι → Set W :=
  fun i => π i '' J Γ π E ∅

theorem reduced_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (i : ι) :
    reduced Γ π E i ⊆ E i := by
  rintro _ ⟨x, ⟨_, hE⟩, rfl⟩
  exact hE i (Set.notMem_empty i)

theorem reduced_withdraw_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) :
    J Γ π (reduced Γ π E) D ⊆ J Γ π E D :=
  fun _ ⟨hx, hE⟩ => ⟨hx, fun i hi => reduced_sub Γ π E i (hE i hi)⟩

theorem reduced_empty (Γ : Set X) (π : ι → X → W) (E : ι → Set W) :
    J Γ π (reduced Γ π E) ∅ = J Γ π E ∅ := by
  apply le_antisymm (reduced_withdraw_sub Γ π E ∅)
  intro x hx
  exact ⟨hx.1, fun i _ => ⟨x, hx, rfl⟩⟩

/-! ### Violated windows, and sets of windows that exclude a reading -/

/-- Windows violated by `x`. -/
def viol (π : ι → X → W) (E : ι → Set W) (x : X) : Set ι :=
  {i | π i x ∉ E i}

theorem mem_J_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) (x : X) :
    x ∈ J Γ π E D ↔ x ∈ Γ ∧ viol π E x ⊆ D := by
  simp only [J, viol, Set.mem_ofPred_eq, Set.subset_def]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hi => by_contra fun hD => hi (h i hD)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hD => by_contra fun hi => hD (h i hi)⟩

theorem extends_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∃ x ∈ Γ, ρ x = r ∧ viol π E x ⊆ D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ((mem_J_iff_viol Γ π E D x).1 hx).1, rfl, ((mem_J_iff_viol Γ π E D x).1 hx).2⟩
  · rintro ⟨x, hx, rfl, hv⟩
    exact ⟨x, (mem_J_iff_viol Γ π E D x).2 ⟨hx, hv⟩, rfl⟩

theorem excludes_iff_notMem_image_J (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y) (C : Set ι) :
    Excludes Γ (fun i x => π i x ∈ E i) ρ {r} C ↔ r ∉ ρ '' J Γ π E Cᶜ := by
  simp [Excludes, Cascade.Support.fam, J]

theorem extends_iff_hits (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∀ C, Excludes Γ (fun i x => π i x ∈ E i) ρ {r} C → (D ∩ C).Nonempty := by
  constructor
  · intro hr C hC
    rw [excludes_iff_notMem_image_J] at hC
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : D ⊆ Cᶜ := fun i hD hC' => (hne ▸ (⟨hD, hC'⟩ : i ∈ D ∩ C) : i ∈ (∅ : Set ι))
    exact hC (Set.image_mono (J_mono Γ π E hsub) hr)
  · intro h
    by_contra hr
    have hC : Excludes Γ (fun i x => π i x ∈ E i) ρ {r} Dᶜ := by
      rwa [excludes_iff_notMem_image_J, compl_compl]
    obtain ⟨i, hD, hDc⟩ := h Dᶜ hC
    exact hDc hD

/-! ### Infinitely many windows -/

theorem Limits.minimal_form_needs_finite :
    let π : ℕ → ℕ → Bool := fun i x => decide (i ≤ x)
    () ∉ (fun _ : ℕ => ()) '' J Set.univ π (fun _ => {true}) ∅ ∧
      ∀ C, Minimal (Excludes Set.univ (fun i x => π i x ∈ ({true} : Set Bool)) (fun _ => ()) {()}) C →
        ((∅ : Set ℕ) ∩ C).Nonempty := by
  have e : (fun i x : ℕ => decide (i ≤ x) ∈ ({true} : Set Bool)) = Cascade.Support.Infinite.prem := by
    funext i x; simp [Cascade.Support.Infinite.prem]
  have u : ({()} : Set Unit) = Set.univ := by ext; simp
  refine ⟨?_, fun C hC => ?_⟩
  · rintro ⟨x, ⟨-, hx⟩, -⟩
    exact absurd (hx (x + 1) (Set.notMem_empty _)) (by simp)
  · rw [e, u] at hC
    exact (Cascade.Support.Infinite.no_support C
      ⟨Set.subset_univ _, hC.1, fun T hT h => hT.not_subset (hC.2 h hT.subset)⟩).elim

end Withdraw

end Cascade.Withdrawal.Windows
