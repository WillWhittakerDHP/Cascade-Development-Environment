import Cascade.Assembly
import Cascade.Decomposition
import Cascade.Family
import Cascade.Observation

/-!
# CE22.ReconBridge — extraction/reconstruction from local descriptions, stated once and
# connected to the release 1.0.1 declarations that are special cases of it

Setting: a carrier `S ⊆ X`, local descriptions `r i : X → L i`.
`E r A i = r i '' A` (extraction), `R S r e = {x ∈ S | ∀ i, r i x ∈ e i}` (reconstruction).

Part 1 restates the general theory (none of it is in release 1.0.1 under any name).
Part 2 proves that release declarations are instances: `Cascade.Assembly.join`, `IRect`,
`Rect`, `Amalg`, `EmptyJoin.no_admissible`, `Cascade.Decomposition.marginalProduct`,
`Cascade.Family.pair_field_sub`.
Part 3 restates question-relative preservation (`LocallySettled`, `preserves_all_iff`) and
relates it to the release's `Cascade.Observation.Resolves`.
-/

namespace CE22

/-! ## Part 1. The connection -/

section General
variable {X ι : Type} {L : ι → Type}

/-- Extraction: the local family each description sees. -/
def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

/-- Reconstruction: the greatest admitted family whose local families lie inside `e`. -/
def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

variable {S : Set X} {r : ∀ i, X → L i}

theorem R_subset (e : ∀ i, Set (L i)) : R S r e ⊆ S := fun _ h => h.1

/-- The Galois connection (for families inside the carrier). -/
theorem gc {A : Set X} (hA : A ⊆ S) (e : ∀ i, Set (L i)) :
    (∀ i, E r A i ⊆ e i) ↔ A ⊆ R S r e := by
  constructor
  · intro h x hx; exact ⟨hA hx, fun i => h i ⟨x, hx, rfl⟩⟩
  · rintro h i _ ⟨x, hx, rfl⟩; exact (h hx).2 i

theorem le_R_E {A : Set X} (hA : A ⊆ S) : A ⊆ R S r (E r A) :=
  (gc hA _).1 fun _ => le_rfl

theorem E_R_le (e : ∀ i, Set (L i)) (i : ι) : E r (R S r e) i ⊆ e i :=
  (gc (R_subset e) e).2 le_rfl i

theorem R_mono {e e' : ∀ i, Set (L i)} (h : ∀ i, e i ⊆ e' i) : R S r e ⊆ R S r e' :=
  fun _ hx => ⟨hx.1, fun i => h i (hx.2 i)⟩

theorem E_mono {A B : Set X} (h : A ⊆ B) (i : ι) : E r A i ⊆ E r B i :=
  Set.image_mono h

/-- `E ∘ R ∘ E = E`: a report extracted from an admitted family is always realized. -/
theorem E_R_E {A : Set X} (hA : A ⊆ S) : E r (R S r (E r A)) = E r A :=
  funext fun i => le_antisymm (E_R_le _ i) (E_mono (le_R_E hA) i)

/-- `R ∘ E ∘ R = R`. -/
theorem R_E_R (e : ∀ i, Set (L i)) : R S r (E r (R S r e)) = R S r e :=
  le_antisymm (R_mono (E_R_le e)) (le_R_E (R_subset e))

/-- Realization is decided by the greatest candidate. -/
theorem realize_iff (e : ∀ i, Set (L i)) :
    (∃ A ⊆ S, E r A = e) ↔ E r (R S r e) = e := by
  constructor
  · rintro ⟨A, hA, rfl⟩; exact E_R_E hA
  · intro h; exact ⟨R S r e, R_subset e, h⟩

/-- The exact-cut form: a family is the reconstruction of `e` iff it is recovered from its own
local images and those images are the realized part of `e`. -/
theorem recon_eq_iff (A : Set X) (e : ∀ i, Set (L i)) :
    A = R S r e ↔ (A = R S r (E r A) ∧ E r A = E r (R S r e)) := by
  constructor
  · rintro rfl; exact ⟨(R_E_R e).symm, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2, R_E_R]

/-- Separation: `E` is injective on subsets of `S` iff every such family is recovered. -/
theorem separates_iff :
    (∀ A B : Set X, A ⊆ S → B ⊆ S → E r A = E r B → A = B) ↔
      ∀ A : Set X, A ⊆ S → R S r (E r A) = A := by
  constructor
  · intro h A hA
    exact h _ _ (R_subset _) hA (E_R_E hA)
  · intro h A B hA hB hE
    rw [← h A hA, ← h B hB, hE]

end General

/-! ## Part 2. Two descriptions (the two sides of a pair) and the release instances -/

section Pair
variable {X Y : Type}

/-- The two side projections of `X × Y`, indexed by `Bool` (`true` = inside, `false` = outside). -/
def pr : ∀ b : Bool, X × Y → cond b X Y
  | true => Prod.fst
  | false => Prod.snd

/-- A pair of supplied side families, as a `Bool`-indexed local family. -/
def sides (Γ₁ : Set X) (Γ₂ : Set Y) : ∀ b : Bool, Set (cond b X Y)
  | true => Γ₁
  | false => Γ₂

theorem E_pr (Γ : Set (X × Y)) : E pr Γ = sides (Prod.fst '' Γ) (Prod.snd '' Γ) := by
  funext b; cases b <;> rfl

theorem mem_R_pr {S : Set (X × Y)} {Γ₁ : Set X} {Γ₂ : Set Y} {p : X × Y} :
    p ∈ R S pr (sides Γ₁ Γ₂) ↔ p ∈ S ∧ p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ := by
  simp only [R, Set.mem_setOf_eq, Bool.forall_bool]
  constructor
  · rintro ⟨h, h2, h1⟩; exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩

/-- The interface-matched carrier. -/
def matched {I : Type} (ι : X → I) (κ : Y → I) : Set (X × Y) := {p | ι p.1 = κ p.2}

/-- **The release's compatible join is reconstruction** on the interface-matched carrier. -/
theorem join_eq_R {I : Type} (ι : X → I) (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    Cascade.Assembly.join Γ₁ Γ₂ (fun x y => ι x = κ y) = R (matched ι κ) pr (sides Γ₁ Γ₂) := by
  ext p; rw [mem_R_pr]
  simp only [Cascade.Assembly.join, matched, Set.mem_setOf_eq]; tauto

/-- **`IRect` is recovery** of the family from its two side images, on the matched carrier. -/
theorem irect_iff_recovery {I : Type} (ι : X → I) (κ : Y → I) (Γ : Set (X × Y)) :
    Cascade.Assembly.IRect ι κ Γ ↔ Γ = R (matched ι κ) pr (E pr Γ) := by
  rw [Cascade.Assembly.irect_iff, E_pr, join_eq_R]

theorem R_univ_pr (F : Set (X × Y)) :
    R Set.univ pr (E pr F) = (Prod.fst '' F) ×ˢ (Prod.snd '' F) := by
  ext p; rw [E_pr, mem_R_pr]; simp [Set.mem_prod]

/-- **`Rect` (the product theorem) is recovery on the full carrier.** -/
theorem rect_iff_recovery (Γ : Set (X × Y)) :
    Cascade.Assembly.Rect Γ ↔ Γ = R Set.univ pr (E pr Γ) := by
  rw [Cascade.Assembly.rect_iff_product, R_univ_pr]

/-- **Amalgamation is recovery of the realized pairs** (release `Cascade.Assembly.Amalg`). -/
theorem amalg_iff_recovery {M I : Type} {Γ : Set M}
    (S : Cascade.Assembly.PreSurgery Γ X Y I) :
    Cascade.Assembly.Amalg S ↔
      (fun m => (S.ins m, S.out m)) '' Γ =
        R (matched S.ι S.κ) pr (E pr ((fun m => (S.ins m, S.out m)) '' Γ)) := by
  rw [← irect_iff_recovery]
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; exact S.compat m hm
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp [e1, e2]⟩
  · rintro ⟨-, hr⟩ m hm m' hm' he
    obtain ⟨m'', hm'', he''⟩ := hr _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    simp only [Prod.mk.injEq] at he''
    exact ⟨m'', hm'', he''.1, he''.2⟩

/-- **`EmptyJoin.no_admissible` is a failure of realization**: the supplied sides `{true}`,
`{false}` are each nonempty, but no matched pair realizes them. -/
theorem emptyJoin_not_realized :
    E pr (R (matched (id : Bool → Bool) id) pr (sides ({true} : Set Bool) ({false} : Set Bool)))
      ≠ sides {true} {false} := by
  intro h
  have hj := (Cascade.Assembly.EmptyJoin.no_admissible).2.2
  have : R (matched (id : Bool → Bool) id) pr (sides ({true} : Set Bool) ({false} : Set Bool)) = ∅ := by
    rw [← join_eq_R]; exact hj
  have h1 := congrFun h true
  rw [this] at h1
  have : (true : Bool) ∈ (∅ : Set Bool) := by
    have hm : (true : Bool) ∈ sides ({true} : Set Bool) ({false} : Set Bool) true := rfl
    rw [← h1] at hm; exact (Set.image_empty _ ▸ hm)
  exact this

/-- **`Decomposition.marginalProduct` is reconstruction from the two marginals** (full carrier). -/
theorem mem_marginalProduct_iff (W : List (X × Y)) (p : X × Y) :
    p ∈ Cascade.Decomposition.marginalProduct W ↔ p ∈ R Set.univ pr (E pr {q | q ∈ W}) := by
  rw [E_pr, mem_R_pr, Cascade.Decomposition.marginalProduct, Cascade.Decomposition.mem_lprod]
  simp [List.mem_map]

/-- **`Family.pair_field_sub` is `le_R_E`** for the joint field read through the two coordinates;
equality (the product case) is recovery of the joint field. -/
theorem pair_field_eq_R {M A B : Type} (Γ : Set M) (q₁ : M → A) (q₂ : M → B) :
    R Set.univ pr (E pr (Cascade.Answer.Field Γ (fun m => (q₁ m, q₂ m)))) =
      Cascade.Answer.Field Γ q₁ ×ˢ Cascade.Answer.Field Γ q₂ := by
  rw [R_univ_pr]
  congr 1 <;> ext a <;> simp [Cascade.Answer.Field]

end Pair

/-! ## Part 3. Which answers survive reconstruction -/

section Preservation
variable {X ι Ω : Type} {L : ι → Type} {S : Set X} {r : ∀ i, X → L i}

/-- At every admitted case some single description settles the question `v` among admitted cases. -/
def LocallySettled (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

theorem image_subset_image_R_E (v : X → Ω) {A : Set X} (hA : A ⊆ S) :
    v '' A ⊆ v '' R S r (E r A) := Set.image_mono (le_R_E hA)

/-- **The answers of `v` survive reconstruction for every admitted family iff `v` is locally
settled.** -/
theorem preserves_all_iff (v : X → Ω) :
    (∀ A : Set X, A ⊆ S → v '' R S r (E r A) = v '' A) ↔ LocallySettled S r v := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    push_neg at hn
    choose a haS hai hav using hn
    have hA : Set.range a ⊆ S := by rintro _ ⟨i, rfl⟩; exact haS i
    have hx' : x ∈ R S r (E r (Set.range a)) :=
      ⟨hx, fun i => ⟨a i, ⟨i, rfl⟩, hai i⟩⟩
    have : v x ∈ v '' Set.range a := h _ hA ▸ ⟨x, hx', rfl⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := this
    exact hav j hj
  · intro hs A hA
    refine le_antisymm ?_ (image_subset_image_R_E v hA)
    rintro _ ⟨y, ⟨hyS, hy⟩, rfl⟩
    obtain ⟨i, hi⟩ := hs y hyS
    obtain ⟨a, haA, hae⟩ := hy i
    exact ⟨a, haA, hi a (hA haA) hae⟩

/-- A description that resolves `v` on `S` (release `Cascade.Observation.Resolves`) settles it at
every case: the uniform case of `LocallySettled`. -/
theorem locallySettled_of_resolves {i : ι} (h : Cascade.Observation.Resolves S (r i) v) :
    LocallySettled S r v :=
  fun x hx => ⟨i, fun a ha he => h a ha x hx he⟩

end Preservation

/-! ## Part 4. The release's two-bit examples read in this vocabulary -/

/-- The diagonal `{x₀ = x₁}` is not recovered from its marginals (release
`Cascade.Family.pair_field_strict`, `Cascade.Decomposition.corr_cross_query` use the same family). -/
theorem diag_not_recovered :
    R Set.univ pr (E pr ({p | p.1 = p.2} : Set (Bool × Bool))) ≠ {p | p.1 = p.2} := by
  intro h
  have : ((true, false) : Bool × Bool) ∈ R Set.univ pr (E pr ({p | p.1 = p.2} : Set (Bool × Bool))) := by
    rw [E_pr, mem_R_pr]
    exact ⟨trivial, ⟨(true, true), rfl, rfl⟩, ⟨(false, false), rfl, rfl⟩⟩
  rw [h] at this
  exact absurd this (by decide)

/-- …and the question `x₀ = x₁` loses its answer under that reconstruction. -/
theorem diag_answer_lost :
    (fun p : Bool × Bool => decide (p.1 = p.2)) '' R Set.univ pr (E pr {p | p.1 = p.2}) ≠
      (fun p : Bool × Bool => decide (p.1 = p.2)) '' {p | p.1 = p.2} := by
  intro h
  have hmem : false ∈ (fun p : Bool × Bool => decide (p.1 = p.2)) ''
      R Set.univ pr (E pr ({p | p.1 = p.2} : Set (Bool × Bool))) := by
    refine ⟨(true, false), ?_, rfl⟩
    rw [E_pr, mem_R_pr]
    exact ⟨trivial, ⟨(true, true), rfl, rfl⟩, ⟨(false, false), rfl, rfl⟩⟩
  rw [h] at hmem
  obtain ⟨⟨a, b⟩, hab, he⟩ := hmem
  simp only [Set.mem_setOf_eq] at hab
  subst hab; simp at he

end CE22
