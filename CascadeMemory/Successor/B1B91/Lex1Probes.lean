import Research.PointDetermination
import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly
import Cascade.Relational
import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.Rel

open B1B91 (ext ext_descent_iff)


/-!
# B1-B91 lexicographer-1 probes (research Lean, not adopted; Cascade 1.0.1)

Correspondences checked for the naming questions of B1-B91.  Each probe says which property of
the statement it preserves; none edits the corpus.
-/

namespace B1B91Lex
open Cascade.Observation Cascade.Sufficiency Cascade.Assembly

/-! ## 1. The pointwise predicate and its instances -/
section Pointwise
variable {M V A : Type}

/-- `Resolves D α f` is Mathlib's `Function.FactorsThrough`, restricted to `D`
(argument order: `FactorsThrough g f` = "g factors through f"). -/
theorem resolves_iff_factorsThrough (D : Set M) (α : M → V) (f : M → A) :
    Resolves D α f ↔ Function.FactorsThrough (fun m : D => f m) (fun m : D => α m) :=
  ⟨fun h a b e => h a a.2 b b.2 e, fun h m hm m' hm' e => @h ⟨m, hm⟩ ⟨m', hm'⟩ e⟩

/-- On the whole carrier, `Resolves` is kernel inclusion `Setoid.ker α ≤ Setoid.ker f`. -/
theorem resolves_univ_iff_ker_le (α : M → V) (f : M → A) :
    Resolves Set.univ α f ↔ Setoid.ker α ≤ Setoid.ker f :=
  ⟨fun h a b e => h a trivial b trivial e, fun h _ _ _ _ e => h e⟩

/-- `Recognizes` is `Resolves` at a `Prop` payload (needs `propext`). -/
theorem recognizes_iff_resolves (D : Set M) (α : M → V) (e : M → Prop) :
    Recognizes D α e ↔ Resolves D α e :=
  ⟨fun h m hm m' hm' hα => propext (h m hm m' hm' hα),
   fun h m hm m' hm' hα => by rw [h m hm m' hm' hα]⟩

/-- `RightSat` has no domain parameter: it is `Resolves` on the whole carrier at the row payload. -/
theorem rightSat_iff_resolves_univ {γ : Type} (h : M → V) (S : M → γ → Prop) :
    Cascade.Relational.RightSat h S ↔ Resolves Set.univ h (fun m => {c | S m c}) := by
  constructor
  · intro hs m _ m' _ e; ext c
    exact ⟨fun hc => hs m' m c e.symm hc, fun hc => hs m m' c e hc⟩
  · intro hr m m' c e hc
    have hrow : {c | S m c} = {c | S m' c} := hr m trivial m' trivial e
    have h2 : c ∈ {c | S m' c} := hc
    rw [← hrow] at h2; exact h2

/-- `LeftSat` (the forth condition) is `Resolves` on the whole carrier at the column payload. -/
theorem leftSat_iff_resolves_univ {α' : Type} (R : α' → M → Prop) (h : M → V) :
    Cascade.Relational.LeftSat R h ↔ Resolves Set.univ h (fun m => {a | R a m}) := by
  constructor
  · intro hs m _ m' _ e; ext a
    exact ⟨fun ha => hs a m m' ha e, fun ha => hs a m' m ha e.symm⟩
  · intro hr a m m' ha e
    have hcol : {a | R a m} = {a | R a m'} := hr m trivial m' trivial e
    have h2 : a ∈ {a | R a m} := ha
    rw [hcol] at h2; exact h2

/-- **`SuffOn` is not the same predicate.**  It carries a named decoder; its existential closure is
`Resolves` only when a decoder can be built.  Separating case: empty family, empty answer type,
inhabited view type. -/
theorem resolves_without_decoder :
    Resolves (∅ : Set Empty) (fun _ => ()) (fun e : Empty => e) ∧
      ¬ ∃ q' : Unit → Empty, SuffOn (∅ : Set Empty) (fun e : Empty => e) (fun _ => ()) q' :=
  ⟨fun m hm => absurd hm (Set.notMem_empty m), fun ⟨q', _⟩ => (q' ()).elim⟩

/-- Cache soundness (`cache_sound_iff`, right side) is literally `Resolves Set.univ`. -/
theorem cache_rhs_iff_resolves {K X W : Type} (κ : X → K) (val : X → W) :
    (∀ x y, κ x = κ y → val x = val y) ↔ Resolves Set.univ κ val :=
  ⟨fun h x _ y _ e => h x y e, fun h x y e => h x trivial y trivial e⟩

end Pointwise

/-! ## 2. The additive extension is Mathlib's relation image / bounded union -/
section Additive
variable {M X : Type}

theorem ext_eq_setRel_image (R : M → Set X) (Γ : Set M) :
    B1B91.ext R Γ = SetRel.image {p : M × X | p.2 ∈ R p.1} Γ := rfl

theorem ext_eq_biUnion (R : M → Set X) (Γ : Set M) :
    B1B91.ext R Γ = ⋃ m ∈ Γ, R m := by
  ext x; simp [B1B91.ext]

/-- RR-06's `outputs` (copied verbatim from `RECOVERIES/RR-06/Fields.lean` at
exp:f089b4dd) is `B1B91.ext` by `rfl`, so `every_image_iff` and `ext_descent_iff` have the same
statement up to unfolding. -/
def rr06Outputs (R : M → Set X) (G : Set M) : Set X := {a | ∃ m ∈ G, a ∈ R m}

theorem rr06Outputs_eq_ext : @rr06Outputs M X = @B1B91.ext M X := rfl

theorem rr06_statement_iff {V : Type} (D : Set M) (view : M → V) (R : M → Set X) :
    ((∀ G ⊆ D, ∀ H ⊆ D, view '' G = view '' H → rr06Outputs R G = rr06Outputs R H) ↔
      ∀ m ∈ D, ∀ n ∈ D, view m = view n → R m = R n) :=
  B1B91.ext_descent_iff

end Additive

/-! ## 3. B1A03 vs RR14C2 FD/MVD statements; amalgamation as fibre product -/
section FD
variable {M X Y I : Type} {Γ : Set M}

/-- RR14C2's `FDout`, copied verbatim (exp:2c254893, `RECOVERIES/RR-14/Critic2.lean`). -/
def FDout (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m'
def FDins (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.ins m = S.ins m'

/-- B1A03's hypothesis `Resolves Γ (val S) S.out` is `FDout S` by `Iff.rfl`. -/
theorem fdout_iff_resolves (S : PreSurgery Γ X Y I) : FDout S ↔ Resolves Γ (val S) S.out := Iff.rfl

/-- `FDins` is `Resolves Γ (val S) S.ins`; B1A03 has no counterpart of `amalg_of_fdins`. -/
theorem fdins_iff_resolves (S : PreSurgery Γ X Y I) : FDins S ↔ Resolves Γ (val S) S.ins := Iff.rfl

/-- The common `prodS` (both files define it with the same term). -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- RR14C2's `prod_amalg_no_fd` has one more conjunct than B1A03's `amalg_without_fd`. -/
theorem prod_no_fdins : ¬ FDins prodS := fun h => by
  have := h (true, true) trivial (false, true) trivial rfl
  simp [prodS] at this

/-- **Amalgamation is "the family's pair image is the fibre product of its part images over the
interface"** (the adopted `join`; cf. `Form.Pres.Open.Cut.fibre_product`, `Tree.cut_image`).
In categorical terms: the square (Γ ⇉ ins''Γ, out''Γ ⇉ I) is a weak pullback. -/
theorem amalg_iff_image_eq_join (S : PreSurgery Γ X Y I) :
    Amalg S ↔ (fun m => (S.ins m, S.out m)) '' Γ =
      join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  constructor
  · intro hA
    ext ⟨x, y⟩; constructor
    · rintro ⟨m, hm, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, e⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' e
      refine ⟨m'', hm'', ?_⟩
      show (S.ins m'', S.out m'') = (S.ins m, S.out m')
      rw [e1, e2]
  · intro h m hm m' hm' e
    have : (S.ins m, S.out m') ∈ join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) :=
      ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, e⟩
    rw [← h] at this
    obtain ⟨m'', hm'', he⟩ := this
    simp only [Prod.mk.injEq] at he
    exact ⟨m'', hm'', he.1, he.2⟩

end FD
end B1B91Lex
