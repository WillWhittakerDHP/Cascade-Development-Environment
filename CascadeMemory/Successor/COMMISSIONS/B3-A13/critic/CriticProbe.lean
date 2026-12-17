import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Cascade.Answer.Field

/-!
# B3-A13 critic probe

Independent probe of `COMMISSIONS/B3-A13/state/{Change,Views,Replacement}.lean`.  Self-contained:
the few definitions needed are restated verbatim (same bodies) so the probe does not depend on the
reviewed files' build path.  Nothing here is adopted.

* §1 Change: the module's `revise` is pointwise too; a revision with a fallback is not; change
  explains every narrowing under a reflexive law; dated but *conflicting* grounds remain
  order-dependent under a recency revision; **the present is a sufficient summary for later
  revisions of the past exactly when the law is backward-deterministic** (`present_sufficient_iff`).
* §2 Views: separation forces an injection `S ↪ Σ i, L i` (cost bound); **two views glue for every
  compatible pair exactly when their square is a weak pullback** (`glue_two_iff`); a three-point
  carrier and the module's own `Coupled` law both break two-view gluing.
* §3 Replacement: `install` can create double occupancy; role-addressed repair does not commute with
  installation; under {repair, install} one step of role observation separates configurations
  (the configuration is the Nerode state); under repairs alone a shelf spare is invisible.
-/

set_option autoImplicit false

namespace B3A13.CriticProbe

/-! ## §1 Change -/
section Change
variable {W : Type}

def post (τ : W → W → Prop) (A : Set W) : Set W := {w' | ∃ w ∈ A, τ w w'}
def revise (A φ : Set W) : Set W := A ∩ φ
def update (τ : W → W → Prop) (A φ : Set W) : Set W := post τ A ∩ φ
def lawful (τ : W → W → Prop) : Set (W × W) := {h | τ h.1 h.2}
def before (A : Set W) : Set (W × W) := {h | h.1 ∈ A}
def present (H : Set (W × W)) : Set W := Prod.snd '' H

/-- **The module's `revise` is also pointwise** (KM U8 holds for it), so "update is pointwise,
revision is not" cannot be what separates them in this model; `revise` is AGM *expansion*. -/
theorem revise_union (A B φ : Set W) : revise (A ∪ B) φ = revise A φ ∪ revise B φ :=
  Set.union_inter_distrib_right A B φ

open Classical in
/-- A revision with a fallback when the new ground is inconsistent with the old attribution
(full-meet revision on possibility sets). -/
noncomputable def reviseFB (A φ : Set W) : Set W := if (A ∩ φ).Nonempty then A ∩ φ else φ

/-- **A revision with a fallback is not pointwise.**  This is where KM revision and update differ. -/
theorem reviseFB_not_pointwise :
    reviseFB ({0, 1} : Set (Fin 3)) {1, 2} ≠ reviseFB {0} {1, 2} ∪ reviseFB {1} {1, 2} := by
  have h1 : ({0, 1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  have h2 : ({0} ∩ {1, 2} : Set (Fin 3)) = ∅ := by ext x; fin_cases x <;> simp
  have h3 : ({1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  simp only [reviseFB, h1, h2, h3, Set.singleton_nonempty, if_true, Set.not_nonempty_empty,
    if_false]
  intro h
  have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := by rw [h]; simp
  simp at this

/-- **Under a reflexive law, change explains every narrowing that revision explains**: a present
attribution can never refute "the subject changed" in favour of "only our grounds changed". -/
theorem change_explains_of_revision (τ : W → W → Prop) (hr : ∀ w, τ w w) (A B : Set W)
    (h : ∃ φ, revise A φ = B) : ∃ φ, update τ A φ = B := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨A ∩ φ, ?_⟩
  ext w
  constructor
  · intro hw; exact hw.2
  · intro hw; exact ⟨⟨w, hw.1, hr w⟩, hw⟩

/-- **Dated grounds that conflict are still order-dependent** under a revision that must accept the
latest ground.  Both grounds concern the *earlier* time, so dating does not remove the order
dependence; it is A10's "we were wrong", which needs a resolution policy. -/
theorem dated_conflict_order_dependent :
    reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {true}))
        (before {false}) ≠
      reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {false})) (before {true}) := by
  have ne : ∀ b : Bool, ((Set.univ : Set (Bool × Bool)) ∩ before {b}).Nonempty :=
    fun b => ⟨(b, b), trivial, rfl⟩
  have em1 : (before {true} ∩ before {false} : Set (Bool × Bool)) = ∅ := by
    ext ⟨x, y⟩; cases x <;> simp [before]
  have em2 : (before {false} ∩ before {true} : Set (Bool × Bool)) = ∅ := by
    ext ⟨x, y⟩; cases x <;> simp [before]
  have hT : reviseFB (Set.univ : Set (Bool × Bool)) (before {true}) = before {true} := by
    rw [reviseFB, if_pos (ne true), Set.univ_inter]
  have hF : reviseFB (Set.univ : Set (Bool × Bool)) (before {false}) = before {false} := by
    rw [reviseFB, if_pos (ne false), Set.univ_inter]
  rw [hT, hF, reviseFB, reviseFB, em1, em2]
  simp only [Set.not_nonempty_empty, if_false]
  intro h
  have : ((false, false) : Bool × Bool) ∈ before ({true} : Set Bool) := by
    rw [← h]; rfl
  simp [before] at this

/-- **Exact condition for the present to retain what later revisions of the past need.**
Over history attributions admitted by a fixed law `τ`, the present projection determines the
present effect of every ground about the earlier time iff `τ` is backward-deterministic (no two
earlier conditions lead to one later condition). -/
theorem present_sufficient_iff (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w v w' hw hv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have := h {(w, w')} {(v, w')} (by simpa [lawful] using hw) (by simpa [lawful] using hv) hp {w}
    have hm : w' ∈ present ({(w, w')} ∩ before {w}) := ⟨(w, w'), ⟨rfl, rfl⟩, rfl⟩
    rw [this] at hm
    obtain ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩ := hm
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
    simp only [before, Set.mem_setOf_eq, Set.mem_singleton_iff] at ha
    rw [hab.1] at ha; exact ha.symm
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) ⊆ present (H' ∩ before ψ) := by
      intro H H' hH hH' hp ψ x hx
      obtain ⟨⟨w, w'⟩, ⟨hwH, hwψ⟩, rfl⟩ := hx
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e : w = v := hb w v _ (hH hwH) (hH' hvH)
      subst e
      exact ⟨(w, w''), ⟨hvH, hwψ⟩, rfl⟩
    intro H H' hH hH' hp ψ
    exact Set.Subset.antisymm (key H H' hH hH' hp ψ) (key H' H hH' hH hp.symm ψ)

/-- The module's `onlyBook` law is not backward-deterministic, which is all that
`Table.present_forgets_past` exhibits. -/
theorem onlyBook_not_backward :
    ¬ ∀ w v w' : Bool × Bool, (w'.2 = w.2) → (w'.2 = v.2) → w = v := by
  intro h
  have := h (true, false) (false, false) (true, false) rfl rfl
  simp at this

end Change

/-! ## §2 Views -/
section Views
open Cascade.Answer
variable {W ι : Type} {L : ι → Type}

def profile (v : ∀ i, W → L i) (G : Set W) : ∀ i, Set (L i) := fun i => Field G (v i)
def Separates (S : Set W) (v : ∀ i, W → L i) : Prop :=
  ∀ G G' : Set W, G ⊆ S → G' ⊆ S → profile v G = profile v G' → G = G'
def Isolates (S : Set W) (v : ∀ i, W → L i) (w : W) : Prop :=
  ∃ i, ∀ w' ∈ S, v i w' = v i w → w' = w

/-- **Isolation forces an injection of the admissible conditions into the disjoint union of the
local vocabularies.**  With the module's `separates_iff_isolating`, a separating family of views
must have at least `|S|` local values in total: Boolean readings must number at least `|S| / 2`,
i.e. at least `2^(n-1)` for `n` free Boolean constituents, against `n` coordinates for merely
identifying the condition. -/
theorem isolating_injects (S : Set W) (v : ∀ i, W → L i) (h : ∀ w ∈ S, Isolates S v w) :
    ∃ f : S → Σ i, L i, Function.Injective f := by
  choose c hc using h
  refine ⟨fun w => ⟨c w.1 w.2, v (c w.1 w.2) w.1⟩, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  obtain ⟨hi, hv⟩ := Sigma.mk.inj_iff.mp hxy
  simp only at hi hv
  have e : v (c y hy) x = v (c y hy) y := by
    have := hv; revert this; rw [hi]; intro e; exact eq_of_heq e
  exact Subtype.ext (hc y hy x hx e)

theorem isolating_card [Finite W] [Finite ι] [∀ i, Finite (L i)] (S : Set W)
    (v : ∀ i, W → L i) (h : ∀ w ∈ S, Isolates S v w) :
    S.ncard ≤ Nat.card (Σ i, L i) := by
  obtain ⟨f, hf⟩ := isolating_injects S v h
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

/-- **Two-view gluing is the weak-pullback condition.**  Given a common coarsening
`f₁ ∘ v₁ = f₂ ∘ v₂` (the "overlap"), every pair of individually realisable local attributions
agreeing on the overlap is the profile of some admissible attribution iff every pair of admissible
conditions agreeing on the overlap is matched by one admissible condition.  A12's `glue_two` is
the case of restrictions of a free product, and A12 `Hiding.bc_iff_weakPullback` is the same
condition. -/
theorem glue_two_iff {L₁ L₂ L₀ : Type} (S : Set W) (v₁ : W → L₁) (v₂ : W → L₂) (f₁ : L₁ → L₀)
    (f₂ : L₂ → L₀) :
    (∀ (e₁ : Set L₁) (e₂ : Set L₂), e₁ ⊆ v₁ '' S → e₂ ⊆ v₂ '' S → f₁ '' e₁ = f₂ '' e₂ →
        ∃ G ⊆ S, v₁ '' G = e₁ ∧ v₂ '' G = e₂) ↔
      (∀ x ∈ S, ∀ y ∈ S, f₁ (v₁ x) = f₂ (v₂ y) → ∃ z ∈ S, v₁ z = v₁ x ∧ v₂ z = v₂ y) := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨G, hG, h1, h2⟩ := h {v₁ x} {v₂ y} (by simpa using ⟨x, hx, rfl⟩)
      (by simpa using ⟨y, hy, rfl⟩) (by simp [hxy])
    have : v₁ x ∈ v₁ '' G := h1 ▸ rfl
    obtain ⟨z, hz, hzx⟩ := this
    have : v₂ z ∈ ({v₂ y} : Set L₂) := h2 ▸ ⟨z, hz, rfl⟩
    exact ⟨z, hG hz, hzx, this⟩
  · intro h e₁ e₂ h1 h2 hc
    refine ⟨{z | z ∈ S ∧ v₁ z ∈ e₁ ∧ v₂ z ∈ e₂}, fun z hz => hz.1, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.1
      · intro l hl
        obtain ⟨x, hx, rfl⟩ := h1 hl
        have : f₁ (v₁ x) ∈ f₂ '' e₂ := hc ▸ ⟨v₁ x, hl, rfl⟩
        obtain ⟨m, hm, hfm⟩ := this
        obtain ⟨y, hy, rfl⟩ := h2 hm
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfm.symm
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzx⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
      · intro m hm
        obtain ⟨y, hy, rfl⟩ := h2 hm
        have : f₂ (v₂ y) ∈ f₁ '' e₁ := hc.symm ▸ ⟨v₂ y, hm, rfl⟩
        obtain ⟨l, hl, hfl⟩ := this
        obtain ⟨x, hx, rfl⟩ := h1 hl
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfl
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzy⟩

/-- **Two non-permuting partitions of three conditions do not glue**, although their only common
coarsening is trivial, so every pair of nonempty local attributions "agrees on the overlap". -/
theorem three_no_glue :
    ¬ ∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
      (fun _ : Bool => ()) (decide (x = 2)) = (fun _ : Bool => ()) (decide (y = 0)) →
      ∃ z ∈ (Set.univ : Set (Fin 3)), decide (z = 2) = decide (x = 2) ∧
        decide (z = 0) = decide (y = 0) := by
  intro h
  obtain ⟨z, -, h1, h2⟩ := h 2 trivial 0 trivial rfl
  fin_cases z <;> simp_all

/-- **The module's own `Coupled` law breaks two-organization gluing.**  On `S = {g | g 0 = g 1}`
the two single-constituent organizations have an empty overlap, so A12's compatibility holds for
"constituent 0 is true" and "constituent 1 is false"; no admissible condition matches them. The law
that makes `{0}` sufficient (`Coupled.separates`) is the same law that destroys `glue_two`. -/
theorem coupled_no_glue :
    ¬ ∀ x ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)), ∀ y ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)),
      (fun _ : Bool => ()) (x 0) = (fun _ : Bool => ()) (y 1) →
      ∃ z ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)), z 0 = x 0 ∧ z 1 = y 1 := by
  intro h
  obtain ⟨z, hz, h1, h2⟩ := h (fun _ => true) rfl (fun _ => false) rfl rfl
  simp only [Set.mem_setOf_eq] at hz
  rw [hz, h2] at h1; exact Bool.false_ne_true h1

end Views

/-! ## §3 Replacement -/
section Replacement
variable {R K V : Type}

structure Config (R K V : Type) where
  occ : R → K
  cond : K → V

def roleState (σ : Config R K V) : R → V := σ.cond ∘ σ.occ
def repair [DecidableEq K] (k : K) (v : V) (σ : Config R K V) : Config R K V :=
  ⟨σ.occ, Function.update σ.cond k v⟩
def install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) : Config R K V :=
  ⟨Function.update σ.occ r k, σ.cond⟩

/-- **`install` does not evict**: one pump can come to occupy two roles. -/
theorem install_double_occupancy :
    let σ : Config Bool (Fin 2) Bool := ⟨fun r => if r then 1 else 0, fun _ => true⟩
    Function.Injective σ.occ ∧ ¬ Function.Injective (install true 0 σ).occ := by
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp_all
  · exact absurd (h (a₁ := true) (a₂ := false) (by simp [install])) (by decide)

/-- Repair addressed to a **role** (what a work order usually records): repair whatever fills `r`. -/
def repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) : Config R K V :=
  repair (σ.occ r) v σ

/-- **Role-addressed repair does not commute with installation**: commutation in the module is a
property of constituent-addressed operations, not of "condition versus organization". -/
theorem repairRole_install_not_comm :
    let start : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![false, true]⟩
    repairRole () true (install () 1 start) ≠ install () 1 (repairRole () true start) := by
  intro start h
  have := congrArg (fun σ : Config Unit (Fin 2) Bool => σ.cond 0) h
  simp [repairRole, repair, install, start] at this

/-- **Under {repair, install}, one step of role observation separates configurations**: the full
configuration is the coarsest sufficient summary (A10's `Fut` collapses to equality). -/
theorem one_step_separates [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) (h0 : roleState σ = roleState σ')
    (hrep : ∀ k v, roleState (repair k v σ) = roleState (repair k v σ'))
    (hins : ∀ r k, roleState (install r k σ) = roleState (install r k σ')) : σ = σ' := by
  have hc : σ.cond = σ'.cond := by
    funext k
    have := congrFun (hins r₀ k) r₀
    simpa [roleState, install] using this
  have ho : σ.occ = σ'.occ := by
    funext r
    by_contra hne
    obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
    have h1 := congrFun (hrep (σ.occ r) v) r
    have h2 := congrFun h0 r
    simp only [roleState, repair, Function.comp, Function.update_self] at h1 h2
    rw [Function.update_of_ne (Ne.symm hne), ← hc] at h1
    rw [← hc] at h2
    exact hv (h2.trans h1.symm).symm
  cases σ; cases σ'; simp_all

/-- Run a sequence of constituent repairs. -/
def runRepairs [DecidableEq K] (σ : Config R K V) (w : List (K × V)) : Config R K V :=
  w.foldl (fun s kv => repair kv.1 kv.2 s) σ

/-- **Under repairs alone, the condition of a constituent on the shelf is invisible**: two
configurations with the same occupancy and the same conditions on occupied constituents agree at
role level after every sequence of repairs.  What must be attributed depends on the operation
class, not on the components. -/
theorem shelf_invisible_under_repairs [DecidableEq K] (σ σ' : Config R K V)
    (ho : σ.occ = σ'.occ) (hc : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r))
    (w : List (K × V)) : roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil => funext r; have := hc r; simp only [runRepairs, roleState, List.foldl, Function.comp]; rw [← ho]; exact this
  | cons kv w ih =>
    apply ih (repair kv.1 kv.2 σ) (repair kv.1 kv.2 σ') (by simp [repair, ho])
    intro r
    simp only [repair]
    by_cases h : σ.occ r = kv.1
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hc r

end Replacement

end B3A13.CriticProbe

#print axioms B3A13.CriticProbe.present_sufficient_iff
#print axioms B3A13.CriticProbe.glue_two_iff
#print axioms B3A13.CriticProbe.isolating_card
#print axioms B3A13.CriticProbe.one_step_separates
#print axioms B3A13.CriticProbe.shelf_invisible_under_repairs
#print axioms B3A13.CriticProbe.dated_conflict_order_dependent
#print axioms B3A13.CriticProbe.repairRole_install_not_comm
#print axioms B3A13.CriticProbe.coupled_no_glue
#print axioms B3A13.CriticProbe.three_no_glue
#print axioms B3A13.CriticProbe.reviseFB_not_pointwise
