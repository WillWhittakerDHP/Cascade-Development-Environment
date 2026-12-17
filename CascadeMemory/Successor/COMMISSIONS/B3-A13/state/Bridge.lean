import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Views
import COMMISSIONS.«B3-A13».state.Replacement
import Mathlib.Data.Set.Card

open B3A13.Change (before lawful present)


/-!
# B3-A13 · Bridge: the critic's sharpened theorems on the modules' own definitions (RR-15)

Added in RR-15 (retrospective recovery, Cascade 1.0.1, build 1.0.1+lean4.36.0).  Nothing here is
adopted.  The B3-A13 critic probe (`critic/CriticProbe.lean`) restated the definitions it needed
rather than importing the modules, so its theorems concerned copies.  This file proves the same
statements about `B3A13.Change`, `B3A13.Views` and `B3A13.Replacement` themselves, so a record can
cite one set of declarations.  Proofs follow the probe's.
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

/-- Change explains every narrowing that revision explains exactly when the law is reflexive.
Sufficiency is the probe's theorem; necessity (RR-17 critic-1, jj4awee5 §3) is read at a
singleton.  `change_explains_of_revision_fails_irrefl` (`ChangeReplacementBoundaries`) is the
empty-law instance of the failure. -/
theorem change_explains_revision_iff_refl (τ : W → W → Prop) :
    (∀ A B : Set W, (∃ φ, revise A φ = B) → ∃ φ, update τ A φ = B) ↔ ∀ w, τ w w := by
  constructor
  · intro h w
    obtain ⟨φ, hφ⟩ := h {w} {w} ⟨{w}, by simp [revise]⟩
    have : w ∈ update τ {w} φ := by rw [hφ]; rfl
    obtain ⟨⟨v, hv, ht⟩, -⟩ := this
    rw [Set.mem_singleton_iff] at hv
    subst hv; exact ht
  · rintro hr A B ⟨φ, rfl⟩
    refine ⟨A ∩ φ, ?_⟩
    ext w
    constructor
    · intro hw; exact hw.2
    · intro hw; exact ⟨⟨w, hw.1, hr w⟩, hw⟩

/-- `revise` (expansion) is pointwise as well as `update`. -/
theorem revise_union (A B φ : Set W) : revise (A ∪ B) φ = revise A φ ∪ revise B φ :=
  Set.union_inter_distrib_right A B φ

/-- **The present determines the effect of every later ground about the past exactly when the law
is backward-deterministic.** -/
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
    simp only [before, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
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

/-- The book-and-magazine law is not backward-deterministic: this is exactly why
`Table.present_forgets_past` can occur under it. -/
theorem Table.onlyBook_not_backward :
    ¬ ∀ w v w' : Table.C, Table.onlyBook w w' → Table.onlyBook v w' → w = v := by
  intro h
  have := h (true, false) (false, false) (true, false) rfl rfl
  simp at this

end B3A13.Change

namespace B3A13.Views

variable {W ι : Type} {L : ι → Type}

/-- Isolation injects the admissible conditions into the disjoint union of the vocabularies. -/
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

/-- **Cost of separation**: a separating family of views has at least `|S|` local values in all. -/
theorem separates_card [Finite W] [Finite ι] [∀ i, Finite (L i)] (S : Set W)
    (v : ∀ i, W → L i) (h : Separates S v) : S.ncard ≤ Nat.card (Σ i, L i) := by
  obtain ⟨f, hf⟩ := isolating_injects S v ((separates_iff_isolating S v).mp h)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

end B3A13.Views

namespace B3A13.Replacement

variable {R K V : Type}

/-- Repair addressed to a role: repair whatever constituent fills `r`. -/
def repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) : Config R K V :=
  repair (σ.occ r) v σ

/-- Role-addressed repair does not commute with installation. -/
theorem repairRole_install_not_comm :
    repairRole () true (install () 1 Pump.start) ≠ install () 1 (repairRole () true Pump.start) := by
  intro h
  have := congrArg (fun σ : Pump.Cfg => σ.cond 0) h
  simp [repairRole, repair, install, Pump.start] at this

/-- **Under {repair, install}, one step of role observation separates configurations**: the full
configuration (occupancy, conditions) is the coarsest sufficient summary. -/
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

/-- Under repairs alone, a constituent on the shelf is invisible at role level. -/
theorem shelf_invisible_under_repairs [DecidableEq K] (σ σ' : Config R K V)
    (ho : σ.occ = σ'.occ) (hc : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r))
    (w : List (K × V)) : roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil =>
    funext r; have := hc r
    simp only [runRepairs, roleState, List.foldl, Function.comp]; rw [← ho]; exact this
  | cons kv w ih =>
    apply ih (repair kv.1 kv.2 σ) (repair kv.1 kv.2 σ') (by simp [repair, ho])
    intro r
    simp only [repair]
    by_cases h : σ.occ r = kv.1
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hc r

/-- The pump's repaired and replaced configurations differ in occupancy, so the shelf lemma does not
apply to them: a single constituent repair already separates them (`Pump.role_state_insufficient`).
In the pump, constituent-addressed repairs and installations each separate the two histories. -/
theorem Pump.repaired_replaced_occ_ne : Pump.repaired.occ ≠ Pump.replaced.occ := by
  intro h
  have := congrFun h ()
  simp [Pump.repaired, Pump.replaced, repair, install, Pump.start] at this

end B3A13.Replacement
