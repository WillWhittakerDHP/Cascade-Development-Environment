import Mathlib
import CascadeMemory.Assembly.Ports.Translation
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

open Cascade.Assembly.Ports (Latent Quantity Quantity.eval base pressure)
open Cascade.Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons)

/-!
# The least translation of labelled report states (future equivalence)

A report state is a finite list of labelled literals over a type `X` of latent
points; its family is the set of points of a fixed base `B` satisfying every
literal; its observation is the image of the family under a fixed `π : X → Y`.
Operations: accept a content (`acc`), accept its negation (`neg`), withdraw a
label (`wd`, removes every literal carrying that label).  Future equivalence
(`Fut`) is equal observation after every finite word over an alphabet: `Withdrawal.Ledgers.EntryLedger.Fut` for the
operations `step`.

* `fut_iff_withdrawals`: if the finite conjunctions of the sets that the alphabet lets one add (`tests`) separate
  families (`Separating`), `Fut` is equality of the families after every finite withdrawal that the alphabet allows;
  that equal families give `Fut` needs no separation (`fut_of_withdrawals`).
* `fut_iff_obs_withdrawals`: if these sets speak only of what is observed, `Fut` is equality of the observations after
  the withdrawals.
* `fut_menu_iff`, `fut_menu_iff_obs`: the same when contents are accepted or denied from one set `C` under any label and
  the labels in `Λ` can be withdrawn (`Menu C Λ`).

Contents separate latent families exactly when every point of the base satisfies one that no other point of the base
with the same observation satisfies (`separating_iff`); so contents that include every fibre of a map injective
together with `π` separate (`separating_of_fibres`).  On the pressure path of `Cascade.Assembly.Ports` readings of any
one node do, with `π = Prod.snd` (`pressure_node_separating`).  Repeating a literal under its own label changes no
future (`fut_cons_of_dup`).
-/

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

/-! ## General setting -/

section General

variable {X Y L : Type*}

/-- A labelled literal: a content (a set of latent points) with a polarity. -/
structure Lit (L X : Type*) where
  label : L
  φ : Set X
  pol : Bool

/-- Where a literal holds: its content if positive, the complement if negative. -/
def Lit.holds (t : Lit L X) : Set X := if t.pol then t.φ else t.φᶜ

/-- A report state. -/
abbrev State (L X : Type*) := List (Lit L X)

/-- The family of a state: points of `B` satisfying every literal. -/
def Fam (B : Set X) (S : State L X) : Set X := {x | x ∈ B ∧ ∀ t ∈ S, x ∈ t.holds}

/-- The observation of a state: the `π`-image of its family. -/
def obs (B : Set X) (π : X → Y) (S : State L X) : Set Y := π '' Fam B S

/-- Operations on report states. -/
inductive Op (L X : Type*)
  | acc (l : L) (φ : Set X)
  | neg (l : L) (φ : Set X)
  | wd (l : L)

variable [DecidableEq L]

/-- One operation. `acc`/`neg` add a literal; `wd l` removes every literal labelled `l`. -/
def step : Op L X → State L X → State L X
  | .acc l φ, S => ⟨l, φ, true⟩ :: S
  | .neg l φ, S => ⟨l, φ, false⟩ :: S
  | .wd l, S => S.filter (fun t => decide (t.label ≠ l))

theorem step_acc (l : L) (φ : Set X) (S : State L X) : step (.acc l φ) S = ⟨l, φ, true⟩ :: S := rfl

theorem step_neg (l : L) (φ : Set X) (S : State L X) : step (.neg l φ) S = ⟨l, φ, false⟩ :: S := rfl

theorem step_wd (l : L) (S : State L X) : step (.wd l) S = S.filter (fun t => decide (t.label ≠ l)) := rfl

/-- Run a word, left to right. -/
abbrev run (w : List (Op L X)) (S : State L X) : State L X := runOps (fun S o => step o S) S w

/-- Future equivalence for the alphabet `A`:
every finite word over `A` yields equal observations. -/
abbrev Fut (B : Set X) (π : X → Y) (A : Op L X → Prop) (S S' : State L X) : Prop :=
  Withdrawal.Ledgers.EntryLedger.Fut (fun S o => step o S) (obs B π) {o | A o} S S'

/-- Accept or deny contents in `C` under any label; withdraw labels in `Λ`. -/
def Menu (C : Set (Set X)) (Λ : Set L) : Op L X → Prop
  | .acc _ φ => φ ∈ C
  | .neg _ φ => φ ∈ C
  | .wd l => l ∈ Λ

/-- The sets on which some literal that `A` lets one add holds. -/
def tests (A : Op L X → Prop) : Set (Set X) := {φ | ∃ l, A (.acc l φ) ∨ A (.neg l φᶜ)}

/-- The conjunctions of finitely many contents. -/
def FiniteMeets (C : Set (Set X)) : Set (Set X) :=
  {φ | ∃ s : List (Set X), (∀ ψ ∈ s, ψ ∈ C) ∧ φ = {x | ∀ ψ ∈ s, x ∈ ψ}}

/-- `C` separates families through `π`: the `π`-images of `F ∩ φ`, `φ ∈ C`,
determine any family `F ⊆ B`. -/
def Separating (B : Set X) (C : Set (Set X)) (π : X → Y) : Prop :=
  ∀ F F' : Set X, F ⊆ B → F' ⊆ B →
    (∀ φ ∈ C, π '' (F ∩ φ) = π '' (F' ∩ φ)) → F = F'

/-- Remove every literal whose label lies in `W`. -/
def remove (S : State L X) (W : Finset L) : State L X :=
  S.filter (fun t => decide (t.label ∉ W))

@[simp] lemma mem_remove (S : State L X) (W : Finset L) (t : Lit L X) :
    t ∈ remove S W ↔ t ∈ S ∧ t.label ∉ W := by
  simp [remove]

/-- Labels withdrawn somewhere in a word. -/
def wdSet : List (Op L X) → Finset L
  | [] => ∅
  | .wd l :: w => insert l (wdSet w)
  | .acc _ _ :: w => wdSet w
  | .neg _ _ :: w => wdSet w

/-- Literals added by a word and not withdrawn later in it. -/
def added : List (Op L X) → State L X
  | [] => []
  | .acc l φ :: w => (if l ∈ wdSet w then [] else [⟨l, φ, true⟩]) ++ added w
  | .neg l φ :: w => (if l ∈ wdSet w then [] else [⟨l, φ, false⟩]) ++ added w
  | .wd _ :: w => added w

theorem mem_run (w : List (Op L X)) (S : State L X) (t : Lit L X) :
    t ∈ run w S ↔ (t ∈ S ∧ t.label ∉ wdSet w) ∨ t ∈ added w := by
  induction w generalizing S with
  | nil => simp [runOps_nil, wdSet, added]
  | cons o w ih =>
    cases o with
    | acc l φ =>
      simp only [runOps_cons, step_acc, ih, wdSet, added, List.mem_cons, List.mem_append]
      by_cases hl : l ∈ wdSet w
      · simp only [hl, if_true, List.not_mem_nil, false_or]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact absurd hl h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr h
        · rintro (⟨h, h'⟩ | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inr h
      · simp only [hl, if_false, List.mem_singleton]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr h)
        · rintro (⟨h, h'⟩ | rfl | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inl ⟨Or.inl rfl, hl⟩
          · exact Or.inr h
    | neg l φ =>
      simp only [runOps_cons, step_neg, ih, wdSet, added, List.mem_cons, List.mem_append]
      by_cases hl : l ∈ wdSet w
      · simp only [hl, if_true, List.not_mem_nil, false_or]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact absurd hl h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr h
        · rintro (⟨h, h'⟩ | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inr h
      · simp only [hl, if_false, List.mem_singleton]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr h)
        · rintro (⟨h, h'⟩ | rfl | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inl ⟨Or.inl rfl, hl⟩
          · exact Or.inr h
    | wd l =>
      simp only [runOps_cons, step_wd, ih, wdSet, added, List.mem_filter, Finset.mem_insert,
        decide_eq_true_eq]
      tauto

/-- The constraint set of the added literals (no base). -/
def addedSet (w : List (Op L X)) : Set X := {x | ∀ t ∈ added w, x ∈ t.holds}

theorem Fam_run (B : Set X) (w : List (Op L X)) (S : State L X) :
    Fam B (run w S) = Fam B (remove S (wdSet w)) ∩ addedSet w := by
  ext x
  simp only [Fam, addedSet, Set.mem_inter_iff, Set.mem_setOf_eq, mem_run, mem_remove]
  constructor
  · rintro ⟨hB, h⟩
    exact ⟨⟨hB, fun t ht => h t (Or.inl ht)⟩, fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨⟨hB, h1⟩, h2⟩
    refine ⟨hB, fun t ht => ?_⟩
    rcases ht with ht | ht
    · exact h1 t ht
    · exact h2 t ht

omit [DecidableEq L] in
lemma Fam_subset (B : Set X) (S : State L X) : Fam B S ⊆ B := fun _ hx => hx.1

@[simp] lemma remove_empty (S : State L X) : remove S ∅ = S := by
  simp [remove]

section Futures
variable {B : Set X} {π : X → Y} {A : Op L X → Prop} {S S' : State L X}

theorem wd_of_mem_wdSet {w : List (Op L X)} (hw : ∀ o ∈ w, A o) {l : L} (h : l ∈ wdSet w) : A (.wd l) := by
  induction w with
  | nil => simp [wdSet] at h
  | cons o w ih =>
    have ih := ih fun o ho => hw o (.tail _ ho)
    cases o with
    | wd a =>
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [hw _ (.head _), ih h]
    | _ => exact ih h

theorem fut_of_withdrawals (h : ∀ W : Finset L, (∀ l ∈ W, A (.wd l)) → Fam B (remove S W) = Fam B (remove S' W)) :
    Fut B π A S S' := fun w hw => by simp only [obs, Fam_run, h _ fun _ => wd_of_mem_wdSet hw]

theorem fut_iff_withdrawals (hsep : Separating B (FiniteMeets (tests A)) π) :
    Fut B π A S S' ↔ ∀ W : Finset L, (∀ l ∈ W, A (.wd l)) → Fam B (remove S W) = Fam B (remove S' W) := by
  refine ⟨fun h W hW => hsep _ _ (Fam_subset B _) (Fam_subset B _) ?_, fut_of_withdrawals⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨w, hw, h₀, h₁⟩ : ∃ w : List (Op L X), (∀ o ∈ w, A o) ∧ wdSet w = ∅ ∧ addedSet w = {x | ∀ ψ ∈ s, x ∈ ψ} := by
    clear h; induction s with
    | nil => exact ⟨[], by simp, rfl, by simp [addedSet, added]⟩
    | cons φ s ih =>
      obtain ⟨w, hw, h₀, h₁⟩ := ih fun ψ hψ => hs ψ (.tail _ hψ)
      obtain ⟨l, hl | hl⟩ := hs φ (.head _)
      · refine ⟨.acc l φ :: w, List.forall_mem_cons.2 ⟨hl, hw⟩, h₀, ?_⟩
        ext x; have := Set.ext_iff.1 h₁ x; simp [addedSet, added, h₀, Lit.holds] at this ⊢
        rw [this]; exact fun _ => Iff.rfl
      · refine ⟨.neg l φᶜ :: w, List.forall_mem_cons.2 ⟨hl, hw⟩, h₀, ?_⟩
        ext x; have := Set.ext_iff.1 h₁ x; simp [addedSet, added, h₀, Lit.holds] at this ⊢
        rw [this]; exact fun _ => Iff.rfl
  have h₂ (ls : List L) : wdSet (ls.map .wd ++ w) = ls.toFinset ∧ added (ls.map .wd ++ w) = added w := by
    induction ls with
    | nil => simp [h₀]
    | cons a ls ih => simp [wdSet, added, ih]
  have := h (W.toList.map .wd ++ w) (by
    simp only [List.mem_append, List.mem_map, Finset.mem_toList]
    rintro _ (⟨a, ha, rfl⟩ | ho)
    exacts [hW a ha, hw _ ho])
  have e : addedSet (W.toList.map .wd ++ w) = {x | ∀ ψ ∈ s, x ∈ ψ} := by rw [← h₁]; simp [addedSet, h₂]
  simpa [obs, Fam_run, h₂, e] using this

theorem fut_iff_obs_withdrawals (hC : ∀ φ ∈ tests A, ∃ ψ, φ = π ⁻¹' ψ) :
    Fut B π A S S' ↔ ∀ W : Finset L, (∀ l ∈ W, A (.wd l)) → obs B π (remove S W) = obs B π (remove S' W) := by
  constructor
  · intro h W hW
    have h₁ (ls : List L) : wdSet (ls.map (.wd (X := X))) = ls.toFinset ∧ added (ls.map (.wd (X := X))) = [] := by
      induction ls with
      | nil => simp [wdSet, added]
      | cons a ls ih => simp [wdSet, added, ih]
    have := h (W.toList.map .wd) (by simpa using hW)
    simpa [obs, Fam_run, h₁, addedSet] using this
  · intro h w hw
    have mem (t) (ht : t ∈ added w) : t.holds ∈ tests A := by
      clear h; induction w with
      | nil => cases ht
      | cons o w ih =>
        have ih := ih fun o ho => hw o (.tail _ ho)
        have ho := hw o (.head _)
        cases o <;> simp only [added, List.mem_append] at ht
        case wd => exact ih ht
        all_goals
          rcases ht with ht | ht
          · split_ifs at ht
            · cases ht
            · obtain rfl := List.mem_singleton.1 ht
              first | exact ⟨_, .inl ho⟩ | exact ⟨_, .inr (by simpa [Lit.holds] using ho)⟩
          · exact ih ht
    have hψ : addedSet w = π ⁻¹' (π '' addedSet w) :=
      (Set.subset_preimage_image _ _).antisymm fun y ⟨x, hx, e⟩ t ht => by
        obtain ⟨ψ, hψ⟩ := hC _ (mem t ht)
        have := hx t ht
        rw [hψ] at this ⊢; exact (e ▸ this : π y ∈ ψ)
    simp only [obs, Fam_run] at h ⊢
    rw [hψ, Set.image_inter_preimage, Set.image_inter_preimage, h _ fun _ => wd_of_mem_wdSet hw]

theorem subset_finiteMeets (C : Set (Set X)) : C ⊆ FiniteMeets C := fun φ hφ => ⟨[φ], by simpa using hφ, by simp⟩

theorem finiteMeets_mono {C C' : Set (Set X)} (h : C ⊆ C') : FiniteMeets C ⊆ FiniteMeets C' :=
  fun _ ⟨s, hs, e⟩ => ⟨s, fun ψ hψ => h (hs ψ hψ), e⟩

theorem Separating.mono {C C' : Set (Set X)} (h : Separating B C π) (hC : C ⊆ C') : Separating B C' π :=
  fun F F' hF hF' H => h F F' hF hF' fun φ hφ => H φ (hC hφ)

variable {C : Set (Set X)} {Λ : Set L}

theorem fut_menu_iff [Nonempty L] (hsep : Separating B (FiniteMeets C) π) :
    Fut B π (Menu C Λ) S S' ↔ ∀ W : Finset L, ↑W ⊆ Λ → Fam B (remove S W) = Fam B (remove S' W) :=
  fut_iff_withdrawals (hsep.mono (finiteMeets_mono fun _ hφ => ⟨Classical.arbitrary L, .inl hφ⟩))

theorem fut_menu_iff_obs (hC : ∀ φ ∈ C, ∃ ψ, φ = π ⁻¹' ψ) :
    Fut B π (Menu C Λ) S S' ↔ ∀ W : Finset L, ↑W ⊆ Λ → obs B π (remove S W) = obs B π (remove S' W) :=
  fut_iff_obs_withdrawals fun φ ⟨_, h⟩ => h.elim (hC φ) fun h =>
    (hC _ h).imp' compl fun ψ e => by rw [Set.preimage_compl, ← e, compl_compl]

theorem fut_menu_empty (h : Fam B S = Fam B S') : Fut B π (Menu C ∅) S S' :=
  fut_of_withdrawals fun W hW => by obtain rfl := Finset.eq_empty_of_forall_notMem hW; simpa using h

end Futures

theorem fut_cons_of_dup (B : Set X) (π : X → Y) (A : Op L X → Prop) (S : State L X)
    (t : Lit L X) (h : ∃ t' ∈ S, t'.label = t.label ∧ t'.holds ⊆ t.holds) :
    Fut B π A S (t :: S) := by
  obtain ⟨t', ht', hl, hsub⟩ := h
  refine fut_of_withdrawals fun W _ => ?_
  ext x
  simp only [Fam, Set.mem_setOf_eq, mem_remove, List.mem_cons]
  constructor
  · rintro ⟨hB, hx⟩
    refine ⟨hB, ?_⟩
    rintro u ⟨rfl | hu, hW⟩
    · exact hsub (hx t' ⟨ht', hl ▸ hW⟩)
    · exact hx u ⟨hu, hW⟩
  · rintro ⟨hB, hx⟩
    exact ⟨hB, fun u ⟨hu, hW⟩ => hx u ⟨Or.inr hu, hW⟩⟩

theorem separating_iff {B : Set X} {C : Set (Set X)} {π : X → Y} :
    Separating B C π ↔ ∀ x ∈ B, ∃ φ ∈ C, x ∈ φ ∧ ∀ y ∈ B, y ∈ φ → π y = π x → y = x := by
  constructor
  · intro h x hx
    by_contra! H
    have : {y | y ∈ B ∧ π y = π x} = {y | (y ∈ B ∧ π y = π x) ∧ y ≠ x} := by
      refine h _ _ (fun _ h => h.1) (fun _ h => h.1.1) fun φ hφ => (Set.Subset.antisymm ?_
        (Set.image_mono fun y hy => ⟨hy.1.1, hy.2⟩))
      rintro _ ⟨y, ⟨hy, hyφ⟩, rfl⟩
      by_cases e : y = x
      · obtain ⟨z, hz, hzφ, hπ, hne⟩ := H φ hφ (e ▸ hyφ)
        exact ⟨z, ⟨⟨⟨hz, hπ⟩, hne⟩, hzφ⟩, hπ.trans hy.2.symm⟩
      · exact ⟨y, ⟨⟨hy, e⟩, hyφ⟩, rfl⟩
    exact (this.subset ⟨hx, rfl⟩ : _ ∧ x ≠ x).2 rfl
  · intro H F F' hF hF' h
    have key : ∀ G G' : Set X, G ⊆ B → G' ⊆ B → (∀ φ ∈ C, π '' (G ∩ φ) = π '' (G' ∩ φ)) → G ⊆ G' := by
      intro G G' hG hG' h x hx
      obtain ⟨φ, hφ, hxφ, hu⟩ := H x (hG hx)
      obtain ⟨y, ⟨hy, hyφ⟩, hπ⟩ := (h φ hφ).subset ⟨x, ⟨hx, hxφ⟩, rfl⟩
      exact hu y (hG' hy) hyφ hπ ▸ hy
    exact (key F F' hF hF' h).antisymm (key F' F hF' hF fun φ hφ => (h φ hφ).symm)

theorem separating_of_fibres {Z : Type*} (B : Set X) (C : Set (Set X)) (π : X → Y)
    (σ : X → Z) (hinj : ∀ x y, σ x = σ y → π x = π y → x = y)
    (hC : ∀ z, {x | σ x = z} ∈ C) : Separating B C π :=
  separating_iff.2 fun x _ => ⟨_, hC (σ x), rfl, fun y _ h h' => hinj y x h h'⟩

end General

/-! ## The pressure instance -/

section Pressure

/-- Node-report contents `{pressure x k = r}`, together with `True`. -/
def nodeReports : Set (Set Latent) :=
  insert Set.univ {φ | ∃ k r, φ = {x | pressure x k = r}}

theorem pressure_node_separating (k : Fin 4) : Separating base {φ | ∃ r, φ = {x | pressure x k = r}} Prod.snd :=
  separating_of_fibres _ _ _ (pressure · k) (fun x y h₁ h₂ => Prod.ext (by fin_cases k <;> simpa [h₂] using h₁) h₂)
    fun r => ⟨r, rfl⟩

theorem pressure_separating : Separating base nodeReports Prod.snd :=
  (pressure_node_separating 0).mono fun _ ⟨r, h⟩ => .inr ⟨0, r, h⟩

end Pressure

/-! ## Two states with one family

On the pressure path `R` and `R''`, which repeats a report under a new label, have the same family.  Without withdrawal
they are future equivalent, and once labels can be withdrawn they are not. -/

section PressureStates

inductive Label | a | b | c | f
  deriving DecidableEq

/-- A positive labelled report `q = v`. -/
def rep (l : Label) (q : Quantity) (v : ℝ) : Lit Label Latent :=
  ⟨l, {x | q.eval x = v}, true⟩

def ra : Lit Label Latent := rep .a (.node 0) 60
def rb : Lit Label Latent := rep .b (.node 2) 20
def rc : Lit Label Latent := rep .c (.node 3) 8
def rf : Lit Label Latent := rep .f (.node 0) 60

def R : State Label Latent := [ra, rb, rc]
/-- `R` plus `f : node0 = 60` (duplicate support under a new label). -/
def R'' : State Label Latent := rf :: R

lemma mem_Fam_iff (S : State Label Latent) (x : Latent) :
    x ∈ Fam base S ↔ (∀ i, 0 ≤ x.2 i) ∧ ∀ t ∈ S, x ∈ t.holds := Iff.rfl

theorem Fam_R_eq_R'' : Fam base R = Fam base R'' := by
  ext x
  simp only [mem_Fam_iff, R, R'', ra, rb, rc, rf, rep, Lit.holds, if_true,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_setOf_eq, Quantity.eval]
  constructor
  · rintro ⟨hb, h0, h2, h3⟩; exact ⟨hb, h0, h0, h2, h3⟩
  · rintro ⟨hb, -, h0, h2, h3⟩; exact ⟨hb, h0, h2, h3⟩

theorem not_fut_R_R'' : ¬ Fut base Prod.snd (Menu nodeReports Set.univ) R R'' := by
  intro h
  have hw := h [Op.wd .a] (by simp [Menu])
  have hm : (![50, 30, 12] : Fin 3 → ℝ) ∈ obs base Prod.snd (run [Op.wd .a] R) := by
    refine ⟨(100, ![50, 30, 12]), ?_, rfl⟩
    simp only [runOps_cons, runOps_nil, step, R, mem_Fam_iff, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
    rintro t ⟨rfl | rfl | rfl, ht⟩
    · simp [ra, rep] at ht
    · simp [rb, rep, Lit.holds, Quantity.eval, pressure]; norm_num
    · simp [rc, rep, Lit.holds, Quantity.eval, pressure]; norm_num
  rw [hw] at hm
  obtain ⟨y, hy, hyd⟩ := hm
  have hf : y ∈ rf.holds := hy.2 rf (by simp [runOps_cons, runOps_nil, step, R'', rf, rep])
  have hb : y ∈ rb.holds := hy.2 rb (by simp [runOps_cons, runOps_nil, step, R'', R, rb, rep])
  simp only [rf, rb, rep, Lit.holds, if_true, Set.mem_setOf_eq, Quantity.eval,
    pressure] at hf hb
  rw [hyd] at hf hb
  simp at hf hb
  linarith

theorem fut_accNeg_R_R'' : Fut base Prod.snd (Menu nodeReports ∅) R R'' :=
  fut_menu_empty Fam_R_eq_R''

end PressureStates

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
