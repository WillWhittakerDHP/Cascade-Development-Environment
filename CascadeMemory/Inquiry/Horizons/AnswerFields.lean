import Mathlib
import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import CascadeMemory.Inquiry.Horizons.IntersectionImages
import CascadeMemory.Inquiry.Schema.OutcomeCells

open Cascade.ChoiceSystem.Viability.FormedPresents (Sys viabChoice mem_iter_viabChoice_succ_iff
  subset_P_viabChoice_iff exists_step_of_mem_V)
open Cascade.ChoiceSystem.Predecessor (iter L V V_sub_L iter_antitone)
open Cascade.Inquiry.Schema.OutcomeCells (cell)


/-!
# Answer fields along formation horizons, and guaranteed conclusions

`Sys` and its choice system `viabChoice` are those of
`Cascade.ChoiceSystem.Viability.FormedPresents` (ChoiceSystem/Viability/FormedPresents.lean); the
`n`-step formed sets `iter (viabChoice T) n`, their intersection `L (viabChoice T)` and the
viability kernel `V (viabChoice T)` are the general construction of
`ChoiceSystem/Predecessor/Basic.lean` at that system, written `iter n`, `L` and `V` (the system
omitted) in the summaries below.

## Answer fields
For `q : S → A` always `q '' V ⊆ q '' L ⊆ ⋂ n, q '' iter n`.
* `mem_image_L_of_finite_fiber`: a finite admitted fiber over `a` lets `a` pass from every horizon to `L`.
* `finite_witness_of_loss`: finite fiber over `a` + `V = L` + `a ∉ q '' V` gives a finite `N` with
  `a ∉ q '' iter N`.  Over every infinite fiber this fails for some law (`finite_fiber_tfae`,
  Horizons/FiniteFibers.lean).
* `Fan`: a root fanning out to countdowns plus a holding loop; both inclusions strict (`Fan.both_strict`).

## Guaranteed conclusions
`preCtl W`: some input has a response, and every response lies in `W`.  `stage G n`: `W₀ = G`,
`Wₙ₊₁ = G ∪ preCtl Wₙ`.  `mu G`: the least fixed point of `W ↦ G ∪ preCtl W`.
* `iUnion_stage_sub_mu`: uniform deadline implies guaranteed conclusion.
* `Fan.root_mem_mu`, `Fan.root_not_mem_iUnion_stage`, `Fan.ctr_mem_stage`: with an environment-chosen countdown the
  conclusion is guaranteed from the root without a uniform deadline.
* `mu_eq_iUnion_stage_of_finite_refinement` (Horizons/FiniteResponseDeadline.lean): equality when every enabled input
  has one with finitely many responses, all among its own; in particular when each input has finitely many.

`preCtl` and `mu` do not consult `adm`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Inquiry.Horizons.AnswerFields

variable {S X : Type}


/-! ## Answer fields along horizons -/

section

variable (T : Sys S X) {A : Type}

theorem mem_image_L_of_finite_fiber (q : S → A) (a : A) (hfin : (cell T.adm q a).Finite)
    (ha : a ∈ ⋂ n, q '' iter (viabChoice T) n) : a ∈ q '' L (viabChoice T) :=
  IntersectionImages.mem_image_iInter_of_finite_fibre (iter_antitone _).directed_ge q
    (fun n => hfin.subset fun _ h => ⟨iter_antitone _ (Nat.zero_le n) h.1, h.2⟩) (Set.mem_iInter.1 ha)

theorem finite_witness_of_loss (q : S → A) (a : A) (hfin : (cell T.adm q a).Finite)
    (hVL : V (viabChoice T) = L (viabChoice T)) (ha : a ∉ q '' V (viabChoice T)) :
    ∃ N, a ∉ q '' iter (viabChoice T) N := by
  by_contra h
  push Not at h
  have := mem_image_L_of_finite_fiber T q a hfin (Set.mem_iInter.2 h)
  rw [← hVL] at this
  exact ha this

end

/-- The answers of the examples. -/
inductive Ans | waiting | counting | holding
  deriving DecidableEq

/-! ### A root fanning out to countdowns, plus a holding loop -/

namespace Fan

inductive St | root | ctr (n : ℕ) | hold

inductive Step : St → Unit → St → Prop
  | fan (n : ℕ) : Step .root () (.ctr n)
  | down (n : ℕ) : Step (.ctr (n + 1)) () (.ctr n)
  | loop : Step .hold () .hold

def sys : Sys St Unit := ⟨Set.univ, Step⟩

def q : St → AnswerFields.Ans
  | .root => .waiting
  | .ctr _ => .counting
  | .hold => .holding

theorem ctr_mem_iter_iff : ∀ k n, St.ctr n ∈ iter (viabChoice sys) k ↔ k ≤ n
  | 0, n => by simp [iter, viabChoice, sys]
  | k + 1, n => by
    rw [mem_iter_viabChoice_succ_iff]
    constructor
    · rintro ⟨-, x, s', hst, hs'⟩
      cases hst with
      | down m => exact Nat.succ_le_succ ((ctr_mem_iter_iff k m).1 hs')
    · intro h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨trivial, (), .ctr m, Step.down m, (ctr_mem_iter_iff k m).2 (by omega)⟩

theorem root_mem_iter : ∀ k, St.root ∈ iter (viabChoice sys) k
  | 0 => trivial
  | k + 1 => (mem_iter_viabChoice_succ_iff sys).2
      ⟨trivial, (), .ctr k, Step.fan k, (ctr_mem_iter_iff k k).2 le_rfl⟩

theorem hold_mem_viab : St.hold ∈ V (viabChoice sys) :=
  OrderHom.le_gfp _ ((subset_P_viabChoice_iff sys (D := {St.hold})).2
    ⟨fun _ _ => trivial, fun s hs => by
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact ⟨(), .hold, Step.loop, rfl⟩⟩) rfl

theorem ctr_not_mem_L (n : ℕ) : St.ctr n ∉ L (viabChoice sys) := fun h =>
  absurd ((ctr_mem_iter_iff (n + 1) n).1 (Set.mem_iInter.1 h (n + 1))) (by omega)

theorem root_mem_L : St.root ∈ L (viabChoice sys) := Set.mem_iInter.2 root_mem_iter

theorem root_not_mem_viab : St.root ∉ V (viabChoice sys) := by
  intro h
  obtain ⟨x, s', hst, hs'⟩ := exists_step_of_mem_V sys h
  cases hst with
  | fan n => exact ctr_not_mem_L n (V_sub_L _ hs')

theorem waiting_mem_L_not_viab :
    Ans.waiting ∈ q '' L (viabChoice sys) ∧ Ans.waiting ∉ q '' V (viabChoice sys) := by
  refine ⟨⟨_, root_mem_L, rfl⟩, ?_⟩
  rintro ⟨s, hs, hq⟩
  cases s with
  | root => exact root_not_mem_viab hs
  | ctr n => cases hq
  | hold => cases hq

theorem counting_mem_horizons_not_L :
    Ans.counting ∈ (⋂ n, q '' iter (viabChoice sys) n) ∧ Ans.counting ∉ q '' L (viabChoice sys) := by
  refine ⟨Set.mem_iInter.2 fun n => ⟨.ctr n, (ctr_mem_iter_iff n n).2 le_rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs, hq⟩
  cases s with
  | root => cases hq
  | ctr n => exact ctr_not_mem_L n hs
  | hold => cases hq

theorem both_strict :
    q '' V (viabChoice sys) ⊂ q '' L (viabChoice sys) ∧ q '' L (viabChoice sys) ⊂ ⋂ n, q '' iter (viabChoice sys) n :=
  ⟨Set.ssubset_iff_subset_ne.2 ⟨Set.image_mono (V_sub_L _), fun h =>
      waiting_mem_L_not_viab.2 (h ▸ waiting_mem_L_not_viab.1)⟩,
   Set.ssubset_iff_subset_ne.2 ⟨Set.image_iInter_subset _ _, fun h =>
      counting_mem_horizons_not_L.2 (h ▸ counting_mem_horizons_not_L.1)⟩⟩

end Fan

/-! ## Guaranteed conclusions (least fixed point) -/

section

variable (T : Sys S X)

/-- Possible predecessor. -/
def preEx (W : Set S) : Set S := {s | ∃ x s', T.step s x s' ∧ s' ∈ W}

/-- Controller-guaranteed predecessor: some input has a response, and every response lies in `W`. -/
def preCtl (W : Set S) : Set S :=
  {s | ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ W}

theorem preCtl_sub_preEx (W : Set S) : preCtl T W ⊆ preEx T W := by
  rintro s ⟨x, ⟨s', hs'⟩, hall⟩
  exact ⟨x, s', hs', hall s' hs'⟩

theorem preCtl_mono {W W' : Set S} (h : W ⊆ W') : preCtl T W ⊆ preCtl T W' :=
  fun _ ⟨x, hx, hall⟩ => ⟨x, hx, fun s' hs' => h (hall s' hs')⟩

/-- Stages: `W₀ = G`, `Wₙ₊₁ = G ∪ preCtl Wₙ`. -/
def stage (G : Set S) : ℕ → Set S
  | 0 => G
  | n + 1 => G ∪ preCtl T (stage G n)

/-- `W ↦ G ∪ preCtl W`, as a monotone map. -/
def muStep (G : Set S) : Set S →o Set S :=
  ⟨fun W => G ∪ preCtl T W, fun _ _ h => Set.union_subset_union_right _ (preCtl_mono T h)⟩

/-- Guaranteed conclusion: the least fixed point of `W ↦ G ∪ preCtl W`. -/
def mu (G : Set S) : Set S := (muStep T G).lfp

theorem mu_least (G : Set S) {W : Set S} (hW : G ∪ preCtl T W ⊆ W) : mu T G ⊆ W := (muStep T G).lfp_le hW

theorem mu_prefixed (G : Set S) : G ∪ preCtl T (mu T G) ⊆ mu T G := (muStep T G).map_lfp.le

theorem stage_sub_of_prefixed (G : Set S) {W : Set S} (hW : G ∪ preCtl T W ⊆ W) :
    ∀ n, stage T G n ⊆ W
  | 0 => fun _ hs => hW (Or.inl hs)
  | n + 1 => fun _ hs => hW (Set.union_subset_union_right _ (preCtl_mono T (stage_sub_of_prefixed G hW n)) hs)

theorem iUnion_stage_sub_mu (G : Set S) : (⋃ n, stage T G n) ⊆ mu T G :=
  Set.iUnion_subset fun n => stage_sub_of_prefixed T G (mu_prefixed T G) n

end

/-! ### Environment-chosen countdown, on the `Fan` system with `G = {ctr 0}` -/

namespace Fan

def G : Set St := {St.ctr 0}

theorem ctr_mem_stage : ∀ n, St.ctr n ∈ stage sys Fan.G n
  | 0 => rfl
  | n + 1 => Or.inr ⟨(), ⟨.ctr n, Step.down n⟩, fun s' hs' => by
      cases hs' with
      | down => exact ctr_mem_stage n⟩

theorem le_of_ctr_mem_stage : ∀ n m, St.ctr m ∈ stage sys Fan.G n → m ≤ n
  | 0, m, h => by
    have : St.ctr m = St.ctr 0 := h
    cases this; exact le_rfl
  | n + 1, m, h => by
    rcases h with h | ⟨x, _, hall⟩
    · have : St.ctr m = St.ctr 0 := h
      cases this; omega
    · cases m with
      | zero => omega
      | succ k =>
        have := le_of_ctr_mem_stage n k (hall _ (Step.down k))
        omega

theorem ctr_mem_mu (n : ℕ) : St.ctr n ∈ mu sys Fan.G :=
  iUnion_stage_sub_mu sys Fan.G (Set.mem_iUnion.2 ⟨n, ctr_mem_stage n⟩)

theorem root_mem_mu : St.root ∈ mu sys Fan.G :=
  mu_prefixed sys Fan.G (Or.inr ⟨(), ⟨.ctr 0, Step.fan 0⟩, fun s' hs' => by
    cases hs' with
    | fan n => exact ctr_mem_mu n⟩)

theorem root_not_mem_stage : ∀ n, St.root ∉ stage sys Fan.G n
  | 0, h => by
    have : St.root = St.ctr 0 := h
    cases this
  | n + 1, h => by
    rcases h with h | ⟨x, _, hall⟩
    · have : St.root = St.ctr 0 := h
      cases this
    · have := le_of_ctr_mem_stage n (n + 1) (hall _ (Step.fan (n + 1)))
      omega

theorem root_not_mem_iUnion_stage : St.root ∉ ⋃ n, stage sys Fan.G n := by
  rw [Set.mem_iUnion]; rintro ⟨n, hn⟩; exact root_not_mem_stage n hn

theorem iUnion_stage_ssub_mu : (⋃ n, stage sys Fan.G n) ⊂ mu sys Fan.G :=
  Set.ssubset_iff_subset_ne.2 ⟨iUnion_stage_sub_mu sys Fan.G, fun h =>
    root_not_mem_iUnion_stage (h ▸ root_mem_mu)⟩

end Fan

end Cascade.Inquiry.Horizons.AnswerFields
