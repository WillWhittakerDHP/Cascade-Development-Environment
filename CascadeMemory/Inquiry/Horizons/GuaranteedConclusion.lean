import CascadeMemory.Inquiry.Horizons.AnswerFields
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Strategies that conclude, and conclusions that are only possible

`stage T G n` holds the starts from which some strategy reaches `G` within `n` steps whatever responses
come, and `mu T G` those from which some strategy reaches `G` with no bound on the number of steps.  The
strategy may consult the whole course so far, but one that consults only the present state serves every
such start at once.  A set avoiding `G` in which the responses can always keep the course lies outside
`mu T G`.  The starts from which `G` is merely reachable form the larger set `muEx T G`, in general strictly.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.AnswerFields

open ChoiceSystem.Viability.FormedPresents (Sys)
open Relation (ReflTransGen)

variable {S X : Type} (T : Sys S X) (G : Set S)

theorem disjoint_mu {D : Set S} (hG : Disjoint D G)
    (hD : ∀ s ∈ D, ∀ x, (∃ t, T.step s x t) → ∃ t ∈ D, T.step s x t) : Disjoint D (mu T G) := by
  refine Set.disjoint_left.2 fun s hs hm => mu_least T G (W := Dᶜ) ?_ hm hs
  rintro s (h | ⟨x, hx, h⟩) hs
  · exact Set.disjoint_left.1 hG hs h
  · obtain ⟨t, ht, hst⟩ := hD s hs x hx
    exact h t hst ht

/-! ## Strategies -/

/-- One step of a course under the strategy `σ`.  A course is recorded as its past states, latest first,
with its present state; `σ` reads all of it and supplies an input or stops.  A course ends on reaching `G`. -/
def Next (σ : List S × S → Option X) (h h' : List S × S) : Prop :=
  h.2 ∉ G ∧ h'.1 = h.2 :: h.1 ∧ ∃ x ∈ σ h, T.step h.2 x h'.2

/-- Every course under `σ` that continues `h` ends in `G` after at most `n` further steps: it is never stuck
outside `G`, and it does not go on for more than `n` steps, or for ever when `n = ⊤`. -/
def Concludes (σ : List S × S → Option X) (n : ℕ∞) (h : List S × S) : Prop :=
  (∀ k, ReflTransGen (Next T G σ) h k → k.2 ∉ G → ∃ k', Next T G σ k k') ∧
    ∀ c : ℕ → List S × S, c 0 = h → ¬ ∀ i : ℕ, (i : ℕ∞) ≤ n → Next T G σ (c i) (c (i + 1))

variable {T G}

theorem Concludes.next {σ : List S × S → Option X} {n : ℕ∞} {h h' : List S × S}
    (hc : Concludes T G σ (n + 1) h) (h1 : Next T G σ h h') : Concludes T G σ n h' :=
  ⟨fun k hk => hc.1 k (.head h1 hk), fun c h0 hh => hc.2 (fun i => i.casesOn h c) rfl fun i hi => by
    cases i with
    | zero => simpa [h0] using h1
    | succ i => exact hh i ((ENat.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast hi))⟩

theorem Concludes.mem_stage {σ : List S × S → Option X} {n : ℕ} {h : List S × S}
    (hc : Concludes T G σ n h) : h.2 ∈ stage T G n := by
  induction n generalizing h with
  | zero =>
    by_contra hG
    obtain ⟨k, hk⟩ := hc.1 h .refl hG
    refine hc.2 (fun i => i.casesOn h fun _ => k) rfl fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    exact hk
  | succ n ih =>
    by_cases hG : h.2 ∈ G
    · exact .inl hG
    · obtain ⟨k, -, -, x, hx, hk⟩ := hc.1 h .refl hG
      exact .inr ⟨x, ⟨_, hk⟩, fun t ht => ih (h := (h.2 :: h.1, t))
        (Concludes.next (by exact_mod_cast hc) ⟨hG, rfl, x, hx, ht⟩)⟩

theorem Concludes.mem_mu {σ : List S × S → Option X} {h : List S × S}
    (hc : Concludes T G σ ⊤ h) : h.2 ∈ mu T G := by
  have ha : Acc (fun a b => Next T G σ b a) h := acc_iff_isEmpty_descending_chain.2
    ⟨fun c => hc.2 c.1 c.2.1 fun i _ => c.2.2 i⟩
  induction ha with
  | intro h _ ih =>
    by_cases hG : h.2 ∈ G
    · exact mu_prefixed T G (.inl hG)
    · obtain ⟨k, -, -, x, hx, hk⟩ := hc.1 h .refl hG
      have hn : ∀ t, T.step h.2 x t → Next T G σ h (h.2 :: h.1, t) := fun t ht => ⟨hG, rfl, x, hx, ht⟩
      exact mu_prefixed T G (.inr ⟨x, ⟨_, hk⟩, fun t ht => ih _ (hn t ht) (hc.next (hn t ht))⟩)

variable (T G)

open OrdinalApprox in
theorem exists_positional_concludes : ∃ f : S → Option X, ∀ s,
    (∀ n : ℕ, s ∈ stage T G n → Concludes T G (fun h => f h.2) n ([], s)) ∧
      (s ∈ mu T G → Concludes T G (fun h => f h.2) ⊤ ([], s)) := by
  let F : Set S →o Set S := muStep T G
  let A : Ordinal.{0} → Set S := lfpApprox F ⊥
  have hA : ∀ a s, s ∈ A a → s ∉ G → ∃ b < a, s ∈ preCtl T (A b) := fun a s hs hG => by
    simp only [A] at hs
    rw [lfpApprox] at hs
    simp only [bot_sup_eq, Set.iSup_eq_iUnion, Set.mem_iUnion] at hs
    obtain ⟨b, hb, h⟩ := hs
    exact ⟨b, hb, h.resolve_left hG⟩
  have hf : ∀ s, ∃ o : Option X, ∀ a, s ∈ A a → s ∉ G →
      ∃ x ∈ o, (∃ t, T.step s x t) ∧ ∃ b < a, ∀ t, T.step s x t → t ∈ A b := fun s => by
    by_cases h : s ∉ G ∧ ∃ a, s ∈ A a
    · obtain ⟨hG, h⟩ := h
      obtain ⟨b, hb, x, hx, hr⟩ := hA _ s (csInf_mem (s := {a | s ∈ A a}) h) hG
      exact ⟨some x, fun a ha _ => ⟨x, rfl, hx, b, hb.trans_le (csInf_le' ha), hr⟩⟩
    · exact ⟨none, fun a ha hG => (h ⟨hG, a, ha⟩).elim⟩
  choose f hf using hf
  have hn : ∀ {a h h'}, h.2 ∈ A a → Next T G (fun h => f h.2) h h' → ∃ b < a, h'.2 ∈ A b := by
    rintro a h h' ha ⟨hG, -, x, hx, hs⟩
    obtain ⟨y, hy, -, b, hb, hr⟩ := hf _ a ha hG
    exact ⟨b, hb, hr _ (Option.mem_unique hy hx ▸ hs)⟩
  have hlive : ∀ {a h}, h.2 ∈ A a → ∀ k, ReflTransGen (Next T G fun h => f h.2) h k → k.2 ∉ G →
      ∃ k', Next T G (fun h => f h.2) k k' := by
    intro a h ha k hk hG
    obtain ⟨b, hb⟩ : ∃ b, k.2 ∈ A b := by
      induction hk with
      | refl => exact ⟨a, ha⟩
      | tail _ h1 ih => obtain ⟨b, hb⟩ := ih h1.1; exact (hn hb h1).imp fun _ h => h.2
    obtain ⟨x, hx, ⟨t, ht⟩, -⟩ := hf _ b hb hG
    exact ⟨(k.2 :: k.1, t), hG, rfl, x, hx, ht⟩
  refine ⟨f, fun s => ⟨fun n hs => ?_, fun hs => ?_⟩⟩
  · have hst : ∀ n : ℕ, stage T G n ⊆ A (n + 1) := fun n => by
      induction n with
      | zero => exact Set.subset_union_left.trans (apply_lfpApprox_le_lfpApprox_of_lt F (a := 0) (by simp))
      | succ n ih =>
        exact (F.mono ih).trans (apply_lfpApprox_le_lfpApprox_of_lt F (by push_cast; exact lt_add_one _))
    refine ⟨hlive (hst n hs), ?_⟩
    have : ∀ (n : ℕ) (c : ℕ → List S × S), (c 0).2 ∈ A (n + 1) →
        ¬ ∀ i ≤ n, Next T G (fun h => f h.2) (c i) (c (i + 1)) := fun n => by
      induction n with
      | zero =>
        intro c h0 hc
        obtain ⟨b, hb, h⟩ := hn h0 (hc 0 le_rfl)
        obtain rfl : b = 0 := by simpa using hb
        simp [A, lfpApprox_zero] at h
      | succ n ih =>
        intro c h0 hc
        obtain ⟨b, hb, h⟩ := hn h0 (hc 0 (Nat.zero_le _))
        exact ih (fun i => c (i + 1)) (lfpApprox_mono_right F (by exact_mod_cast Order.lt_add_one_iff.1 hb) h)
          fun i hi => hc (i + 1) (by omega)
    exact fun c h0 hc => this n c (h0 ▸ hst n hs) fun i hi => hc i (by exact_mod_cast hi)
  · obtain ⟨a, ha⟩ : ∃ a, s ∈ A a := by
      obtain ⟨a, ha⟩ := lfp_mem_range_lfpApprox F
      exact ⟨a, (ha ▸ hs : s ∈ lfpApprox F ⊥ a)⟩
    refine ⟨hlive ha, fun c h0 hc => ?_⟩
    have : ∀ a, ∀ i, (c i).2 ∉ A a := fun a => by
      induction a using WellFoundedLT.induction with | ind a ih
      intro i hi
      obtain ⟨b, hb, h⟩ := hn hi (hc i le_top)
      exact ih b hb _ h
    exact this a 0 (h0 ▸ ha)

theorem mem_stage_iff {s : S} {n : ℕ} : s ∈ stage T G n ↔ ∃ σ, Concludes T G σ n ([], s) :=
  ⟨fun h => ⟨_, ((exists_positional_concludes T G).choose_spec s).1 n h⟩, fun ⟨_, h⟩ => h.mem_stage⟩

theorem mem_mu_iff {s : S} : s ∈ mu T G ↔ ∃ σ, Concludes T G σ ⊤ ([], s) :=
  ⟨fun h => ⟨_, ((exists_positional_concludes T G).choose_spec s).2 h⟩, fun ⟨_, h⟩ => h.mem_mu⟩

/-! ## Possible conclusions -/

/-- Possible conclusion: the least fixed point of `W ↦ G ∪ preEx W`, as the intersection of its pre-fixed
sets. -/
def muEx : Set S := ⋂₀ {W | G ∪ preEx T W ⊆ W}

theorem mem_muEx_iff {s : S} :
    s ∈ muEx T G ↔ ∃ t ∈ G, ReflTransGen (fun a b => ∃ x, T.step a x b) s t := by
  constructor
  · refine fun h => h {s | ∃ t ∈ G, ReflTransGen (fun a b => ∃ x, T.step a x b) s t} ?_
    rintro a (ha | ⟨x, b, hb, t, ht, h⟩)
    · exact ⟨a, ha, .refl⟩
    · exact ⟨t, ht, .head ⟨x, hb⟩ h⟩
  · rintro ⟨t, ht, h⟩ W hW
    induction h using ReflTransGen.head_induction_on with
    | refl => exact hW (.inl ht)
    | head h _ ih => exact hW (.inr (h.imp fun _ h => ⟨_, h, ih⟩))

theorem mu_subset_muEx : mu T G ⊆ muEx T G :=
  Set.sInter_subset_sInter fun _ h => (Set.union_subset_union_right _ (preCtl_sub_preEx T _)).trans h

theorem exists_possible_not_guaranteed :
    ∃ (T : Sys Bool Unit) (G : Set Bool), «false» ∈ muEx T G ∧ «false» ∉ mu T G := by
  refine ⟨⟨Set.univ, fun s _ _ => s = «false»⟩, {true}, ?_, ?_⟩
  · exact (mem_muEx_iff _ _).2 ⟨true, rfl, .single ⟨(), rfl⟩⟩
  · exact Set.disjoint_left.1 (disjoint_mu _ _ (D := {«false»}) (by simp) (by simp)) rfl

end Cascade.Inquiry.Horizons.AnswerFields
