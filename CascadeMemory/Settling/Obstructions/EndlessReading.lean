import CascadeMemory.Inquiry.DisturbingTests.CellCovers
import CascadeMemory.Settling.Obstructions.AdversarySize
import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# When reading has to come to an end

Reading `Γ` with the tests in `A` can go on for ever when some infinite sequence of readings rules out a further case
each time (`Endless`).  Cases, tests and outcomes may be infinite in number.

If it cannot, the obstructions of `Inseparability` are the only ones: with some response available, a strategy settles
`Γ` iff every part of `Γ` that no accessible test splits has a common acceptable response
(`exists_settles_iff_of_not_endless`).  This is exact.  Reading has to come to an end iff the criterion holds for every
part of the tests and every question (`not_endless_iff`), and iff for every part of the tests some strategy leaves,
whatever the case, a set of cases which those tests do not split (`not_endless_iff_complete`).
A strategy that does this with all the tests is not enough, since other tests may still be read for ever
(`Examples.endless_and_complete`).  When each test has finitely many outcomes on `Γ`, reading has to come to an end
iff the tests tell only finitely many classes of cases in `Γ` apart (`not_endless_iff_finite`).

Where reading has to end, any choice of finitely many readings at each law can be met
(`findsCells_of_not_endless`).  The converse fails for the sequences of bits, read bit by bit
(`Examples.endless_and_findsCells`).  Nor is it a matter of compactness: a single test that tells every number ends the
reading at once (`Examples.not_endless_and_not_isCompact`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open _root_.Inquiry.Resolution Settling Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ : Set X}

/-- Some infinite sequence of readings by tests of `A` rules out a further case of `Γ` each time. -/
def Endless (t : ι → X → O) (A : Set ι) (Γ : Set X) : Prop :=
  ∃ S : ℕ → Set X, S 0 = Γ ∧ ∀ k, ∃ i ∈ A, ∃ o, S (k + 1) = cell t (S k) i o ∧ S (k + 1) ≠ S k

theorem Endless.mono {A' : Set ι} (hA : A' ⊆ A) : Endless t A' Γ → Endless t A Γ :=
  fun ⟨S, h0, h⟩ => ⟨S, h0, fun k => (h k).imp fun _ hi => ⟨hA hi.1, hi.2⟩⟩

-- if play inside `D` cannot keep moving for ever, `D` holds a position that every move may leave where it is
private theorem exists_stuck {S : Type*} {G : S → Set (Set S)} {D : Set S} {s₀ : S} (h₀ : s₀ ∈ D)
    (hD : ∀ s ∈ D, ∀ J ∈ G s, (J ∩ D).Nonempty)
    (he : ¬ ∃ p : ℕ → S, p 0 = s₀ ∧ ∀ k, p (k + 1) ∈ D ∧ p (k + 1) ≠ p k ∧ ∃ J ∈ G (p k), p (k + 1) ∈ J) :
    ∃ s ∈ D, ∀ J ∈ G s, s ∈ J := by
  by_contra! h
  have step (s : D) : ∃ s' : D, s'.1 ≠ s.1 ∧ ∃ J ∈ G s.1, s'.1 ∈ J := by
    obtain ⟨J, hJ, hs⟩ := h s s.2
    obtain ⟨u, hu, huD⟩ := hD s s.2 J hJ
    exact ⟨⟨u, huD⟩, fun e => hs (e ▸ hu), J, hJ, hu⟩
  choose f hf using step
  refine he ⟨fun k => (f^[k] ⟨s₀, h₀⟩).1, rfl, fun k => ⟨Subtype.property _, ?_⟩⟩
  simpa only [Function.iterate_succ_apply'] using hf _

theorem mem_mentionSome_of_settles {σ : Tree ι O Y} (hu : Tree.UsesOnly A σ) (hs : settles R t σ Γ) {Δ : Set X}
    (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty) (hsep : Inseparable t A Δ) : Δ ∈ mentionSome R := by
  obtain ⟨d, hd⟩ := hne
  by_contra hno
  refine forall_not_settles_iff.2 ⟨{Δ}, rfl, ?_, ?_⟩ σ hu (settles_mono R t σ hΔ hs)
  · rintro _ _ rfl; exact hno
  · rintro _ _ rfl i hi
    exact ⟨t i d, Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hsep i hi x h d hd⟩⟩⟩

theorem exists_settles_iff_of_not_endless [Nonempty Y] (he : ¬ Endless t A Γ) :
    (∃ σ : Tree ι O Y, Tree.UsesOnly A σ ∧ settles R t σ Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R := by
  refine ⟨fun ⟨σ, hu, hs⟩ Δ => mem_mentionSome_of_settles hu hs, fun h => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨C, hΓ, h0, h1⟩ := forall_not_settles_iff.1 hn
  obtain ⟨S, ⟨hS, hSΓ⟩, hst⟩ := exists_stuck (G := fun S => (fun i => Set.range (cell t S i)) '' A)
    (D := {S | S ∈ C ∧ S ⊆ Γ}) (s₀ := Γ) ⟨hΓ, subset_rfl⟩
    (by
      rintro S ⟨hS, hSΓ⟩ _ ⟨i, hi, rfl⟩
      obtain ⟨o, ho⟩ := h1 0 S hS i hi
      exact ⟨_, ⟨o, rfl⟩, ho, fun z hz => hSΓ hz.1⟩)
    (by
      rintro ⟨p, hp0, hp⟩
      refine he ⟨p, hp0, fun k => ?_⟩
      obtain ⟨-, hne, _, ⟨i, hi, rfl⟩, o, ho⟩ := hp k
      exact ⟨i, hi, o, ho.symm, hne⟩)
  have hne : S.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    exact h0 0 S hS ⟨Classical.arbitrary Y, by simp [e]⟩
  refine h0 0 S hS (h S hSΓ hne fun i hi x hx x' hx' => ?_)
  obtain ⟨o, ho⟩ := hst _ ⟨i, hi, rfl⟩
  have hx1 : x ∈ cell t S i o := by rw [ho]; exact hx
  have hx2 : x' ∈ cell t S i o := by rw [ho]; exact hx'
  exact hx1.2.trans hx2.2.symm

theorem not_endless_iff : ¬ Endless t A Γ ↔ ∀ A' ⊆ A, ∀ R : X → ℕ → Prop,
    ((∃ σ : Tree ι O ℕ, Tree.UsesOnly A' σ ∧ settles R t σ Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t A' Δ → Δ ∈ mentionSome R) := by
  refine ⟨fun he A' hA R => exists_settles_iff_of_not_endless fun h => he (h.mono hA), ?_⟩
  rintro H ⟨S, hS0, hS⟩
  choose i hiA o hSo hne using hS
  have hsub (k) : S (k + 1) ⊆ S k := by rw [hSo]; exact fun x hx => hx.1
  have hanti : Antitone S := antitone_nat_of_succ_le hsub
  -- response `k` is right for the cases gone by stage `k`, and for those that never go
  let R : X → ℕ → Prop := fun x k => x ∉ S k ∨ ∀ m, x ∈ S m
  obtain ⟨σ, hu, hs⟩ := (H (Set.range i) (Set.range_subset_iff.2 hiA) R).2 fun Δ hΔ _ hsep => by
    by_cases hall : ∀ k, Δ ⊆ S k
    · exact ⟨0, fun x hx => .inr fun m => hall m hx⟩
    · classical
      push Not at hall
      have hk := Nat.find_spec hall
      cases hK : Nat.find hall with
      | zero => rw [hK, hS0] at hk; exact (hk hΔ).elim
      | succ k =>
        rw [hK] at hk
        have hin : Δ ⊆ S k := not_not.1 (Nat.find_min hall (by omega))
        obtain ⟨x, hx, hxS⟩ := Set.not_subset.1 hk
        refine ⟨k + 1, fun z hz => .inl fun hzS => hxS ?_⟩
        rw [hSo] at hzS ⊢
        exact ⟨hin hx, (hsep _ ⟨k, rfl⟩ x hx z hz).trans hzS.2⟩
  -- the sets that contain some `S k` defeat every strategy
  refine forall_not_settles_iff.2 ⟨{T | ∃ k, S k ⊆ T}, ⟨0, hS0.le⟩, ?_, ?_⟩ σ hu hs
  · rintro - T ⟨k, hk⟩ ⟨y, hy⟩
    obtain ⟨x, hx, hx'⟩ := Set.exists_of_ssubset ((hsub (max k y)).ssubset_of_ne (hne _))
    exact (hy x (hk (hanti (le_max_left ..) hx))).elim (· (hanti (le_max_right ..) hx)) fun h => hx' (h _)
  · rintro - T ⟨k, hk⟩ _ ⟨j, rfl⟩
    refine ⟨o j, max k (j + 1), fun x hx => ⟨hk (hanti (le_max_left ..) hx), ?_⟩⟩
    have := hanti (le_max_right k _) hx
    rw [hSo] at this; exact this.2

theorem not_endless_iff_complete : ¬ Endless t A Γ ↔ ∀ A' ⊆ A, ∃ σ : Tree ι O (Set X), Tree.UsesOnly A' σ ∧
    settles (fun x Δ => x ∈ Δ ∧ Δ ⊆ Γ ∧ Inseparable t A' Δ) t σ Γ := by
  constructor
  · exact fun he A' hA => (exists_settles_iff_of_not_endless fun h => he (h.mono hA)).2
      fun Δ hΔ _ hi => ⟨Δ, fun x hx => ⟨hx, hΔ, hi⟩⟩
  · refine fun H => not_endless_iff.2 fun A' hA R =>
      ⟨fun ⟨σ, hu, hs⟩ Δ => mem_mentionSome_of_settles hu hs, fun h => ?_⟩
    classical
    obtain ⟨σ, hu, hs⟩ := H A' hA
    have (Δ : Set X) : ∃ y, Δ ⊆ Γ → Inseparable t A' Δ → ∀ x ∈ Δ, R x y := by
      by_cases hd : Δ ⊆ Γ ∧ Δ.Nonempty ∧ Inseparable t A' Δ
      · obtain ⟨y, hy⟩ := h Δ hd.1 hd.2.1 hd.2.2; exact ⟨y, fun _ _ => hy⟩
      · exact ⟨0, fun h1 h2 x hx => (hd ⟨h1, ⟨x, hx⟩, h2⟩).elim⟩
    choose f hf using this
    clear H h
    have key (σ : Tree ι O (Set X)) : ∀ Γ', Tree.UsesOnly A' σ →
        settles (fun x Δ => x ∈ Δ ∧ Δ ⊆ Γ ∧ Inseparable t A' Δ) t σ Γ' →
        ∃ τ : Tree ι O ℕ, Tree.UsesOnly A' τ ∧ settles R t τ Γ' := by
      induction σ with
      | done Δ => exact fun Γ' _ h => ⟨.done (f Δ), trivial, fun x hx => hf Δ (h x hx).2.1 (h x hx).2.2 x (h x hx).1⟩
      | ask i k ih =>
        intro Γ' hu h
        choose τ h1 h2 using fun o => ih o _ (hu.2 o) (h o)
        exact ⟨.ask i τ, ⟨hu.1, h1⟩, h2⟩
    exact key σ Γ hu hs

theorem not_endless_iff_finite (hO : ∀ i ∈ A, (t i '' Γ).Finite) :
    ¬ Endless t A Γ ↔ ((fun x (i : A) => t i x) '' Γ).Finite := by
  constructor
  · intro h
    obtain ⟨σ, hu, hs⟩ := not_endless_iff_complete.1 h A subset_rfl
    have key (σ : Tree ι O (Set X)) : ∀ W ⊆ Γ, Tree.UsesOnly A σ →
        settles (fun x Δ => x ∈ Δ ∧ Δ ⊆ Γ ∧ Inseparable t A Δ) t σ W → ((fun x (i : A) => t i x) '' W).Finite := by
      induction σ with
      | done Δ =>
        intro W _ _ h
        refine Set.Subsingleton.finite ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact funext fun i => (h x hx).2.2 i i.2 x (h x hx).1 y (h y hy).1
      | ask i τ ih =>
        intro W hW hu h
        have : (fun x (i : A) => t i x) '' W ⊆ ⋃ o ∈ t i '' Γ, (fun x (i : A) => t i x) '' (cell t W i o) := by
          rintro _ ⟨x, hx, rfl⟩
          exact Set.mem_biUnion ⟨x, hW hx, rfl⟩ ⟨x, ⟨hx, rfl⟩, rfl⟩
        exact ((hO i hu.1).biUnion fun o _ => ih o (cell t W i o) (fun x hx => hW hx.1) (hu.2 o) (h o)).subset this
    exact key σ Γ subset_rfl hu hs
  · intro hf
    rintro ⟨S, h0, hS⟩
    have hsub k : S (k + 1) ⊆ S k := by obtain ⟨i, _, o, e, _⟩ := hS k; rw [e]; exact fun x hx => hx.1
    have hanti : Antitone S := antitone_nat_of_succ_le hsub
    have hG k : S k ⊆ Γ := h0 ▸ hanti (Nat.zero_le k)
    let p := fun x (i : A) => t i x
    have hlt k : (p '' S (k + 1)).ncard < (p '' S k).ncard := by
      refine Set.ncard_lt_ncard ⟨Set.image_mono (hsub k), fun hle => ?_⟩ (hf.subset (Set.image_mono (hG k)))
      obtain ⟨i, hi, o, e, hne⟩ := hS k
      refine hne ((hsub k).antisymm fun x hx => ?_)
      obtain ⟨y, hy, hxy⟩ := hle ⟨x, hx, rfl⟩
      rw [e] at hy ⊢
      exact ⟨hx, (congrFun hxy ⟨i, hi⟩).symm.trans hy.2⟩
    exact not_strictAnti_of_wellFoundedLT (fun k => (p '' S k).ncard) (strictAnti_nat_of_succ_lt hlt)

theorem findsCells_of_not_endless {Θ D Ω : Type} [Nonempty Θ] {r : Θ → D → Ω} {F : Set Θ} {A : Set D}
    (h : ¬ Endless (fun d θ => r θ d) A F) : Tree.FindsCells r F A := by
  intro S hS
  obtain ⟨T, hT, hs⟩ := (exists_settles_iff_of_not_endless (R := fun θ c => c ∈ F ∧ ∀ d ∈ S c, r θ d = r c d) h).2
    fun Δ hΔ ⟨c, hc⟩ hi => ⟨c, fun θ hθ => ⟨hΔ hc, fun d hd => hi d (hS c (hΔ hc) hd) θ hθ c hc⟩⟩
  refine ⟨T, hT, fun θ hθ => ?_⟩
  clear hT h
  have key : ∀ (T : Tree D Ω Θ) (W : Set Θ),
      settles (fun θ c => c ∈ F ∧ ∀ d ∈ S c, r θ d = r c d) (fun d θ => r θ d) T W →
        ∀ θ ∈ W, Tree.run r T θ ∈ F ∧ ∀ d ∈ S (Tree.run r T θ), r θ d = r (Tree.run r T θ) d := by
    intro T
    induction T with
    | done c => exact fun W h θ hθ => h θ hθ
    | ask d k ih => exact fun W h θ hθ => ih _ _ (h (r θ d)) θ ⟨hθ, rfl⟩
  exact key T F hs θ hθ

namespace Examples

theorem endless_and_complete : ∃ (t : Option ℕ → ℕ → ℕ), Endless t Set.univ Set.univ ∧ ∃ σ : Tree _ ℕ (Set ℕ),
    Tree.UsesOnly Set.univ σ ∧ settles (fun x Δ => x ∈ Δ ∧ Δ ⊆ Set.univ ∧ Inseparable t Set.univ Δ) t σ Set.univ := by
  refine ⟨fun i x => i.elim x fun j => if x = j then 1 else 0, ⟨fun k => {x | k ≤ x}, by simp, fun k => ⟨some k,
    trivial, 0, ?_, ?_⟩⟩, ?_⟩
  · ext x; simp [cell]; omega
  · intro e; have := (Set.ext_iff.1 e k).2 (le_refl k); simp at this
  · refine ⟨.ask none fun o => .done {o}, ⟨trivial, fun _ => trivial⟩, fun o x hx => ⟨hx.2, Set.subset_univ _, ?_⟩⟩
    rintro i - y rfl z rfl; rfl

theorem endless_and_findsCells : Endless (fun (n : ℕ) (x : ℕ → Bool) => x n) Set.univ Set.univ ∧
    Tree.FindsCells (fun (x : ℕ → Bool) (n : ℕ) => x n) Set.univ Set.univ := by
  constructor
  · refine ⟨fun k => {x | ∀ j < k, x j = false}, by ext; simp, fun k => ⟨k, trivial, false, ?_, fun e => ?_⟩⟩
    · ext x; simp only [cell, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h => ⟨fun j hj => h j (.inl hj), h k (.inr rfl)⟩,
        by rintro ⟨h, h'⟩ j (hj | rfl); exacts [h j hj, h']⟩
    · have := (Set.ext_iff.1 e fun j => decide (j = k)).2 (fun j hj => by simp; omega)
      simpa using this k (Nat.lt_succ_self k)
  · refine Tree.findsCells_of_isCompact ?_
    exact isCompact_univ.image (continuous_pi fun d => continuous_apply _)

theorem not_endless_and_not_isCompact : ¬ Endless (fun (_ : Unit) (x : ℕ) => x) Set.univ Set.univ ∧
    ¬ IsCompact ((fun (x : ℕ) (_ : (Set.univ : Set Unit)) => x) '' Set.univ) := by
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨_, -, a, ha, -⟩ := hS 0
    obtain ⟨_, -, b, hb, hne⟩ := hS 1
    obtain ⟨_, -, c, hc, hne'⟩ := hS 2
    have h1 : S 1 ⊆ {a} := by rw [ha]; exact fun x hx => hx.2
    have sub {T : Set ℕ} {i o} : cell (fun (_ : Unit) (x : ℕ) => x) T i o ⊆ T := fun x hx => hx.1
    have h2 : S 2 ⊆ S 1 := hb ▸ sub
    have h3 : S 3 ⊆ S 2 := hc ▸ sub
    rcases Set.subset_singleton_iff_eq.1 h1 with h | h
    · exact hne (by rw [h] at h2 ⊢; exact Set.subset_empty_iff.1 h2)
    · rcases Set.subset_singleton_iff_eq.1 (h2.trans h1) with h' | h'
      · exact hne' (by rw [h'] at h3 ⊢; exact Set.subset_empty_iff.1 h3)
      · exact hne (h'.trans h.symm)
  · intro h
    have := h.image (continuous_apply (⟨(), trivial⟩ : (Set.univ : Set Unit)))
    rw [Set.image_image, Set.image_id', isCompact_iff_finite] at this
    exact Set.infinite_univ this

end Examples

end Cascade.Settling.Obstructions
