import Research.HorizonSimulation.Examples

/-!
# Impossibility certificates (B068, target 6)

* `Q M W = admᶜ ∪ {s | ∀ c enabled, resp s c meets W}`: the dual of `P` (`compl_P`:
  `(P D)ᶜ = Q Dᶜ`).
* `compl_iter`: `(iter M n)ᶜ = Q^[n] admᶜ`; hence `not_mem_L_iff`: `s ∉ L` iff `s` lies in a
  finite stage `Q^[n] admᶜ`.
* `IsCert M W r`: every admitted `w ∈ W` and every enabled choice at `w` has a response
  `w' ∈ W` with `r w' w` (non-admitted members of `W` need nothing).
* `not_mem_V_iff_wf`: `s ∉ V` iff some `W ∋ s` is certified by a well-founded relation.
* `not_mem_V_iff_ranking`: `s ∉ V` iff some `W ∋ s` is certified by `ρ w' < ρ w` for an ordinal
  rank `ρ : S → Ordinal.{0}`.
* `MachineB.omega_le_rank`, `MachineB.no_nat_ranking`: in machine B every ordinal ranking that
  certifies the start gives it rank at least `ω`, so no `ℕ`-valued ranking certifies it, though an
  ordinal one does (`MachineB.start_has_ranking`).
-/

set_option autoImplicit false

namespace HorizonSimulation

open B040.ChoicePredecessor Ordinal

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- The dual of `P`: non-admitted states, and states every enabled choice of which meets `W`. -/
def Q (W : Set S) : Set S := M.admᶜ ∪ {s | ∀ c, M.en s c → (M.resp s c ∩ W).Nonempty}

theorem compl_P (D : Set S) : (P M D)ᶜ = Q M Dᶜ := by
  ext s
  by_cases hs : s ∈ M.adm
  · rw [Set.mem_compl_iff, not_mem_P_iff M hs]
    constructor
    · exact fun h => Or.inr h
    · rintro (h | h)
      · exact absurd hs h
      · exact h
  · exact iff_of_true (fun h => hs h.1) (Or.inl hs)

/-- **6(a).** The complement of the `n`-th horizon is the `n`-th `Q`-stage from `admᶜ`. -/
theorem compl_iter : ∀ n, (iter M n)ᶜ = (Q M)^[n] M.admᶜ
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← compl_iter n]
    exact compl_P M (iter M n)

/-- **6(a).** A state fails `L` iff it lies in some finite `Q`-stage. -/
theorem not_mem_L_iff (s : S) : s ∉ L M ↔ ∃ n, s ∈ (Q M)^[n] M.admᶜ := by
  constructor
  · intro h
    rw [mem_L_iff] at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, compl_iter M n ▸ hn⟩
  · rintro ⟨n, hn⟩ hL
    rw [← compl_iter] at hn
    exact hn ((mem_L_iff M).1 hL n)

/-- `W` is certified losing along `r`: each admitted member, for each enabled choice, has a
response in `W` that is `r`-below it. -/
def IsCert (W : Set S) (r : S → S → Prop) : Prop :=
  ∀ w ∈ W, w ∈ M.adm → ∀ c, M.en w c → ∃ w' ∈ M.resp w c, w' ∈ W ∧ r w' w

/-- An ordinal ranking certificate. -/
def IsRanking (W : Set S) (ρ : S → Ordinal.{0}) : Prop := IsCert M W (fun a b => ρ a < ρ b)

theorem not_mem_V_of_cert {W : Set S} {r : S → S → Prop} (hwf : WellFounded r)
    (h : IsCert M W r) : ∀ w ∈ W, w ∉ V M := by
  intro w
  refine hwf.induction (C := fun w => w ∈ W → w ∉ V M) w ?_
  intro w ih hw hV
  obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge hV
  obtain ⟨w', hw', hw'W, hr'⟩ := h w hw ha c hc
  exact ih w' hr' hw'W (hr hw')

/-- Losing within ordinal `o` (skolemized so that the inductive is not nested). -/
inductive LoseAt : Ordinal.{0} → S → Prop
  | nadm {o : Ordinal.{0}} {s : S} : s ∉ M.adm → LoseAt o s
  | step {o : Ordinal.{0}} {s : S} : s ∈ M.adm → (f : ∀ c, M.en s c → S) →
      (p : ∀ c, M.en s c → Ordinal.{0}) → (∀ c h, f c h ∈ M.resp s c) → (∀ c h, p c h < o) →
      (∀ c h, LoseAt (p c h) (f c h)) → LoseAt o s

theorem exists_loseAt_of_not_mem_V {s : S} (hs : s ∉ V M) : ∃ o, LoseAt M o s := by
  by_contra hno
  let D : Set S := {t | ¬ ∃ o, LoseAt M o t}
  have hD : D ⊆ P M D := by
    intro t ht
    have hta : t ∈ M.adm := by
      by_contra h
      exact ht ⟨0, LoseAt.nadm h⟩
    refine (mem_P_iff_not_defeats M hta).2 fun hdef => ht ?_
    have hpick : ∀ c (_ : M.en t c), ∃ w ∈ M.resp t c, ∃ o, LoseAt M o w := fun c h => by
      obtain ⟨w, hw, hwD⟩ := hdef c h
      exact ⟨w, hw, not_not.1 hwD⟩
    choose f hf p hp using hpick
    let g : {c // M.en t c} → Ordinal.{0} := fun c => p c.1 c.2
    have hb : BddAbove (Set.range g) := bddAbove_of_small
    exact ⟨iSup g + 1, LoseAt.step hta f p hf
      (fun c h => lt_of_le_of_lt (le_ciSup hb ⟨c, h⟩) (lt_add_one _)) hp⟩
  exact hs ((P M).le_gfp hD hno)

/-- The set of states losing within some ordinal. -/
def loseSet : Set S := {s | ∃ o, LoseAt M o s}

/-- The least ordinal within which `s` loses. -/
noncomputable def rank (s : S) : Ordinal.{0} := sInf {o | LoseAt M o s}

theorem loseAt_rank {s : S} (h : s ∈ loseSet M) : LoseAt M (rank M s) s :=
  csInf_mem (s := {o | LoseAt M o s}) h

theorem rank_le {s : S} {o : Ordinal.{0}} (h : LoseAt M o s) : rank M s ≤ o := csInf_le' h

theorem loseSet_isRanking : IsRanking M (loseSet M) (rank M) := by
  intro w hw ha c hc
  cases loseAt_rank M hw with
  | nadm hna => exact absurd ha hna
  | step _ f p hf hp hl =>
    exact ⟨f c hc, hf c hc, ⟨_, hl c hc⟩, lt_of_le_of_lt (rank_le M (hl c hc)) (hp c hc)⟩

/-- **6(b), ordinal form.** `s ∉ V` iff an ordinal ranking certifies some `W ∋ s`. -/
theorem not_mem_V_iff_ranking (s : S) :
    s ∉ V M ↔ ∃ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W ∧ IsRanking M W ρ := by
  constructor
  · intro hs
    exact ⟨loseSet M, rank M, exists_loseAt_of_not_mem_V M hs, loseSet_isRanking M⟩
  · rintro ⟨W, ρ, hs, h⟩
    exact not_mem_V_of_cert M (InvImage.wf ρ wellFounded_lt) h s hs

/-- **6(b), well-founded form.** `s ∉ V` iff some `W ∋ s` is certified along a well-founded
relation. -/
theorem not_mem_V_iff_wf (s : S) :
    s ∉ V M ↔ ∃ (W : Set S) (r : S → S → Prop), WellFounded r ∧ s ∈ W ∧ IsCert M W r := by
  constructor
  · intro hs
    obtain ⟨W, ρ, hsW, h⟩ := (not_mem_V_iff_ranking M s).1 hs
    exact ⟨W, _, InvImage.wf ρ wellFounded_lt, hsW, h⟩
  · rintro ⟨W, r, hwf, hs, h⟩
    exact not_mem_V_of_cert M hwf h s hs

end General

namespace MachineB

theorem le_rank_some {W : Set (Option ℕ)} {ρ : Option ℕ → Ordinal.{0}}
    (h : IsRanking M W ρ) : ∀ i : ℕ, some i ∈ W → (i : Ordinal.{0}) ≤ ρ (some i)
  | 0 => fun _ => by simp
  | i + 1 => fun hw => by
    obtain ⟨w', hw', hw'W, hlt⟩ := h (some (i + 1)) hw trivial i rfl
    have hw'' : w' = some i := hw'
    subst hw''
    have := le_rank_some h i hw'W
    push_cast
    exact Order.add_one_le_of_lt (lt_of_le_of_lt this hlt)

/-- **6(b), machine B.** Any ordinal ranking certifying the start gives it rank at least `ω`. -/
theorem omega_le_rank {W : Set (Option ℕ)} {ρ : Option ℕ → Ordinal.{0}}
    (h : IsRanking M W ρ) (hs : none ∈ W) : ω ≤ ρ none := by
  refine omega0_le.2 fun n => ?_
  obtain ⟨w', hw', hw'W, hlt⟩ := h none hs trivial n trivial
  have hw'' : w' = some n := hw'
  subst hw''
  exact le_of_lt (lt_of_le_of_lt (le_rank_some h n hw'W) hlt)

/-- **6(b), machine B.** No `ℕ`-valued ranking certifies the start. -/
theorem no_nat_ranking :
    ¬ ∃ (W : Set (Option ℕ)) (ρ : Option ℕ → ℕ), none ∈ W ∧ IsCert M W (fun a b => ρ a < ρ b) := by
  rintro ⟨W, ρ, hs, h⟩
  have hR : IsRanking M W (fun s => (ρ s : Ordinal.{0})) := by
    intro w hw ha c hc
    obtain ⟨w', hw', hw'W, hlt⟩ := h w hw ha c hc
    exact ⟨w', hw', hw'W, show (ρ w' : Ordinal.{0}) < ρ w from Nat.cast_lt.2 hlt⟩
  exact absurd (omega_le_rank hR hs) (not_le.2 (natCast_lt_omega0 _))

/-- The start of machine B does have an ordinal ranking certificate. -/
theorem start_has_ranking :
    ∃ (W : Set (Option ℕ)) (ρ : Option ℕ → Ordinal.{0}), none ∈ W ∧ IsRanking M W ρ :=
  (not_mem_V_iff_ranking M none).1 start_not_mem_V

end MachineB

end HorizonSimulation
