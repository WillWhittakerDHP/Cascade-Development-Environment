import Mathlib
import COMMISSIONS.«B3-A08».organized.Formation

/-!
# Finitely many admitted successor states per state suffice for the viability limit

Card pc3ewn6a (B3-A08).  `Sys`, `pre`, `formedN`, `ViabDomain`, `Viab` and the lemmas `pre_mono`,
`pre_sub_adm`, `formedN_succ_sub`, `formedN_antitone`, `viab_domain`, `viab_largest`, `viab_fixed`,
`viab_greatest_fixed`, `viab_sub_formedN` are copied verbatim from `B3A08.Formation` (lab/rr15-a08
6507490, Formation.lean, sha256 acdf9917…).  The source proves `Viab T = ⋂ n, formedN T n` for a finite
state type (`viab_eq_iInter`).

* `viab_eq_iInter_of_finiteSucc`: the same equality when each admitted state has only finitely many
  admitted successor states (over all inputs).  States and inputs may be infinite.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.ViabilityFiniteSuccessors

variable {S X : Type}

structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable (T : Sys S X)

def pre (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ K}

def formedN : ℕ → Set S
  | 0 => T.adm
  | n + 1 => pre T (formedN n)

def ViabDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D

def Viab : Set S := ⋃₀ {D | ViabDomain T D}

theorem pre_mono {K K' : Set S} (h : K ⊆ K') : pre T K ⊆ pre T K' :=
  fun _ ⟨hs, x, s', hst, hk⟩ => ⟨hs, x, s', hst, h hk⟩

theorem pre_sub_adm (K : Set S) : pre T K ⊆ T.adm := fun _ h => h.1

theorem formedN_succ_sub : ∀ n, formedN T (n + 1) ⊆ formedN T n
  | 0 => pre_sub_adm T _
  | n + 1 => pre_mono T (formedN_succ_sub n)

theorem formedN_antitone : Antitone (formedN T) :=
  antitone_nat_of_succ_le (formedN_succ_sub T)

theorem viab_domain : ViabDomain T (Viab T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩
    obtain ⟨x, s', h, h'⟩ := hD.2 s hs
    exact ⟨x, s', h, D, hD, h'⟩

theorem viab_largest {D : Set S} (hD : ViabDomain T D) : D ⊆ Viab T :=
  fun _ hs => ⟨D, hD, hs⟩

theorem viab_fixed : pre T (Viab T) = Viab T := by
  apply Set.Subset.antisymm
  · intro s hs
    have hD : ViabDomain T (insert s (Viab T)) := by
      refine ⟨Set.insert_subset hs.1 (viab_domain T).1, ?_⟩
      intro t ht
      rcases ht with rfl | ht
      · obtain ⟨x, s', h, h'⟩ := hs.2
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
      · obtain ⟨x, s', h, h'⟩ := (viab_domain T).2 t ht
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
    exact viab_largest T hD (Set.mem_insert _ _)
  · intro s hs
    exact ⟨(viab_domain T).1 hs, (viab_domain T).2 s hs⟩

theorem viab_greatest_fixed {K : Set S} (hK : K ⊆ pre T K) : K ⊆ Viab T :=
  viab_largest T ⟨fun _ hs => (hK hs).1, fun s hs => (hK hs).2⟩

theorem viab_sub_formedN : ∀ n, Viab T ⊆ formedN T n
  | 0 => (viab_domain T).1
  | n + 1 => by
    rw [← viab_fixed T]
    exact pre_mono T (viab_sub_formedN n)

/-- Admitted successor states of `s`, over all inputs. -/
def succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

/-- **Finitely many admitted successors per admitted state suffice for `Viab = ⋂ formedN`.** -/
theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ T.adm, (succSet T s).Finite) :
    Viab T = ⋂ n, formedN T n := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter (viab_sub_formedN T)
  · apply viab_greatest_fixed
    intro s hs
    have hsn : ∀ n, s ∈ formedN T n := Set.mem_iInter.1 hs
    have hadm : s ∈ T.adm := hsn 0
    haveI : Finite (succSet T s) := (hfin s hadm).to_subtype
    let c : ℕ → Set (succSet T s) := fun n => {t | t.1 ∈ formedN T n}
    have hc : Antitone c := fun m n hmn t ht => formedN_antitone T hmn ht
    have hne : ∀ n, (c n).Nonempty := by
      intro n
      obtain ⟨-, x, t, hst, ht⟩ := hsn (n + 1)
      have htadm : t ∈ T.adm := formedN_antitone T (Nat.zero_le n) ht
      exact ⟨⟨t, htadm, x, hst⟩, ht⟩
    obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
    obtain ⟨t, ht⟩ := hne n₀
    have hall : ∀ m, t.1 ∈ formedN T m := by
      intro m
      rcases le_total m n₀ with h | h
      · exact formedN_antitone T h ht
      · have : c n₀ = c m := hn₀ m h
        have ht' : t ∈ c m := this ▸ ht
        exact ht'
    obtain ⟨x, hx⟩ := t.2.2
    exact ⟨hadm, x, t.1, hx, Set.mem_iInter.2 hall⟩

end RR18.ViabilityFiniteSuccessors
