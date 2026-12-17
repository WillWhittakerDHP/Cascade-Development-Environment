import Research.B006.Grounds

open Corpus.Withdrawal (LabelLoss.R rBase rPrem rR)
open Corpus.Withdrawal.LabelLoss (Prem Prem.q R Resp prem)


/-!
# B006 critic-2 probes on `B006.Grounds` (abdb7f2b)

* `withdraw_bridge`, `withdraw_bridge_finite`: passing to the catalogue `C \ Y` and asking
  `C \ Y ∈ Dset (C \ Y) a` is exactly the release's withdrawal `Excludes (C \ Y)`, and (finite `C`)
  is the withdrawal criterion `Corpus.Withdrawal.exclusion_survives_iff_finite` read through `mem_min_Dset_iff_isSupport`.
* `Hstar`: a common weakening of both hypotheses of T2(d); `Min_D_eq_of_Hstar`.
* `Uinf_neither_but_eq`: equality of minimal families holds in a model where neither stated hypothesis
  holds (so "fails without both" can only mean "can fail").
* `Uh_*`: `Hstar` holds where neither stated hypothesis holds.
-/

namespace B006.CriticGrounds

open Organization.Incidence Cascade.Support B005.MeetFutures B006.Grounds
open Corpus.Withdrawal (IsGround Grounds MinComplete not_isGround_infSets)

section Bridge
variable {M A P' : Type} (R : M → A → Prop) (base : Set M) (prem : P' → M → Prop)

theorem withdraw_bridge (C Y : Set P') (a : A) :
    C \ Y ∈ Dset R base prem (C \ Y) a ↔ Excludes base prem (fun m => R m a) {False} (C \ Y) :=
  ⟨fun h => (mem_up_fam_iff_excludes R base prem _ a).1 h.2,
   fun h => ⟨subset_rfl, (mem_up_fam_iff_excludes R base prem _ a).2 h⟩⟩

theorem withdraw_bridge_finite [DecidableEq P'] (C : Finset P') (Y : Set P') (a : A) :
    (↑C \ Y) ∈ Dset R base prem (↑C \ Y) a ↔
      ∃ S ∈ Grounds (Dset R base prem ↑C a) ↑C, Disjoint S Y := by
  rw [withdraw_bridge, Corpus.Withdrawal.exclusion_survives_iff_finite C.finite_toSet]
  simp only [mem_min_Dset_iff_isSupport]

end Bridge

section Hstar
variable {M A P' : Type} {R : M → A → Prop} {base : Set M} {prem : P' → M → Prop} {C : Set P'}

variable (R base prem C) in
/-- Every warranting `T ⊆ C` contains some per-response minimal ground. -/
def Hstar : Prop :=
  ∀ T ⊆ C, T ∈ D R base prem C → ∃ N ∈ ⋃ a, Grounds (Dset R base prem C a) C, N ⊆ T

theorem Hstar_of_minComplete (hc : MinComplete (D R base prem C) C) : Hstar R base prem C := by
  intro T hT hTD
  obtain ⟨N, hNT, hN⟩ := hc T hT hTD
  exact ⟨N, Min_D_subset ⟨hNT.trans hT, hN⟩, hNT⟩

theorem Hstar_of_each (hc : ∀ a, MinComplete (Dset R base prem C a) C) : Hstar R base prem C := by
  intro T hT hTD
  obtain ⟨a, ha⟩ := mem_D.1 hTD
  obtain ⟨N, hNT, hN⟩ := hc a T hT ha
  exact ⟨N, Set.mem_iUnion.2 ⟨a, hNT.trans hT, hN⟩, hNT⟩

theorem Min_D_eq_of_Hstar (h : Hstar R base prem C) :
    Grounds (D R base prem C) C = Grounds (⋃ a, Grounds (Dset R base prem C a) C) C := by
  refine Set.Subset.antisymm Min_D_subset_Min_union ?_
  rintro S ⟨hSC, hSU, hmin⟩
  obtain ⟨a, haS⟩ := Set.mem_iUnion.1 hSU
  refine ⟨hSC, mem_D.2 ⟨a, haS.2.1⟩, fun T hT hTD => ?_⟩
  obtain ⟨N, hNU, hNT⟩ := h T (hT.subset.trans hSC) hTD
  exact hmin N (hNT.trans_ssubset hT) hNU

/-- `Hstar` is exactly labelled recovery of `D` from the per-response minimal grounds. -/
theorem Hstar_iff_labelled_recovery :
    Hstar R base prem C ↔ ∀ S ⊆ C,
      (S ∈ D R base prem C ↔ ∃ a, ∃ N ∈ Grounds (Dset R base prem C a) C, N ⊆ S) := by
  constructor
  · intro h S hSC
    refine ⟨fun hS => ?_, fun ⟨a, N, hN, hNS⟩ => mem_D.2 ⟨a, Dset_upward hNS hSC hN.2.1⟩⟩
    obtain ⟨N, hNU, hNS⟩ := h S hSC hS
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hNU
    exact ⟨a, N, ha, hNS⟩
  · intro h T hT hTD
    obtain ⟨a, N, hN, hNT⟩ := (h T hT).1 hTD
    exact ⟨N, Set.mem_iUnion.2 ⟨a, hN⟩, hNT⟩

end Hstar

/-- In the `Uinf` model of `recovery_fails_infinite`: neither hypothesis of T2(d) holds, yet the two
minimal families are equal (both empty); `Hstar` fails too. -/
theorem Uinf_neither_but_eq :
    ¬ MinComplete (D rR (rBase Uinf) rPrem Set.univ) Set.univ ∧
      ¬ (∀ a, MinComplete (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) ∧
      ¬ Hstar rR (rBase Uinf) rPrem Set.univ ∧
      Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ =
        Grounds (⋃ a, Grounds (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) Set.univ := by
  obtain ⟨-, h1, h2, hU, -, hrec⟩ := recovery_fails_infinite
  refine ⟨fun hc => hrec (recovers_of_minComplete hc), fun hc => ?_, fun h => ?_, h1.trans h2.symm⟩
  · obtain ⟨N, -, hN⟩ := hc () Set.univ subset_rfl
      (by rw [realize_Dset_univ Uinf Uinf_upper]; exact Set.infinite_univ)
    rw [realize_Dset_univ Uinf Uinf_upper] at hN
    exact not_isGround_infSets N hN
  · obtain ⟨N, hN, -⟩ := h Set.univ subset_rfl hU
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hN
    rw [realize_Dset_univ Uinf Uinf_upper] at ha
    exact not_isGround_infSets N ha.2

/-- `none ↦` sets containing some tail; `some n ↦` sets containing the tail `[n, ∞)`. -/
def Uh : Option ℕ → Set (Set ℕ)
  | none => {S | ∃ n, Set.Ici n ⊆ S}
  | some n => {S | Set.Ici n ⊆ S}

theorem Uh_upper : ∀ a, IsUpperSet (Uh a) := by
  intro a
  cases a with
  | none => exact fun S T hST ⟨n, hn⟩ => ⟨n, hn.trans hST⟩
  | some n => exact fun S T hST hS => hS.trans hST

theorem Uh_Dset (a : Option ℕ) : Dset rR (rBase Uh) rPrem Set.univ a = Uh a :=
  realize_Dset_univ Uh Uh_upper a

theorem Uh_tail_min (n : ℕ) : IsGround (Uh (some n)) (Set.Ici n) :=
  ⟨show Set.Ici n ⊆ Set.Ici n from subset_rfl, fun V hV hVU => (Set.ssubset_iff_subset_ne.1 hV).2
    (Set.Subset.antisymm hV.subset hVU)⟩

theorem Uh_none_noMin (S : Set ℕ) : ¬ IsGround (Uh none) S := by
  rintro ⟨⟨n, hn⟩, hmin⟩
  have hnS : n ∈ S := hn (Set.mem_Ici.2 le_rfl)
  apply hmin (S \ {n}) (Set.sdiff_singleton_ssubset.2 hnS)
  refine ⟨n + 1, fun k hk => ⟨hn (Set.mem_Ici.2 (Nat.le_of_succ_le hk)), fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff] at h; subst h; exact absurd (Set.mem_Ici.1 hk) (by omega)

theorem Uh_D (S : Set ℕ) : S ∈ D rR (rBase Uh) rPrem Set.univ ↔ ∃ n, Set.Ici n ⊆ S := by
  rw [mem_D]
  constructor
  · rintro ⟨a, ha⟩
    rw [Uh_Dset] at ha
    cases a with
    | none => exact ha
    | some n => exact ⟨n, ha⟩
  · intro h; exact ⟨none, by rw [Uh_Dset]; exact h⟩

/-- **`Hstar` is strictly weaker than the disjunction of the two stated hypotheses.** -/
theorem Uh_Hstar_neither :
    Hstar rR (rBase Uh) rPrem Set.univ ∧
      ¬ MinComplete (D rR (rBase Uh) rPrem Set.univ) Set.univ ∧
      ¬ (∀ a, MinComplete (Dset rR (rBase Uh) rPrem Set.univ a) Set.univ) := by
  refine ⟨fun T _ hTD => ?_, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨n, hn⟩ := (Uh_D T).1 hTD
    refine ⟨Set.Ici n, Set.mem_iUnion.2 ⟨some n, Set.subset_univ _, ?_⟩, hn⟩
    rw [Uh_Dset]; exact Uh_tail_min n
  · obtain ⟨S, -, hS, hmin⟩ := hc Set.univ subset_rfl ((Uh_D _).2 ⟨0, Set.subset_univ _⟩)
    apply Uh_none_noMin S
    refine ⟨(Uh_D S).1 hS, fun T hT hTU => hmin T hT ((Uh_D T).2 hTU)⟩
  · obtain ⟨S, -, hS⟩ := hc none Set.univ subset_rfl
      (by rw [Uh_Dset]; exact ⟨0, Set.subset_univ _⟩)
    rw [Uh_Dset] at hS
    exact Uh_none_noMin S hS

/-! ### A non-relabelling witness for T3 -/

open LabelLoss in
/-- Both responses acceptable exactly where `p` holds. -/
def Rflat : Bool × Bool → Resp → Prop := fun m _ => m.1 = true

open LabelLoss in
theorem flat_sameIssue :
    ∀ Δ ⊆ (Set.univ : Set (Bool × Bool)),
      (∃ x, ∀ m ∈ Δ, LabelLoss.R m x) ↔ (∃ x, ∀ m ∈ Δ, Rflat m x) := by
  intro Δ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨.a, fun m hm => ?_⟩
    cases x
    · exact hx m hm
    · exact (hx m hm).1
  · rintro ⟨x, hx⟩
    exact ⟨.a, fun m hm => hx m hm⟩

open LabelLoss in
/-- Same `D` on every catalogue; after withdrawing `q`, `Rflat` keeps **both** responses while `R`
loses `b`. The two relations are not label permutations of each other (under `Rflat` the two
responses have equal `Dset`s; under `R` they do not). -/
theorem flat_keeps_both :
    (∀ C : Set Prem, D LabelLoss.R Set.univ prem C = D Rflat Set.univ prem C) ∧
      Set.univ \ {Prem.q} ∈ Dset Rflat Set.univ prem (Set.univ \ {Prem.q}) .b ∧
      Set.univ \ {Prem.q} ∉ Dset LabelLoss.R Set.univ prem (Set.univ \ {Prem.q}) .b := by
  refine ⟨fun C => D_eq_of_sameIssue flat_sameIssue C, ⟨subset_rfl, fun m hm => ?_⟩,
    label_loss.2.2.2.2.2.2.2⟩
  exact hm.2 .p ⟨trivial, by simp⟩

end B006.CriticGrounds
