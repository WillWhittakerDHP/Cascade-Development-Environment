import Research.B007.Referent

/-!
# B007 critic-2: witnesses against / around `B007.Referent`

Not adopted.  Commission B007, participant critic-2, Cascade 1.0.1 (1.0.1+lean4.36.0).
-/

namespace B007.ReferentCritic

open Organization.Incidence Cascade.Support B006.Grounds B007.Referent B007.Referent.Valve

/-! ## K1. In the valve, the post-withdrawal follow-up IS a function of the warranted set together
with the reply's own warrant bit (for every premise set `S`, not only `C ∖ {tL}`).  So
`followup_not_function_of_warrant` fails there only because `F` is not told which reply. -/

theorem other_mem_iff (a : Side) (W : Set Side) :
    other a ∈ W ↔ W = Set.univ ∨ (W.Nonempty ∧ a ∉ W) := by
  constructor
  · intro h
    by_cases ha : a ∈ W
    · left
      refine Set.eq_univ_of_forall fun x => ?_
      cases a <;> cases x <;> assumption
    · exact Or.inr ⟨⟨_, h⟩, ha⟩
  · rintro (h | ⟨⟨x, hx⟩, ha⟩)
    · rw [h]; trivial
    · cases a <;> cases x <;> first | exact hx | exact absurd hx ha

theorem valve_followup_function_of_set_and_own_bit :
    ∃ F : Set Side → Prop → Prop × Prop,
      ∀ (S : Set Prem) (a : Side),
        verdict (Q a) (Γ S) = F (up R (Γ S)) (a ∈ up R (Γ S)) := by
  refine ⟨fun W aft => (W = Set.univ ∨ (W.Nonempty ∧ ¬ aft), False), fun S a => ?_⟩
  refine Prod.ext (propext ?_) (propext ⟨fun h => not_fails_all (other a) S h, False.elim⟩)
  exact other_mem_iff a (up R (Γ S))

/-- But the reply's own warrant trajectory alone does not determine it (this is the genuine
content of `reply_survival_indep_followup`). -/
theorem valve_followup_not_function_of_own_trajectory :
    ¬ ∃ G : Prop → Prop → Prop × Prop,
      ∀ (S : Set Prem) (a : Side),
        verdict (Q a) (Γ S) = G (a ∈ up R (Γ Set.univ)) (a ∈ up R (Γ S)) := by
  rintro ⟨G, hG⟩
  obtain ⟨⟨hl, -, hyl, -, -, -⟩, -, ⟨hr', hnr, -⟩⟩ := valve_separation
  obtain ⟨⟨hr, -⟩, -⟩ := reply_survival_indep_followup
  have h1 := hG Set.univ .left
  have h2 := hG W .right
  have e1 : (Side.left ∈ up R (Γ Set.univ)) = True := eq_true hl
  have e2 : (Side.right ∈ up R (Γ Set.univ)) = True := eq_true hr
  have e3 : (Side.right ∈ up R (Γ W)) = True := eq_true hr'
  rw [e1] at h1
  rw [e2, e3] at h2
  exact hnr (cast (congrArg Prod.fst (h1.trans h2.symm)) hyl)

/-! ## K2. The negative-ground condition in C3/C4 is needed: same Yes-grounds (both empty),
different No-grounds, not interchangeable.  Stated for a referent continuation, so it also
shows that `interch_referent_iff` needs the negative B006 family, not only `Dset R`. -/

/-- Referents `true`/`false`: `true` is acceptable only at `leftOnly`; `false` never. -/
def Rx : St → Bool → Prop
  | m, true => m = St.leftOnly
  | _, false => False

theorem leftOnly_mem_empty : St.leftOnly ∈ Γ (∅ : Set Prem) :=
  ⟨trivial, fun p hp => (Set.notMem_empty p hp).elim⟩

theorem Dset_Rx_empty (b : Bool) (C : Set Prem) : Dset Rx Set.univ prem C b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun S hS => ?_
  have := hS.2 (both_mem S)
  cases b with
  | false => exact (this : False)
  | true => exact nomatch (this : St.both = St.leftOnly)

theorem negative_condition_needed :
    Dset Rx Set.univ prem Set.univ true = Dset Rx Set.univ prem Set.univ false ∧
      Dset (fun m c => ¬ Rx m c) Set.univ prem Set.univ true ≠
        Dset (fun m c => ¬ Rx m c) Set.univ prem Set.univ false ∧
      YesG Set.univ prem Set.univ (fun a m => Rx m (id a)) true =
        YesG Set.univ prem Set.univ (fun a m => Rx m (id a)) false ∧
      ¬ Interch Set.univ prem Set.univ (fun a m => Rx m (id a)) true false := by
  have hne : Dset (fun m c => ¬ Rx m c) Set.univ prem Set.univ true ≠
      Dset (fun m c => ¬ Rx m c) Set.univ prem Set.univ false := by
    intro h
    have hmem : (∅ : Set Prem) ∈ Dset (fun m c => ¬ Rx m c) Set.univ prem Set.univ false :=
      ⟨Set.empty_subset _, fun _ _ h => h⟩
    rw [← h] at hmem
    exact hmem.2 leftOnly_mem_empty rfl
  refine ⟨by rw [Dset_Rx_empty, Dset_Rx_empty], hne, ?_, fun h => hne ?_⟩
  · show Dset Rx Set.univ prem Set.univ true = Dset Rx Set.univ prem Set.univ false
    rw [Dset_Rx_empty, Dset_Rx_empty]
  · exact ((interch_referent_iff Set.univ prem Set.univ Rx id true false).1 h).2

/-! ## K3. Rival formulation: the pair verdict is exactly the image of the question on the family
(four values of `Set Prop` restricted to `{True, False}` ↔ four pairs).  Hence `Interch` is
agreement of images `Q a '' Γ_S = Q b '' Γ_S` for every `S ⊆ C`. -/

section Rival
variable {M : Type}

theorem mem_image_true (φ : M → Prop) (Γ : Set M) : True ∈ φ '' Γ ↔ ∃ m ∈ Γ, φ m :=
  ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, h ▸ trivial⟩, fun ⟨m, hm, h⟩ => ⟨m, hm, eq_true h⟩⟩

theorem mem_image_false (φ : M → Prop) (Γ : Set M) : False ∈ φ '' Γ ↔ ∃ m ∈ Γ, ¬ φ m :=
  ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, of_eq_false h⟩, fun ⟨m, hm, h⟩ => ⟨m, hm, eq_false h⟩⟩

theorem verdict_fst_iff_image (φ : M → Prop) (Γ : Set M) :
    (verdict φ Γ).1 ↔ False ∉ φ '' Γ := by
  rw [mem_image_false]
  exact ⟨fun h ⟨m, hm, hn⟩ => hn (h m hm), fun h m hm => by_contra fun hn => h ⟨m, hm, hn⟩⟩

theorem verdict_snd_iff_image (φ : M → Prop) (Γ : Set M) :
    (verdict φ Γ).2 ↔ True ∉ φ '' Γ := by
  rw [mem_image_true]
  exact ⟨fun h ⟨m, hm, hp⟩ => h m hm hp, fun h m hm hp => h ⟨m, hm, hp⟩⟩

theorem verdict_eq_iff_image_eq (φ ψ : M → Prop) (Γ : Set M) :
    verdict φ Γ = verdict ψ Γ ↔ φ '' Γ = ψ '' Γ := by
  constructor
  · intro h
    have h1 : False ∈ φ '' Γ ↔ False ∈ ψ '' Γ := by
      rw [← not_iff_not, ← verdict_fst_iff_image, ← verdict_fst_iff_image, h]
    have h2 : True ∈ φ '' Γ ↔ True ∈ ψ '' Γ := by
      rw [← not_iff_not, ← verdict_snd_iff_image, ← verdict_snd_iff_image, h]
    ext p
    rcases Classical.propComplete p with rfl | rfl
    · exact h2
    · exact h1
  · intro h
    refine Prod.ext (propext ?_) (propext ?_)
    · rw [verdict_fst_iff_image, verdict_fst_iff_image, h]
    · rw [verdict_snd_iff_image, verdict_snd_iff_image, h]

theorem interch_iff_image {A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P)
    (Q : A → M → Prop) (a b : A) :
    Interch base prem C Q a b ↔ ∀ S ⊆ C, Q a '' fam base prem S = Q b '' fam base prem S :=
  forall₂_congr fun _ _ => verdict_eq_iff_image_eq _ _ _

end Rival

/-! ## K4. C4 holds even among referent continuations of the same `R`:
`f = other` (B007's `Q`) and `f = const left` give different `≈_C`. -/

theorem interch_not_function_of_R_referent :
    ¬ ∃ Φ : Side → Side → Prop,
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ (fun _ m => R m Side.left) a b) ∧
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ (fun a m => R m (other a)) a b) := by
  rintro ⟨Φ, h1, h2⟩
  exact interch_at_C_not_interch.2 ((h2 _ _).1 ((h1 _ _).2 fun _ _ => rfl))

end B007.ReferentCritic
