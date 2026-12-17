import Research.B006.Grounds

/-!
# B007 — follow-ups whose meaning is fixed by the reply

Research Lean (not adopted), commission B007, participant formalizer-1, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Builds on `Research/B006/Grounds.lean` (lab/formal-b006-grounds,
abdb7f2b, unchanged) for `Dset`, `mem_up_fam_iff_excludes`, `Dset_eq_excludes`,
`mem_min_Dset_iff_isSupport`, `LabelLoss.min_principal`, and on
the maintained subject `CascadeMemory/Corpus/Withdrawal` for the withdrawal criterion
(`exclusion_survives_iff_finite`, and `excludes_sub_iff` at `minComplete_of_finite`), which
`Research/B005/WithdrawalSurvival.lean` first stated as `withdraw_survives_iff`, `survival`.
`Γ_S` is the release's `Cascade.Support.fam base prem S`; `up` is `Organization.Incidence.up`.

A follow-up is `Q : A → M → Prop`: `Q a` is the yes/no question asked after reply `a`.
Its verdict on a family `Γ` is the pair `verdict (Q a) Γ = (∀ m ∈ Γ, Q a m, ∀ m ∈ Γ, ¬ Q a m)`
(a pair, not the release's `Field`, so that the empty family — both components true — is
visible).  Its per-answer ground families are B006's `Dset` for the response relations
`Qrel Q m a := Q a m` and `Qneg Q m a := ¬ Q a m`.

* §1 Valve: `Valve.valve_separation`, `Valve.followup_not_function_of_warrant`,
  `Valve.reply_survival_indep_followup`, `Valve.survival_not_implies`.
* §2 `yes_after_withdraw_iff`, `no_after_withdraw_iff` (no finiteness),
  `yes_after_withdraw_iff_support`, `no_after_withdraw_iff_support` (finite `C`),
  `yes_survival_of_same_supports` (only `Q a`'s supports matter; `R` does not occur),
  `Valve.supports_R`, `Valve.supports_Q`, `Valve.reply_grounds_do_not_fix_followup`.
* §3 `Interch`, `interch_iff_grounds`, `interch_iff_supports` (finite `C`),
  `interch_equivalence`, `interch_iff_future_eq`, `interch_coarsest`,
  `Valve.interch_at_C_not_interch`, `Valve.interch_iff_eq`.
* §4 `Valve.interch_strictly_finer_than_warranted`, `Valve.interch_not_function_of_R`,
  `yesG_referent`, `noG_referent`, `interch_referent_iff`, `Valve.Q_is_referent`.
* §5 `Factor.comp_edit_eq`, `Factor.invariant_iff_const_on_reach`.
-/

namespace B007.Referent

open Organization.Incidence Cascade.Support B005.MeetFutures B006.Grounds

/-- The verdict of a yes/no question `φ` on a family `Γ`: (yes warranted, no warranted). -/
def verdict {M : Type} (φ : M → Prop) (Γ : Set M) : Prop × Prop :=
  (∀ m ∈ Γ, φ m, ∀ m ∈ Γ, ¬ φ m)

section General
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- The follow-up read as a response relation: reply `a` is "accepted" at `m` iff `Q a m`. -/
def Qrel : M → A → Prop := fun m a => Q a m
/-- Its negation as a response relation. -/
def Qneg : M → A → Prop := fun m a => ¬ Q a m

/-- Per-answer ground family of the follow-up's Yes after reply `a` (B006 `Dset` of `Qrel Q`). -/
def YesG (a : A) : Set (Set P) := Dset (Qrel Q) base prem C a
/-- Per-answer ground family of the follow-up's No after reply `a`. -/
def NoG (a : A) : Set (Set P) := Dset (Qneg Q) base prem C a

theorem verdict_fst_iff (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).1 ↔ a ∈ up (Qrel Q) (fam base prem S) := Iff.rfl
theorem verdict_snd_iff (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).2 ↔ a ∈ up (Qneg Q) (fam base prem S) := Iff.rfl

/-! ## §2. Where the withdrawal reaches the follow-up -/

/-- **§2.** After reply `a`, the follow-up's Yes holds on `Γ_{C∖Y}` iff `C ∖ Y` lies in the
per-answer ground family of `Q a`.  (Near-definitional.) -/
theorem yes_after_withdraw_iff (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (C \ Y))).1 ↔ C \ Y ∈ YesG base prem C Q a :=
  ⟨fun h => ⟨Set.sdiff_subset, h⟩, fun h => h.2⟩

theorem no_after_withdraw_iff (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (C \ Y))).2 ↔ C \ Y ∈ NoG base prem C Q a :=
  ⟨fun h => ⟨Set.sdiff_subset, h⟩, fun h => h.2⟩

/-- The follow-up's Yes on `Γ_S` is the release's exclusion of `False` for the question `Q a`. -/
theorem yes_iff_excludes (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).1 ↔ Excludes base prem (Q a) {False} S :=
  mem_up_fam_iff_excludes (Qrel Q) base prem S a

theorem no_iff_excludes (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).2 ↔ Excludes base prem (fun m => ¬ Q a m) {False} S :=
  mem_up_fam_iff_excludes (Qneg Q) base prem S a

/-- **§2, finite catalogue.** The follow-up's Yes after reply `a` survives withdrawal of `Y` iff
some release support (in `C`) of the exclusion of `False` for `Q a` is disjoint from `Y`. -/
theorem yes_after_withdraw_iff_support [DecidableEq P] (C : Finset P) (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (↑C \ Y))).1 ↔
      ∃ S, IsSupport base prem (Q a) {False} ↑C S ∧ Disjoint S Y :=
  (yes_iff_excludes base prem Q a _).trans (Corpus.Withdrawal.exclusion_survives_iff_finite C.finite_toSet Y)

theorem no_after_withdraw_iff_support [DecidableEq P] (C : Finset P) (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (↑C \ Y))).2 ↔
      ∃ S, IsSupport base prem (fun m => ¬ Q a m) {False} ↑C S ∧ Disjoint S Y :=
  (no_iff_excludes base prem Q a _).trans (Corpus.Withdrawal.exclusion_survives_iff_finite C.finite_toSet Y)

end General

/-- **§2, only the follow-up's supports matter.** For any two yes/no questions `φ, ψ` (e.g. `Q a`
and `Q' b`, under any response relations whatsoever — no `R` occurs), equal release supports in a
finite catalogue give the same Yes after every withdrawal. -/
theorem yes_survival_of_same_supports {M P : Type} [DecidableEq P] {base : Set M}
    {prem : P → M → Prop} (C : Finset P) {φ ψ : M → Prop}
    (h : ∀ S, IsSupport base prem φ {False} ↑C S ↔ IsSupport base prem ψ {False} ↑C S)
    (Y : Set P) :
    (verdict φ (fam base prem (↑C \ Y))).1 ↔ (verdict ψ (fam base prem (↑C \ Y))).1 := by
  rw [yes_after_withdraw_iff_support base prem (fun (_ : Unit) => φ) C () Y,
    yes_after_withdraw_iff_support base prem (fun (_ : Unit) => ψ) C () Y]
  exact exists_congr fun S => and_congr_left fun _ => h S

/-! ## §3. Interchangeability -/

section Interch
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- `a ≈_C b`: replies `a` and `b` give the same follow-up verdict on every `Γ_S`, `S ⊆ C`. -/
def Interch (a b : A) : Prop :=
  ∀ S ⊆ C, verdict (Q a) (fam base prem S) = verdict (Q b) (fam base prem S)

/-- **§3.** `a ≈_C b` iff the follow-up's Yes-ground families and No-ground families agree. -/
theorem interch_iff_grounds (a b : A) :
    Interch base prem C Q a b ↔
      YesG base prem C Q a = YesG base prem C Q b ∧ NoG base prem C Q a = NoG base prem C Q b := by
  constructor
  · intro H
    refine ⟨Set.ext fun S => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩,
      Set.ext fun S => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩⟩
    · exact cast (congrArg Prod.fst (H S h.1)) h.2
    · exact cast (congrArg Prod.fst (H S h.1)).symm h.2
    · exact cast (congrArg Prod.snd (H S h.1)) h.2
    · exact cast (congrArg Prod.snd (H S h.1)).symm h.2
  · rintro ⟨hY, hN⟩ S hS
    refine Prod.ext (propext ⟨fun h => ?_, fun h => ?_⟩) (propext ⟨fun h => ?_, fun h => ?_⟩)
    · exact ((Set.ext_iff.1 hY S).1 ⟨hS, h⟩).2
    · exact ((Set.ext_iff.1 hY S).2 ⟨hS, h⟩).2
    · exact ((Set.ext_iff.1 hN S).1 ⟨hS, h⟩).2
    · exact ((Set.ext_iff.1 hN S).2 ⟨hS, h⟩).2

end Interch

section Supports
variable {M A P : Type} {base : Set M} {prem : P → M → Prop}

/-- Agreement of exclusion on all subsets of `C` gives the same supports (no finiteness). -/
theorem isSupport_congr {B : Type} {q₁ q₂ : M → B} {X : Set B} {C : Set P}
    (h : ∀ S ⊆ C, Excludes base prem q₁ X S ↔ Excludes base prem q₂ X S) (S : Set P) :
    IsSupport base prem q₁ X C S ↔ IsSupport base prem q₂ X C S := by
  constructor
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (h S hSC).1 hx, fun T hT hTx => hmin T hT ((h T (hT.subset.trans hSC)).2 hTx)⟩
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (h S hSC).2 hx, fun T hT hTx => hmin T hT ((h T (hT.subset.trans hSC)).1 hTx)⟩

/-- For a finite catalogue, agreement of exclusion on all subsets iff same supports. -/
theorem excludes_agree_iff_supports [DecidableEq P] {B : Type} {q₁ q₂ : M → B} {X : Set B}
    (C : Finset P) :
    (∀ S ⊆ (↑C : Set P), Excludes base prem q₁ X S ↔ Excludes base prem q₂ X S) ↔
      ∀ S, IsSupport base prem q₁ X ↑C S ↔ IsSupport base prem q₂ X ↑C S := by
  refine ⟨isSupport_congr, fun h S hS => ?_⟩
  rw [Corpus.Withdrawal.excludes_sub_iff (Corpus.Withdrawal.minComplete_of_finite _ C.finite_toSet) hS,
    Corpus.Withdrawal.excludes_sub_iff (Corpus.Withdrawal.minComplete_of_finite _ C.finite_toSet) hS]
  exact exists_congr fun T => and_congr_left fun _ => h T

/-- `Dset` equality is agreement of the corresponding exclusions on subsets of `C`. -/
theorem Dset_eq_iff_excludes (R : M → A → Prop) (C : Set P) (a b : A) :
    Dset R base prem C a = Dset R base prem C b ↔
      ∀ S ⊆ C, Excludes base prem (fun m => R m a) {False} S ↔
        Excludes base prem (fun m => R m b) {False} S := by
  rw [Dset_eq_excludes, Dset_eq_excludes, Set.ext_iff]
  exact ⟨fun h S hS => (and_iff_right hS).symm.trans ((h S).trans (and_iff_right hS)),
    fun h S => ⟨fun ⟨hS, hx⟩ => ⟨hS, (h S hS).1 hx⟩, fun ⟨hS, hx⟩ => ⟨hS, (h S hS).2 hx⟩⟩⟩

/-- **§3, finite catalogue.** `a ≈_C b` iff `Q a`, `Q b` have the same release supports and
`¬ Q a`, `¬ Q b` have the same release supports. -/
theorem interch_iff_supports [DecidableEq P] (C : Finset P) (Q : A → M → Prop) (a b : A) :
    Interch base prem ↑C Q a b ↔
      (∀ S, IsSupport base prem (Q a) {False} ↑C S ↔ IsSupport base prem (Q b) {False} ↑C S) ∧
      (∀ S, IsSupport base prem (fun m => ¬ Q a m) {False} ↑C S ↔
        IsSupport base prem (fun m => ¬ Q b m) {False} ↑C S) := by
  rw [interch_iff_grounds, YesG, YesG, NoG, NoG, Dset_eq_iff_excludes, Dset_eq_iff_excludes]
  exact and_congr (excludes_agree_iff_supports C) (excludes_agree_iff_supports C)

end Supports

section Kernel
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- The future of reply `a`: the follow-up verdict at each subcatalogue of `C`. -/
def future (a : A) : {S : Set P // S ⊆ C} → Prop × Prop :=
  fun S => verdict (Q a) (fam base prem S.1)

/-- **§3, kernel.** `≈_C` is the kernel of `a ↦ future a`. -/
theorem interch_iff_future_eq (a b : A) :
    Interch base prem C Q a b ↔ future base prem C Q a = future base prem C Q b :=
  ⟨fun h => funext fun S => h S.1 S.2, fun h S hS => congrFun h ⟨S, hS⟩⟩

theorem interch_equivalence : Equivalence (Interch base prem C Q) :=
  ⟨fun _ _ _ => rfl, fun h S hS => (h S hS).symm, fun h h' S hS => (h S hS).trans (h' S hS)⟩

/-- **§3, coarsest (definitional: `Iff.rfl`).** A relation on replies preserves the follow-up
verdict at every `S ⊆ C` iff it is contained in `≈_C`; with `interch_equivalence`, `≈_C` is the
coarsest such equivalence. -/
theorem interch_coarsest (E : A → A → Prop) :
    (∀ a b, E a b → ∀ S ⊆ C, verdict (Q a) (fam base prem S) = verdict (Q b) (fam base prem S)) ↔
      ∀ a b, E a b → Interch base prem C Q a b := Iff.rfl

end Kernel

/-! ## §4. Referent maps -/

section Referent
variable {M A B P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P)
  (R : M → B → Prop) (f : A → B)

/-- When the follow-up after `a` asks about the referent `f a` (`Q a = R(·, f a)`), its Yes-ground
family is B006's `Dset R (f a)` (definitional). -/
theorem yesG_referent (a : A) :
    YesG base prem C (fun a m => R m (f a)) a = Dset R base prem C (f a) := rfl

theorem noG_referent (a : A) :
    NoG base prem C (fun a m => R m (f a)) a = Dset (fun m c => ¬ R m c) base prem C (f a) := rfl

/-- **§4.** For a referent map `f`, `a ≈_C b` iff the referents have the same B006 grounds
families, positive and negative. -/
theorem interch_referent_iff (a b : A) :
    Interch base prem C (fun a m => R m (f a)) a b ↔
      Dset R base prem C (f a) = Dset R base prem C (f b) ∧
      Dset (fun m c => ¬ R m c) base prem C (f a) =
        Dset (fun m c => ¬ R m c) base prem C (f b) :=
  interch_iff_grounds base prem C _ a b

end Referent

/-! ## §1 and witnesses: the valve -/

namespace Valve

inductive St | leftOnly | rightOnly | both
  deriving DecidableEq

inductive Side | left | right
  deriving DecidableEq

inductive Prem | tL | tR
  deriving DecidableEq

/-- The response relation: reply `a` ("valve `a` works") is acceptable at `m`, that is, valve `a`
works in situation `m`. -/
def R : St → Side → Prop
  | m, .left => m = .leftOnly ∨ m = .both
  | m, .right => m = .rightOnly ∨ m = .both

/-- The premise stating that valve `a` works. -/
def tOf : Side → Prem
  | .left => .tL
  | .right => .tR

/-- `tL`: "Left works"; `tR`: "Right works". -/
def prem : Prem → St → Prop
  | .tL => fun m => R m .left
  | .tR => fun m => R m .right

def other : Side → Side
  | .left => .right
  | .right => .left

/-- The follow-up after reply `a`: "does the other one work?" -/
def Q : Side → St → Prop := fun a m => R m (other a)

/-- `Γ_S`. -/
abbrev Γ (S : Set Prem) : Set St := fam Set.univ prem S

/-- The catalogue after withdrawing `tL`. -/
abbrev W : Set Prem := Set.univ \ {Prem.tL}

theorem prem_tOf (a : Side) : prem (tOf a) = fun m => R m a := by cases a <;> rfl

/-- Valve `a` works throughout `Γ_S` iff its premise is in `S`. -/
theorem works_all_iff (a : Side) (S : Set Prem) : (∀ m ∈ Γ S, R m a) ↔ tOf a ∈ S := by
  constructor
  · intro h
    by_contra hn
    cases a with
    | left =>
      have hm : St.rightOnly ∈ Γ S := ⟨trivial, fun p hp => by
        cases p with
        | tL => exact absurd hp hn
        | tR => exact Or.inl rfl⟩
      rcases h _ hm with h | h <;> cases h
    | right =>
      have hm : St.leftOnly ∈ Γ S := ⟨trivial, fun p hp => by
        cases p with
        | tL => exact Or.inl rfl
        | tR => exact absurd hp hn⟩
      rcases h _ hm with h | h <;> cases h
  · intro h m hm
    have := hm.2 (tOf a) h
    rwa [prem_tOf] at this

theorem both_mem (S : Set Prem) : St.both ∈ Γ S :=
  ⟨trivial, fun p _ => by cases p <;> exact Or.inr rfl⟩

/-- No valve fails throughout any `Γ_S`. -/
theorem not_fails_all (a : Side) (S : Set Prem) : ¬ ∀ m ∈ Γ S, ¬ R m a :=
  fun h => h _ (both_mem S) (by cases a <;> exact Or.inr rfl)

theorem tL_mem_univ : Prem.tL ∈ (Set.univ : Set Prem) := trivial
theorem tR_mem_univ : Prem.tR ∈ (Set.univ : Set Prem) := trivial
theorem tR_mem_W : Prem.tR ∈ W := ⟨trivial, by simp⟩
theorem tL_not_mem_W : Prem.tL ∉ W := fun h => h.2 rfl

/-- **§1, valve separation.** With `C = {tL, tR}`: both replies warranted and both follow-ups
Yes (and not No).  Withdrawing `tL`: reply Left is no longer warranted but its follow-up is Yes;
reply Right stays warranted but its follow-up is open (neither Yes nor No). -/
theorem valve_separation :
    (Side.left ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ Set.univ) ∧
      (verdict (Q .left) (Γ Set.univ)).1 ∧ ¬ (verdict (Q .left) (Γ Set.univ)).2 ∧
      (verdict (Q .right) (Γ Set.univ)).1 ∧ ¬ (verdict (Q .right) (Γ Set.univ)).2) ∧
    (Side.left ∉ up R (Γ W) ∧ (verdict (Q .left) (Γ W)).1) ∧
    (Side.right ∈ up R (Γ W) ∧ ¬ (verdict (Q .right) (Γ W)).1 ∧
      ¬ (verdict (Q .right) (Γ W)).2) := by
  refine ⟨⟨(works_all_iff .left _).2 trivial, (works_all_iff .right _).2 trivial,
    (works_all_iff .right _).2 trivial, not_fails_all .right _,
    (works_all_iff .left _).2 trivial, not_fails_all .left _⟩,
    ⟨fun h => tL_not_mem_W ((works_all_iff .left _).1 h), (works_all_iff .right _).2 tR_mem_W⟩,
    ⟨(works_all_iff .right _).2 tR_mem_W, fun h => tL_not_mem_W ((works_all_iff .left _).1 h),
      not_fails_all .left _⟩⟩

/-- **§1(a).** The post-withdrawal follow-up verdict is not a function of
`(Γ_C, Γ_{C∖{tL}}, warranted set at C, warranted set at C∖{tL})` over the warranted replies.
(It is, trivially, a function of the reply together with `Γ_{C∖Y}`: `verdict (Q a) Γ_{C∖Y}`.) -/
theorem followup_not_function_of_warrant :
    ¬ ∃ F : Set St → Set St → Set Side → Set Side → Prop × Prop,
      ∀ a ∈ up R (Γ Set.univ),
        verdict (Q a) (Γ W) = F (Γ Set.univ) (Γ W) (up R (Γ Set.univ)) (up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨hl, hr, -⟩, ⟨-, hyes⟩, ⟨-, hno, -⟩⟩ := valve_separation
  have h := (hF _ hl).trans (hF _ hr).symm
  exact hno (cast (congrArg Prod.fst h) hyes)

/-- **§1(b).** Survival of the reply's warrant and survival of the follow-up's Yes, under
withdrawal of `tL`, are independent: Right keeps its warrant and loses the follow-up's Yes; Left
loses its warrant and keeps the follow-up's Yes. -/
theorem reply_survival_indep_followup :
    (Side.right ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ W) ∧
      (verdict (Q .right) (Γ Set.univ)).1 ∧ ¬ (verdict (Q .right) (Γ W)).1) ∧
    (Side.left ∈ up R (Γ Set.univ) ∧ Side.left ∉ up R (Γ W) ∧
      (verdict (Q .left) (Γ Set.univ)).1 ∧ (verdict (Q .left) (Γ W)).1) := by
  obtain ⟨⟨hl, hr, hyl, -, hyr, -⟩, ⟨hl', hyl'⟩, ⟨hr', hyr', -⟩⟩ := valve_separation
  exact ⟨⟨hr, hr', hyr, hyr'⟩, ⟨hl, hl', hyl, hyl'⟩⟩

/-- **§1(b), as non-implications** (between survival from `C` to `C ∖ {tL}`). -/
theorem survival_not_implies :
    (¬ ∀ a, (a ∈ up R (Γ Set.univ) ∧ a ∈ up R (Γ W)) →
        ((verdict (Q a) (Γ Set.univ)).1 → (verdict (Q a) (Γ W)).1)) ∧
    (¬ ∀ a, ((verdict (Q a) (Γ Set.univ)).1 ∧ (verdict (Q a) (Γ W)).1) →
        (a ∈ up R (Γ Set.univ) → a ∈ up R (Γ W))) := by
  obtain ⟨⟨hr, hr', hyr, hyr'⟩, ⟨hl, hl', hyl, hyl'⟩⟩ := reply_survival_indep_followup
  exact ⟨fun h => hyr' (h .right ⟨hr, hr'⟩ hyr), fun h => hl' (h .left ⟨hyl, hyl'⟩ hl)⟩

/-! ### §2 witnesses: supports of the reply and of the follow-up -/

theorem Dset_works (C : Set Prem) (a : Side) :
    Dset R Set.univ prem C a = {S | S ⊆ C ∧ {tOf a} ⊆ S} := by
  ext S
  exact and_congr_right fun _ => (works_all_iff a S).trans Set.singleton_subset_iff.symm

/-- The release supports (catalogue `{tL, tR}`) of reply `a`'s warrant: exactly `{tOf a}`. -/
theorem supports_R (a : Side) (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m a) {False} Set.univ S ↔ S = {tOf a} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_works,
    LabelLoss.min_principal (Set.subset_univ _)]
  rfl

/-- The release supports of the follow-up's Yes after reply `a`: exactly `{tOf (other a)}`. -/
theorem supports_Q (a : Side) (S : Set Prem) :
    IsSupport Set.univ prem (Q a) {False} Set.univ S ↔ S = {tOf (other a)} :=
  supports_R (other a) S

/-- The follow-up after `a` asks about the referent `other a`: `Q = R(·, other ·)`. -/
theorem Q_is_referent : Q = fun a m => R m (other a) := rfl

/-- **§2, the reply's grounds do not fix the follow-up.** Reply Left has the same response
relation `R` (hence the same reply grounds, supports `{tL}`) under the two continuations `Q`
("does the other one work?") and `fun a m => R m a` ("does the same one work?", referent map `id`);
withdrawing `tR` keeps the follow-up's Yes under the latter and loses it under `Q`. -/
theorem reply_grounds_do_not_fix_followup :
    (∀ S, IsSupport Set.univ prem (fun m => R m .left) {False} Set.univ S ↔ S = {Prem.tL}) ∧
    (verdict (fun m => R m .left) (Γ (Set.univ \ {Prem.tR}))).1 ∧
    ¬ (verdict (Q .left) (Γ (Set.univ \ {Prem.tR}))).1 := by
  refine ⟨supports_R .left, (works_all_iff .left _).2 ⟨trivial, by simp [tOf]⟩,
    fun h => ((works_all_iff .right _).1 h).2 rfl⟩

/-! ### §3, §4 witnesses -/

theorem NoG_empty (a : Side) (C : Set Prem) : NoG Set.univ prem C Q a = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h => not_fails_all (other a) _ h.2

theorem YesG_eq (a : Side) (C : Set Prem) :
    YesG Set.univ prem C Q a = {S | S ⊆ C ∧ {tOf (other a)} ⊆ S} :=
  Dset_works C (other a)

/-- At `S = C` alone, Left and Right give the same follow-up verdict. -/
theorem interch_at_C :
    verdict (Q .left) (Γ Set.univ) = verdict (Q .right) (Γ Set.univ) := by
  obtain ⟨⟨-, -, hyl, hnl, hyr, hnr⟩, -⟩ := valve_separation
  exact Prod.ext (propext (iff_of_true hyl hyr)) (propext (iff_of_false hnl hnr))

/-- **§3.** Agreement at `S = C` does not give `≈_C`. -/
theorem interch_at_C_not_interch :
    verdict (Q .left) (Γ Set.univ) = verdict (Q .right) (Γ Set.univ) ∧
      ¬ Interch Set.univ prem Set.univ Q .left .right := by
  refine ⟨interch_at_C, fun h => ?_⟩
  obtain ⟨-, ⟨-, hyl⟩, ⟨-, hyr, -⟩⟩ := valve_separation
  exact hyr (cast (congrArg Prod.fst (h W Set.sdiff_subset)) hyl)

theorem tOf_other_inj {a b : Side} (h : tOf (other a) = tOf (other b)) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- In the valve, `≈_C` (catalogue `{tL, tR}`) is equality of replies. -/
theorem interch_iff_eq (a b : Side) : Interch Set.univ prem Set.univ Q a b ↔ a = b := by
  rw [interch_iff_grounds, NoG_empty, NoG_empty, YesG_eq, YesG_eq]
  refine ⟨fun hh => tOf_other_inj ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
  have h := hh.1
  have hm : ({tOf (other a)} : Set Prem) ∈ {S : Set Prem | S ⊆ Set.univ ∧ {tOf (other b)} ⊆ S} := by
    rw [← h]; exact ⟨Set.subset_univ _, subset_rfl⟩
  exact (Set.singleton_subset_iff.1 hm.2).symm

/-- **§4.** On replies warranted at `C`, `≈_C` is strictly finer than "both warranted": Left and
Right are both warranted and not interchangeable. -/
theorem interch_strictly_finer_than_warranted :
    (∀ a b, a ∈ up R (Γ Set.univ) → b ∈ up R (Γ Set.univ) →
        Interch Set.univ prem Set.univ Q a b →
          (a ∈ up R (Γ Set.univ) ∧ b ∈ up R (Γ Set.univ))) ∧
      Side.left ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ Set.univ) ∧
      ¬ Interch Set.univ prem Set.univ Q .left .right :=
  ⟨fun _ _ ha hb _ => ⟨ha, hb⟩, valve_separation.1.1, valve_separation.1.2.1,
    interch_at_C_not_interch.2⟩

/-- A follow-up that ignores the reply: "does some valve work?" -/
def Qsome : Side → St → Prop := fun _ m => R m .left ∨ R m .right

theorem interch_Qsome (a b : Side) : Interch Set.univ prem Set.univ Qsome a b :=
  fun _ _ => rfl

/-- **§4, `≈_C` is not determined by the demand.** Two continuations over the same `R`, `base`,
`prem`, `C` induce different `≈_C`; hence no relation on replies defined from those data (both
warranted, same `Dset R`, same mention-some issue `D R`, …) coincides with `≈_C` for every
continuation. -/
theorem interch_not_function_of_R :
    ¬ ∃ Φ : Side → Side → Prop,
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ Qsome a b) ∧
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ Q a b) := by
  rintro ⟨Φ, h1, h2⟩
  exact interch_at_C_not_interch.2 ((h2 _ _).1 ((h1 _ _).2 (interch_Qsome _ _)))

end Valve

/-! ## §5. Factorization (definitional) -/

namespace Factor

/-- A use factoring through an aspect `π` is unchanged by any edit preserving `π`. -/
theorem comp_edit_eq {S Asp V : Type} (π : S → Asp) (g : Asp → V) (ε : S → S) (h : π ∘ ε = π) :
    (g ∘ π) ∘ ε = g ∘ π := by
  rw [Function.comp_assoc, h]

/-- One edit step from `s` to `t`. -/
def Step {S : Type} (E : Set (S → S)) (s t : S) : Prop := ∃ ε ∈ E, t = ε s

/-- `u` is invariant under every edit in `E` iff it is constant along `E`-reachability. -/
theorem invariant_iff_const_on_reach {S V : Type} (u : S → V) (E : Set (S → S)) :
    (∀ ε ∈ E, u ∘ ε = u) ↔ ∀ s t, Relation.ReflTransGen (Step E) s t → u s = u t := by
  constructor
  · intro H s t hst
    induction hst with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨ε, hε, rfl⟩ := hbc
      exact ih.trans (congrFun (H ε hε) _).symm
  · intro H ε hε
    funext s
    exact (H s (ε s) (Relation.ReflTransGen.single ⟨ε, hε, rfl⟩)).symm

end Factor

end B007.Referent
