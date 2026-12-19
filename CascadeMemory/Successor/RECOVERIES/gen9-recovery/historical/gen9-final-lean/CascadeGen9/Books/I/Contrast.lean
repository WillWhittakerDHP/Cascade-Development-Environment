import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records

/-!
# Book I · Paired contrast between bearers within one account (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated (repair round 2).

## Question (I01/I10 bearer-indexed part; case ref F2, shared dependency SD1)

Two bearers in one account (two windows at 08:00, two beads, two specimens, two fixtures) are
compared: one shows the outcome and the other does not. When does the contrast locate the
difference in the feature under test, and what does a "no other difference was seen" record
contribute?

## Account

* **Stipulated.** `σ` is a type of candidate accounts and `U` a type of bearers. In each account a
  bearer carries features `feat s u : β × γ`: the first component is the feature under test, the
  second gathers the "otherwise alike" features. `out s u` is the bearer's outcome in that account.
  These maps are model premises; their physical reading belongs to the whole-case module.
* **Stipulated (law premise).** Unit homogeneity on a family `F` (`Homogeneous`): within an account
  of `F`, bearers with equal features have the same outcome. It is a law premise with its own
  warrant, not derived from any record.
* **Derived.** With homogeneity, an observed contrast plus equality of the alike features locates a
  difference in the feature under test (`contrast_locates_difference`), pointwise and on a whole
  qualified family (`contrast_locates_difference_on`, `contrast_locates_difference_qualified`).
* **Controls.** Without homogeneity the contrast locates nothing (`contrast_needs_homogeneity`).
  When the alike premise is only a visibility-limited negative (`Records.notSeen`), the located
  difference has mixed answers (`contrast_needs_alike`), as `Records.visibility_negative_not_excluded`
  predicts.
* **Comparative proxy.** Two bearers' proxy readings compared in one account order the underlying
  property only with a monotone proxy law (`comparative_proxy`), and not without it
  (`comparative_proxy_needs_law`).
* **Limit: homogeneity can encode the conclusion** (revision r3, pre-freeze; review F05, reviewer
  scratch S2-E). `Homogeneous` together with the alike premise already says that the feature split
  captures every outcome-relevant difference. If the split is not independently warranted it can
  carry the conclusion: taking the outcome itself as the feature under test makes every outcome map
  homogeneous (`homogeneous_trivial_when_feature_is_outcome`), and the "located difference" is then
  the observed contrast restated. The derived results therefore have content only through an
  independent warrant that the feature under test is the hypothesized difference-maker and not the
  outcome, and that the alike component exhausts the other outcome-relevant features. Whole-case
  modules must exhibit that warrant; an audit must check it.
* **Substitution reading** (revision r3, pre-freeze; case R2). Homogeneity directly gives a
  non-interventional "attributable to the feature" reading: within an account of the family, any
  bearer whose features equal `v`'s has `v`'s outcome, and likewise for `u`
  (`contrast_substitute`); in particular a bearer with `u`'s alike features and `v`'s tested feature
  has `v`'s outcome (`contrast_substitute_tested`). This is a corollary of `Homogeneous` at a bearer
  that exists in the account; it says nothing about intervening on `u`, and it inherits the F05 limit.
* **Strict comparative proxy** (revision r3, pre-freeze; case R3). With a strictly monotone proxy
  law, strictly ordered readings give a strictly ordered property (`comparative_proxy_strict`).
* **Out of scope.** The counterfactual reading ("had this bearer's feature matched, its outcome
  would match") needs an intervention on a bearer feature (SD2); nothing here supplies it.

No axiom, sorry or placeholder is used.
-/

namespace CascadeGen9.BookI.Contrast

open Cascade.QuestionStatus CascadeGen9.BookI.Records

universe u w x y z

variable {σ : Type u} {U : Type w} {β : Type x} {γ : Type y}

/-! ## §1 Homogeneity and the located difference -/

/-- **Unit homogeneity on a family.** Within each account of `F`, bearers alike in all features have
the same outcome. -/
def Homogeneous (F : σ → Prop) (feat : σ → U → β × γ) (out : σ → U → Prop) : Prop :=
  ∀ s u v, F s → feat s u = feat s v → (out s u ↔ out s v)

/-- The observed contrast between bearers `u` and `v`: `u` shows the outcome, `v` does not. -/
def contrastObserved (out : σ → U → Prop) (u v : U) : Qualification σ :=
  fun s => out s u ∧ ¬ out s v

/-- The two bearers agree on the "otherwise alike" features. -/
def Alike (feat : σ → U → β × γ) (u v : U) : σ → Prop :=
  fun s => (feat s u).2 = (feat s v).2

/-- The located difference: the bearers differ in the feature under test. -/
def LocatedDifference (feat : σ → U → β × γ) (u v : U) : σ → Prop :=
  fun s => (feat s u).1 ≠ (feat s v).1

/-- **A contrast locates a difference in the feature under test**, given homogeneity and equality
of the alike features. -/
theorem contrast_locates_difference {F : σ → Prop} {feat : σ → U → β × γ} {out : σ → U → Prop}
    (hH : Homogeneous F feat out) {s : σ} {u v : U} (hs : F s) (hu : out s u) (hv : ¬ out s v)
    (halike : (feat s u).2 = (feat s v).2) : (feat s u).1 ≠ (feat s v).1 := by
  intro h1
  exact hv ((hH s u v hs (Prod.ext h1 halike)).mp hu)

/-- **Family form.** If the contrast and the alike premise hold in every account of an inhabited
homogeneous family, the located difference is entailed. -/
theorem contrast_locates_difference_on {F : σ → Prop} {feat : σ → U → β × γ}
    {out : σ → U → Prop} {u v : U} (hH : Homogeneous F feat out) (hne : ∃ s, F s)
    (hobs : ∀ s, F s → contrastObserved out u v s) (halike : ∀ s, F s → Alike feat u v s) :
    Entailed F (LocatedDifference feat u v) :=
  ⟨hne, fun s hs => contrast_locates_difference hH hs (hobs s hs).1 (hobs s hs).2 (halike s hs)⟩

/-- **Qualified form.** Qualifying a homogeneous family on which the alike premise holds by the
contrast record entails the located difference, whenever the result is inhabited. -/
theorem contrast_locates_difference_qualified {F : σ → Prop} {feat : σ → U → β × γ}
    {out : σ → U → Prop} {u v : U} (hH : Homogeneous F feat out)
    (halike : ∀ s, F s → Alike feat u v s) (hne : ∃ s, qualify F (contrastObserved out u v) s) :
    Entailed (qualify F (contrastObserved out u v)) (LocatedDifference feat u v) :=
  contrast_locates_difference_on (fun s a b hs => hH s a b hs.1) hne (fun _ hs => hs.2)
    (fun s hs => halike s hs.1)

/-- **Substitution corollary** (revision r3, pre-freeze; case R2). Within an account of a homogeneous
family, a bearer `w` whose features equal `v`'s has `v`'s outcome, and a bearer `w'` whose features
equal `u`'s has `u`'s outcome. This is the non-interventional "the outcome goes with the features"
reading; it is a direct corollary of `Homogeneous` and needs `w`, `w'` to be bearers of the account. -/
theorem contrast_substitute {F : σ → Prop} {feat : σ → U → β × γ} {out : σ → U → Prop}
    (hH : Homogeneous F feat out) {s : σ} (hs : F s) {u v w w' : U}
    (hw : feat s w = feat s v) (hw' : feat s w' = feat s u) :
    (out s w ↔ out s v) ∧ (out s w' ↔ out s u) :=
  ⟨hH s w v hs hw, hH s w' u hs hw'⟩

/- (Revision r4 note, review N2: under `Alike` the substituted bearer has exactly `v`'s features,
so this is `Homogeneous` at two bearers with equal features; it is not evidence about the tested
feature and must not be cited as such.)
-/
/-- **Substitution of the tested feature** (revision r3, pre-freeze; case R2, the form the case
rerun proposed). With the alike premise, a bearer `w` carrying `v`'s tested feature and `u`'s alike
features has `v`'s outcome. Corollary of `contrast_substitute`; subject to the F05 limit (see the
module doc). -/
theorem contrast_substitute_tested {F : σ → Prop} {feat : σ → U → β × γ} {out : σ → U → Prop}
    (hH : Homogeneous F feat out) {s : σ} (hs : F s) {u v w : U}
    (halike : Alike feat u v s) (hw : feat s w = ((feat s v).1, (feat s u).2)) :
    out s w ↔ out s v :=
  (contrast_substitute hH hs (u := u) (v := v) (w' := u)
    (by rw [hw, show (feat s u).2 = (feat s v).2 from halike]) rfl).1

/-! ## §2 Controls -/

/-- **Without homogeneity the contrast locates nothing.** One account, two bearers with identical
features (both components `Unit`); the outcome differs. The contrast and the alike premise hold, the
features under test are equal, and homogeneity fails. -/
theorem contrast_needs_homogeneity :
    let F : Unit → Prop := fun _ => True
    let feat : Unit → Bool → Unit × Unit := fun _ _ => ((), ())
    let out : Unit → Bool → Prop := fun _ u => u = true
    ¬ Homogeneous F feat out ∧ contrastObserved out true false () ∧ Alike feat true false () ∧
      Excluded F (LocatedDifference feat true false) := by
  intro F feat out
  refine ⟨fun hH => ?_, ⟨rfl, by decide⟩, rfl, ⟨⟨(), trivial⟩, fun _ _ h => h rfl⟩⟩
  have := (hH () true false trivial rfl).mp rfl
  cases this

/-- The visibility of an "otherwise alike" difference in the control below: visible only in the
account in which there is none. -/
def alikeControlVisible : Bool → Prop := fun s => s = true

/-- **With the alike premise only as a visibility-limited negative, the located difference is
mixed.** Accounts `Bool`, bearers `Bool`. In account `true` the bearers differ in the feature under
test; in account `false` they differ only in a hidden alike feature. Both accounts are homogeneous
and show the contrast. The record "no alike-feature difference seen" (`notSeen`) keeps both, so the
located-difference query has mixed answers. -/
theorem contrast_needs_alike :
    let F : Bool → Prop := fun _ => True
    let feat : Bool → Bool → Bool × Bool := fun s u => if s then (u, false) else (false, u)
    let out : Bool → Bool → Prop := fun _ u => u = true
    let diffAlike : Bool → Prop := fun s => ¬ Alike feat true false s
    let G := qualify (qualify F (contrastObserved out true false))
      (notSeen alikeControlVisible diffAlike)
    Homogeneous F feat out ∧ (∀ s, F s → contrastObserved out true false s) ∧
      MixedAnswers G (LocatedDifference feat true false) := by
  intro F feat out diffAlike G
  refine ⟨?_, fun _ _ => ⟨rfl, by decide⟩, ?_, ?_⟩
  · intro s a b _ h
    have hab : a = b := by
      cases s
      · simpa [feat] using congrArg Prod.snd h
      · simpa [feat] using congrArg Prod.fst h
    subst hab; exact Iff.rfl
  · refine ⟨true, ⟨⟨trivial, rfl, by decide⟩, ?_⟩, ?_⟩
    · rintro ⟨_, h⟩; exact h rfl
    · simp [LocatedDifference, feat]
  · refine ⟨false, ⟨⟨trivial, rfl, by decide⟩, ?_⟩, ?_⟩
    · rintro ⟨h, _⟩; cases h
    · simp [LocatedDifference, feat]

/-! ## §3 Comparative proxy -/

/-- **A comparative proxy orders the property only through a monotone proxy law.** If throughout the
family each bearer's property is `L` of its proxy reading with `L` monotone, and the readings are
ordered in every account, the property ordering is entailed. -/
theorem comparative_proxy {α : Type z} {δ : Type x} [Preorder α] [Preorder δ] {F : σ → Prop}
    {r : σ → U → α} {p : σ → U → δ} {L : α → δ} {u v : U}
    (hlaw : ∀ s, F s → ∀ w, p s w = L (r s w)) (hL : Monotone L) (hne : ∃ s, F s)
    (hread : ∀ s, F s → r s v ≤ r s u) : Entailed F (fun s => p s v ≤ p s u) :=
  ⟨hne, fun s hs => show p s v ≤ p s u by rw [hlaw s hs v, hlaw s hs u]; exact hL (hread s hs)⟩

/-- **Strict comparative proxy** (revision r3, pre-freeze; case R3). With a strictly monotone proxy
law and strictly ordered readings in every account of an inhabited family, the strict property
ordering is entailed. -/
theorem comparative_proxy_strict {α : Type z} {δ : Type x} [Preorder α] [Preorder δ]
    {F : σ → Prop} {r : σ → U → α} {p : σ → U → δ} {L : α → δ} {u v : U}
    (hlaw : ∀ s, F s → ∀ w, p s w = L (r s w)) (hL : StrictMono L) (hne : ∃ s, F s)
    (hread : ∀ s, F s → r s v < r s u) : Entailed F (fun s => p s v < p s u) :=
  ⟨hne, fun s hs => show p s v < p s u by rw [hlaw s hs v, hlaw s hs u]; exact hL (hread s hs)⟩

/-! ## §4 Limit: homogeneity can encode the conclusion (revision r3, pre-freeze; review F05) -/

/-- **Homogeneity is trivial when the feature under test is the outcome** (revision r3, pre-freeze;
review F05, after reviewer scratch S2-E). Taking the outcome itself as the tested feature and no
alike features, `Homogeneous` holds for every outcome map on every family. So
`contrast_locates_difference` has content only through an independent warrant for the feature
split. -/
theorem homogeneous_trivial_when_feature_is_outcome (F : σ → Prop) (out : σ → U → Prop) :
    Homogeneous F (fun s u => (out s u, ())) out := by
  intro s u v _ h
  have : out s u = out s v := congrArg Prod.fst h
  rw [this]

/-- **Without the proxy law the comparison does not carry.** Accounts `Bool`, bearers `Bool`. Both
accounts have the same readings (17 against 9); in account `true` the property follows the reading,
in account `false` it is reversed. The property ordering has mixed answers. -/
theorem comparative_proxy_needs_law :
    let F : Bool → Prop := fun _ => True
    let r : Bool → Bool → ℕ := fun _ w => if w then 17 else 9
    let p : Bool → Bool → ℕ := fun s w => if s then (if w then 17 else 9) else (if w then 0 else 1)
    (∀ s, F s → r s false ≤ r s true) ∧ MixedAnswers F (fun s => p s false ≤ p s true) := by
  intro F r p
  refine ⟨fun _ _ => by simp [r], ⟨true, trivial, by simp [p]⟩, ⟨false, trivial, by simp [p]⟩⟩

end CascadeGen9.BookI.Contrast
