import Research.B007.Missing

/-!
# B007 · Exact conditions for when an edit reaches the family

This answers critic-3's `law_correction_conservative` and `interpretive_correction_inert`: the
witnesses in `Research/B007/Missing.lean` show that a correction **can** reopen or reach the result,
not that it always does.  Here are the exact conditions.

* **General lemma** (`edit_unchanged_iff`, `edit_unchanged_iff'`): an entry contributes a condition
  `cond` on top of the other admitted conditions, whose family is `Γ₀`.  An edit that replaces the
  condition by `cond'` (through a new law, reply or content) leaves the family unchanged iff
  `{m | cond' m} ∩ Γ₀ = {m | cond m} ∩ Γ₀`.  The exact `Cascade.Supply` classification
  (`edit_restricting_iff`, `edit_conservative_iff`, `edit_reopening_iff`, `edit_trichotomy`) is
  given in terms of the two conditions on `Γ₀`.
* **A3** (`law_correction_*_iff`): correcting the supplied law `l` to `l'` after the mark `r` has been
  recorded is classified by the two preimages of `r` on `Γ`.
* **B1** (`interp_correction_*`): correcting the reply reaches `famOccI` iff the outcome's preimage
  under the old and new laws differ on the part of `Γ` the content admits (content held fixed), or,
  in general, iff the joint conditions "content ∧ outcome preimage" differ on `Γ`.  Dually, for the
  plain model, correcting the reply reaches `famOcc` iff the reply contents differ on the outcome
  cell (`plain_correction_unchanged_iff`).
* **Corrected docstrings** for the restated witnesses: a correction *can* reopen or reach the result
  (`law_correction_can_reopen`, `interpretive_correction_can_reach`); the A2/A4 statements hold
  **for the family of all histories** (`Γ = Set.univ : Set (Set T)`).
-/

set_option autoImplicit false

namespace B007.MissingExact

open Cascade.Answer Cascade.Family Cascade.Supply

/-! ## The general lemma -/

section General

variable {M : Type}

/-- **An edit reaches the family iff it changes the entry's condition on the family of the other
conditions.**  `Γ₀` is the family admitted by every other condition; the entry contributes `cond`
before the edit and `cond'` after it. -/
theorem edit_unchanged_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    restrict Γ₀ cond' = restrict Γ₀ cond ↔ {m | cond' m} ∩ Γ₀ = {m | cond m} ∩ Γ₀ := by
  constructor
  · intro h
    ext m
    constructor
    · rintro ⟨h1, h2⟩
      have hx : m ∈ restrict Γ₀ cond' := ⟨h2, h1⟩
      rw [h] at hx
      exact ⟨hx.2, h2⟩
    · rintro ⟨h1, h2⟩
      have hx : m ∈ restrict Γ₀ cond := ⟨h2, h1⟩
      rw [← h] at hx
      exact ⟨hx.2, h2⟩
  · intro h
    ext m
    constructor
    · rintro ⟨h2, h1⟩
      have hx : m ∈ {m | cond' m} ∩ Γ₀ := ⟨h1, h2⟩
      rw [h] at hx
      exact ⟨h2, hx.1⟩
    · rintro ⟨h2, h1⟩
      have hx : m ∈ {m | cond m} ∩ Γ₀ := ⟨h1, h2⟩
      rw [← h] at hx
      exact ⟨h2, hx.1⟩

/-- Pointwise form of `edit_unchanged_iff`. -/
theorem edit_unchanged_iff' (Γ₀ : Set M) (cond cond' : M → Prop) :
    restrict Γ₀ cond' = restrict Γ₀ cond ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m := by
  constructor
  · intro h m hm
    constructor
    · intro hc
      have hx : m ∈ restrict Γ₀ cond' := ⟨hm, hc⟩
      rw [h] at hx
      exact hx.2
    · intro hc
      have hx : m ∈ restrict Γ₀ cond := ⟨hm, hc⟩
      rw [← h] at hx
      exact hx.2
  · intro h
    ext m
    exact ⟨fun ⟨hm, hc⟩ => ⟨hm, (h m hm).1 hc⟩, fun ⟨hm, hc⟩ => ⟨hm, (h m hm).2 hc⟩⟩

/-- The edit is **restricting** iff on `Γ₀` the new condition implies the old one. -/
theorem edit_restricting_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Restricting (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m → cond m := by
  unfold Restricting
  rw [Set.image_id]
  constructor
  · intro h m hm hc
    exact (h ⟨hm, hc⟩).2
  · rintro h m ⟨hm, hc⟩
    exact ⟨hm, h m hm hc⟩

/-- The edit is **conservative** iff the two conditions agree on `Γ₀`. -/
theorem edit_conservative_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m := by
  unfold Conservative
  rw [Set.image_id]
  exact edit_unchanged_iff' Γ₀ cond cond'

/-- The edit **reopens** iff some member of `Γ₀` meets the new condition but not the old. -/
theorem edit_reopening_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Reopening (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∃ m ∈ Γ₀, cond' m ∧ ¬ cond m := by
  show ¬ Restricting _ _ _ ↔ _
  rw [edit_restricting_iff]
  push Not
  exact Iff.rfl

/-- **The exact trichotomy** for an edit of one condition, in terms of the two conditions on `Γ₀`:
conservative iff they agree; properly restricting iff the new one implies the old and some member
meets the old but not the new; reopening iff some member meets the new but not the old. -/
theorem edit_trichotomy (Γ₀ : Set M) (cond cond' : M → Prop) :
    (Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m) ∧
    ((Restricting (restrict Γ₀ cond) (restrict Γ₀ cond') id ∧
        ¬ Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id) ↔
      (∀ m ∈ Γ₀, cond' m → cond m) ∧ ∃ m ∈ Γ₀, cond m ∧ ¬ cond' m) ∧
    (Reopening (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∃ m ∈ Γ₀, cond' m ∧ ¬ cond m) := by
  refine ⟨edit_conservative_iff Γ₀ cond cond', ?_, edit_reopening_iff Γ₀ cond cond'⟩
  rw [edit_restricting_iff, edit_conservative_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra hc
    push Not at hc
    exact hn fun m hm => ⟨h m hm, hc m hm⟩
  · rintro ⟨h, m, hm, hc, hc'⟩
    exact ⟨h, fun H => hc' ((H m hm).2 hc)⟩

/-- Restricting twice is restricting once by the conjunction. -/
theorem restrict_restrict (Γ : Set M) (p q : M → Prop) :
    restrict (restrict Γ p) q = restrict Γ (fun m => p m ∧ q m) := by
  ext m
  exact ⟨fun ⟨⟨hm, hp⟩, hq⟩ => ⟨hm, hp, hq⟩, fun ⟨hm, hp, hq⟩ => ⟨⟨hm, hp⟩, hq⟩⟩

theorem restrict_congr {Γ : Set M} {p q : M → Prop} (h : ∀ m ∈ Γ, p m ↔ q m) :
    restrict Γ p = restrict Γ q :=
  (edit_unchanged_iff' Γ q p).2 h

end General

/-! ## A3 · Correcting a supplied law -/

section A3

open B007.Missing.A3

variable {Λ M R : Type}

/-- **Correcting the law `l` to `l'` leaves the family unchanged iff the two preimages of the
recorded mark agree on `Γ`.** -/
theorem law_correction_unchanged_iff (Γ : Set M) (law : Λ → M → R) (r : R) (l l' : Λ) :
    supplied Γ law r l' = supplied Γ law r l ↔ {m | law l' m = r} ∩ Γ = {m | law l m = r} ∩ Γ :=
  edit_unchanged_iff Γ (fun m => law l m = r) (fun m => law l' m = r)

theorem law_correction_restricting_iff (Γ : Set M) (law : Λ → M → R) (r : R) (l l' : Λ) :
    Restricting (supplied Γ law r l) (supplied Γ law r l') id ↔
      ∀ m ∈ Γ, law l' m = r → law l m = r :=
  edit_restricting_iff Γ (fun m => law l m = r) (fun m => law l' m = r)

theorem law_correction_conservative_iff (Γ : Set M) (law : Λ → M → R) (r : R) (l l' : Λ) :
    Conservative (supplied Γ law r l) (supplied Γ law r l') id ↔
      ∀ m ∈ Γ, law l' m = r ↔ law l m = r :=
  edit_conservative_iff Γ (fun m => law l m = r) (fun m => law l' m = r)

theorem law_correction_reopening_iff (Γ : Set M) (law : Λ → M → R) (r : R) (l l' : Λ) :
    Reopening (supplied Γ law r l) (supplied Γ law r l') id ↔
      ∃ m ∈ Γ, law l' m = r ∧ law l m ≠ r :=
  edit_reopening_iff Γ (fun m => law l m = r) (fun m => law l' m = r)

/-- **Exact trichotomy for a law correction**, by the preimages of `r` on `Γ`. -/
theorem law_correction_trichotomy (Γ : Set M) (law : Λ → M → R) (r : R) (l l' : Λ) :
    (Conservative (supplied Γ law r l) (supplied Γ law r l') id ↔
        ∀ m ∈ Γ, law l' m = r ↔ law l m = r) ∧
    ((Restricting (supplied Γ law r l) (supplied Γ law r l') id ∧
        ¬ Conservative (supplied Γ law r l) (supplied Γ law r l') id) ↔
      (∀ m ∈ Γ, law l' m = r → law l m = r) ∧ ∃ m ∈ Γ, law l m = r ∧ ¬ law l' m = r) ∧
    (Reopening (supplied Γ law r l) (supplied Γ law r l') id ↔
        ∃ m ∈ Γ, law l' m = r ∧ ¬ law l m = r) :=
  edit_trichotomy Γ (fun m => law l m = r) (fun m => law l' m = r)

/-- Corrected docstring for `B007.Missing.A3.law_correction_reopens`: **correcting a supplied law
can reopen** (a witness; by `law_correction_trichotomy` it can also be conservative or properly
restricting). -/
theorem law_correction_can_reopen :
    Reopening (supplied (Set.univ : Set Bool) (fun l m => xor l m) true false)
      (supplied (Set.univ : Set Bool) (fun l m => xor l m) true true) id :=
  B007.Missing.A3.law_correction_reopens.2.2.1

end A3

/-! ## B1 · Correcting the prompting reply -/

section B1

open B007.Missing.B1

variable {M Rep Test O : Type}

/-- **With the reply's content unchanged on `Γ`, a correction reaches the interpretive family iff
the outcome's preimages under the old and new laws differ on the part of `Γ` the content
admits.** -/
theorem interp_correction_unchanged_iff_of_content (Γ : Set M) (c : Rep → M → Prop)
    (obsI : Rep → Test → M → O) (E : Occasion Rep Test O) (a' : Rep)
    (hc : ∀ m ∈ Γ, c a' m ↔ c E.reply m) :
    famOccI Γ c obsI (E.correct a') = famOccI Γ c obsI E ↔
      ∀ m ∈ restrict Γ (c E.reply), obsI a' E.test m = E.outcome ↔ obsI E.reply E.test m = E.outcome := by
  have h1 : famOccI Γ c obsI (E.correct a') =
      restrict (restrict Γ (c E.reply)) (fun m => obsI a' E.test m = E.outcome) := by
    show restrict (restrict Γ (c a')) _ = _
    rw [restrict_congr hc]
    rfl
  rw [h1]
  exact edit_unchanged_iff' _ _ _

/-- The decomposition behind the trichotomy (content unchanged on `Γ`): before and after the
correction the interpretive family is the content-admitted family `Γ₀` restricted by the old,
resp. new, outcome preimage, so `edit_trichotomy` classifies the correction exactly. -/
theorem interp_correction_decomposition (Γ : Set M) (c : Rep → M → Prop)
    (obsI : Rep → Test → M → O) (E : Occasion Rep Test O) (a' : Rep)
    (hc : ∀ m ∈ Γ, c a' m ↔ c E.reply m) :
    famOccI Γ c obsI E =
        restrict (restrict Γ (c E.reply)) (fun m => obsI E.reply E.test m = E.outcome) ∧
      famOccI Γ c obsI (E.correct a') =
        restrict (restrict Γ (c E.reply)) (fun m => obsI a' E.test m = E.outcome) := by
  refine ⟨rfl, ?_⟩
  show restrict (restrict Γ (c a')) _ = _
  rw [restrict_congr hc]
  rfl

/-- **In general** (content may change too), a correction leaves `famOccI` unchanged iff the joint
conditions "content ∧ outcome preimage" agree on `Γ`. -/
theorem interp_correction_unchanged_iff (Γ : Set M) (c : Rep → M → Prop)
    (obsI : Rep → Test → M → O) (E : Occasion Rep Test O) (a' : Rep) :
    famOccI Γ c obsI (E.correct a') = famOccI Γ c obsI E ↔
      ∀ m ∈ Γ, (c a' m ∧ obsI a' E.test m = E.outcome) ↔
        (c E.reply m ∧ obsI E.reply E.test m = E.outcome) := by
  show restrict (restrict Γ (c a')) _ = restrict (restrict Γ (c E.reply)) _ ↔ _
  rw [restrict_restrict, restrict_restrict]
  exact edit_unchanged_iff' _ _ _

/-- **Plain model, dually**: correcting the reply reaches `famOcc` iff the old and new contents
differ on the outcome's cell (the family of the outcome restriction alone). -/
theorem plain_correction_unchanged_iff (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) (a' : Rep) :
    famOcc Γ c obs (E.correct a') = famOcc Γ c obs E ↔
      ∀ m ∈ famWithdrawReply Γ obs E, c a' m ↔ c E.reply m := by
  rw [correct_outcome_invariant, famOcc_eq_inter]
  have e : ∀ a : Rep, restrict Γ (c a) ∩ famWithdrawReply Γ obs E =
      restrict (famWithdrawReply Γ obs E) (c a) := fun a => by
    ext m
    exact ⟨fun ⟨⟨hm, hc⟩, _, ho⟩ => ⟨⟨hm, ho⟩, hc⟩, fun ⟨⟨hm, ho⟩, hc⟩ => ⟨⟨hm, hc⟩, hm, ho⟩⟩
  rw [e a', e E.reply]
  exact edit_unchanged_iff' _ _ _

/-- **A reply-dependent law whose correction is inert** (as critic-3 found), obtained from the exact
condition: the two laws differ, but give the recorded outcome `2` the same preimage. -/
theorem interp_correction_inert_example :
    (fun (a : Bool) (_ : Unit) (m : Bool) => if m then (2 : Fin 3) else if a then 1 else 0) true ≠
        (fun (a : Bool) (_ : Unit) (m : Bool) => if m then (2 : Fin 3) else if a then 1 else 0) false ∧
      famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => if m then (2 : Fin 3) else if a then 1 else 0)
          ((⟨false, (), 2⟩ : Occasion Bool Unit (Fin 3)).correct true) =
        famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => if m then (2 : Fin 3) else if a then 1 else 0)
          ⟨false, (), 2⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun h ()) false
    simp at this
  · refine (interp_correction_unchanged_iff_of_content (Set.univ : Set Bool) (fun _ _ => True)
      (fun (a : Bool) (_ : Unit) (m : Bool) => if m then (2 : Fin 3) else if a then 1 else 0)
      ⟨false, (), 2⟩ true (fun _ _ => Iff.rfl)).2 ?_
    intro m _
    cases m <;> simp

/-- Corrected docstring for `B007.Missing.B1.interpretive_correction_reaches`: when the reply supplies
the reading law, **a correction can reach the result** (a witness; exactly when the outcome's
preimages differ on the content-admitted family, `interp_correction_unchanged_iff_of_content`). -/
theorem interpretive_correction_can_reach :
    Reopening (famOccI (Set.univ : Set Bool) (fun _ _ => True)
        (fun (a : Bool) (_ : Unit) m => xor a m) ⟨false, (), true⟩)
      (famOccI (Set.univ : Set Bool) (fun _ _ => True)
        (fun (a : Bool) (_ : Unit) m => xor a m)
        ((⟨false, (), true⟩ : Occasion Bool Unit Bool).correct true)) id :=
  B007.Missing.B1.interpretive_correction_reaches.2.2

end B1

/-! ## A2 and A4 restated with their scope: the family of all histories -/

section Scope

open B007.Missing.A2 Inquiry.Resolution

variable {T : Type}

/-- **For the family of all histories** (`Set.univ : Set (Set T)`, every event set possible before
the detector is consulted): the silent family agrees with the unperformed one on the region `S` iff
`S ∩ Cov = ∅`.  Not proved for a smaller prior family. -/
theorem allHistories_silent_eq_unperformed_on_iff (Cov S : Set T) :
    (· ∩ S) '' silentExact Cov = (· ∩ S) '' (Set.univ : Set (Set T)) ↔ S ∩ Cov = ∅ :=
  silent_eq_unperformed_on_iff Cov S

/-- **For the family of all histories**: silence settles "nothing in `S`" iff `S ⊆ Cov`. -/
theorem allHistories_silence_settles_iff (Cov S : Set T) :
    (∀ h ∈ silentExact Cov, ∀ t ∈ S, t ∉ h) ↔ S ⊆ Cov :=
  silence_settles_iff Cov S

/-- **For the family of all histories**: the mention-some demand "name a quiet place" is resolved by
silence iff `Cov` is nonempty. -/
theorem allHistories_mentionSome_iff (Cov : Set T) :
    silentExact Cov ∈ mentionSome (fun (h : Set T) (t : T) => t ∉ h) ↔ Cov.Nonempty :=
  B007.Missing.A4.silent_mentionSome_iff Cov

/-- **For the family of all histories**: the mention-all demand is resolved iff `Cov = univ`. -/
theorem allHistories_mentionAll_iff (Cov : Set T) :
    silentExact Cov ∈ partIssue (fun h : Set T => hᶜ) ↔ Cov = Set.univ :=
  B007.Missing.A4.silent_mentionAll_iff Cov

/-- **For the family of all histories**: the polar demand "nothing anywhere?" is resolved iff
`Cov = univ`. -/
theorem allHistories_polar_iff (Cov : Set T) :
    silentExact Cov ∈ polar {h : Set T | h = ∅} ↔ Cov = Set.univ :=
  B007.Missing.A4.silent_polar_iff Cov

end Scope

end B007.MissingExact
