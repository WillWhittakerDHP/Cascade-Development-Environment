import Cascade.Support
import Cascade.Supply
import Mathlib.Basic.Countable.Basic

/-!
# When two attributions concern the same candidate

A *handle* is a label that claims use, the same label in every case.  A case (`Case`) assigns each handle a subject
token.  Each kind of attribution is subject-level, with a Boolean value at each subject, or handle-level, with one at
each handle; `sub` says which.  Every handle designates some subject, and a subject need not exist.

**Designation account.**  `α` and `β` concern one subject in a case iff `σ α = σ β`.  `famD` is `Support.fam` over the
accepted sources.  No claim changes its truth value when subject tokens are renamed (`satD_relabel`, `view_relabel`).

**Anchor account.**  Each identification and each value is a flag, indexed by a pair of handles or by a kind and a
handle (`Flags`), and claims are reports on flags.  The couplings (`Coupled sub`) say that the identity flags form an
equivalence relation with which every subject-level value flag is congruent.  `Reference/Identity/AnchorFlags.lean`
gives an instance with two handles in the reference language.

1. *Bridge.*  A coupled flag assignment is the view of some designation case iff its identity classes embed in `ℕ`
   (`realizable_iff_class_embedding`).  So over countably many handles the views are exactly the flag assignments that
   satisfy the couplings (`coupled_iff_view`); for handles numbered by `ℕ` such a case is computed, the subject of a
   handle being the least handle identified with it (`realize`, `view_realize`).  A claim holds of a case iff it holds
   of its view (`sat_view`).  So over countably many handles, for every claim list and every set of accepted sources,
   the anchor family is the image of the designation family, and every handle-level question has the same field in both
   (`famA_eq_image`, `field_bridge`).
2. *A missing coupling changes a field.*  A flag assignment that violates a coupling satisfies a list of at most two
   claims, which some designation case satisfies too, and a further claim that no designation case satisfies together
   with the list (`uncoupled_changes_field`, `uncoupled_detected`).
3. *Agreement is per kind.*  One claim list is inconsistent when `called` is subject-level and consistent when it is
   handle-level (`agreement_is_per_kind`).
4. *Identification alone.*  Adding the claim that `α` and `β` are one subject to a claim list that does not mention `β`
   does not change the field of a question whose answer in any case is still its answer once `β` is redirected to the
   subject of `α`, for some choice of the values at `β` of the handle-level kinds (`acceptance_conservative`).
5. *Merging.*  The family of the claims about `β` rewritten as claims about `α` (`mergeQ`) is the preimage of the
   original family under `precomp` (`merged_family_preimage`).  Suppose that in every admitted case the two are
   identified and agree on the handle-level kinds (`Encodes`).  Then a question that no admitted case answers
   differently after `precomp` has on the original family the field that its composite with `precomp` has on the merged
   one (`field_mergeQ`), as every handle-level question does (`field_of_translated_merge`), and a question that cannot
   tell `α` from `β` keeps its field (`merge_conservative`).  Without the agreement merging can empty a nonempty family
   (`merge_breaks_handle_kind`).  Two claim lists can have one merged list and one accepted family and differ after the
   identification is withdrawn (`merged_records_agree`, `accepted_families_agree`, `withdrawals_differ`).  In the merged
   list the observer alone excludes an answer that in the original only the observer and the identifying source together
   exclude (`merge_misattributes`).
6. *An inquiry revised* (section 4).  A plan speaks of `α`, an observer of `β`, and a third source identifies them.
   With all accepted, the common subject is called for and absent (`accepted_discrepancy`).  With the identification
   withdrawn, the presence of `α` is open and the absence of `β` stays determined (`withdrawal_reopens`,
   `observer_survives`).  With a claim of distinctness in its place the same holds, and the identity question is
   determined *no* (`correction_to_distinct`).  Identity can be determined while existence is open
   (`identity_without_existence`), and two admitted cases with equal values at both handles can differ on identity
   (`profile_not_identity`).
-/

namespace Cascade.Reference.Identity

open Cascade Cascade.Answer

/-! ## 1. Cases, claims and the designation family -/

/-- A designation case.  `σ h` is the subject that handle `h` designates; `v k s` is the value of a subject-level kind
`k` at subject `s`; `u k h` is the value of a handle-level kind `k` at handle `h`.  Subject tokens are internal to the
case. -/
structure Case (H K : Type) where
  σ : H → Nat
  v : K → Nat → Bool
  u : K → H → Bool

/-- A claim: a value of one kind at a handle, or that two handles concern one subject, or two. -/
inductive Claim (H K : Type) where
  | attr (h : H) (k : K) (b : Bool)
  | same (h h' : H)
  | apart (h h' : H)

variable {S H K A : Type}

/-! `sub k = true` says that kind `k` is subject-level.  The values of a subject-level kind agree at handles that
designate one subject; those of a handle-level kind need not. -/
variable (sub : K → Bool)

/-- The value of kind `k` attributed through handle `h`. -/
def Case.at (c : Case H K) (k : K) (h : H) : Bool := if sub k then c.v k (c.σ h) else c.u k h

/-- The designation reading of a claim. -/
def satD (c : Case H K) : Claim H K → Prop
  | .attr h k b => c.«at» sub k h = b
  | .same h h' => c.σ h = c.σ h'
  | .apart h h' => c.σ h ≠ c.σ h'

/-- A claim with its source. -/
structure Entry (S H K : Type) where
  src : S
  claim : Claim H K

/-- Source `s`'s premise: every claim it made holds. -/
def premD (Q : List (Entry S H K)) (s : S) (c : Case H K) : Prop :=
  ∀ e ∈ Q, e.src = s → satD sub c e.claim

/-- The designation family: `Support.fam` over the accepted sources. -/
def famD (Q : List (Entry S H K)) (acc : Set S) : Set (Case H K) :=
  Support.fam Set.univ (premD sub Q) acc

variable {sub}

theorem mem_famD {Q : List (Entry S H K)} {acc : Set S} {c : Case H K} :
    c ∈ famD sub Q acc ↔ ∀ e ∈ Q, e.src ∈ acc → satD sub c e.claim := by
  simp only [famD, Support.fam, premD, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · intro h e he hs; exact h _ hs e he rfl
  · intro h s hs e he hes; exact h e he (hes ▸ hs)

/-- Rename the subject tokens of a case by a permutation. -/
def relabel (π : Equiv.Perm Nat) (c : Case H K) : Case H K :=
  ⟨π ∘ c.σ, fun k n => c.v k (π.symm n), c.u⟩

theorem satD_relabel (π : Equiv.Perm Nat) (c : Case H K) (κ : Claim H K) :
    satD sub (relabel π c) κ ↔ satD sub c κ := by
  cases κ <;> simp [satD, relabel, Case.at]

/-! ## 2. The anchor account and the bridge -/

/-- An identity flag for each pair of handles and a value flag for each kind and handle. -/
structure Flags (H K : Type) where
  same : H → H → Bool
  val : K → H → Bool

variable (sub) in
/-- The couplings: the identity flags form an equivalence relation, and the value flags of subject-level kinds are
congruent with it. -/
structure Coupled (F : Flags H K) : Prop where
  refl : ∀ h, F.same h h = true
  symm : ∀ h h', F.same h h' = true → F.same h' h = true
  trans : ∀ h h' h'', F.same h h' = true → F.same h' h'' = true → F.same h h'' = true
  cong : ∀ k, sub k = true → ∀ h h', F.same h h' = true → F.val k h = F.val k h'

/-- The anchor reading of a claim: a report on one flag. -/
def satA (F : Flags H K) : Claim H K → Prop
  | .attr h k b => F.val k h = b
  | .same h h' => F.same h h' = true
  | .apart h h' => F.same h h' = false

def premA (Q : List (Entry S H K)) (s : S) (F : Flags H K) : Prop :=
  ∀ e ∈ Q, e.src = s → satA F e.claim

variable (sub) in
/-- The anchor family: coupled flag assignments satisfying the accepted reports. -/
def famA (Q : List (Entry S H K)) (acc : Set S) : Set (Flags H K) :=
  Support.fam {F | Coupled sub F} (premA Q) acc

variable (sub) in
/-- The handle-level view of a case. -/
def view (c : Case H K) : Flags H K :=
  ⟨fun h h' => decide (c.σ h = c.σ h'), fun k h => c.«at» sub k h⟩

theorem view_coupled (c : Case H K) : Coupled sub (view sub c) where
  refl h := by simp [view]
  symm h h' := by simp [view]; exact Eq.symm
  trans h h' h'' := by simp [view]; exact Eq.trans
  cong k hk h h' := by simp [view, Case.at, hk]; intro e; rw [e]

theorem view_relabel (π : Equiv.Perm Nat) (c : Case H K) :
    view sub (relabel π c) = view sub c := by
  simp [view, relabel, Case.at]

theorem sat_view (c : Case H K) (κ : Claim H K) : satA (view sub c) κ ↔ satD sub c κ := by
  cases κ <;> simp [satA, satD, view]

theorem view_eq_of_claims {c d : Case H K} (h : ∀ κ, satD sub d κ → satD sub c κ) : view sub c = view sub d := by
  simp only [view, Flags.mk.injEq]
  refine ⟨funext₂ fun x y => decide_eq_decide.2 ⟨fun e => ?_, h (.same x y)⟩, funext₂ fun k x => h (.attr x k _) rfl⟩
  by_contra hne
  exact h (.apart x y) hne e

/-- Being identified, as an equivalence relation on the handles. -/
def flagSetoid (F : Flags H K) (hc : Coupled sub F) : Setoid H where
  r x y := F.same x y = true
  iseqv := ⟨hc.refl, fun {x y} => hc.symm x y, fun {x y z} => hc.trans x y z⟩

theorem realizable_iff_class_embedding (F : Flags H K) (hc : Coupled sub F) :
    (∃ c : Case H K, view sub c = F) ↔ Nonempty (Quotient (flagSetoid F hc) ↪ Nat) := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    let qcode : Quotient (flagSetoid (view sub c) hc) → Nat :=
      Quotient.lift c.σ (by intro a b hab; exact of_decide_eq_true hab)
    refine ⟨⟨qcode, ?_⟩⟩
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        apply Quotient.sound
        exact decide_eq_true h
  · rintro ⟨j⟩
    let code : H → Nat := fun h => j (Quotient.mk (flagSetoid F hc) h)
    have eqc (h h' : H) : code h = code h' ↔ F.same h h' = «true» := by
      constructor
      · intro e
        exact Quotient.exact (j.injective e)
      · intro e
        exact congrArg j (Quotient.sound e)
    let v : K → Nat → Bool := fun k n =>
      if p : ∃ h : H, code h = n then F.val k (Classical.choose p) else false
    let c : Case H K := ⟨code, v, F.val⟩
    refine ⟨c, ?_⟩
    cases F with
    | mk same val =>
      simp only [view, Flags.mk.injEq]
      constructor
      · funext h h'
        change decide (code h = code h') = same h h'
        cases e : same h h' <;> simp_all
      · funext k h
        change (if sub k then v k (code h) else val k h) = val k h
        cases hk : sub k
        · rfl
        · simp only [ite_true]
          have p : ∃ h' : H, code h' = code h := ⟨h,rfl⟩
          simp only [v, dite_eq_left p]
          exact hc.cong k hk _ _ ((eqc _ _).1 (Classical.choose_spec p))

section Realize
variable {K : Type} {sub : K → Bool} (F : Flags Nat K) (hF : Coupled sub F)

/-- The least handle identified with `h`: a subject token for `h`'s class. -/
def rep (h : Nat) : Nat := Nat.find (⟨h, hF.refl h⟩ : ∃ m, F.same h m = true)

include hF in
theorem rep_same (h : Nat) : F.same h (rep F hF h) = «true» :=
  Nat.find_spec (⟨h, hF.refl h⟩ : ∃ m, F.same h m = true)

include hF in
theorem rep_eq_iff (h h' : Nat) : rep F hF h = rep F hF h' ↔ F.same h h' = «true» := by
  constructor
  · intro e
    have h1 := rep_same F hF h
    have h2 := hF.symm _ _ (rep_same F hF h')
    rw [e] at h1
    exact hF.trans _ _ _ h1 h2
  · intro hs
    apply le_antisymm
    · exact Nat.find_min' _ (hF.trans _ _ _ hs (rep_same F hF h'))
    · exact Nat.find_min' _ (hF.trans _ _ _ (hF.symm _ _ hs) (rep_same F hF h))

/-- A designation case realizing a coupled flag assignment: subjects are identity classes, and handle-level kinds are
read off the flags. -/
def realize : Case Nat K := ⟨rep F hF, fun k n => F.val k n, fun k h => F.val k h⟩

theorem view_realize : view sub (realize F hF) = F := by
  obtain ⟨same, val⟩ := F
  simp only [view, realize, Flags.mk.injEq, Case.at]
  constructor
  · funext h h'
    have := rep_eq_iff ⟨same, val⟩ hF h h'
    cases hs : same h h' <;> simp_all
  · funext k h
    cases hk : sub k
    · rfl
    · exact (hF.cong k hk _ _ (rep_same _ hF h)).symm

end Realize

theorem coupled_iff_view [Countable H] (F : Flags H K) : Coupled sub F ↔ ∃ c : Case H K, view sub c = F :=
  ⟨fun hF => (realizable_iff_class_embedding F hF).2 (nonempty_embedding_nat _), fun ⟨c, hc⟩ => hc ▸ view_coupled c⟩

theorem famA_eq_image [Countable H] (Q : List (Entry S H K)) (acc : Set S) :
    famA sub Q acc = view sub '' famD sub Q acc := by
  ext F
  simp only [famA, famD, Support.fam, premA, premD, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_image,
    coupled_iff_view]
  constructor
  · rintro ⟨⟨c, rfl⟩, hp⟩
    exact ⟨c, fun s hs e he hes => (sat_view c _).1 (hp s hs e he hes), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, rfl⟩, fun s hs e he hes => (sat_view c _).2 (hc s hs e he hes)⟩

theorem field_bridge [Countable H] (Q : List (Entry S H K)) (acc : Set S) (q : Flags H K → A) :
    Field (famD sub Q acc) (q ∘ view sub) = Field (famA sub Q acc) q := by
  simp only [Field, famA_eq_image, Set.image_comp]

theorem uncoupled_changes_field (F : Flags H K) (hF : ¬ Coupled sub F) :
    ∃ (L : List (Claim H K)) (κ : Claim H K),
      L.length ≤ 2 ∧ (∃ c : Case H K, ∀ x ∈ L, satD sub c x) ∧ (∀ x ∈ L, satA F x) ∧ satA F κ ∧
      ∀ c : Case H K, (∀ x ∈ L, satD sub c x) → ¬ satD sub c κ := by
  let c₀ (f : K → Bool) : Case H K := ⟨fun _ => 0, fun k _ => f k, fun k _ => f k⟩
  have same₀ : ∀ f h h', satD sub (c₀ f) (.same h h') := fun _ _ _ => rfl
  by_cases hr : ∀ h, F.same h h = true
  · by_cases hs : ∀ h h', F.same h h' = true → F.same h' h = true
    · by_cases ht : ∀ h h' h'', F.same h h' = true → F.same h' h'' = true →
          F.same h h'' = true
      · by_cases hc : ∀ k, sub k = true → ∀ h h', F.same h h' = true → F.val k h = F.val k h'
        · exact absurd ⟨hr, hs, ht, hc⟩ hF
        · push Not at hc
          obtain ⟨k, hk, h, h', e, ne⟩ := hc
          refine ⟨[.same h h', .attr h k (F.val k h)], .attr h' k (F.val k h'),
            by simp, ⟨c₀ (fun _ => F.val k h), ?_⟩, ?_, rfl, ?_⟩
          · intro x hx; simp at hx
            rcases hx with rfl | rfl
            · exact same₀ _ _ _
            · simp [satD, Case.at, hk, c₀]
          · simp [satA, e]
          · intro c hc h3
            have e1 := hc (.same h h') (by simp)
            have e2 := hc (.attr h k (F.val k h)) (by simp)
            simp only [satD, Case.at, hk, ite_true] at e1 e2 h3
            rw [e1] at e2; exact ne (e2.symm.trans h3)
      · push Not at ht
        obtain ⟨h, h', h'', e1, e2, e3⟩ := ht
        refine ⟨[.same h h', .same h' h''], .apart h h'', by simp, ⟨c₀ (fun _ => true), ?_⟩, ?_,
          by simp [satA, e3], ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact same₀ _ _ _
        · simp [satA, e1, e2]
        · intro c hc d
          have a := hc (.same h h') (by simp)
          have b := hc (.same h' h'') (by simp)
          simp only [satD] at a b d
          exact d (a.trans b)
    · push Not at hs
      obtain ⟨h, h', e1, e2⟩ := hs
      refine ⟨[.same h h'], .apart h' h, by simp, ⟨c₀ (fun _ => true), ?_⟩, by simp [satA, e1],
        by simp [satA, e2], ?_⟩
      · intro x hx; simp at hx; subst hx; exact same₀ _ _ _
      · intro c hc d
        have a := hc (.same h h') (by simp)
        simp only [satD] at a d
        exact d a.symm
  · push Not at hr
    obtain ⟨h, e⟩ := hr
    refine ⟨[], .apart h h, by simp, ⟨c₀ (fun _ => true), by simp⟩, by simp, by simp [satA, e], ?_⟩
    intro c _ d
    exact (d rfl).elim

theorem uncoupled_detected (F : Flags H K) (hF : ¬ Coupled sub F) :
    ∃ L : List (Claim H K), (∀ κ ∈ L, satA F κ) ∧ ∀ c : Case H K, ¬ ∀ κ ∈ L, satD sub c κ := by
  obtain ⟨L, κ, -, -, hL, hκ, hno⟩ := uncoupled_changes_field F hF
  refine ⟨L ++ [κ], fun x hx => ?_, fun c hc => hno c (fun x hx => hc x (by simp [hx])) (hc κ (by simp))⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact hL x hx
  · simp at hx; exact hx ▸ hκ

/-! ## 3. Identification alone, and merging as a change of representation -/

/-- Whether a claim mentions handle `β`. -/
def Claim.mentions (β : H) : Claim H K → Prop
  | .attr h _ _ => h = β
  | .same h h' => h = β ∨ h' = β
  | .apart h h' => h = β ∨ h' = β

theorem satD_off [DecidableEq H] (c : Case H K) {β : H} (n : Nat) (w : K → Bool) {κ : Claim H K}
    (hκ : ¬ κ.mentions β) :
    satD sub ⟨Function.update c.σ β n, c.v, fun k => Function.update (c.u k) β (w k)⟩ κ ↔ satD sub c κ := by
  cases κ <;> simp_all [Claim.mentions, satD, Case.at]

theorem acceptance_conservative [DecidableEq H] {α β : H} (hαβ : α ≠ β) (Q : List (Entry S H K)) (acc : Set S) (s : S)
    (hQ : ∀ e ∈ Q, ¬ e.claim.mentions β) (q : Case H K → A)
    (hq : ∀ c : Case H K, ∃ w : K → Bool,
      q ⟨Function.update c.σ β (c.σ α), c.v, fun k => Function.update (c.u k) β (w k)⟩ = q c) :
    Field (famD sub (Q ++ [⟨s, .same α β⟩]) acc) q = Field (famD sub Q acc) q := by
  refine Set.Subset.antisymm (Set.image_mono fun c hc => mem_famD.2 fun e he => mem_famD.1 hc e (by simp [he])) ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨w, hw⟩ := hq c
  refine ⟨_, mem_famD.2 fun e he hes => ?_, hw⟩
  rcases List.mem_append.1 he with he | he
  · exact (satD_off c _ w (hQ e he)).2 (mem_famD.1 hc e he hes)
  · obtain rfl := List.mem_singleton.1 he
    simp [satD, hαβ]

/-- Rename the handles a claim mentions. -/
def Claim.rename (ρ : H → H) : Claim H K → Claim H K
  | .attr h k b => .attr (ρ h) k b
  | .same h h' => .same (ρ h) (ρ h')
  | .apart h h' => .apart (ρ h) (ρ h')

/-- Rewrite the claims through a renaming of handles. -/
def mergeQ (ρ : H → H) (Q : List (Entry S H K)) : List (Entry S H K) :=
  Q.map fun e => ⟨e.src, e.claim.rename ρ⟩

/-- Read a case through a renaming of handles.  Handle-level values move with their handles. -/
def precomp (ρ : H → H) (c : Case H K) : Case H K := ⟨c.σ ∘ ρ, c.v, fun k h => c.u k (ρ h)⟩

theorem satD_rename (ρ : H → H) (c : Case H K) (κ : Claim H K) :
    satD sub c (κ.rename ρ) ↔ satD sub (precomp ρ c) κ := by
  cases κ <;> rfl

theorem merged_family_preimage (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S) :
    famD sub (mergeQ ρ Q) acc = precomp ρ ⁻¹' famD sub Q acc := by
  ext c
  simp [mem_famD, mergeQ, satD_rename]

variable (sub) in
/-- In the case `c`, each handle and its image under `ρ` have one subject and agree on every handle-level kind. -/
def Encodes (ρ : H → H) (c : Case H K) : Prop :=
  ∀ h, c.σ (ρ h) = c.σ h ∧ ∀ k, sub k = false → c.u k (ρ h) = c.u k h

theorem satD_precomp {ρ : H → H} {c : Case H K} (hc : Encodes sub ρ c) (κ : Claim H K) :
    satD sub (precomp ρ c) κ ↔ satD sub c κ := by
  cases κ with
  | attr h k b =>
    simp only [satD, Case.at, precomp, Function.comp, (hc h).1]
    cases hk : sub k
    · simp [(hc h).2 k hk]
    · simp
  | same h h' => simp [satD, precomp, (hc h).1, (hc h').1]
  | apart h h' => simp [satD, precomp, (hc h).1, (hc h').1]

theorem field_mergeQ (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD sub Q acc, Encodes sub ρ c) (q : Case H K → A)
    (hq : ∀ c ∈ famD sub Q acc, q (precomp ρ c) = q c) :
    Field (famD sub Q acc) q = Field (famD sub (mergeQ ρ Q) acc) (q ∘ precomp ρ) := by
  rw [merged_family_preimage]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, mem_famD.2 fun e he hs => (satD_precomp (hid c hc) _).2 (mem_famD.1 hc e he hs), hq c hc⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, hc, rfl⟩

theorem merge_conservative (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD sub Q acc, Encodes sub ρ c)
    (q : Case H K → A) (hq : ∀ c, q (precomp ρ c) = q c) :
    Field (famD sub Q acc) q = Field (famD sub (mergeQ ρ Q) acc) q :=
  (field_mergeQ ρ Q acc hid q fun c _ => hq c).trans (congrArg _ (funext hq))

theorem field_of_translated_merge (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD sub Q acc, Encodes sub ρ c) (q : Flags H K → A) :
    Field (famD sub Q acc) (q ∘ view sub) = Field (famD sub (mergeQ ρ Q) acc) ((q ∘ view sub) ∘ precomp ρ) :=
  field_mergeQ ρ Q acc hid _ fun c hc => congrArg q (view_eq_of_claims fun κ => (satD_precomp (hid c hc) κ).2)

/-! ## 4. An inquiry with a plan, an observer and an identification

Handles: `0` (α) and `1` (β).  Sources: plan `0`, observer `1`, identifying source `2`, correcting source `3`.  Kinds:
`called` (the plan calls for it) and `present` (it exists). -/

inductive Kind where
  | called
  | present
  deriving DecidableEq

abbrev E := Entry Nat Nat Kind
abbrev C := Case Nat Kind

/-- Both kinds are subject-level. -/
def deRe : Kind → Bool := fun _ => true

/-- `called` is handle-level: what the plan lists under its own label. -/
def planLevel : Kind → Bool
  | .called => false
  | .present => true

@[simp] theorem at_deRe (c : C) (k : Kind) (h : Nat) : c.«at» deRe k h = c.v k (c.σ h) := rfl

/-- Plan: α's subject is called for.  Observer: β's subject is not present.  Source 2: α is β. -/
def inquiry : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 1 .present false⟩, ⟨2, .same 0 1⟩]

/-- `inquiry` with the observer's claim about α. -/
def inquiry' : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 0 .present false⟩, ⟨2, .same 0 1⟩]

/-- `inquiry` with source 3's claim of distinctness in place of source 2's identification. -/
def corrected : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 1 .present false⟩, ⟨3, .apart 0 1⟩]

def presentα (c : C) : Bool := c.v .present (c.σ 0)
def presentβ (c : C) : Bool := c.v .present (c.σ 1)
def calledα (c : C) : Bool := c.v .called (c.σ 0)
def conforms (c : C) : Bool := c.v .called (c.σ 0) == c.v .present (c.σ 0)
def sameαβ (c : C) : Bool := decide (c.σ 0 = c.σ 1)

/-- Every source but 2. -/
def noId : Set Nat := Set.univ \ {2}

/-- The case with subjects `a` of α and `b` of β and the given values at subjects. -/
def mk (a b : Nat) (pres called : Nat → Bool) : C :=
  ⟨fun h => if h = 0 then a else if h = 1 then b else 0,
   fun k n => match k with | .called => called n | .present => pres n, fun _ _ => false⟩

/-- α and β designate one absent subject `0`, called for. -/
def oneAbsent : C := mk 0 0 (fun _ => false) (fun _ => true)
/-- α's subject `0` present and called for; β's subject `1` absent. -/
def twoApart : C := mk 0 1 (fun n => n == 0) (fun _ => true)
/-- α's subject `0` and β's subject `1` both absent; `0` called for. -/
def twoAbsent : C := mk 0 1 (fun _ => false) (fun _ => true)

theorem mem_inquiry_univ (c : C) :
    c ∈ famD deRe inquiry Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = false ∧ c.σ 0 = c.σ 1 := by
  simp [mem_famD, inquiry, satD]

theorem mem_inquiry_noId (c : C) :
    c ∈ famD deRe inquiry noId ↔ c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = «false» := by
  simp [mem_famD, inquiry, satD, noId]

theorem mem_inquiry'_noId (c : C) :
    c ∈ famD deRe inquiry' noId ↔ c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 0) = «false» := by
  simp [mem_famD, inquiry', satD, noId]

theorem accepted_discrepancy :
    Field.Determined (famD deRe inquiry Set.univ) presentα false ∧
    Field.Determined (famD deRe inquiry Set.univ) calledα true ∧
    Field.Determined (famD deRe inquiry Set.univ) conforms false ∧
    Field.Determined (famD deRe inquiry Set.univ) sameαβ «true» := by
  have hne : (famD deRe inquiry Set.univ).Nonempty :=
    ⟨oneAbsent, (mem_inquiry_univ _).2 (by simp [oneAbsent, mk])⟩
  refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩, ⟨hne, ?_⟩, ⟨hne, ?_⟩⟩ <;> intro c hc <;>
    obtain ⟨h1, h2, h3⟩ := (mem_inquiry_univ c).1 hc <;>
    simp_all [presentα, calledα, conforms, sameαβ]

theorem withdrawal_reopens :
    Field.Underdetermined (famD deRe inquiry noId) presentα ∧
    Field.Underdetermined (famD deRe inquiry noId) conforms ∧
    Field.Underdetermined (famD deRe inquiry noId) sameαβ := by
  have h1 : twoApart ∈ famD deRe inquiry noId := (mem_inquiry_noId _).2 (by simp [twoApart, mk])
  have h2 : oneAbsent ∈ famD deRe inquiry noId := (mem_inquiry_noId _).2 (by simp [oneAbsent, mk])
  have h3 : twoAbsent ∈ famD deRe inquiry noId := (mem_inquiry_noId _).2 (by simp [twoAbsent, mk])
  exact ⟨⟨_, h1, _, h2, by decide⟩, ⟨_, h1, _, h2, by decide⟩, ⟨_, h2, _, h3, by decide⟩⟩

theorem observer_survives :
    Field.Determined (famD deRe inquiry noId) presentβ false ∧
    Field.Determined (famD deRe inquiry noId) calledα «true» := by
  have hne : (famD deRe inquiry noId).Nonempty :=
    ⟨twoApart, (mem_inquiry_noId _).2 (by simp [twoApart, mk])⟩
  exact ⟨⟨hne, fun c hc => by simpa [presentβ] using ((mem_inquiry_noId c).1 hc).2⟩,
    ⟨hne, fun c hc => by simpa [calledα] using ((mem_inquiry_noId c).1 hc).1⟩⟩

theorem correction_to_distinct :
    Field.Underdetermined (famD deRe corrected Set.univ) presentα ∧
    Field.Determined (famD deRe corrected Set.univ) presentβ false ∧
    Field.Determined (famD deRe corrected Set.univ) sameαβ «false» := by
  have hm : ∀ c : C, c ∈ famD deRe corrected Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = false ∧ c.σ 0 ≠ c.σ 1 := by
    intro c; simp [mem_famD, corrected, satD]
  have h1 : twoApart ∈ famD deRe corrected Set.univ := (hm _).2 (by simp [twoApart, mk])
  have h3 : twoAbsent ∈ famD deRe corrected Set.univ := (hm _).2 (by simp [twoAbsent, mk])
  refine ⟨⟨_, h1, _, h3, by decide⟩, ⟨⟨_, h1⟩, fun c hc => ?_⟩, ⟨⟨_, h1⟩, fun c hc => ?_⟩⟩
  · simpa [presentβ] using ((hm c).1 hc).2.1
  · simpa [sameαβ] using ((hm c).1 hc).2.2

/-! ### Merging and withdrawal -/

/-- Merge β into α. -/
def βtoα (h : Nat) : Nat := if h = 1 then 0 else h

theorem merged_records_agree : mergeQ βtoα inquiry = mergeQ βtoα inquiry' := by
  simp [mergeQ, inquiry, inquiry', Claim.rename, βtoα]

theorem accepted_families_agree : famD deRe inquiry Set.univ = famD deRe inquiry' Set.univ := by
  ext c; simp only [mem_famD, inquiry, inquiry', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, satD, at_deRe, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨a, b, e⟩; exact ⟨a, e ▸ b, e⟩
  · rintro ⟨a, b, e⟩; exact ⟨a, e ▸ b, e⟩

theorem withdrawals_differ : famD deRe inquiry noId ≠ famD deRe inquiry' noId := by
  intro h
  have : twoApart ∈ famD deRe inquiry' noId := h ▸ (mem_inquiry_noId _).2 (by simp [twoApart, mk])
  simp [mem_inquiry'_noId, twoApart, mk] at this

theorem merge_keeps_present (q : C → Bool) (hq : ∀ c, q (precomp βtoα c) = q c) :
    Field (famD deRe inquiry Set.univ) q = Field (famD deRe (mergeQ βtoα inquiry) Set.univ) q := by
  refine merge_conservative βtoα inquiry Set.univ (fun c hc h => ⟨?_, fun k hk => by simp [deRe] at hk⟩) q hq
  obtain ⟨-, -, e⟩ := (mem_inquiry_univ c).1 hc
  unfold βtoα; split <;> simp_all

theorem presentα_merge_invariant (c : C) : presentα (precomp βtoα c) = presentα c := by
  simp [presentα, precomp, βtoα]

theorem merge_misattributes :
    ¬ Support.Excludes Set.univ (premD deRe inquiry) presentα {true} {1} ∧
    Support.Excludes Set.univ (premD deRe inquiry) presentα {true} {1, 2} ∧
    Support.Essential Set.univ (premD deRe inquiry) presentα {true} Set.univ 2 ∧
    Support.Excludes Set.univ (premD deRe (mergeQ βtoα inquiry)) presentα {true} {1} ∧
    ¬ Support.Essential Set.univ (premD deRe (mergeQ βtoα inquiry)) presentα {true} Set.univ 2 := by
  have fam_eq : ∀ (Q : List E) (T : Set Nat), Support.fam Set.univ (premD deRe Q) T = famD deRe Q T :=
    fun _ _ => rfl
  have ex1 : Support.Excludes Set.univ (premD deRe (mergeQ βtoα inquiry)) presentα {true} {1} := by
    intro c hc
    rw [fam_eq, mem_famD] at hc
    have := hc ⟨1, .attr 0 .present false⟩ (by simp [mergeQ, inquiry, Claim.rename, βtoα]) rfl
    simp [satD] at this; simp [presentα, this]
  refine ⟨fun h => ?_, fun c hc => ?_, ⟨trivial, fun c hc => ?_, fun h => ?_⟩, ex1,
    fun ⟨_, _, h⟩ => h (ex1.mono (by intro x hx; simp at hx; simp [hx]))⟩
  · have : twoApart ∈ Support.fam Set.univ (premD deRe inquiry) {1} := by
      rw [fam_eq, mem_famD]; intro e he hs
      simp [inquiry] at he; simp at hs
      rcases he with rfl | rfl | rfl <;> simp_all [satD, twoApart, mk]
    exact h _ this (by simp [presentα, twoApart, mk])
  · rw [fam_eq, mem_famD] at hc
    have a := hc ⟨1, .attr 1 .present false⟩ (by simp [inquiry]) (by simp)
    have b := hc ⟨2, .same 0 1⟩ (by simp [inquiry]) (by simp)
    simp [satD] at a b; simp [presentα, b, a]
  · rw [fam_eq, mem_famD] at hc
    have a := hc ⟨1, .attr 1 .present false⟩ (by simp [inquiry]) trivial
    have b := hc ⟨2, .same 0 1⟩ (by simp [inquiry]) trivial
    simp [satD] at a b; simp [presentα, b, a]
  · have : twoApart ∈ Support.fam Set.univ (premD deRe inquiry) (Set.univ \ {2}) := by
      rw [fam_eq]; exact (mem_inquiry_noId _).2 (by simp [twoApart, mk])
    exact h _ this (by simp [presentα, twoApart, mk])

/-! ### Identity without existence, and profiles without identity -/

theorem identity_without_existence :
    let Q : List E := [⟨2, .same 0 1⟩]
    Field.Determined (famD deRe Q Set.univ) sameαβ true ∧
    Field.Underdetermined (famD deRe Q Set.univ) presentα ∧
    ∀ c ∈ famD deRe Q Set.univ, presentα c = presentβ c := by
  intro Q
  have hm : ∀ c : C, c ∈ famD deRe Q Set.univ ↔ c.σ 0 = c.σ 1 := by intro c; simp [Q, mem_famD, satD]
  have h1 : mk 0 0 (fun _ => true) (fun _ => true) ∈ famD deRe Q Set.univ := (hm _).2 (by simp [mk])
  have h2 : oneAbsent ∈ famD deRe Q Set.univ := (hm _).2 (by simp [oneAbsent, mk])
  refine ⟨⟨⟨_, h2⟩, fun c hc => by simp [sameαβ, (hm c).1 hc]⟩,
    ⟨_, h1, _, h2, by decide⟩, fun c hc => by simp [presentα, presentβ, (hm c).1 hc]⟩

theorem profile_not_identity :
    let Q : List E := [⟨1, .attr 0 .present true⟩, ⟨1, .attr 1 .present true⟩]
    let c₁ := mk 0 1 (fun _ => true) (fun _ => true)
    let c₂ := mk 0 0 (fun _ => true) (fun _ => true)
    c₁ ∈ famD deRe Q Set.univ ∧ c₂ ∈ famD deRe Q Set.univ ∧
    (view deRe c₁).val = (view deRe c₂).val ∧ (∀ k, (view deRe c₁).val k 0 = (view deRe c₁).val k 1) ∧
    sameαβ c₁ = false ∧ sameαβ c₂ = «true» := by
  intro Q c₁ c₂
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · simp [Q, c₁, mem_famD, satD, mk]
  · simp [Q, c₂, mem_famD, satD, mk]
  · funext k h; cases k <;> simp [c₁, c₂, view, mk]
  · intro k; cases k <;> simp [c₁, view, mk]

/-! ### Agreement per kind

The plan lists α, the plan does not list β, and α is β. -/

def listing : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨0, .attr 1 .called false⟩, ⟨2, .same 0 1⟩]

theorem agreement_is_per_kind :
    famD deRe listing Set.univ = ∅ ∧
    ∃ c ∈ famD planLevel listing Set.univ,
      c.σ 0 = c.σ 1 ∧ c.«at» planLevel .called 0 ≠ c.«at» planLevel .called 1 := by
  refine ⟨Set.eq_empty_of_forall_notMem fun c hc => ?_, ?_⟩
  · rw [mem_famD] at hc
    have a := hc ⟨0, .attr 0 .called true⟩ (by simp [listing]) trivial
    have b := hc ⟨0, .attr 1 .called false⟩ (by simp [listing]) trivial
    have e := hc ⟨2, .same 0 1⟩ (by simp [listing]) trivial
    simp only [satD, at_deRe] at a b e
    rw [e] at a; rw [a] at b; exact Bool.noConfusion b
  · let c : C := ⟨fun _ => 0, fun _ _ => false, fun _ h => h == 0⟩
    refine ⟨c, mem_famD.2 fun e he _ => ?_, rfl, by simp [c, Case.at, planLevel]⟩
    simp [listing] at he
    rcases he with rfl | rfl | rfl <;> simp [satD, c, Case.at, planLevel]

theorem merge_breaks_handle_kind :
    (famD planLevel listing Set.univ).Nonempty ∧
    famD planLevel (mergeQ βtoα listing) Set.univ = ∅ := by
  obtain ⟨-, c, hc, -⟩ := agreement_is_per_kind
  refine ⟨⟨c, hc⟩, Set.eq_empty_of_forall_notMem fun c hc => ?_⟩
  rw [mem_famD] at hc
  have a := hc ⟨0, .attr 0 .called true⟩ (by simp [mergeQ, listing, Claim.rename, βtoα]) trivial
  have b := hc ⟨0, .attr 0 .called false⟩ (by simp [mergeQ, listing, Claim.rename, βtoα]) trivial
  simp only [satD] at a b
  rw [a] at b; exact Bool.noConfusion b

end Cascade.Reference.Identity
