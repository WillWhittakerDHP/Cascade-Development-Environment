import Cascade.Support
import Cascade.Supply

/-!
# What makes two attributions concern the same candidate? (B3-A03, Phase A, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Three things kept apart.**

* A **handle** (`H`) is a label the inquiry introduces when a claim is made: "the valve the plan
  calls for", "the item the observer looked for".  Handles are the inquiry's own vocabulary, so the
  same handle in two cases is the same label by construction.
* A **claim slot** is an `Entry`: a source and the claim it makes about one or two handles.
* A **proposed subject** is what a handle designates *in one case*.  Here a case gives each handle a
  case-internal subject token (`Case.σ`); nothing compares subject tokens across cases
  (`satD_relabel`, `view_relabel`).  Each kind of degree of freedom (`K`), existence among them,
  gives each subject a Boolean value.  Subjects need not exist.

**Designation account.**  "Do `α` and `β` concern one subject?" is `σ α = σ β` in a case.  It is
meaningful whenever both handles are introduced; an identity *claim* (`Claim.same`) asserts it; a
source's support for it constrains the family only when that source is accepted (`acc`).  The
family is Book I's `Support.fam` over the accepted sources, so Book I's supports, essential premises
and withdrawal apply unchanged.

**Anchor account.**  The strongest existing-language rival found: every degree of freedom and every
identification is an attribute flag of one existing anchor, indexed by handle or handle pair
(`Flags`), and the sourced claims are reports on those flags.  Identity is one flag per pair;
accepting or withdrawing it edits one report.  What the anchor needs as standing supply is the
**coupling** (`Coupled`): the identity flags form an equivalence relation, and every value flag is
congruent with it.

**What is proved.**

1. *Bridge.*  A flag assignment is the handle-level view of some designation case iff it satisfies
   the couplings (`view_coupled`, `view_realize`).  Every claim means the same in both
   (`sat_view`), so for every claim list and every set of accepted sources the anchor family is the
   image of the designation family, and every handle-level question has the same field
   (`famA_eq_image`, `field_bridge`).  Hence translating commutes with *every* revision of the claim
   list or of the accepted sources: acceptance, withdrawal and correction of identity support alike
   (`withdraw_commutes`).  No re-indexing is needed in either account.
2. *The couplings are exactly the supply.*  Any flag assignment violating one coupling satisfies a
   finite claim list (at most three claims) that no designation case satisfies (`uncoupled_detected`).
   An anchor with weaker standing constraints therefore gives a wrong field on some inquiry.
3. *Identification alone is conservative.*  Adding the bare claim "α is β" to an inquiry that says
   nothing about β changes no field of a question that does not read β (`identification_alone_conservative`).
4. *Merging as a change of representation.*  Rewriting every claim about β as a claim about α
   (`mergeQ`) preserves every present field of a question that cannot tell α from β, provided the
   identification is accepted (`merge_conservative`).  It does **not** support revision: two inquiries
   with the same merged record and the same family withdraw the identification differently
   (`no_split_after_merge`, `no_withdraw_on_identified_families`), and the merged record credits the
   observer alone with a determination that rested on the identification too (`merge_misattributes`).
5. *The worked revision* (§4): plan about α, observer about β, sourced identity of α and β, with α and
   β possibly absent.  Accepted, the inquiry has a determined discrepancy about one absent subject
   (`accepted_discrepancy`).  Withdrawn, α's presence reopens while the observer's determination
   about β survives (`withdrawal_reopens`, `observer_survives`).  Corrected to distinctness, the same
   holds and the identity question is determined *no* (`correction_to_distinct`).  Equal value
   profiles never settle identity (`profile_not_identity`).
-/

namespace CascadeResearch.Identity

open Cascade Cascade.Answer

/-! ## 1. Cases, claims and the designation family -/

/-- A designation case.  `σ h` is the subject handle `h` designates in this case; `v k s` is the
value of degree of freedom `k` at subject `s`.  Subject tokens are internal to the case. -/
structure Case (H K : Type) where
  σ : H → Nat
  v : K → Nat → Bool

/-- What a source can say: a value of one degree of freedom at a handle's subject, or that two
handles concern one subject, or two. -/
inductive Claim (H K : Type) where
  | attr (h : H) (k : K) (b : Bool)
  | same (h h' : H)
  | apart (h h' : H)

variable {S H K A : Type}

/-- The designation reading of a claim. -/
def satD (c : Case H K) : Claim H K → Prop
  | .attr h k b => c.v k (c.σ h) = b
  | .same h h' => c.σ h = c.σ h'
  | .apart h h' => c.σ h ≠ c.σ h'

/-- A claim slot: who said what. -/
structure Entry (S H K : Type) where
  src : S
  claim : Claim H K

/-- Source `s`'s premise: every claim it made holds. -/
def premD (Q : List (Entry S H K)) (s : S) (c : Case H K) : Prop :=
  ∀ e ∈ Q, e.src = s → satD c e.claim

/-- **The designation family**: Book I's `Support.fam` over the accepted sources. -/
def famD (Q : List (Entry S H K)) (acc : Set S) : Set (Case H K) :=
  Support.fam Set.univ (premD Q) acc

theorem mem_famD {Q : List (Entry S H K)} {acc : Set S} {c : Case H K} :
    c ∈ famD Q acc ↔ ∀ e ∈ Q, e.src ∈ acc → satD c e.claim := by
  simp only [famD, Support.fam, premD, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · intro h e he hs; exact h _ hs e he rfl
  · intro h s hs e he hes; exact h e he (hes ▸ hs)

/-- Rename the subject tokens of a case by a permutation. -/
def relabel (π : Equiv.Perm Nat) (c : Case H K) : Case H K :=
  ⟨π ∘ c.σ, fun k n => c.v k (π.symm n)⟩

/-- **No claim reads subject tokens.**  Renaming the subjects of a case changes no claim; so nothing
in either family depends on a token meaning the same subject in two cases. -/
theorem satD_relabel (π : Equiv.Perm Nat) (c : Case H K) (κ : Claim H K) :
    satD (relabel π c) κ ↔ satD c κ := by
  cases κ <;> simp [satD, relabel]

/-! ## 2. The anchor account and the bridge -/

/-- The anchor's flags: an identity flag for each pair of handles and a value flag for each
degree of freedom and handle. -/
structure Flags (H K : Type) where
  same : H → H → Bool
  val : K → H → Bool

/-- **The couplings**: the standing constraints the anchor must carry. -/
structure Coupled (F : Flags H K) : Prop where
  refl : ∀ h, F.same h h = true
  symm : ∀ h h', F.same h h' = true → F.same h' h = true
  trans : ∀ h h' h'', F.same h h' = true → F.same h' h'' = true → F.same h h'' = true
  cong : ∀ k h h', F.same h h' = true → F.val k h = F.val k h'

/-- The anchor reading of a claim: a report on one flag. -/
def satA (F : Flags H K) : Claim H K → Prop
  | .attr h k b => F.val k h = b
  | .same h h' => F.same h h' = true
  | .apart h h' => F.same h h' = false

def premA (Q : List (Entry S H K)) (s : S) (F : Flags H K) : Prop :=
  ∀ e ∈ Q, e.src = s → satA F e.claim

/-- **The anchor family**: coupled flag assignments satisfying the accepted reports. -/
def famA (Q : List (Entry S H K)) (acc : Set S) : Set (Flags H K) :=
  Support.fam {F | Coupled F} (premA Q) acc

/-- The handle-level view of a case. -/
def view (c : Case H K) : Flags H K :=
  ⟨fun h h' => decide (c.σ h = c.σ h'), fun k h => c.v k (c.σ h)⟩

theorem view_coupled (c : Case H K) : Coupled (view c) where
  refl h := by simp [view]
  symm h h' := by simp [view]; exact Eq.symm
  trans h h' h'' := by simp [view]; exact Eq.trans
  cong k h h' := by simp [view]; intro e; rw [e]

theorem view_relabel (π : Equiv.Perm Nat) (c : Case H K) : view (relabel π c) = view c := by
  simp [view, relabel]

/-- Every claim means the same of a case and of its view. -/
theorem sat_view (c : Case H K) (κ : Claim H K) : satA (view c) κ ↔ satD c κ := by
  cases κ <;> simp [satA, satD, view]

section Realize
variable {K : Type} (F : Flags Nat K) (hF : Coupled F)

/-- The least handle identified with `h`: a subject token for `h`'s class. -/
def rep (h : Nat) : Nat := Nat.find (⟨h, hF.refl h⟩ : ∃ m, F.same h m = true)

include hF in
theorem rep_same (h : Nat) : F.same h (rep F hF h) = true :=
  Nat.find_spec (⟨h, hF.refl h⟩ : ∃ m, F.same h m = true)

include hF in
theorem rep_eq_iff (h h' : Nat) : rep F hF h = rep F hF h' ↔ F.same h h' = true := by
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

/-- A designation case realizing a coupled flag assignment: subjects are identity classes. -/
def realize : Case Nat K := ⟨rep F hF, fun k n => F.val k n⟩

theorem view_realize : view (realize F hF) = F := by
  obtain ⟨same, val⟩ := F
  simp only [view, realize, Flags.mk.injEq]
  constructor
  · funext h h'
    have := rep_eq_iff ⟨same, val⟩ hF h h'
    cases hs : same h h' <;> simp_all
  · funext k h
    exact (hF.cong k _ _ (rep_same _ hF h)).symm

end Realize

/-- **Coupling characterizes realizability**: a flag assignment over countably many handles is the
view of a designation case iff it satisfies the couplings. -/
theorem coupled_iff_view (F : Flags Nat K) : Coupled F ↔ ∃ c : Case Nat K, view c = F :=
  ⟨fun hF => ⟨realize F hF, view_realize F hF⟩, fun ⟨c, hc⟩ => hc ▸ view_coupled c⟩

/-- **Bridge.**  For every claim list and every set of accepted sources, the anchor family is
the image of the designation family. -/
theorem famA_eq_image (Q : List (Entry S Nat K)) (acc : Set S) :
    famA Q acc = view '' famD Q acc := by
  ext F
  simp only [famA, famD, Support.fam, premA, premD, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_image]
  constructor
  · rintro ⟨hF, hp⟩
    refine ⟨realize F hF, fun s hs e he hes => ?_, view_realize F hF⟩
    rw [← sat_view, view_realize]; exact hp s hs e he hes
  · rintro ⟨c, hc, rfl⟩
    exact ⟨view_coupled c, fun s hs e he hes => (sat_view c _).2 (hc s hs e he hes)⟩

/-- **Every handle-level question has the same field in both accounts.** -/
theorem field_bridge (Q : List (Entry S Nat K)) (acc : Set S) (q : Flags Nat K → A) :
    Field (famD Q acc) (q ∘ view) = Field (famA Q acc) q := by
  simp only [Field, famA_eq_image, Set.image_comp]

/-- **Translation commutes with revision.**  Withdrawing a source, or replacing the claim list
(acceptance, correction), and then reading the anchor gives the anchor reading of the revised
designation inquiry.  This is `field_bridge` at the revised arguments: the bridge is uniform in the
claim list and the accepted sources, so no revision can separate the accounts at handle level. -/
theorem withdraw_commutes (Q Q' : List (Entry S Nat K)) (acc : Set S) (s : S)
    (q : Flags Nat K → A) :
    Field (famD Q (acc \ {s})) (q ∘ view) = Field (famA Q (acc \ {s})) q ∧
    Field (famD Q' acc) (q ∘ view) = Field (famA Q' acc) q :=
  ⟨field_bridge Q _ q, field_bridge Q' acc q⟩

/-- **Each coupling is needed.**  A flag assignment violating any coupling satisfies a claim list of
at most three claims that no designation case satisfies.  So an anchor whose standing constraints
omit any coupling admits a flag assignment on some finite inquiry whose designation family is empty:
its fields differ there. -/
theorem uncoupled_detected (F : Flags H K) (hF : ¬ Coupled F) :
    ∃ L : List (Claim H K), (∀ κ ∈ L, satA F κ) ∧ ∀ c : Case H K, ¬ ∀ κ ∈ L, satD c κ := by
  by_cases hr : ∀ h, F.same h h = true
  · by_cases hs : ∀ h h', F.same h h' = true → F.same h' h = true
    · by_cases ht : ∀ h h' h'', F.same h h' = true → F.same h' h'' = true →
          F.same h h'' = true
      · by_cases hc : ∀ k h h', F.same h h' = true → F.val k h = F.val k h'
        · exact absurd ⟨hr, hs, ht, hc⟩ hF
        · push Not at hc
          obtain ⟨k, h, h', e, ne⟩ := hc
          refine ⟨[.same h h', .attr h k (F.val k h), .attr h' k (F.val k h')], ?_, ?_⟩
          · simp [satA, e]
          · intro c hc
            have e1 := hc (.same h h') (by simp)
            have e2 := hc (.attr h k (F.val k h)) (by simp)
            have e3 := hc (.attr h' k (F.val k h')) (by simp)
            simp only [satD] at e1 e2 e3
            rw [e1] at e2; exact ne (e2.symm.trans e3)
      · push Not at ht
        obtain ⟨h, h', h'', e1, e2, e3⟩ := ht
        refine ⟨[.same h h', .same h' h'', .apart h h''], ?_, ?_⟩
        · simp [satA, e1, e2, e3]
        · intro c hc
          have a := hc (.same h h') (by simp)
          have b := hc (.same h' h'') (by simp)
          have d := hc (.apart h h'') (by simp)
          simp only [satD] at a b d
          exact d (a.trans b)
    · push Not at hs
      obtain ⟨h, h', e1, e2⟩ := hs
      refine ⟨[.same h h', .apart h' h], ?_, ?_⟩
      · simp [satA, e1, e2]
      · intro c hc
        have a := hc (.same h h') (by simp)
        have d := hc (.apart h' h) (by simp)
        simp only [satD] at a d
        exact d a.symm
  · push Not at hr
    obtain ⟨h, e⟩ := hr
    refine ⟨[.apart h h], ?_, ?_⟩
    · simp [satA, e]
    · intro c hc
      have d := hc (.apart h h) (by simp)
      exact (d rfl).elim

/-! ## 3. Identification alone, and merging as a change of representation -/

/-- Whether a claim mentions handle `β`. -/
def Claim.mentions (β : H) : Claim H K → Prop
  | .attr h _ _ => h = β
  | .same h h' => h = β ∨ h' = β
  | .apart h h' => h = β ∨ h' = β

theorem satD_off [DecidableEq H] (c : Case H K) (β : H) (n : Nat) (κ : Claim H K)
    (hκ : ¬ κ.mentions β) :
    satD ⟨fun h => if h = β then n else c.σ h, c.v⟩ κ ↔ satD c κ := by
  cases κ <;> simp_all [Claim.mentions, satD]

/-- **Identification alone does not shrink a field.**  If an inquiry says nothing about `β`, adding
an accepted claim that `α` and `β` concern one subject changes no field of a question that ignores
`β`'s subject.  (This is the upstream form of PA-A01's discriminator: learning co-designation alone
must not decide what is open about the subject.) -/
theorem identification_alone_conservative [DecidableEq H] (Q : List (Entry S H K)) (acc : Set S)
    {α β : H} (hαβ : α ≠ β) (hQ : ∀ e ∈ Q, ¬ e.claim.mentions β) (s : S)
    (q : Case H K → A)
    (hq : ∀ c c' : Case H K, (∀ h, h ≠ β → c.σ h = c'.σ h) → c.v = c'.v → q c = q c') :
    Field (famD (Q ++ [⟨s, .same α β⟩]) acc) q = Field (famD Q acc) q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨c, mem_famD.2 fun e he hes => ?_, rfl⟩
    exact mem_famD.1 hc e (List.mem_append_left _ he) hes
  · rintro _ ⟨c, hc, rfl⟩
    let c' : Case H K := ⟨fun h => if h = β then c.σ α else c.σ h, c.v⟩
    refine ⟨c', mem_famD.2 fun e he hes => ?_, ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact (satD_off c β _ _ (hQ e he)).2 (mem_famD.1 hc e he hes)
      · simp at he; subst he; simp [satD, c', hαβ]
    · exact (hq c c' (fun h hh => by simp [c', hh]) rfl).symm

/-- Rename the handles a claim mentions. -/
def Claim.rename (ρ : H → H) : Claim H K → Claim H K
  | .attr h k b => .attr (ρ h) k b
  | .same h h' => .same (ρ h) (ρ h')
  | .apart h h' => .apart (ρ h) (ρ h')

/-- **Merge**: rewrite the record through a renaming of handles (for instance, β ↦ α). -/
def mergeQ (ρ : H → H) (Q : List (Entry S H K)) : List (Entry S H K) :=
  Q.map fun e => ⟨e.src, e.claim.rename ρ⟩

def precomp (ρ : H → H) (c : Case H K) : Case H K := ⟨c.σ ∘ ρ, c.v⟩

theorem satD_rename (ρ : H → H) (c : Case H K) (κ : Claim H K) :
    satD c (κ.rename ρ) ↔ satD (precomp ρ c) κ := by
  cases κ <;> rfl

theorem precomp_mem_of_merged {ρ : H → H} {Q : List (Entry S H K)} {acc : Set S} {c : Case H K}
    (hc : c ∈ famD (mergeQ ρ Q) acc) : precomp ρ c ∈ famD Q acc := by
  refine mem_famD.2 fun e he hes => ?_
  have := mem_famD.1 hc ⟨e.src, e.claim.rename ρ⟩ (List.mem_map.2 ⟨e, he, rfl⟩) hes
  exact (satD_rename ρ c _).1 this

/-- **Merging preserves present fields** of every question that cannot tell a handle from its
image, provided the identification it encodes is accepted (every admitted case has `σ (ρ h) = σ h`). -/
theorem merge_conservative (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD Q acc, ∀ h, c.σ (ρ h) = c.σ h)
    (q : Case H K → A) (hq : ∀ c, q (precomp ρ c) = q c) :
    Field (famD Q acc) q = Field (famD (mergeQ ρ Q) acc) q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, hc, rfl⟩
    have hpc : precomp ρ c = c := by
      cases c; simp only [precomp, Case.mk.injEq, and_true]; funext h; exact hid _ hc h
    refine ⟨c, mem_famD.2 fun e he hes => ?_, rfl⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    rw [satD_rename, hpc]; exact mem_famD.1 hc e₀ he₀ hes
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨precomp ρ c, precomp_mem_of_merged hc, hq c⟩

/-! ## 4. The worked inquiry: plan, observer and identification

Handles: `0` (α, the valve the plan calls for) and `1` (β, the valve the observer looked for at the
site).  Sources: plan `0`, observer `1`, identifying source `2` (say, the schedule that maps plan
item to site position), and a correcting source `3`.  Kinds: `called` (the plan calls for the
subject: an intended attribution, read *de re*) and `present` (the subject exists: an actual
attribution).  Existence of either subject is open until a claim constrains it. -/

inductive Kind where
  | called
  | present
  deriving DecidableEq

abbrev E := Entry Nat Nat Kind
abbrev C := Case Nat Kind

/-- Plan: α's subject is called for.  Observer: β's subject is not present.  Source 2: α is β. -/
def inquiry : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 1 .present false⟩, ⟨2, .same 0 1⟩]

/-- The same, but the observer's claim is about α. -/
def inquiry' : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 0 .present false⟩, ⟨2, .same 0 1⟩]

/-- Correction: source 2's identification is replaced by source 3's distinctness claim. -/
def corrected : List E :=
  [⟨0, .attr 0 .called true⟩, ⟨1, .attr 1 .present false⟩, ⟨3, .apart 0 1⟩]

def presentα (c : C) : Bool := c.v .present (c.σ 0)
def presentβ (c : C) : Bool := c.v .present (c.σ 1)
def calledα (c : C) : Bool := c.v .called (c.σ 0)
def conforms (c : C) : Bool := c.v .called (c.σ 0) == c.v .present (c.σ 0)
def sameαβ (c : C) : Bool := decide (c.σ 0 = c.σ 1)

/-- Withdraw source 2. -/
def noId : Set Nat := Set.univ \ {2}

/-- One case builder: subjects of α and β, and a value table. -/
def mk (a b : Nat) (pres called : Nat → Bool) : C :=
  ⟨fun h => if h = 0 then a else if h = 1 then b else 0,
   fun k n => match k with | .called => called n | .present => pres n⟩

/-- α and β designate one absent subject `0`, called for. -/
def oneAbsent : C := mk 0 0 (fun _ => false) (fun _ => true)
/-- α's subject `0` present and called for; β's subject `1` absent. -/
def twoApart : C := mk 0 1 (fun n => n == 0) (fun _ => true)
/-- α's subject `0` and β's subject `1` both absent; `0` called for. -/
def twoAbsent : C := mk 0 1 (fun _ => false) (fun _ => true)

theorem mem_inquiry_univ (c : C) :
    c ∈ famD inquiry Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = false ∧ c.σ 0 = c.σ 1 := by
  simp [mem_famD, inquiry, satD]

theorem mem_inquiry_noId (c : C) :
    c ∈ famD inquiry noId ↔ c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = false := by
  simp [mem_famD, inquiry, satD, noId]

theorem mem_inquiry'_noId (c : C) :
    c ∈ famD inquiry' noId ↔ c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 0) = false := by
  simp [mem_famD, inquiry', satD, noId]

/-- **Accepted: one absent subject, a determined discrepancy.**  Every admitted case has α's subject
called for, absent, and the same as β's; so it does not conform.  Some case is admitted, and in it
the identified subject is absent: identification does not wait on existence. -/
theorem accepted_discrepancy :
    Field.Determined (famD inquiry Set.univ) presentα false ∧
    Field.Determined (famD inquiry Set.univ) calledα true ∧
    Field.Determined (famD inquiry Set.univ) conforms false ∧
    Field.Determined (famD inquiry Set.univ) sameαβ true := by
  have hne : (famD inquiry Set.univ).Nonempty :=
    ⟨oneAbsent, (mem_inquiry_univ _).2 (by simp [oneAbsent, mk])⟩
  refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩, ⟨hne, ?_⟩, ⟨hne, ?_⟩⟩ <;> intro c hc <;>
    obtain ⟨h1, h2, h3⟩ := (mem_inquiry_univ c).1 hc <;>
    simp_all [presentα, calledα, conforms, sameαβ]

/-- **Withdrawn: the earlier question can be asked again.**  Without source 2, evidence about β no
longer settles α: α's presence, conformance and the identity question are all open. -/
theorem withdrawal_reopens :
    Field.Underdetermined (famD inquiry noId) presentα ∧
    Field.Underdetermined (famD inquiry noId) conforms ∧
    Field.Underdetermined (famD inquiry noId) sameαβ := by
  have h1 : twoApart ∈ famD inquiry noId := (mem_inquiry_noId _).2 (by simp [twoApart, mk])
  have h2 : oneAbsent ∈ famD inquiry noId := (mem_inquiry_noId _).2 (by simp [oneAbsent, mk])
  have h3 : twoAbsent ∈ famD inquiry noId := (mem_inquiry_noId _).2 (by simp [twoAbsent, mk])
  exact ⟨⟨_, h1, _, h2, by decide⟩, ⟨_, h1, _, h2, by decide⟩, ⟨_, h2, _, h3, by decide⟩⟩

/-- **What remains attributable.**  After withdrawal, the observer still determines β's absence and
the plan still determines that α's subject is called for. -/
theorem observer_survives :
    Field.Determined (famD inquiry noId) presentβ false ∧
    Field.Determined (famD inquiry noId) calledα true := by
  have hne : (famD inquiry noId).Nonempty :=
    ⟨twoApart, (mem_inquiry_noId _).2 (by simp [twoApart, mk])⟩
  exact ⟨⟨hne, fun c hc => by simpa [presentβ] using ((mem_inquiry_noId c).1 hc).2⟩,
    ⟨hne, fun c hc => by simpa [calledα] using ((mem_inquiry_noId c).1 hc).1⟩⟩

/-- **Corrected to distinctness.**  α's presence reopens, β's absence stays determined, and the
identity question is determined *no*. -/
theorem correction_to_distinct :
    Field.Underdetermined (famD corrected Set.univ) presentα ∧
    Field.Determined (famD corrected Set.univ) presentβ false ∧
    Field.Determined (famD corrected Set.univ) sameαβ false := by
  have hm : ∀ c : C, c ∈ famD corrected Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 1) = false ∧ c.σ 0 ≠ c.σ 1 := by
    intro c; simp [mem_famD, corrected, satD]
  have h1 : twoApart ∈ famD corrected Set.univ := (hm _).2 (by simp [twoApart, mk])
  have h3 : twoAbsent ∈ famD corrected Set.univ := (hm _).2 (by simp [twoAbsent, mk])
  refine ⟨⟨_, h1, _, h3, by decide⟩, ⟨⟨_, h1⟩, fun c hc => ?_⟩, ⟨⟨_, h1⟩, fun c hc => ?_⟩⟩
  · simpa [presentβ] using ((hm c).1 hc).2.1
  · simpa [sameαβ] using ((hm c).1 hc).2.2

/-! ### Merging loses the revision -/

/-- Merge β into α. -/
def βtoα (h : Nat) : Nat := if h = 1 then 0 else h

theorem merged_records_agree : mergeQ βtoα inquiry = mergeQ βtoα inquiry' := by
  simp [mergeQ, inquiry, inquiry', Claim.rename, βtoα]

theorem accepted_families_agree : famD inquiry Set.univ = famD inquiry' Set.univ := by
  ext c; simp only [mem_famD, inquiry, inquiry', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, satD, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨a, b, e⟩; exact ⟨a, e ▸ b, e⟩
  · rintro ⟨a, b, e⟩; exact ⟨a, e ▸ b, e⟩

theorem withdrawals_differ : famD inquiry noId ≠ famD inquiry' noId := by
  intro h
  have : twoApart ∈ famD inquiry' noId := h ▸ (mem_inquiry_noId _).2 (by simp [twoApart, mk])
  simp [mem_inquiry'_noId, twoApart, mk] at this

/-- **No split after merge.**  No function of the merged record computes the family after the
identification is withdrawn. -/
theorem no_split_after_merge :
    ¬ ∃ W : List E → Set C, ∀ Q, W (mergeQ βtoα Q) = famD Q noId := by
  rintro ⟨W, hW⟩
  exact withdrawals_differ ((hW inquiry).symm.trans (merged_records_agree ▸ hW inquiry'))

/-- Nor does any function of the accepted family (Book I's `no_withdraw_on_families`, here for an
identification). -/
theorem no_withdraw_on_identified_families :
    ¬ ∃ W : Set C → Set C, ∀ Q, W (famD Q Set.univ) = famD Q noId := by
  rintro ⟨W, hW⟩
  exact withdrawals_differ ((hW inquiry).symm.trans (accepted_families_agree ▸ hW inquiry'))

/-- On the accepted inquiry, merging preserves every present field of a question about α alone. -/
theorem merge_keeps_present (q : C → Bool) (hq : ∀ c, q (precomp βtoα c) = q c) :
    Field (famD inquiry Set.univ) q = Field (famD (mergeQ βtoα inquiry) Set.univ) q := by
  refine merge_conservative βtoα inquiry Set.univ (fun c hc h => ?_) q hq
  obtain ⟨-, -, e⟩ := (mem_inquiry_univ c).1 hc
  unfold βtoα; split <;> simp_all

theorem presentα_merge_invariant (c : C) : presentα (precomp βtoα c) = presentα c := by
  simp [presentα, precomp, βtoα]

/-- **The merged record misattributes support.**  In the original inquiry the observer alone does
not exclude "α present"; the observer with the identifying source does, and the identification is
essential.  In the merged record the observer alone excludes it, and the identification is no
longer essential.  (Book I's `Support.Excludes` and `Support.Essential`.) -/
theorem merge_misattributes :
    ¬ Support.Excludes Set.univ (premD inquiry) presentα {true} {1} ∧
    Support.Excludes Set.univ (premD inquiry) presentα {true} {1, 2} ∧
    Support.Essential Set.univ (premD inquiry) presentα {true} Set.univ 2 ∧
    Support.Excludes Set.univ (premD (mergeQ βtoα inquiry)) presentα {true} {1} ∧
    ¬ Support.Essential Set.univ (premD (mergeQ βtoα inquiry)) presentα {true} Set.univ 2 := by
  have fam_eq : ∀ (Q : List E) (T : Set Nat), Support.fam Set.univ (premD Q) T = famD Q T :=
    fun _ _ => rfl
  have ex1 : Support.Excludes Set.univ (premD (mergeQ βtoα inquiry)) presentα {true} {1} := by
    intro c hc
    rw [fam_eq, mem_famD] at hc
    have := hc ⟨1, .attr 0 .present false⟩ (by simp [mergeQ, inquiry, Claim.rename, βtoα]) rfl
    simp [satD] at this; simp [presentα, this]
  refine ⟨fun h => ?_, fun c hc => ?_, ⟨trivial, fun c hc => ?_, fun h => ?_⟩, ex1,
    fun ⟨_, _, h⟩ => h (ex1.mono (by intro x hx; simp at hx; simp [hx]))⟩
  · have : twoApart ∈ Support.fam Set.univ (premD inquiry) {1} := by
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
  · have : twoApart ∈ Support.fam Set.univ (premD inquiry) (Set.univ \ {2}) := by
      rw [fam_eq]; exact (mem_inquiry_noId _).2 (by simp [twoApart, mk])
    exact h _ this (by simp [presentα, twoApart, mk])

/-! ### Identity without existence, and profiles without identity -/

/-- Only the identification is accepted: identity is determined while existence stays open, and
the subjects' presence agrees in every case. -/
theorem identity_without_existence :
    let Q : List E := [⟨2, .same 0 1⟩]
    Field.Determined (famD Q Set.univ) sameαβ true ∧
    Field.Underdetermined (famD Q Set.univ) presentα ∧
    ∀ c ∈ famD Q Set.univ, presentα c = presentβ c := by
  intro Q
  have hm : ∀ c : C, c ∈ famD Q Set.univ ↔ c.σ 0 = c.σ 1 := by intro c; simp [Q, mem_famD, satD]
  have h1 : mk 0 0 (fun _ => true) (fun _ => true) ∈ famD Q Set.univ := (hm _).2 (by simp [mk])
  have h2 : oneAbsent ∈ famD Q Set.univ := (hm _).2 (by simp [oneAbsent, mk])
  refine ⟨⟨⟨_, h2⟩, fun c hc => by simp [sameαβ, (hm c).1 hc]⟩,
    ⟨_, h1, _, h2, by decide⟩, fun c hc => by simp [presentα, presentβ, (hm c).1 hc]⟩

/-- **Equal profiles do not identify.**  Two admitted cases give α and β the same value of every
degree of freedom and differ only in whether α and β concern one subject. -/
theorem profile_not_identity :
    let Q : List E := [⟨1, .attr 0 .present true⟩, ⟨1, .attr 1 .present true⟩]
    let c₁ := mk 0 1 (fun _ => true) (fun _ => true)
    let c₂ := mk 0 0 (fun _ => true) (fun _ => true)
    c₁ ∈ famD Q Set.univ ∧ c₂ ∈ famD Q Set.univ ∧
    (view c₁).val = (view c₂).val ∧ (∀ k, (view c₁).val k 0 = (view c₁).val k 1) ∧
    sameαβ c₁ = false ∧ sameαβ c₂ = true := by
  intro Q c₁ c₂
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · simp [Q, c₁, mem_famD, satD, mk]
  · simp [Q, c₂, mem_famD, satD, mk]
  · funext k h; cases k <;> simp [c₁, c₂, view, mk]
  · intro k; cases k <;> simp [c₁, view, mk]

end CascadeResearch.Identity
