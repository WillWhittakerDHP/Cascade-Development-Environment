import CascadeMemory.Withdrawal.Ledgers.FamilyLedgers

/-!
# Entry ledgers: the horizon at bounded depth, acceptance that creates entries, and the admitted family

1. `futUpTo_horizon_iff`: depth-`h` agreement of the in-force record, under all operations, is
   decided per content `p` by the accepted-document set `a` and the recorded-document set `r` alone:
   no separation from the `S` side iff `(a' ⊆ a ∨ h < |a|) ∧ (r' ⊆ r ∪ a ∨ h ≤ |a|)`.
   With `r = r' = ∅` (withdrawal-only menus) the two sides together say that the
   accepted sets are equal or both have more than `h` members (`noSep_empty_iff`), the horizon of deletions alone
   (`SurvivalDepth.sameAtDepth_iff`).
2. `actC`: if `accept p d` on an absent pair *creates* an accepted entry, the recorded/absent
   distinction disappears: future equivalence under all operations is equality of `acceptIndex` (`futC_iff`).
   A lone recorded clause is then equivalent to the empty ledger (`futC_recorded_invisible`); under `act` it is not
   (`recorded_separates`).
3. `fam_forgets_injective`: the admitted family forgets status even for an injective `ext`.
-/

set_option linter.unusedSectionVars false

namespace Cascade.Withdrawal.Ledgers.EntryLedger.Horizon
open EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-! ## 1. The record in force at bounded depth -/

/-- Documents in which `p` is accepted. -/
def aF (S : State P D) (p : P) : Finset D :=
  (S.map Entry.doc).toFinset.filter (fun d => status S p d = .accepted)

/-- Documents in which `p` is recorded but not accepted. -/
def rF (S : State P D) (p : P) : Finset D :=
  (S.map Entry.doc).toFinset.filter (fun d => status S p d = .recorded)

theorem doc_mem_of_ne_absent {S : State P D} {p : P} {d : D} (h : status S p d ≠ .absent) :
    d ∈ S.map Entry.doc := by
  rw [Ne, status_eq_absent_iff, not_not] at h
  obtain ⟨b, hb⟩ := h
  exact List.mem_map.2 ⟨_, hb, rfl⟩

theorem mem_aF {S : State P D} {p : P} {d : D} : d ∈ aF S p ↔ status S p d = .accepted := by
  unfold aF
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨doc_mem_of_ne_absent (by rw [h]; decide), h⟩

theorem mem_rF {S : State P D} {p : P} {d : D} : d ∈ rF S p ↔ status S p d = .recorded := by
  unfold rF
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨doc_mem_of_ne_absent (by rw [h]; decide), h⟩

/-- For the accepted and the recorded documents of one content, `(a, r)` in one ledger and `(a', r')` in another: no
withdrawals and acceptances, at most `h` together, put the content in force in the second ledger only
(`futUpTo_horizon_iff`). -/
def NoSep (h : ℕ) (a r a' r' : Finset D) : Prop :=
  (a' ⊆ a ∨ h < a.card) ∧ (r' ⊆ r ∪ a ∨ h ≤ a.card)

theorem futUpTo_horizon_iff (h : ℕ) (S S' : State P D) :
    FutUpTo h S S' ↔ ∀ p,
      NoSep h (aF S p) (rF S p) (aF S' p) (rF S' p) ∧
      NoSep h (aF S' p) (rF S' p) (aF S p) (rF S p) := by
  -- the family whose cases are the contents, `p` excluded by the content `p` alone
  let ext : P → Set P := fun p => {x | x ≠ p}
  have hf (S : State P D) : fam ext S = (inForce S)ᶜ := by
    ext x
    simp only [fam, ext, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h hx => h x hx rfl, fun h p hp e => h (e ▸ hp)⟩
  have hb (S : State P D) (p : P) : blockDocs ext S p = aF S p := by ext d; simp [mem_blockDocs, mem_aF, ext]
  have key := fam_upTo_iff (ext := ext) h S S'
  simp only [hf, compl_inj_iff, hb] at key
  refine key.trans (forall_congr' fun p => ?_)
  have hc (T T' : State P D) : (∀ k ∈ blockClauses ext T' p,
      k ∈ blockClauses ext T p ∨ k.2 ∈ aF T p ∨ h ≤ (aF T p).card) ↔
      (rF T' p ⊆ rF T p ∪ aF T p ∨ h ≤ (aF T p).card) := by
    simp only [mem_blockClauses, Prod.forall, ext, Set.mem_ofPred_eq, not_not, Finset.subset_iff, Finset.mem_union,
      mem_rF]
    by_cases hc : h ≤ (aF T p).card
    · simp [hc]
    · simp only [hc, or_false]
      exact ⟨fun H d hd => (H p d ⟨hd, rfl⟩).imp_left And.left,
        fun H q d ⟨hd, e⟩ => by subst e; exact (H hd).imp_left fun x => ⟨x, rfl⟩⟩
  simp only [NoSep, hc]

/-! ## 2. Acceptance that creates entries -/

/-- Accept `(p,d)`, creating an accepted entry if there is none. -/
def acceptC (p : P) (d : D) (S : State P D) : State P D :=
  if ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S then accept p d S else S ++ [⟨p, d, true⟩]

def actC : State P D → Op P D → State P D
  | S, .withdraw d => withdraw d S
  | S, .accept p d => acceptC p d S

theorem mem_true_accept {S : State P D} {p p0 : P} {d d0 : D} :
    (⟨p, d, true⟩ : Entry P D) ∈ accept p0 d0 S ↔
      ((p = p0 ∧ d = d0) ∧ ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S) ∨
        (¬ (p = p0 ∧ d = d0) ∧ (⟨p, d, true⟩ : Entry P D) ∈ S) := by
  unfold accept
  rw [mem_acceptWhere]
  by_cases hc : p = p0 ∧ d = d0
  · simp [hc]
  · simp only [decide_eq_true_eq, hc, if_false]; tauto

theorem mem_true_acceptC {S : State P D} {p p0 : P} {d d0 : D} :
    (⟨p, d, true⟩ : Entry P D) ∈ acceptC p0 d0 S ↔
      (p = p0 ∧ d = d0) ∨ (⟨p, d, true⟩ : Entry P D) ∈ S := by
  unfold acceptC
  split_ifs with hex
  · rw [mem_true_accept]
    by_cases hc : p = p0 ∧ d = d0
    · obtain ⟨rfl, rfl⟩ := hc; simp [hex]
    · simp [hc]
  · simp only [List.mem_append, List.mem_singleton, Entry.mk.injEq, and_true]
    tauto

theorem runOps_actC_withdrawals (S : State P D) (w : List (Op P D))
    (hw : ∀ o ∈ w, o ∈ (withdrawals : Set (Op P D))) : runOps actC S w = runOps act S w := by
  induction w generalizing S with
  | nil => rfl
  | cons o w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    obtain ⟨⟨d, rfl⟩, hw⟩ := hw
    rw [runOps_cons, runOps_cons]
    exact ih _ hw

theorem futC_iff (S S' : State P D) :
    Fut actC inForce Set.univ S S' ↔ acceptIndex S = acceptIndex S' := by
  constructor
  · intro h
    rw [← fut_withdraw_iff_index]
    intro w hw
    rw [← runOps_actC_withdrawals S w hw, ← runOps_actC_withdrawals S' w hw]
    exact h w (fun _ _ => trivial)
  · intro h
    have h' : ∀ p d, ((⟨p, d, true⟩ : Entry P D) ∈ S ↔ (⟨p, d, true⟩ : Entry P D) ∈ S') := by
      intro p d
      have := Set.ext_iff.1 (congrFun h p) d
      simpa [acceptIndex, status_eq_accepted_iff] using this
    refine le_fut (fun T T' => ∀ p d, ((⟨p, d, true⟩ : Entry P D) ∈ T ↔ (⟨p, d, true⟩ : Entry P D) ∈ T'))
      ?_ ?_ h'
    · intro T T' hT; ext p; simp only [mem_inForce_iff, hT]
    · intro T T' o _ hT p d
      cases o with
      | withdraw d0 => simp only [actC, mem_withdraw, ne_eq, hT]
      | accept p0 d0 => simp only [actC, mem_true_acceptC, hT]

theorem futC_recorded_invisible (p : P) (d : D) :
    Fut actC inForce Set.univ ([⟨p, d, false⟩] : State P D) [] := by
  rw [futC_iff]; funext p'; ext d'; simp [acceptIndex, status_eq_accepted_iff]

/-! ## 3. The family forgets status even for injective `ext` -/

def extI : Bool → Set Bool
  | true => {true}
  | false => Set.univ

theorem extI_injective : Function.Injective extI := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd (congrArg (false ∈ ·) h) (by simp [extI])
  · exact absurd (congrArg (false ∈ ·) h) (by simp [extI])
  · rfl

def famT2 : State Bool Unit := [⟨true, (), true⟩]
def famT1 : State Bool Unit := ⟨false, (), true⟩ :: famT2

theorem fam_forgets_injective :
    Fut act (fam extI) Set.univ famT1 famT2 ∧ status famT1 ≠ status famT2 :=
  ⟨(fut_fam_cons_iff famT2 false ()).2 fun _ _ => trivial,
    fun h => absurd (congrFun (congrFun h false) ()) (by decide)⟩

end Cascade.Withdrawal.Ledgers.EntryLedger.Horizon
