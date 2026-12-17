import Research.EntryLedgerDepth

/-!
# Entry ledgers: the bounded-depth horizon in least-record form, and two modelling probes

Commission B015 (critic-1), reviewing card rc59knam.

1. `futUpTo_horizon_iff`: depth-`h` agreement of the in-force record, under all operations, is
   decided per content `p` by the accepted-document set `a` and the recorded-document set `r` alone:
   no separation from the `S` side iff `(a' ⊆ a ∨ h < |a|) ∧ (r' ⊆ r ∪ a ∨ h ≤ |a|)`.
   With `r = r' = ∅` (withdrawal-only menus) this is the deletion-horizon shape of n8eh86zs §3.
2. `actC`: if `accept p d` on an absent pair *creates* an accepted entry, the recorded/absent
   distinction disappears: future equivalence under all operations is equality of `acceptIndex`.
3. `fam_forgets_injective`: the admitted family forgets status even for an injective `ext`.
-/

set_option linter.unusedSectionVars false

namespace EntryLedger.Critic
open EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-! ## 1. Horizon form of `futUpTo_iff` -/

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

/-- Abstract reachability from accepted set `a` and recorded set `r`. -/
def R (a r W A : Finset D) : Prop := ∃ d, d ∉ W ∧ (d ∈ a ∨ (d ∈ r ∧ d ∈ A))

/-- No test of size `≤ h` is passed by `(a', r')` and failed by `(a, r)`. -/
def NoSep (h : ℕ) (a r a' r' : Finset D) : Prop :=
  (a' ⊆ a ∨ h < a.card) ∧ (r' ⊆ r ∪ a ∨ h ≤ a.card)

theorem one_side_iff (h : ℕ) (a r a' r' : Finset D) :
    (∀ W A : Finset D, W.card + A.card ≤ h → R a' r' W A → R a r W A) ↔ NoSep h a r a' r' := by
  constructor
  · intro H
    constructor
    · by_contra hc
      rw [not_or, Finset.not_subset, not_lt] at hc
      obtain ⟨⟨d, hda', hda⟩, hcard⟩ := hc
      obtain ⟨d', hd'W, hd'⟩ := H a ∅ (by simpa using hcard) ⟨d, hda, Or.inl hda'⟩
      rcases hd' with h1 | ⟨-, h2⟩
      · exact hd'W h1
      · simp at h2
    · by_contra hc
      rw [not_or, Finset.not_subset, not_le] at hc
      obtain ⟨⟨d, hdr', hdra⟩, hcard⟩ := hc
      rw [Finset.mem_union, not_or] at hdra
      obtain ⟨d', hd'W, hd'⟩ := H a {d} (by simp; omega)
        ⟨d, hdra.2, Or.inr ⟨hdr', Finset.mem_singleton_self d⟩⟩
      rcases hd' with h1 | ⟨h2, h3⟩
      · exact hd'W h1
      · rw [Finset.mem_singleton] at h3; subst h3; exact hdra.1 h2
  · rintro ⟨h1, h2⟩ W A hc ⟨d, hdW, hd⟩
    by_contra hR
    have hR' : ∀ x, x ∉ W → x ∉ a ∧ (x ∈ r → x ∉ A) := by
      intro x hx
      refine ⟨fun hxa => hR ⟨x, hx, Or.inl hxa⟩, fun hxr hxA => hR ⟨x, hx, Or.inr ⟨hxr, hxA⟩⟩⟩
    have haW : a ⊆ W := by
      intro x hxa; by_contra hxW; exact (hR' x hxW).1 hxa
    have hcard := Finset.card_le_card haW
    rcases hd with hda' | ⟨hdr', hdA⟩
    · rcases h1 with h1 | h1
      · exact hdW (haW (h1 hda'))
      · omega
    · rcases h2 with h2 | h2
      · rcases Finset.mem_union.1 (h2 hdr') with h3 | h3
        · exact (hR' d hdW).2 h3 hdA
        · exact hdW (haW h3)
      · have : 0 < A.card := Finset.card_pos.2 ⟨d, hdA⟩
        omega

theorem reach_iff_R (S : State P D) (p : P) (W A : Finset D) :
    reach S p (W : Set D) (A : Set D) ↔ R (aF S p) (rF S p) W A := by
  unfold reach R
  simp only [Finset.mem_coe, mem_aF, mem_rF]

/-- **Horizon form.** Depth-`h` agreement under all operations is decided, content by content,
by the accepted and recorded document sets, in the shape of the deletion horizon. -/
theorem futUpTo_horizon_iff (h : ℕ) (S S' : State P D) :
    FutUpTo h S S' ↔ ∀ p,
      NoSep h (aF S p) (rF S p) (aF S' p) (rF S' p) ∧
      NoSep h (aF S' p) (rF S' p) (aF S p) (rF S p) := by
  rw [futUpTo_iff]
  simp only [reach_iff_R]
  constructor
  · intro H p
    exact ⟨(one_side_iff h _ _ _ _).1 (fun W A hc => (H p W A hc).2),
      (one_side_iff h _ _ _ _).1 (fun W A hc => (H p W A hc).1)⟩
  · intro H p W A hc
    exact ⟨(one_side_iff h _ _ _ _).2 (H p).2 W A hc, (one_side_iff h _ _ _ _).2 (H p).1 W A hc⟩

/-! ## 2. If acceptance could create entries, `recorded` would be invisible -/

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

/-- **Probe.** With creating acceptance, future equivalence under all operations is equality of
the accept index: the recorded/absent distinction of `fut_iff` is due to acceptance being of
recorded entries only. -/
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

/-- ... whereas under `act` a lone recorded clause is visible (`recorded_separates`). -/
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

def famT1 : State Bool Unit := [⟨true, (), true⟩, ⟨false, (), true⟩]
def famT2 : State Bool Unit := [⟨true, (), true⟩]

theorem fam_famT1 : fam extI famT1 = {true} := by
  ext x
  simp only [fam, Set.mem_iInter, mem_inForce_iff, famT1]
  constructor
  · intro hx; simpa [extI] using hx true ⟨(), by simp⟩
  · intro hx p _; cases p <;> simp_all [extI]

theorem fam_famT2 : fam extI famT2 = {true} := by
  ext x
  simp only [fam, Set.mem_iInter, mem_inForce_iff, famT2]
  constructor
  · intro hx; simpa [extI] using hx true ⟨(), by simp⟩
  · intro hx p ⟨d, hd⟩
    cases p
    · simp at hd
    · simpa [extI] using hx

theorem fam_forgets_injective :
    Fut act (fam extI) Set.univ famT1 famT2 ∧ status famT1 ≠ status famT2 := by
  constructor
  · refine le_fut (fun T T' => (T = famT1 ∧ T' = famT2) ∨ (T = [] ∧ T' = [])) ?_ ?_
      (Or.inl ⟨rfl, rfl⟩)
    · rintro T T' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [fam_famT1, fam_famT2]
      · rfl
    · rintro T T' o - (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · cases o with
        | withdraw d => right; cases d; exact ⟨by decide, by decide⟩
        | accept b d => left; cases b <;> cases d <;> exact ⟨by decide, by decide⟩
      · right
        cases o <;> exact ⟨rfl, rfl⟩
  · intro h
    have := congrFun (congrFun h false) ()
    revert this; decide

/-! ## 4. Pooled acceptance needs exactly the same record as split acceptance -/

theorem pool_withdraws_eq (S : State P D) (L : List D) :
    runOps actPool S (L.map PoolOp.withdraw) = runOps act S (L.map Op.withdraw) := by
  induction L generalizing S with
  | nil => rfl
  | cons d L ih =>
    rw [List.map_cons, List.map_cons, runOps_cons, runOps_cons]
    exact ih _

theorem inForce_acceptDoc_of_onlyDoc {T S : State P D} {d : D}
    (hT : ∀ e, e ∈ T ↔ e ∈ S ∧ e.doc = d) (p : P) :
    p ∈ inForce (actPool T (.acceptDoc d)) ↔ ∃ b, (⟨p, d, b⟩ : Entry P D) ∈ S := by
  rw [mem_inForce_iff_status]
  simp only [status_actPool, stepPool]
  constructor
  · rintro ⟨d', h⟩
    split_ifs at h with h1 h2
    · subst h1
      obtain ⟨b, hb⟩ := not_not.1 (status_eq_absent_iff.not.1 h2)
      exact ⟨b, ((hT _).1 hb).1⟩
    · have h3 := status_eq_accepted_iff.1 h
      obtain ⟨-, h5⟩ := (hT _).1 h3
      exact absurd h5 h1
  · rintro ⟨b, hb⟩
    refine ⟨d, ?_⟩
    have : status T p d ≠ .absent := by
      rw [Ne, status_eq_absent_iff, not_not]; exact ⟨b, (hT _).2 ⟨hb, rfl⟩⟩
    simp [this]

/-- **Pooled acceptance forgets nothing more.** Under per-document acceptance and withdrawal,
future equivalence of the in-force record is again equality of status: pooling changes which
states are reachable (`pooled_ties`), not which distinctions must be kept. -/
theorem fut_pool_iff (S S' : State P D) :
    Fut actPool inForce Set.univ S S' ↔ status S = status S' := by
  constructor
  · intro h
    funext p d
    have hS := fun e => (mem_probe (S := S) (S' := S') (d := d) e).1
    have hS' := fun e => (mem_probe (S := S) (S' := S') (d := d) e).2
    have h1 := Set.ext_iff.1 (h ((others S S' d).map PoolOp.withdraw) (fun _ _ => trivial)) p
    rw [pool_withdraws_eq, pool_withdraws_eq, inForce_of_onlyDoc hS, inForce_of_onlyDoc hS'] at h1
    have h2 := Set.ext_iff.1 (h ((others S S' d).map PoolOp.withdraw ++ [PoolOp.acceptDoc d])
      (fun _ _ => trivial)) p
    simp only [runOps_append, runOps_cons, runOps_nil] at h2
    rw [pool_withdraws_eq, pool_withdraws_eq, inForce_acceptDoc_of_onlyDoc hS,
      inForce_acceptDoc_of_onlyDoc hS'] at h2
    exact status_eq_iff.2 ⟨h1, h2⟩
  · intro h
    refine le_fut (fun T T' => status T = status T') ?_ ?_ h
    · intro T T' hT; ext p; rw [mem_inForce_iff_status, mem_inForce_iff_status, hT]
    · intro T T' o _ hT; funext p d; rw [status_actPool, status_actPool, hT]

#print axioms fut_pool_iff
#print axioms futUpTo_horizon_iff
#print axioms futC_iff
#print axioms fam_forgets_injective

end EntryLedger.Critic
