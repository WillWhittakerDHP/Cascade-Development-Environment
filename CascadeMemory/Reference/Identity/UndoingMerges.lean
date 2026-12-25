import CascadeMemory.Reference.Identity.SameCandidate
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Which questions survive a merge, and what undoing it takes

Merging handles rewrites a record through a renaming `ρ` that fixes its own values.  With finitely many handles and
kinds, a question about handles keeps its field for every record and accepted set whose cases all encode `ρ` exactly
when no case answers it differently after being read through `ρ` (`survives_rewriting_iff`).  In `inquiry` the absence
of β is determined before the rewriting; afterwards that of α still is, and the presence of β is open, no claim being
about β (`replaced_handle_open`).

Accepting a report that `α` and `β` are one subject adds to the record instead of rewriting it.  Again with finitely
many handles and kinds, a question keeps its field under this for every record silent about `β` exactly when its
answer in any case is still its answer once `β` is redirected to the subject of `α`, for some choice of the values at
`β` of the handle-level kinds (`survives_acceptance_iff`).  If every kind is subject-level, this says that the question
is invariant under the redirection.  The record has to be silent about `β`: in `inquiry`, which mentions `β`, accepting
the identification changes the field of `presentα` (`accepted_discrepancy`, `withdrawal_reopens`).  For cases
constrained beforehand the change is computed by `field_organization`.

For redirections of referents to bearers of the same profile, `BearerAccounts.merge_invariant_iff` says which formulas
keep their value.

The records that a renaming rewrites to a given one together admit exactly the cases in which, for each accepted
rewritten entry, some claim renamed to it holds (`rewriting_remainder`).  From the rewritten `inquiry` there remain that
α or β was called and that α or β is absent (`inquiry_remainder`).

A summary of the record determines the family after every withdrawal iff it determines what each source by itself
admits (`recoverable_iff`).  The rewritten claims do not, even together with the original claims about identity with
their sources, and the accepted family (`link_not_enough`).
`Cascade.Withdrawal.Records.Correction.maximal_supports_iff` says which retained descriptions are minimal.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

open Cascade.Answer

variable {S H K A : Type} {sub : K → Bool}

theorem finite_claim [Finite H] [Finite K] : Finite (Claim H K) :=
  Finite.of_injective
    (fun | .attr h k b => Sum.inl (h, k, b) | .same h h' => .inr (.inl (h, h')) | .apart h h' => .inr (.inr (h, h')) :
      Claim H K → (H × K × Bool) ⊕ (H × H) ⊕ (H × H)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp)

theorem survives_rewriting_iff [Finite H] [Finite K] [Nonempty S] {ρ : H → H} (hρ : ∀ h, ρ (ρ h) = ρ h)
    (q : Flags H K → A) :
    (∀ (Q : List (Entry S H K)) (acc : Set S), (∀ c ∈ famD sub Q acc, Encodes sub ρ c) →
      Field (famD sub Q acc) (q ∘ view sub) = Field (famD sub (mergeQ ρ Q) acc) (q ∘ view sub)) ↔
      ∀ c : Case H K, q (view sub (precomp ρ c)) = q (view sub c) := by
  refine ⟨fun hq c => ?_, fun hq Q acc hid => merge_conservative ρ Q acc hid _ hq⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  have := finite_claim (H := H) (K := K)
  -- the record of everything true when `c` is read through the renaming
  let Q : List (Entry S H K) := (Set.toFinite {κ | satD sub (precomp ρ c) κ}).toFinset.toList.map (⟨s, ·⟩)
  have hQ : ∀ d, d ∈ famD sub Q {s} ↔ ∀ κ, satD sub (precomp ρ c) κ → satD sub d κ := by simp [mem_famD, Q]
  have hv := fun d hd => view_eq_of_claims ((hQ d).1 hd)
  have key := hq Q {s} fun d hd h => ⟨(hQ d).1 hd (.same (ρ h) h) (congrArg c.σ (hρ h)), fun k hk => ?_⟩
  · have hc : q (view sub c) ∈ Field (famD sub (mergeQ ρ Q) {s}) (q ∘ view sub) :=
      ⟨c, by rw [merged_family_preimage]; exact (hQ _).2 fun _ => id, rfl⟩
    obtain ⟨d, hd, e⟩ := key ▸ hc
    exact (congrArg q (hv d hd)).symm.trans e
  · have := fun x => congrFun₂ (congrArg Flags.val (hv d hd)) k x
    simp only [view, Case.at, hk, precomp, Bool.false_eq_true, if_false] at this
    rw [this, this, hρ]

theorem survives_acceptance_iff [Finite H] [Finite K] [Nonempty S] [DecidableEq H] {α β : H} (hαβ : α ≠ β)
    (q : Flags H K → A) :
    (∀ (Q : List (Entry S H K)) (acc : Set S) (s : S), (∀ e ∈ Q, ¬ e.claim.mentions β) →
      Field (famD sub (Q ++ [⟨s, .same α β⟩]) acc) (q ∘ view sub) = Field (famD sub Q acc) (q ∘ view sub)) ↔
      ∀ c : Case H K, ∃ w : K → Bool,
        q (view sub ⟨Function.update c.σ β (c.σ α), c.v, fun k => Function.update (c.u k) β (w k)⟩) =
          q (view sub c) := by
  refine ⟨fun hq c => ?_, fun hq Q acc s hQ => acceptance_conservative hαβ Q acc s hQ _ hq⟩
  · obtain ⟨s⟩ := ‹Nonempty S›
    have := finite_claim (H := H) (K := K)
    -- the record of everything true of `c` that is not about `β`
    let Q : List (Entry S H K) := (Set.toFinite {κ | satD sub c κ ∧ ¬ κ.mentions β}).toFinset.toList.map (⟨s, ·⟩)
    have hQ : ∀ d, d ∈ famD sub Q {s} ↔ ∀ κ, satD sub c κ → ¬ κ.mentions β → satD sub d κ := by
      simp only [mem_famD, Q, List.forall_mem_map]
      simp
    obtain ⟨d, hd, e⟩ : q (view sub c) ∈ Field (famD sub (Q ++ [⟨s, .same α β⟩]) {s}) (q ∘ view sub) := by
      rw [hq Q {s} s (by simp only [Q, List.forall_mem_map]; simp)]
      exact ⟨c, (hQ c).2 fun _ h _ => h, rfl⟩
    rw [mem_famD] at hd
    have hs : d.σ α = d.σ β := hd ⟨s, .same α β⟩ (by simp) rfl
    have hd' := (hQ d).1 (mem_famD.2 fun e he h => hd e (by simp [he]) h)
    refine ⟨fun k => d.u k β, (congrArg q (view_eq_of_claims fun κ hκ => ?_)).symm.trans e⟩
    by_cases hm : κ.mentions β
    swap
    · exact hd' κ ((satD_off _ _ _ hm).1 hκ) hm
    -- a claim about `β` is read at `α`, except for the value of a handle-level kind
    have r : ∀ h, ∃ g, g ≠ β ∧ Function.update c.σ β (c.σ α) h = c.σ g ∧ d.σ h = d.σ g := fun h => by
      by_cases hh : h = β
      · exact ⟨α, hαβ, by simp [hh], by rw [hh, hs]⟩
      · exact ⟨h, hh, by simp [hh], rfl⟩
    rcases κ with ⟨h, k, b⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain rfl : h = β := hm
      cases hk : sub k
      · simpa [satD, Case.at, hk] using hκ
      · have := hd' (.attr α k b) (by simpa [satD, Case.at, hk] using hκ) hαβ
        simpa [satD, Case.at, hk, hs] using this
    all_goals
      obtain ⟨g, hg, e1, e2⟩ := r h
      obtain ⟨g', hg', e1', e2'⟩ := r h'
      simp only [satD, e1, e1', e2, e2'] at hκ ⊢
    · exact hd' (.same g g') hκ (by simp [Claim.mentions, hg, hg'])
    · exact hd' (.apart g g') hκ (by simp [Claim.mentions, hg, hg'])

theorem replaced_handle_open :
    Field (famD deRe inquiry Set.univ) presentβ = {false} ∧
      Field (famD deRe (mergeQ βtoα inquiry) Set.univ) presentβ = Set.univ ∧
      Field (famD deRe (mergeQ βtoα inquiry) Set.univ) presentα = {false} := by
  have hm : ∀ c, c ∈ famD deRe (mergeQ βtoα inquiry) Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 0) = false := by
    simp [mem_famD, mergeQ, inquiry, satD, Claim.rename, βtoα]
  refine ⟨(Field.determined_iff).1 ⟨accepted_discrepancy.1.1, fun c hc => ((mem_inquiry_univ c).1 hc).2.1⟩,
    Set.eq_univ_of_forall fun b => ⟨mk 0 1 (fun n => n == 1 && b) (fun _ => true), (hm _).2 (by simp [mk]), ?_⟩, ?_⟩
  · simp [presentβ, mk]
  · rw [← merge_keeps_present _ presentα_merge_invariant]
    exact (Field.determined_iff).1 accepted_discrepancy.1

theorem rewriting_remainder (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S) :
    ⋃ Q' ∈ {Q' : List (Entry S H K) | mergeQ ρ Q' = mergeQ ρ Q}, famD sub Q' acc =
      {c | ∀ e ∈ mergeQ ρ Q, e.src ∈ acc → ∃ κ : Claim H K, κ.rename ρ = e.claim ∧ satD sub c κ} := by
  ext c
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨Q', hQ', hc⟩ e he hs
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hQ' ▸ he)
    exact ⟨e'.claim, rfl, mem_famD.1 hc e' he' hs⟩
  · intro h
    have : ∀ e : Entry S H K, ∃ κ : Claim H K,
        e ∈ Q → κ.rename ρ = e.claim.rename ρ ∧ (e.src ∈ acc → satD sub c κ) := by
      intro e
      by_cases he : e ∈ Q ∧ e.src ∈ acc
      · obtain ⟨κ, h1, h2⟩ := h ⟨e.src, e.claim.rename ρ⟩ (List.mem_map.2 ⟨e, he.1, rfl⟩) he.2
        exact ⟨κ, fun _ => ⟨h1, fun _ => h2⟩⟩
      · exact ⟨e.claim, fun hQ => ⟨rfl, fun hs => absurd ⟨hQ, hs⟩ he⟩⟩
    choose f hf using this
    refine ⟨Q.map fun e => ⟨e.src, f e⟩, ?_, mem_famD.2 fun e he hs => ?_⟩
    · simp only [mergeQ, List.map_map]
      exact List.map_congr_left fun e he => by simp [(hf e he).1]
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (hf e' he').2 hs

theorem inquiry_remainder (c : C) :
    c ∈ ⋃ Q ∈ {Q : List E | mergeQ βtoα Q = mergeQ βtoα inquiry}, famD deRe Q Set.univ ↔
      (c.v .called (c.σ 0) = true ∨ c.v .called (c.σ 1) = true) ∧
        (c.v .present (c.σ 0) = false ∨ c.v .present (c.σ 1) = false) := by
  have h0 : ∀ h, βtoα h = 0 ↔ h = 0 ∨ h = 1 := fun h => by unfold βtoα; split <;> omega
  have key : ∀ k b, (∃ κ : Claim Nat _, κ.rename βtoα = .attr 0 k b ∧ satD deRe c κ) ↔
      c.v k (c.σ 0) = b ∨ c.v k (c.σ 1) = b := by
    intro k b
    constructor
    · rintro ⟨κ, h, hs⟩
      cases κ <;> simp only [Claim.rename, Claim.attr.injEq, reduceCtorEq] at h
      obtain ⟨h, rfl, rfl⟩ := h
      rcases (h0 _).1 h with rfl | rfl
      exacts [.inl hs, .inr hs]
    · rintro (h | h)
      exacts [⟨.attr 0 k b, rfl, h⟩, ⟨.attr 1 k b, rfl, h⟩]
  rw [rewriting_remainder]
  have hm : mergeQ βtoα inquiry = [⟨0, .attr 0 .called true⟩, ⟨1, .attr 0 .present false⟩, ⟨2, .same 0 0⟩] := rfl
  simp only [hm, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_univ, forall_const, key, and_congr_right_iff]
  exact fun _ => and_iff_left ⟨.same 0 0, rfl, rfl⟩

theorem recoverable_iff {Q R S M : Type*} (content : Q → S → Set M) (D : Q → R) :
    (∃ W : R → Set S → Set M, ∀ x acc, W (D x) acc = ⋂ s ∈ acc, content x s) ↔
      ∀ x y, D x = D y → content x = content y := by
  constructor
  · rintro ⟨W, hW⟩ x y h
    funext s
    simpa [h, hW y] using (hW x {s}).symm
  · intro h
    refine ⟨fun r acc => ⋂ s ∈ acc, Function.extend D content (fun _ _ => ∅) r s, fun x acc => ?_⟩
    dsimp only
    rw [Function.FactorsThrough.extend_apply (fun x y e => h x y e)]

theorem link_not_enough :
    ¬ ∃ W : List E → List E → Set C → Set C, ∀ Q : List E,
      W (mergeQ βtoα Q) (Q.filter fun e => e.claim matches .same _ _ | .apart _ _) (famD deRe Q Set.univ) =
        famD deRe Q noId := by
  rintro ⟨W, hW⟩
  have h := hW inquiry
  rw [merged_records_agree, accepted_families_agree] at h
  exact withdrawals_differ (h.symm.trans (hW inquiry'))

end Cascade.Reference.Identity
