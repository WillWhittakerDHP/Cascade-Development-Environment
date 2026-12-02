import Cascade.Standin

/-!
# Cascade.Standin.Refine — transformation contracts and composition of stand-in operations

Three kinds of change are kept apart, with their exact family-level effect:

| change | effect on the completion family | effect on answers |
| --- | --- | --- |
| **split** on an unknown edge (`split_family`) | same possibilities, a different representation (a union of two stand-ins) | field unchanged (`split_field`) |
| **supply** (evidence: `supplyPresent`, `supplyAbsent`) | restriction (`supply*_family`) | field can only shrink; determined answers survive unless the family empties |
| **revise** (withdraw an exclusion, admit a slot as possibly present, admit a further possible edge) | widening (`widen_family`) | every completion survives; further answers may appear (`Cascade.Examples.Standin.revise_changes_answer`) |

Composition and reuse:

* supplies commute and are idempotent as families (`supplyAbsent_comm`);
* the relevance filter may be **reused** after any supply as a sound superset
  (`relevant_supplyAbsent_sub`, `relevant_supplyPresent_sub`) — a sufficient reuse condition, not
  a claim that recomputation is pointless;
* **decisiveness is not reusable**: an edge that is not decisive can become decisive after
  another supply (`Cascade.Examples.Standin.decisive_not_stable`), so the choice of the next supply must be
  recomputed;
* `present_supply_settles_iff`, `absent_supply_settles_iff` — the exact per-direction effect of
  one observation (the converse of `decisive_present` / `decisive_absent`);
* `investigate` — a question-directed refinement loop against a source of observations that asks
  only about identifiable edges; `investigate_sound` (a determined result is the true
  completion's answer); `relevant_nil_not_under` (its stopping condition).
-/

namespace Cascade.Standin.Refine
open Cascade Prep Reduce Combined Cascade.Standin

variable {n : Nat}

/-! ## Split: same possibilities, a different representation -/

/-- **Split** on an edge of unknown status. -/
theorem split_family (p : Standin n) {e : GEdge} (he : e ∈ p.known ∨ e ∈ p.possible) :
    p.Γ = (p.supplyPresent e).Γ ∪ (p.supplyAbsent e).Γ := by
  rw [supplyPresent_family p he, supplyAbsent_family]
  exact (Cascade.Family.split_merge p.Γ (fun c => e ∈ c.2)).symm

theorem split_field (p : Standin n) {e : GEdge} (he : e ∈ p.known ∨ e ∈ p.possible) {A : Type}
    (q : List (Fin n) × List GEdge → A) :
    Cascade.Answer.Field p.Γ q = Cascade.Answer.Field (p.supplyPresent e).Γ q ∪ Cascade.Answer.Field (p.supplyAbsent e).Γ q := by
  rw [split_family p he, Cascade.Answer.Field, Set.image_union]; rfl

/-- The split's union is answered exactly by `askUngated`; its family is the original. -/
theorem split_union (p : Standin n) {e : GEdge} (he : e ∈ p.known ∨ e ∈ p.possible) :
    ΓU [p.supplyPresent e, p.supplyAbsent e] = p.Γ := by
  rw [split_family p he]
  ext c
  simp only [ΓU, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl | rfl, hc⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (hc | hc)
    · exact ⟨_, Or.inl rfl, hc⟩
    · exact ⟨_, Or.inr rfl, hc⟩

/-! ## Supplies compose as restrictions -/

theorem supplyAbsent_comm (p : Standin n) (e f : GEdge) :
    ((p.supplyAbsent e).supplyAbsent f).Γ = ((p.supplyAbsent f).supplyAbsent e).Γ := by
  rw [supplyAbsent_family, supplyAbsent_family, supplyAbsent_family, supplyAbsent_family,
    Cascade.Family.restrict_comm]

theorem supplyAbsent_idem (p : Standin n) (e : GEdge) :
    ((p.supplyAbsent e).supplyAbsent e).Γ = (p.supplyAbsent e).Γ := by
  rw [supplyAbsent_family, supplyAbsent_family, Cascade.Family.restrict_idem]

/-! ## Revision: widening -/

/-- `p'` is a **widening** of `p`: every declaration of `p` that restricts completions is at
least as strong as `p'`'s. -/
structure Widens (p p' : Standin n) : Prop where
  presentLo : ∀ u ∈ p'.presentLo, u ∈ p.presentLo
  up : ∀ u ∈ p.upSlots, u ∈ p'.upSlots
  known : ∀ e ∈ p'.known, e ∈ p.known
  edges : ∀ e, e ∈ p.known ∨ e ∈ p.possible → e ∈ p'.known ∨ e ∈ p'.possible
  excluded : ∀ e ∈ p'.excluded, e ∈ p.excluded

/-- **Revision widens**: every completion of `p` remains a completion of `p'`. -/
theorem widen_family {p p' : Standin n} (h : Widens p p') : p.Γ ⊆ p'.Γ := by
  rintro c ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨fun u hu => h1 u (h.presentLo u hu), fun u hu => h.up u (h2 u hu),
    fun e he => h3 e (h.known e he), fun e he => h.edges e (h4 e he),
    fun e he hx => h5 e he (h.excluded e hx), h6⟩

theorem widen_field {p p' : Standin n} (h : Widens p p') {A : Type}
    (q : List (Fin n) × List GEdge → A) : Cascade.Answer.Field p.Γ q ⊆ Cascade.Answer.Field p'.Γ q := by
  rintro _ ⟨c, hc, rfl⟩; exact ⟨c, widen_family h hc, rfl⟩

/-! ## Reuse of the relevance filter -/

theorem hiN_supplyAbsent_sub (p : Standin n) (e : GEdge) :
    ∀ f ∈ (p.supplyAbsent e).hiN, f ∈ p.hiN := by
  intro f hf
  simp only [Standin.hiN, Standin.supplyAbsent, List.mem_filter, Standin.edgeOK,
    Standin.upSlots, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons] at hf ⊢
  refine ⟨hf.1, hf.2.1, ?_⟩
  simp only [Bool.or_eq_false_iff] at hf
  exact hf.2.2.2

/-- **Sound reuse after an absence supply**: the relevant set after the supply is contained in the
relevant set before it. -/
theorem relevant_supplyAbsent_sub (p : Standin n) (e : GEdge) {S T : List (Fin n)} {ℓ : Nat} :
    ∀ f ∈ (p.supplyAbsent e).relevant S T ℓ, f ∈ p.relevant S T ℓ := by
  intro f hf
  simp only [Standin.relevant, List.mem_filter] at hf ⊢
  exact ⟨tcone_mono S T ℓ (hiN_supplyAbsent_sub p e) f hf.1, hf.2⟩

/-- **Sound reuse after a presence supply** of an already possible edge. -/
theorem relevant_supplyPresent_sub (p : Standin n) {e : GEdge} (he : e ∈ p.possible)
    {S T : List (Fin n)} {ℓ : Nat} :
    ∀ f ∈ (p.supplyPresent e).relevant S T ℓ, f ∈ p.relevant S T ℓ ∧ f ≠ e := by
  intro f hf
  have hsub : ∀ g ∈ (p.supplyPresent e).hiN, g ∈ p.hiN := by
    intro g hg
    simp only [Standin.hiN, Standin.supplyPresent, List.mem_filter, List.mem_append,
      List.mem_cons, Standin.edgeOK, Standin.upSlots] at hg ⊢
    refine ⟨?_, hg.2⟩
    rcases hg.1 with (rfl | h) | h
    · exact Or.inr he
    · exact Or.inl h
    · exact Or.inr h
  simp only [Standin.relevant, Standin.supplyPresent, List.mem_filter, List.contains_cons,
    Bool.not_eq_true', Bool.or_eq_false_iff] at hf
  refine ⟨?_, ?_⟩
  · simp only [Standin.relevant, List.mem_filter]
    exact ⟨tcone_mono S T ℓ hsub f hf.1, by simpa using hf.2.2⟩
  · intro hfe; subst hfe; simp at hf

/-! ## Exact per-direction usefulness of a supply -/

/-- **Presence supply.** After supplying `e` present, `no` remains possible iff the supplied
stand-in is consistent and `known ∪ {e}` still has no route.  So, for an underdetermined
question, observing `e` present settles it iff `routeB (e :: known)` (or the observation is
inconsistent with the declarations). -/
theorem present_supply_settles_iff (p : Standin n) (e : GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ c ∈ (p.supplyPresent e).Γ, ¬ ULinkQ n ℓ S T c.2) ↔
      (p.supplyPresent e).loOK = true ∧ ¬ ULinkQ n ℓ S T (e :: p.known) :=
  possNo_iff (p.supplyPresent e) S T ℓ

theorem mem_hiN_supplyAbsent (p : Standin n) (e f : GEdge) :
    f ∈ (p.supplyAbsent e).hiN ↔ f ∈ p.hiN ∧ f ≠ e := by
  simp only [Standin.hiN, Standin.supplyAbsent, List.mem_filter, Standin.edgeOK,
    Standin.upSlots, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  tauto

/-- **Absence supply.** After supplying `e` absent, `yes` remains possible iff the supplied
stand-in is consistent and the upper graph without `e` still has a route. -/
theorem absent_supply_settles_iff (p : Standin n) (e : GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ c ∈ (p.supplyAbsent e).Γ, ULinkQ n ℓ S T c.2) ↔
      (p.supplyAbsent e).loOK = true ∧ ULinkQ n ℓ S T (p.hiN.filter (· ≠ e)) := by
  rw [possYes_iff]
  refine and_congr_right fun _ => ulinkQ_congr fun f => ?_
  rw [mem_hiN_supplyAbsent, List.mem_filter, decide_eq_true_iff]

/-! ## Executable refinement: observations, next supply, and the loop -/

/-- An edge is decisive **in at least one direction** (observing it present would settle `yes`,
or observing it absent would settle `no`).  Usefulness of an actual observation is
per direction: `present_supply_settles_iff`, `absent_supply_settles_iff`. -/
def decisive (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) (e : GEdge) : Bool :=
  routeB n (e :: p.known) S T ℓ || !routeB n (p.hiN.filter (· ≠ e)) S T ℓ

/-- Both endpoints are identifiable (ports or named slots): only such an edge can be asked of an
observer.  An edge to an anonymous slot is a representational artifact until the slot is
individuated. -/
def identifiable (p : Standin n) (e : GEdge) : Bool :=
  (p.ports ++ p.named).any (fun u => u.val == e.src) &&
    (p.ports ++ p.named).any (fun u => u.val == e.dst)

/-- Relevant unknown edges that can be asked about. -/
def askable (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : List GEdge :=
  (p.relevant S T ℓ).filter (identifiable p)

/-- Anonymous endpoints of relevant unknown edges: the slots an author would have to
individuate (a representation commitment) before asking about them. -/
def individuationNeeds (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : List Nat :=
  ((p.relevant S T ℓ).flatMap (fun e => [e.src, e.dst])).filter
    (fun x => !(p.ports ++ p.named).any (fun u => u.val == x)) |>.dedup

/-- The next supply to request: an askable edge decisive in some direction if one exists, else
the first askable relevant edge; `none` when nothing askable is relevant. -/
def nextSupply (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) : Option GEdge :=
  match (askable p S T ℓ).find? (decisive p S T ℓ) with
  | some e => some e
  | none => (askable p S T ℓ).head?

theorem nextSupply_mem {p : Standin n} {S T : List (Fin n)} {ℓ : Nat} {e : GEdge}
    (h : nextSupply p S T ℓ = some e) : e ∈ p.known ∨ e ∈ p.possible := by
  have hask : e ∈ askable p S T ℓ := by
    unfold nextSupply at h
    split at h
    · rename_i e' he'
      simp only [Option.some.injEq] at h; subst h
      exact List.mem_of_find?_eq_some he'
    · exact List.mem_of_mem_head? h
  simp only [askable, Standin.relevant, List.mem_filter] at hask
  have hhi : e ∈ p.hiN := tcone_sub _ _ _ _ e hask.1.1
  simp only [Standin.hiN, List.mem_filter, List.mem_append] at hhi
  exact hhi.1

/-- Apply an observation about edge `e` (`true` = present). -/
def observe (p : Standin n) (e : GEdge) (present : Bool) : Standin n :=
  if present then p.supplyPresent e else p.supplyAbsent e

/-- **The refinement loop `investigate`.** Ask; if underdetermined, request the next askable
supply from the observation source `obs`, apply it, and continue.  Returns the trace of supplies and the
final outcome.  It stops underdetermined when only edges to anonymous slots remain relevant
(`individuationNeeds`). -/
def investigate (p : Standin n) (S T : List (Fin n)) (ℓ : Nat) (obs : GEdge → Bool) :
    Nat → List (GEdge × Bool) × Cascade.Standin.Outcome
  | 0 => ([], ask p S T ℓ)
  | fuel + 1 =>
    match ask p S T ℓ with
    | .underdetermined y z =>
      match nextSupply p S T ℓ with
      | some e =>
        let r := investigate (observe p e (obs e)) S T ℓ obs fuel
        ((e, obs e) :: r.1, r.2)
      | none => ([], .underdetermined y z)
    | o => ([], o)

/-- **Soundness of the loop.** If the observations are those of an actual completion `c` of the
stand-in, a determined result of `investigate` is `c`'s answer. -/
theorem investigate_sound (S T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge) :
    ∀ (fuel : Nat) (p : Standin n), c ∈ p.Γ → ∀ b : Bool,
      (investigate p S T ℓ (fun e => c.2.contains e) fuel).2 = .determined b →
        (ULinkQ n ℓ S T c.2 ↔ b = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hc b h
    simp only [investigate] at h
    exact (askUngated_determined h).2 c ⟨p, List.mem_singleton_self p, hc⟩
  | succ fuel ih =>
    intro p hc b h
    simp only [investigate] at h
    split at h
    · split at h
      · rename_i e he
        refine ih _ ?_ b h
        unfold observe
        split
        · rename_i hce
          rw [supplyPresent_family p (nextSupply_mem he)]
          exact ⟨hc, by simpa using hce⟩
        · rename_i hce
          rw [supplyAbsent_family]
          exact ⟨hc, by simpa using hce⟩
      · cases h
    · exact (askUngated_determined (h : ask p S T ℓ = .determined b)).2 c
        ⟨p, List.mem_singleton_self p, hc⟩

/-- When no relevant unknown remains and the facts are consistent, `ask` is not
underdetermined (for a supported, gate-free stand-in).  This is the stopping condition of the
loop, not a termination proof for `investigate` itself (fuel bounds the loop; that the loop
settles within a given fuel is not proved). -/
theorem relevant_nil_not_under (p : Standin n) {S T : List (Fin n)} {ℓ : Nat}
    (h : p.relevant S T ℓ = []) (hok : p.loOK = true) :
    ∀ y z, ask p S T ℓ ≠ .underdetermined y z := by
  intro y z hask
  obtain ⟨⟨P, hP⟩, hy, ⟨P', hP'⟩, hz⟩ := askUngated_under hask
  rcases relevant_nil_determined p h with heq | hbad
  · have hy' : ULinkQ n ℓ S T p.hiN := by
      obtain ⟨_, _, hhi⟩ := (edges_family p y).mp ⟨P, by
        simpa [ΓU] using hP⟩
      exact ulinkQ_mono hhi hy
    rw [← routeB_iff, heq, routeB_iff] at hy'
    obtain ⟨_, hkn, _⟩ := (edges_family p z).mp ⟨P', by simpa [ΓU] using hP'⟩
    exact hz (ulinkQ_mono hkn hy')
  · rw [hok] at hbad; cases hbad

end Cascade.Standin.Refine
