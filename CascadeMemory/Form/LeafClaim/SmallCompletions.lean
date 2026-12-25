import Form.Identity
import Form.LeafClaimWitness
import Mathlib.Computability.Partrec
import CascadeMemory.Inquiry.Wanted

/-!
# Leaf claims beyond the two answered classes

`Claim.ask` answers positive existential claims and one universal quantifier over such a matrix.  Negating the body
of a question exchanges yes and no (`verdict_not`).  A Boolean combination of claims that are each purely existential
or purely universal, as in counting leaves, keeps its truth value in some completion whose number of leaves is linear
in the claim and the presentation (`exists_small_completion`, `bounded_boolOneSided`); direct connections between bound
leaves may be negated in such claims.

Stated as `Wanted`, without proof: a computable bound on the leaves needed exists for unary negation
(`unaryNegation_bounded`); none exists for unary negation with distinctness (`unaryNegation_distinct_unbounded`), for
Boolean combinations of one-sided claims in which walks of any length between bound leaves may be negated
(`boolOneSided_walks_unbounded`), or for all claims (`alternation_unbounded`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.SmallCompletions

open _root_.Form _root_.Form.LeafClaim
open _root_.Form.Pres (OneHolder.P)

/-! ## Negating the body -/

/-- The verdict with yes and no exchanged. -/
def exchange : Verdict → Verdict
  | .noAdmissible => .noAdmissible
  | .determined .yes => .determined .no
  | .determined .no => .determined .yes
  | .determined .inapplicable => .determined .inapplicable
  | .underdetermined p => .underdetermined ⟨p.no, p.yes, p.inap⟩

theorem verdict_not (P : Pres) (xs : List ℕ) (φ : Claim) :
    (PQ.presupposing xs (.not φ)).verdict P = exchange ((PQ.presupposing xs φ).verdict P) := by
  have h (y n i : Bool) : Verdict.ofPoss ⟨n, y, i⟩ = exchange (Verdict.ofPoss ⟨y, n, i⟩) := by
    revert y n i; decide
  have hy : (PQ.presupposing xs (.not φ)).Possible P .yes ↔ (PQ.presupposing xs φ).Possible P .no :=
    (PQ.possible_yes_iff P _).trans (PQ.possible_no_iff P (.presupposing xs φ)).symm
  have hn : (PQ.presupposing xs (.not φ)).Possible P .no ↔ (PQ.presupposing xs φ).Possible P .yes := by
    simp only [PQ.possible_yes_iff, PQ.possible_no_iff, PQ.presupposing, Claim.holds, PF.holds, not_not]
  have hi : (PQ.presupposing xs (.not φ)).Possible P .inapplicable ↔ (PQ.presupposing xs φ).Possible P .inapplicable :=
    (PQ.possible_inapplicable_iff P _).trans (PQ.possible_inapplicable_iff P (.presupposing xs φ)).symm
  rw [PQ.verdict, PQ.verdict, ← h]
  congr 2
  exacts [decide_eq_decide.2 hy, decide_eq_decide.2 hn, decide_eq_decide.2 hi]

/-! ## Existential and universal claims -/

/-- Purely existential (`true`) and purely universal (`false`) claims.  `within` and `same` are both.  A walk atom is
existential, since it asks for the leaves along the walk; between two leaf variables it counts as both when its bound
is at most `m`, although for `m > 1` a universal claim can then hide an existential quantifier. -/
def OneSided (m : ℕ) : Bool → Claim → Prop
  | _, .tt | _, .ff | _, .within _ _ | _, .same _ _ => True
  | b, .reach (.var _) (.var _) ℓ => b = true ∨ ℓ ≤ m
  | b, .reach _ _ _ => b = true
  | b, .ex _ _ φ => b = true ∧ OneSided m b φ
  | b, .all _ _ φ => b = false ∧ OneSided m b φ
  | b, .not φ => OneSided m (!b) φ
  | b, .and φ ψ | b, .or φ ψ => OneSided m b φ ∧ OneSided m b ψ

/-- Boolean combinations of purely existential and purely universal claims: "`x` has at least two leaves",
`ex 0 x (ex 1 x (not (same 0 1)))`, "at most one", `all 0 x (all 1 x (same 0 1))`, "every leaf of `x` is directly
connected to every leaf of `x`", `all 0 x (all 1 x (reach (var 0) (var 1) 1))`, and their combinations. -/
def BoolOneSided (m : ℕ) : Claim → Prop
  | .tt | .ff | .within _ _ | .same _ _ | .reach _ _ _ => True
  | .ex _ _ φ => OneSided m true φ
  | .all _ _ φ => OneSided m false φ
  | .not φ => BoolOneSided m φ
  | .and φ ψ | .or φ ψ => BoolOneSided m φ ∧ BoolOneSided m ψ

/-- The number of connectives, quantifiers and atoms of a claim, a walk atom counted with its bound. -/
def size : Claim → ℕ
  | .tt | .ff | .within _ _ | .same _ _ => 1
  | .reach _ _ ℓ => ℓ + 1
  | .ex _ _ φ | .all _ _ φ | .not φ => size φ + 1
  | .and φ ψ | .or φ ψ => size φ + size ψ + 1

/-- The part of a situation on the leaves `S`. -/
def restrict (G : Comp) (S : List ℕ) : Comp :=
  ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

variable {P : Pres} {G : Comp}

theorem mem_restrict_E {S : List ℕ} {e : Edge} : e ∈ (restrict G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [restrict]

theorem walk_leaves {E : List Edge} {L : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) {k a b : ℕ}
    (w : Walk E k a b) (ha : a ∈ L) : ∃ S ⊆ L, S.length ≤ k + 1 ∧ a ∈ S ∧
      ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a => exact ⟨[a], by simpa, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he _ ih =>
    obtain ⟨S, hS, hl, hm, h⟩ := ih (hE _ he).2
    exact ⟨a :: S, List.cons_subset.2 ⟨ha, hS⟩, by simpa using hl, by simp, fun E' hE' =>
      .cons (hE' _ he (by simp) (by simp [hm])) (h E' fun e he h1 h2 => hE' e he (by simp [h1]) (by simp [h2]))⟩

private theorem oneSided_reach {m ℓ : ℕ} {s t : End} (h : OneSided m false (.reach s t ℓ)) :
    ∃ i j, s = .var i ∧ t = .var j ∧ ℓ ≤ m := by
  cases s <;> cases t <;> simp_all [OneSided]

private theorem witness (hG : P.Completes G) (φ : Claim) : ∀ (b : Bool) (ρ : Env), OneSided 1 b φ →
    (Claim.holds P G ρ φ ↔ b = true) → ∃ S ⊆ G.leaves, S.length ≤ size φ ∧
      ∀ S' ⊆ G.leaves, S ⊆ S' → (Claim.holds P (restrict G S') ρ φ ↔ b = true) := by
  unfold Claim.holds
  induction φ with
  | tt | ff | same => exact fun b ρ _ h => ⟨[], by simp, by simp, fun _ _ _ => h⟩
  | base e => exact e.elim
  | within i x =>
    rintro (_ | _) ρ - h
    · exact ⟨[], by simp, by simp, fun S' hS' _ => iff_of_false (fun ⟨a, ha, hl, hx⟩ =>
        Bool.noConfusion (h.1 ⟨a, ha, hS' hl, hx⟩)) (by simp)⟩
    · obtain ⟨a, ha, hl, hx⟩ := h.2 rfl
      exact ⟨[a], by simpa, by simp [size], fun S' _ h => iff_of_true ⟨a, ha, h (by simp), hx⟩ rfl⟩
  | reach s t ℓ =>
    rintro (_ | _) ρ - h
    · refine ⟨[], by simp, by simp, fun S' _ _ => iff_of_false (fun ⟨a, c, k, ha, hc, h1, h2, w⟩ =>
        Bool.noConfusion (h.1 ⟨a, c, k, ?_, ?_, h1, h2, w.mono fun e he => (mem_restrict_E.1 he).1⟩)) (by simp)⟩
      · cases s <;> exact ha
      · cases t <;> exact hc
    obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h.2 rfl
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, hm⟩ := w.src_mem
    obtain ⟨S, hS, hl, -, hw⟩ := walk_leaves hG.edges w (hG.edges _ hm).1
    exact ⟨S, hS, by simp only [size]; omega, fun S' _ h => iff_of_true ⟨a, c, k + 1, by cases s <;> exact ha,
      by cases t <;> exact hc, h1, h2, hw _ fun e he h1 h2 => mem_restrict_E.2 ⟨he, h h1, h h2⟩⟩ rfl⟩
  | ex i x φ ih =>
    rintro b ρ ⟨rfl, hφ⟩ h
    obtain ⟨a, ha, hh⟩ := h.2 rfl
    obtain ⟨S, hS, hl, hw⟩ := ih true _ hφ (iff_of_true hh rfl)
    exact ⟨a :: S, List.cons_subset.2 ⟨ha.1, hS⟩, by simpa [size] using hl, fun S' hS' h =>
      iff_of_true ⟨a, ⟨h (by simp), ha.2⟩, (hw S' hS' fun _ h' => h (by simp [h'])).2 rfl⟩ rfl⟩
  | all i x φ ih =>
    rintro b ρ ⟨rfl, hφ⟩ h
    have h' := mt h.1 (by simp)
    simp only [PF.holds, not_forall] at h'
    obtain ⟨a, ha, hh⟩ := h'
    obtain ⟨S, hS, hl, hw⟩ := ih false _ hφ (iff_of_false hh (by simp))
    exact ⟨a :: S, List.cons_subset.2 ⟨ha.1, hS⟩, by simpa [size] using hl, fun S' hS' h =>
      iff_of_false (fun hc => Bool.noConfusion ((hw S' hS' fun _ h' => h (by simp [h'])).1
        (hc a ⟨h (by simp), ha.2⟩))) (by simp)⟩
  | not φ ih =>
    intro b ρ hφ h
    obtain ⟨S, hS, hl, hw⟩ := ih (!b) ρ hφ (by cases b <;> simp_all [PF.holds])
    exact ⟨S, hS, by simp only [size]; omega, fun S' hS' h => by
      have := hw S' hS' h; cases b <;> simp_all [PF.holds]⟩
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    rintro b ρ ⟨h1, h2⟩ h
    by_cases p : PF.holds P G some noBase ρ φ ↔ b = true
    all_goals by_cases q : PF.holds P G some noBase ρ ψ ↔ b = true
    · obtain ⟨S, hS, hl, hw⟩ := ih b ρ h1 p
      obtain ⟨T, hT, hl', hw'⟩ := ih' b ρ h2 q
      refine ⟨S ++ T, List.append_subset.2 ⟨hS, hT⟩, by simp only [size, List.length_append]; omega, fun S' hS' h => ?_⟩
      have := hw S' hS' (List.append_subset.1 h).1
      have := hw' S' hS' (List.append_subset.1 h).2
      simp_all [PF.holds]
    · obtain ⟨S, hS, hl, hw⟩ := ih b ρ h1 p
      refine ⟨S, hS, by simp only [size]; omega, fun S' hS' h => ?_⟩
      have := hw S' hS' h
      cases b <;> simp_all [PF.holds]
    · obtain ⟨S, hS, hl, hw⟩ := ih' b ρ h2 q
      refine ⟨S, hS, by simp only [size]; omega, fun S' hS' h => ?_⟩
      have := hw S' hS' h
      cases b <;> simp_all [PF.holds]
    · cases b <;> simp_all [PF.holds]

private theorem extend {S : List ℕ} (hS : S ⊆ G.leaves) (φ : Claim) : ∀ (b : Bool) (ρ : Env),
    (∀ i a, ρ i = some a → a ∈ S) → OneSided 1 b φ →
    (Claim.holds P (restrict G S) ρ φ ↔ b = true) → (Claim.holds P G ρ φ ↔ b = true) := by
  have up {ρ : Env} (hρ : ∀ i a, ρ i = some a → a ∈ S) {a : ℕ} (ha : a ∈ S) (i : ℕ) :
      ∀ j c, Function.update ρ i (some a) j = some c → c ∈ S := fun j c h => by
    by_cases e : j = i
    · subst e; simp_all
    · exact hρ j c (by simpa [e] using h)
  unfold Claim.holds
  induction φ with
  | tt | ff | same => exact fun b ρ _ _ h => h
  | base e => exact e.elim
  | within i x =>
    exact fun b ρ hρ _ h => Iff.trans ⟨fun ⟨a, ha, _, hx⟩ => ⟨a, ha, hρ i a ha, hx⟩,
      fun ⟨a, ha, hl, hx⟩ => ⟨a, ha, hS hl, hx⟩⟩ h
  | reach s t ℓ =>
    rintro (_ | _) ρ hρ hb h
    · obtain ⟨i, j, rfl, rfl, hℓ⟩ := oneSided_reach hb
      refine iff_of_false (fun ⟨a, c, k, ha, hc, h1, h2, w⟩ => Bool.noConfusion (h.1 ⟨a, c, k, ha, hc, h1, h2, ?_⟩))
        (by simp)
      obtain rfl : k = 1 := by omega
      obtain _ | ⟨he, w'⟩ := w
      cases w'
      exact .cons (mem_restrict_E.2 ⟨he, hρ i a ha, hρ j c hc⟩) (.nil c)
    obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h.2 rfl
    exact iff_of_true ⟨a, c, k, by cases s <;> exact ha, by cases t <;> exact hc, h1, h2,
      w.mono fun e he => (mem_restrict_E.1 he).1⟩ rfl
  | ex i x φ ih =>
    rintro b ρ hρ ⟨rfl, hφ⟩ h
    obtain ⟨a, ha, hh⟩ := h.2 rfl
    exact iff_of_true ⟨a, ⟨hS ha.1, ha.2⟩, (ih true _ (up hρ ha.1 i) hφ (iff_of_true hh rfl)).2 rfl⟩ rfl
  | all i x φ ih =>
    rintro b ρ hρ ⟨rfl, hφ⟩ h
    have h' := mt h.1 (by simp)
    simp only [PF.holds, not_forall] at h'
    obtain ⟨a, ha, hh⟩ := h'
    exact iff_of_false (fun hc => Bool.noConfusion ((ih false _ (up hρ ha.1 i) hφ (iff_of_false hh (by simp))).1
      (hc a ⟨hS ha.1, ha.2⟩))) (by simp)
  | not φ ih =>
    intro b ρ hρ hφ h
    have := ih (!b) ρ hρ hφ (by cases b <;> simp_all [PF.holds])
    cases b <;> simp_all [PF.holds]
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    rintro b ρ hρ ⟨h1, h2⟩ h
    have := ih b ρ hρ h1
    have := ih' b ρ hρ h2
    cases b <;> simp only [PF.holds, Bool.false_eq_true, iff_false, iff_true] at * <;> tauto

private theorem agree (hG : P.Completes G) (φ : Claim) (hφ : BoolOneSided 1 φ) : ∃ S ⊆ G.leaves, S.length ≤ size φ ∧
    ∀ S' ⊆ G.leaves, S ⊆ S' → (Claim.holds P (restrict G S') Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  have one (b : Bool) (φ : Claim) (h : OneSided 1 b φ) : ∃ S ⊆ G.leaves, S.length ≤ size φ ∧ ∀ S' ⊆ G.leaves, S ⊆ S' →
      (Claim.holds P (restrict G S') Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
    by_cases v : Claim.holds P G Env.empty φ ↔ b = true
    · obtain ⟨S, hS, hl, hw⟩ := witness hG φ b _ h v
      exact ⟨S, hS, hl, fun S' hS' h => (hw S' hS' h).trans v.symm⟩
    · refine ⟨[], by simp, by simp, fun S' hS' _ => ?_⟩
      have := mt (extend hS' φ b Env.empty (by simp [Env.empty]) h) v
      tauto
  induction φ with
  | tt | ff | same | within => exact one true _ trivial
  | base e => exact e.elim
  | reach s t => exact one true _ (by cases s <;> cases t <;> simp [OneSided])
  | ex => exact one true _ ⟨rfl, hφ⟩
  | all => exact one false _ ⟨rfl, hφ⟩
  | not φ ih =>
    obtain ⟨S, hS, hl, hw⟩ := ih hφ
    exact ⟨S, hS, by simp only [size]; omega, fun S' hS' h => not_congr (hw S' hS' h)⟩
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    obtain ⟨S, hS, hl, hw⟩ := ih hφ.1
    obtain ⟨T, hT, hl', hw'⟩ := ih' hφ.2
    refine ⟨S ++ T, List.append_subset.2 ⟨hS, hT⟩, by simp only [size, List.length_append]; omega, fun S' hS' h => ?_⟩
    have h1 := hw S' hS' (List.append_subset.1 h).1
    have h2 := hw' S' hS' (List.append_subset.1 h).2
    simp only [Claim.holds, PF.holds] at *
    tauto

theorem exists_small_completion (hG : P.Completes G) {φ : Claim} (hφ : BoolOneSided 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ size φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  obtain ⟨S, hS, hl, hw⟩ := agree hG φ hφ
  choose! f hf using hG.pres
  choose! g hg using hG.kn
  let R := P.refs.filter fun x => decide (x ∉ P.unsettled)
  let T := S ++ (R.map f ++ (P.known.map (fun e => (g e).1) ++ P.known.map (fun e => (g e).2)))
  have hR : R.length ≤ P.refs.length := List.length_filter_le _ _
  have hT : T ⊆ G.leaves := by
    intro a ha
    simp only [T, R, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    rcases ha with ha | ⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hS ha
    · exact (hf x hx.1 hx.2).1
    · exact (hG.edges _ (hg e he).1).1
    · exact (hG.edges _ (hg e he).1).2
  refine ⟨restrict G T, ⟨fun e he => (mem_restrict_E.1 he).2, fun a ha => hG.own a (hT ha), fun x hx hu => ?_,
    fun e he => hG.lic e (mem_restrict_E.1 he).1, fun e he => ?_⟩, ?_, hw T hT (by simp [T])⟩
  · refine ⟨f x, ?_, (hf x hx hu).2⟩
    simp only [restrict, T, R, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact .inr (.inl ⟨x, ⟨hx, hu⟩, rfl⟩)
  · refine ⟨g e, mem_restrict_E.2 ⟨(hg e he).1, ?_, ?_⟩, (hg e he).2⟩ <;>
      simp only [T, List.mem_append, List.mem_map]
    · exact .inr (.inr (.inl ⟨e, he, rfl⟩))
    · exact .inr (.inr (.inr ⟨e, he, rfl⟩))
  · simp only [restrict, T, List.length_append, List.length_map]; omega

/-! ## Computable bounds -/

/-- Some computable bound, in the sizes of the presentation and the claim, on the number of leaves needed: whenever a
closed claim of `K` holds in some completion of a presentation of `D`, it holds in one within the bound. -/
def Bounded (D : Set Pres) (K : Set Claim) : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧ ∀ P ∈ D, ∀ φ ∈ K, φ.free = [] → (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) →
    ∃ G, P.Completes G ∧ G.leaves.length ≤ b (P.refs.length + P.known.length + size φ) ∧ Claim.holds P G Env.empty φ

theorem bounded_boolOneSided : Bounded Set.univ {φ | BoolOneSided 1 φ} := by
  refine ⟨fun n => 2 * n, (Primrec.nat_mul.comp (.const 2) .id).to_comp, fun P _ φ hφ _ ⟨G, hG, h⟩ => ?_⟩
  obtain ⟨G', hG', hl, hh⟩ := exists_small_completion hG hφ
  exact ⟨G', hG', hl.trans (by dsimp only; omega), hh.2 h⟩

def boolOneSided_walks_unbounded : Wanted :=
  ⟨¬ Bounded {P | P.wellDeclared = true} {φ | ∃ m, BoolOneSided m φ}⟩

/-- Claims in which every negation outside the class `N`, and every universal quantifier, stands over a body with at
most one free leaf variable (for a universal quantifier, its own). -/
def UnaryNegation (N : Claim → Prop) : Claim → Prop
  | .tt | .ff | .within _ _ | .same _ _ | .reach _ _ _ => True
  | .ex _ _ φ => UnaryNegation N φ
  | .all i _ φ => UnaryNegation N φ ∧ ∀ j ∈ φ.free, j = i
  | .not φ => N φ ∨ UnaryNegation N φ ∧ ∀ i ∈ φ.free, ∀ j ∈ φ.free, i = j
  | .and φ ψ | .or φ ψ => UnaryNegation N φ ∧ UnaryNegation N ψ

theorem unaryNegation_of_posEx (N : Claim → Prop) : ∀ φ : Claim, φ.PosEx → UnaryNegation N φ
  | .tt, _ | .ff, _ | .within _ _, _ | .same _ _, _ | .reach _ _ _, _ => trivial
  | .ex _ _ φ, h => unaryNegation_of_posEx N φ h
  | .and φ ψ, h | .or φ ψ, h => ⟨unaryNegation_of_posEx N φ h.1, unaryNegation_of_posEx N ψ h.2⟩

def unaryNegation_bounded : Wanted :=
  ⟨Bounded {P | P.wellDeclared = true} {φ | UnaryNegation (fun _ => False) φ}⟩

def unaryNegation_distinct_unbounded : Wanted :=
  ⟨¬ Bounded {P | P.wellDeclared = true} {φ | UnaryNegation (fun ψ => ∃ i j, ψ = .same i j) φ}⟩

theorem openHolder_completes {V : List ℕ} (hV : V ≠ []) {E : List Edge} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) :
    OneHolder.P.Completes ⟨V, fun _ => some 2, E⟩ := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil V hV
  refine ⟨hE, fun _ _ o ho => ?_, fun x hx _ => ⟨a, ha, 2, rfl, ?_⟩, fun _ _ => rfl, by simp [OneHolder.P]⟩
  · cases ho; exact ⟨by decide, fun h => absurd h (by decide)⟩
  · obtain rfl : x = 2 := by simpa [OneHolder.P] using hx
    decide

def alternation_unbounded : Wanted := ⟨¬ Bounded {OneHolder.P} Set.univ⟩

end Cascade.Form.LeafClaim.SmallCompletions
