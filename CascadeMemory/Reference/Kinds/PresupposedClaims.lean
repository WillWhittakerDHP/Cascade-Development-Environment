import CascadeMemory.Reference.Presentations.DependentCarrier
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Withdrawing what a claim presupposes

A candidate may have two parts.  A case records which parts it has and a condition for exactly the parts it has
(`OLaw`).  A sourced claim (`OClaim`) says that the candidate has a part, or that a part is on (or off), under one of
two policies: `strict` (the part exists and has that condition) or `ifPresent` (if the part exists, it has that
condition).  On a lawful case a strict state claim entails that the part exists (`strict_entails_part`), and the
question whether a part is on is *inapplicable* exactly when the candidate lacks it (`stateQ_inapplicable_iff`).

Let `L` hold only where `p` does.  After the source of `p` is withdrawn, the strict claim `L` stands and keeps `p`.  The
conditional claim, that `L` holds if `p` does, keeps the old cases and reopens to those without `p`.  Beforehand the two
have one admitted family, so where some case lacks `p` no function of the family gives both results
(`withdraw_presupposed`).  The expansion of a nonempty family by supplied meanings is the same whether one supplier or
two gave a meaning, and so does not determine what the withdrawal of one leaves (`no_withdraw_on_expansion`).

Suppose that some case meets the claims of every source.  Let each source report instead that one part is present, and
ask whether the claims of the sources whose parts are present suffice for the answer: the same withdrawals leave this
settled as leave the answer settled (`presence_reproduces`).  With three reported links among three parts, any two make
one whole and one does not (`one_whole_reports`).  If claims about the presence and state of single parts leave the
state of one part determined after the withdrawal of any one of three sources, they leave it determined after the
withdrawal of some two (`state_two_withdrawals`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.SourcedOrganization

open Cascade.Answer Cascade.Family

/-- A case: which of two parts the candidate has, and the condition of each part it has. -/
abbrev OCase := (Fin 2 → Bool) × (Fin 2 → Option Bool)

/-- The domain law: a condition is recorded exactly for a present part. -/
def OLaw (x : OCase) : Prop := ∀ p, (x.2 p).isSome = true ↔ x.1 p = true

/-- Policies for state claims. -/
inductive SPolicy where
  | strict
  | ifPresent
  deriving DecidableEq

/-- Sourced claims. -/
inductive OClaim where
  | hasPart (src : Nat) (p : Fin 2)
  | stateIs (src : Nat) (pol : SPolicy) (p : Fin 2) (v : Bool)
  deriving DecidableEq

/-- The source of a claim. -/
def OClaim.src : OClaim → Nat
  | .hasPart s _ => s
  | .stateIs s _ _ _ => s

/-- What a claim requires of a case. -/
def OClaim.holds : OClaim → OCase → Prop
  | .hasPart _ p, x => x.1 p = true
  | .stateIs _ .strict p v, x => x.2 p = some v
  | .stateIs _ .ifPresent p v, x => x.1 p = true → x.2 p = some v

/-- The accepted family of a list of claims. -/
def ofam (cs : List OClaim) : Set OCase := {x | OLaw x ∧ ∀ c ∈ cs, c.holds x}

/-- Withdraw a source. -/
def owithdraw (cs : List OClaim) (s : Nat) : List OClaim := cs.filter fun c => c.src != s

/-- "Is part `p` on?", with presupposition that the part exists. -/
def stateQ (p : Fin 2) (x : OCase) : Presentations.DependentCarrier.Status Bool :=
  match x.2 p with
  | none => .inapplicable
  | some v => .value v

theorem strict_entails_part {x : OCase} (hx : OLaw x) {s : Nat} {p : Fin 2} {v : Bool}
    (h : (OClaim.stateIs s .strict p v).holds x) : x.1 p = «true» :=
  (hx p).1 (by simp [OClaim.holds] at h; simp [h])

theorem stateQ_inapplicable_iff {x : OCase} (hx : OLaw x) (p : Fin 2) : stateQ p x = .inapplicable ↔ x.1 p = false := by
  have := hx p
  cases h : x.2 p <;> simp_all [stateQ]

variable {M : Type}

theorem withdraw_presupposed {Γ : Set M} {p L : M → Prop} (hL : ∀ m ∈ Γ, L m → p m) :
    restrict (restrict Γ p) L = restrict Γ L ∧
      restrict (restrict Γ p) (fun m => p m → L m) = restrict Γ L ∧
      restrict Γ (fun m => p m → L m) = restrict Γ L ∪ restrict Γ (fun m => ¬ p m) ∧
      ((∃ m ∈ Γ, ¬ p m) → ¬ ∃ W : Set M → Set M, W (restrict (restrict Γ p) L) = restrict Γ L ∧
        W (restrict (restrict Γ p) fun m => p m → L m) = restrict Γ fun m => p m → L m) := by
  have h1 : restrict (restrict Γ p) L = restrict Γ L :=
    Set.ext fun m => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hL m h.1 h.2⟩, h.2⟩⟩
  have h2 : restrict (restrict Γ p) (fun m => p m → L m) = restrict Γ L :=
    Set.ext fun m => ⟨fun h => ⟨h.1.1, h.2 h.1.2⟩, fun h => ⟨⟨h.1, hL m h.1 h.2⟩, fun _ => h.2⟩⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · ext m; simp only [restrict, Set.mem_union, Set.mem_ofPred_eq]; tauto
  · rintro ⟨m, hm, hp⟩ ⟨W, hs, hc⟩
    rw [h1] at hs
    rw [h2, hs] at hc
    exact hp (hL m hm (hc.symm.subset ⟨hm, fun h => absurd h hp⟩).2)

theorem no_withdraw_on_expansion {S X : Type} {Γ : Set M} (hΓ : Γ.Nonempty) (μ : X) {a b : S} (hab : b ≠ a) :
    ¬ ∃ W : Set (M × X) → Set (M × X), ∀ L ∈ [[(a, μ)], [(a, μ), (b, μ)]],
      W (expand Γ fun _ => {ν | ∃ s, (s, ν) ∈ L}) = expand Γ fun _ => {ν | ∃ s ≠ a, (s, ν) ∈ L} := by
  rintro ⟨W, h⟩
  obtain ⟨m, hm⟩ := hΓ
  have h1 := (h [(a, μ), (b, μ)] (by simp)).symm.trans
    ((congrArg W (by simp [exists_or])).trans (h [(a, μ)] (by simp)))
  obtain ⟨-, s, hs, h2⟩ := h1.subset (show (m, μ) ∈ _ from ⟨hm, b, hab, by simp⟩)
  exact hs (by simpa using h2)

theorem presence_reproduces {S A : Type} {Γ : Set M} {C : S → Set M} (q : M → A) (a : A)
    (hne : ∃ m ∈ Γ, ∀ s, m ∈ C s) (D : Set S) :
    Field.Determined {P : Set S | ∀ s ∉ D, s ∈ P} (fun P => ∀ m ∈ Γ, (∀ s ∈ P, m ∈ C s) → q m = a) True ↔
      Field.Determined {m ∈ Γ | ∀ s ∉ D, m ∈ C s} q a := by
  obtain ⟨m, hm, hC⟩ := hne
  exact ⟨fun h => ⟨⟨m, hm, fun s _ => hC s⟩, fun x hx => of_eq_true (h.2 Dᶜ fun _ hs => hs) x hx.1 hx.2⟩,
    fun h => ⟨⟨Set.univ, fun _ _ => trivial⟩, fun P hP =>
      eq_true fun x hx hPx => h.2 x ⟨hx, fun s hs => hPx s (hP s hs)⟩⟩⟩

/-- The three potential undirected links among parts `0, 1, 2`: `01`, `02`, `12`. -/
abbrev Links := Fin 3 → Bool

/-- The index of the potential link between two distinct parts. -/
def eidx (i j : Fin 3) : Option (Fin 3) :=
  (![![none, some 0, some 1], ![some 0, none, some 2], ![some 1, some 2, none]] : Fin 3 → Fin 3 → Option (Fin 3)) i j

/-- Adjacency under a link set. -/
def adj (E : Links) (i j : Fin 3) : Bool :=
  match eidx i j with
  | none => false
  | some e => E e

/-- Whether two parts are joined by a path of links. -/
def comp (E : Links) (i j : Fin 3) : Bool :=
  decide (i = j) || adj E i j || (adj E i 0 && adj E 0 j) || (adj E i 1 && adj E 1 j) || (adj E i 2 && adj E 2 j)

theorem one_whole_reports :
    let fam (D : Set (Fin 3)) : Set Links := {E | ∀ e ∉ D, E e = true}
    let whole := fun E => comp E 0 1 && comp E 0 2
    (∀ i, Field.Determined (fam {i}) whole true) ∧ ∀ i j, Field.Underdetermined (fam {i, j}) whole ↔ i ≠ j := by
  intro fam whole
  have h1 : ∀ i, Field.Determined (fam {i}) whole true := fun i =>
    ⟨⟨fun _ => true, fun _ _ => rfl⟩, by
      simp only [fam, whole, Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert i; decide⟩
  refine ⟨h1, fun i j => ⟨?_, fun hij => ?_⟩⟩
  · rintro h rfl
    exact Field.determined_not_underdetermined (h1 i) (by simpa using h)
  · refine ⟨fun _ => true, fun _ _ => rfl, fun e => decide (e ≠ i ∧ e ≠ j), fun e he => ?_, ?_⟩
    · simpa using he
    · revert i j; decide

theorem state_two_withdrawals (cs : List OClaim) (p : Fin 2) (a) {s : Fin 3 → ℕ} (hs : s.Injective)
    (h : ∀ i, Field.Determined (ofam (owithdraw cs (s i))) (stateQ p) a) :
    ∃ i j, i ≠ j ∧ Field.Determined (ofam (owithdraw (owithdraw cs (s i)) (s j))) (stateQ p) a := by
  by_contra hn
  have hx : ∀ k : Fin 3, ∃ x, OLaw x ∧ (∀ c ∈ cs, (∀ l ≠ k, c.src ≠ s l) → c.holds x) ∧ stateQ p x ≠ a := by
    intro k
    by_contra hk
    push Not at hk
    obtain ⟨y, hy⟩ := (h (k + 1)).1
    refine hn ⟨k + 1, k + 2, by fin_cases k <;> decide, ⟨y, hy.1, fun c hc => hy.2 c (List.mem_of_mem_filter hc)⟩,
      fun x hx => hk x hx.1 fun c hc hl => hx.2 c ?_⟩
    simp [owithdraw, hc, hl (k + 1) (by fin_cases k <;> decide), hl (k + 2) (by fin_cases k <;> decide)]
  choose x hl hc hne using hx
  have pigeon : ∀ (v : Fin 3 → Option Bool) w, (∀ k, v k ≠ w) → ∃ i j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ v j = v k := by
    decide +kernel
  obtain ⟨y₀, hy₀⟩ := (h 0).1
  obtain ⟨i, j, k, hj, hk, hjk, e⟩ := pigeon (fun k => (x k).2 p) (y₀.2 p) fun k hk =>
    hne k (by rw [← (h 0).2 y₀ hy₀]; simp only [stateQ, hk])
  obtain ⟨y, hyl, hy⟩ := (h i).1
  have e1 : (x j).1 p = (x k).1 p := by
    rw [Bool.eq_iff_iff, ← hl j p, ← hl k p, e]
  let z : OCase := (Function.update y.1 p ((x j).1 p), Function.update y.2 p ((x j).2 p))
  refine hne j (Eq.trans ?_ ((h i).2 z ⟨fun r => ?_, fun c hcs => ?_⟩))
  · simp [stateQ, z]
  · by_cases hr : r = p
    · subst hr; simpa [z] using hl j r
    · simpa [z, hr] using hyl r
  · have hci : c ∈ cs ∧ c.src ≠ s i := by simpa [owithdraw] using hcs
    have h3 : ∀ l, l = i ∨ l = j ∨ l = k := by omega
    have key : c.holds (x j) ∨ c.holds (x k) := by
      by_cases hsk : c.src = s k
      · refine .inr (hc k c hci.1 fun l hl h' => hl (hs (h'.symm.trans hsk)))
      · refine .inl (hc j c hci.1 fun l hl h' => ?_)
        rcases h3 l with rfl | rfl | rfl
        exacts [hci.2 h', hl rfl, hsk h']
    have hyc := hy c hcs
    rcases c with ⟨_, r⟩ | ⟨_, _ | _, r, v⟩ <;> by_cases hr : r = p <;>
      first | (subst hr; simpa [OClaim.holds, z, e, e1] using key) | simpa [OClaim.holds, z, hr] using hyc

end Cascade.Reference.Kinds.SourcedOrganization
