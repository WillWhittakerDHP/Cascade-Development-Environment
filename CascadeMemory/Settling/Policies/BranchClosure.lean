import CascadeMemory.Settling.Policies.KonigBridge

/-!
# Closed policies whose cases all stop

* `closedOn_iff_no_branch`: if every case of `Γ` stops, `p` is closed on `Γ` iff it has no unstopped branch over `Γ`.
* `exists_closed_policy_of_settleable`: for two-valued tests, if `Γ` is settleable within `n`, some policy settles it
  eventually, stops on every case by stage `n` and is closed on `Γ`.  If also every test is accessible and there is
  some response, `Γ` is settleable at some allowance iff some policy closed on `Γ` settles it eventually
  (`exists_settleable_iff_closed_policy`).
* `Examples.LiteralClosure.closedOn_not_closedLitOn`: a policy closed in the sense of `ClosedOn` and not in the
  stage-by-stage sense of `ClosedLitOn`.
-/

namespace Cascade.Settling.Policies.BranchClosure

open Remedies Closure
open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι : Type}

theorem closedOn_iff_no_branch {t : ι → X → Bool} {p : Closure.Policy ι Y} {Γ : Set X}
    (hstop : ∀ c ∈ Γ, ∃ k, Stopped t p c k) :
    ClosedOn t p Γ ↔ ¬ ∃ h, IsBranch t p Γ h := by
  constructor
  · rintro hcl ⟨h, hb⟩
    obtain ⟨c, hc, hall⟩ := hcl h hb
    obtain ⟨k, y, hy⟩ := hstop c hc
    exact (hb k).1 y (by rw [← hall k]; exact hy)
  · intro hno h hb; exact (hno ⟨h, hb⟩).elim

/-! ## From a strategy to a closed policy -/

/-- The policy that follows the strategy tree along the record. -/
def stratPolicy : Tree ι Bool Y → Closure.Policy ι Y
  | .done y, _ => .inr y
  | .ask i _, [] => .inl i
  | .ask _ k, b :: r => stratPolicy (k b) r

theorem run_done (t : ι → X → Bool) (y : Y) (c : X) :
    ∀ j, run t (stratPolicy (.done y : Tree ι Bool Y)) c j = []
  | 0 => rfl
  | j + 1 => by
      rw [run_succ_inr (y := y) (by rw [run_done t y c j]; rfl)]
      exact run_done t y c j

theorem run_ask (t : ι → X → Bool) (i : ι) (k : Bool → Tree ι Bool Y) (c : X) :
    ∀ j, run t (stratPolicy (.ask i k)) c (j + 1) =
      t i c :: run t (stratPolicy (k (t i c))) c j
  | 0 => by
      rw [run_succ_inl (i := i) (by rfl)]; rfl
  | j + 1 => by
      have ih := run_ask t i k c j
      cases h : stratPolicy (k (t i c)) (run t (stratPolicy (k (t i c))) c j) with
      | inl i' =>
          rw [run_succ_inl (i := i') (by rw [ih]; exact h), ih, run_succ_inl h]; rfl
      | inr y =>
          rw [run_succ_inr (y := y) (by rw [ih]; exact h), ih, run_succ_inr h]

theorem stratPolicy_settles (t : ι → X → Bool) (R : X → Y → Prop) :
    ∀ (σ : Tree ι Bool Y) (A : Set ι) (n : ℕ) (Δ : Set X), σ.Within A n → settles R t σ Δ →
      ∀ c ∈ Δ, ∃ y, stratPolicy σ (run t (stratPolicy σ) c n) = .inr y ∧
        ∀ c' ∈ Δ, run t (stratPolicy σ) c' n = run t (stratPolicy σ) c n → R c' y
  | .done y, _, n, Δ, _, hs => fun c _ =>
      ⟨y, rfl, fun c' hc' _ => hs c' hc'⟩
  | .ask _ _, _, 0, _, hw, _ => hw.elim
  | .ask i k, A, n + 1, Δ, hw, hs => fun c hc => by
      obtain ⟨y, hy, hall⟩ := stratPolicy_settles t R (k (t i c)) A n (cell t Δ i (t i c))
        (hw.2 _) (hs _) c ⟨hc, rfl⟩
      refine ⟨y, ?_, fun c' hc' hrec => ?_⟩
      · rw [run_ask]; exact hy
      · rw [run_ask, run_ask] at hrec
        obtain ⟨hb, htail⟩ := List.cons.inj hrec
        rw [hb] at htail
        exact hall c' ⟨hc', hb⟩ htail

theorem exists_closed_policy_of_settleable {R : X → Y → Prop} {t : ι → X → Bool} {A : Set ι}
    {n : ℕ} {Γ : Set X} (h : Settleable R t A n Γ) :
    ∃ p : Closure.Policy ι Y, SettlesEventually R t p Γ ∧ (∀ c ∈ Γ, Stopped t p c n) ∧ ClosedOn t p Γ := by
  obtain ⟨σ, hw, hs⟩ := h
  have key := stratPolicy_settles t R σ A n Γ hw hs
  have hstop : ∀ c ∈ Γ, Stopped t (stratPolicy σ) c n := fun c hc =>
    let ⟨y, hy, _⟩ := key c hc; ⟨y, hy⟩
  refine ⟨stratPolicy σ, fun c hc => ?_, hstop, closedOn_of_uniform_bound hstop⟩
  obtain ⟨y, hy, hall⟩ := key c hc
  exact ⟨n, y, hy, hall⟩

theorem exists_settleable_iff_closed_policy [Inhabited Y] {R : X → Y → Prop}
    {t : ι → X → Bool} {Γ : Set X} :
    (∃ n, Settleable R t Set.univ n Γ) ↔
      ∃ p : Closure.Policy ι Y, SettlesEventually R t p Γ ∧ ClosedOn t p Γ := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨p, hs, -, hc⟩ := exists_closed_policy_of_settleable h
    exact ⟨p, hs, hc⟩
  · rintro ⟨p, hs, hc⟩
    obtain ⟨K, -, hK⟩ := settleable_of_closed (A := Set.univ) (fun _ _ _ => trivial) hs hc
    exact ⟨K, hK⟩

/-! ## `ClosedOn` is strictly weaker than `ClosedLitOn` -/

namespace Examples.LiteralClosure

def t (_ : Unit) (c : Bool) : Bool := c
def p : Closure.Policy Unit Bool := fun _ => .inl ()

theorem run_eq (c : Bool) : ∀ k, run t p c k = List.replicate k c
  | 0 => rfl
  | k + 1 => by
      rw [run_succ_inl (i := ()) rfl, run_eq c k, List.replicate_succ']; rfl

theorem closedOn : ClosedOn t p Set.univ := by
  intro h hb
  obtain ⟨-, c, -, hc⟩ := hb 1
  refine ⟨c, trivial, fun k => ?_⟩
  obtain ⟨-, c', -, hc'⟩ := hb (max k 1)
  have h1 : run t p c' 1 = run t p c 1 := by
    rw [hc' 1 (le_max_right _ _), hc 1 le_rfl]
  rw [run_eq, run_eq] at h1
  simp only [List.replicate_one, List.cons.injEq, and_true] at h1
  rw [← h1]; exact hc' k (le_max_left _ _)

def h (k : ℕ) : List Bool := if k = 1 then [true] else List.replicate k false

theorem not_closedLitOn : ¬ ClosedLitOn t p Set.univ := by
  intro hl
  have hr : IsRunLit t p Set.univ h := fun k => by
    refine ⟨(fun y hy => by simp [p] at hy), ?_⟩
    by_cases hk : k = 1
    · exact ⟨true, trivial, by subst hk; rw [run_eq]; simp [h]⟩
    · exact ⟨false, trivial, by rw [run_eq]; simp [h, hk]⟩
  obtain ⟨c, -, hc⟩ := hl h hr
  have a := hc 1; have b := hc 2
  rw [run_eq] at a b
  simp [h] at a b
  subst a; simp at b

theorem closedOn_not_closedLitOn : ClosedOn t p Set.univ ∧ ¬ ClosedLitOn t p Set.univ :=
  ⟨closedOn, not_closedLitOn⟩

end Examples.LiteralClosure

end Cascade.Settling.Policies.BranchClosure
