import Mathlib
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import CascadeMemory.Correspondence.Presentations.Transfer

/-!
# Local exchange of reports and permutation invariance up to future equivalence

A total deterministic update `δ : S → X → S` (states `S`, reports `X`), extended to lists by
`foldl` (`Cascade.Withdrawal.Ledgers.EntryLedger.runOps`), and a diagnosis `D : S → α`.  Future equivalence
`EntryLedger.Fut δ D Set.univ s t` says that `s` and `t` give the same diagnosis after every list
of further reports; it is an equivalence and a congruence (`fut_equivalence`, `fut_univ_runOps`).

* `perm_futEq`: local exchange (up to future equivalence) of `Y`-reports at every state of a set `R` that is closed
  under `Y`-reports gives future equivalence for every permutation of a list of `Y`-reports, from any state of `R`.
  With `fut_univ_runOps` the same holds for a block of `Y`-reports before an arbitrary suffix, and after any prefix that
  leads into `R`.  The states reachable from a given one are closed under all reports (`reachable_closed`).
* `exchangeOn_iff_perm`: on a set closed under `Y`-reports, local exchange is equivalent to permutation invariance.
* `exchangeOn_union`: if `Y`-reports exchange up to later `Y`-reports, new `Z`-reports commute with them, and the
  `Z`-reports exchange among themselves, then all reports exchange up to all later reports.
* `perm_invariant_iff_exchangeOn`: with the whole log as state, an answer computed from the log in any way is the same
  for all orders of the reports exactly if any two reports exchange, up to future equivalence, at every log.
* `AppendLog.diag_exchange_not_enough`, `AppendLog.initial_exchange_not_enough`: exchange judged by the present
  diagnosis, or at the initial state alone, is not enough.
-/

namespace Cascade.Dynamics.FutureEquivalence.Exchange

variable {S X α : Type*}

open Withdrawal.Ledgers.EntryLedger (Fut runOps runOps_append runOps_cons fut_equivalence fut_univ_runOps)

/-- A set of states closed under every report. -/
def ClosedUnder (δ : S → X → S) (R : Set S) : Prop := ∀ s ∈ R, ∀ x, δ s x ∈ R

theorem ClosedUnder.runMem {δ : S → X → S} {R : Set S} (hR : ClosedUnder δ R) {s : S}
    (hs : s ∈ R) (xs : List X) : runOps δ s xs ∈ R := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (hR s hs x)

/-- The states reachable from `s₀`. -/
def Reachable (δ : S → X → S) (s₀ : S) : Set S := {s | ∃ xs, runOps δ s₀ xs = s}

theorem start_mem_reachable (δ : S → X → S) (s₀ : S) : s₀ ∈ Reachable δ s₀ := ⟨[], rfl⟩

theorem reachable_closed (δ : S → X → S) (s₀ : S) : ClosedUnder δ (Reachable δ s₀) := by
  rintro _ ⟨xs, rfl⟩ x
  exact ⟨xs ++ [x], by rw [runOps_append]; rfl⟩

/-- Local exchange of `Y`-reports, up to future equivalence, at every state of `R`. -/
def ExchangeOn (δ : S → X → S) (D : S → α) (R : Set S) (Y : Set X) : Prop :=
  ∀ s ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, Fut δ D Set.univ (δ (δ s x) y) (δ (δ s y) x)

section Exchange

variable {δ : S → X → S} {D : S → α} {R : Set S} {Y Z : Set X}

theorem perm_futEq (hR : ∀ s ∈ R, ∀ x ∈ Y, δ s x ∈ R) (hex : ExchangeOn δ D R Y)
    {xs xs' : List X} (hp : xs.Perm xs') (hY : ∀ x ∈ xs, x ∈ Y) :
    ∀ s ∈ R, Fut δ D Set.univ (runOps δ s xs) (runOps δ s xs') := by
  intro s hs
  induction hp generalizing s with
  | nil => exact (fut_equivalence _).refl _
  | cons x _ ih => exact ih (fun a ha => hY a (.tail _ ha)) _ (hR s hs x (hY x (.head _)))
  | swap x y l => exact fut_univ_runOps (hex s hs y (hY y (by simp)) x (hY x (by simp))) l
  | trans h₁ _ ih₁ ih₂ =>
    exact (fut_equivalence _).trans (ih₁ hY s hs) (ih₂ (fun a ha => hY a (h₁.mem_iff.2 ha)) s hs)

theorem exchangeOn_iff_perm (hR : ∀ s ∈ R, ∀ x ∈ Y, δ s x ∈ R) :
    ExchangeOn δ D R Y ↔
      ∀ s ∈ R, ∀ xs xs' : List X, xs.Perm xs' → (∀ x ∈ xs, x ∈ Y) →
        Fut δ D Set.univ (runOps δ s xs) (runOps δ s xs') :=
  ⟨fun hex s hs _ _ hp hY => perm_futEq hR hex hp hY s hs, fun h s hs x hx y hy =>
    h s hs [x, y] [y, x] (.swap y x []) (by simp [hx, hy])⟩

theorem exchangeOn_union (hR : ClosedUnder δ R) (hYZ : Y ∪ Z = Set.univ)
    (hY : ∀ s ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, Fut δ D Y (δ (δ s x) y) (δ (δ s y) x))
    (hc : ∀ s ∈ R, ∀ x ∈ Y, ∀ z ∈ Z, δ (δ s x) z = δ (δ s z) x) (hZ : ExchangeOn δ D R Z) :
    ExchangeOn δ D R Set.univ := by
  have mem (x : X) : x ∈ Y ∨ x ∈ Z := hYZ.symm.subset trivial
  have key {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (w : List X) : ∀ v : List X, (∀ a ∈ v, a ∈ Y) → ∀ s ∈ R,
      D (runOps δ (runOps δ (δ (δ s x) y) v) w) = D (runOps δ (runOps δ (δ (δ s y) x) v) w) := by
    have comm {z : X} (hz : z ∈ Z) (v : List X) : (∀ a ∈ v, a ∈ Y) → ∀ s ∈ R,
        δ (runOps δ s v) z = runOps δ (δ s z) v := by
      induction v with
      | nil => exact fun _ _ _ => rfl
      | cons a v ih =>
        intro hv s hs
        rw [runOps_cons, runOps_cons, ih (fun b hb => hv b (.tail _ hb)) _ (hR s hs a), hc s hs a (hv a (.head _)) z hz]
    induction w with
    | nil => exact fun v hv s hs => hY s hs x hx y hy v hv
    | cons z w ih =>
      intro v hv s hs
      rcases mem z with hz | hz
      · have := ih (v ++ [z]) (by simpa [or_imp, forall_and] using ⟨hv, hz⟩) s hs
        rwa [runOps_append, runOps_append] at this
      · have h {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) :
            δ (runOps δ (δ (δ s a) b) v) z = runOps δ (δ (δ (δ s z) a) b) v := by
          rw [comm hz v hv _ (hR _ (hR s hs a) b), hc _ (hR s hs a) b hb z hz, hc s hs a ha z hz]
        rw [runOps_cons, runOps_cons, h hx hy, h hy hx]
        exact ih v hv _ (hR s hs z)
  intro s hs x _ y _
  rcases mem x with hx | hx <;> rcases mem y with hy | hy
  · exact fun w _ => key hx hy w [] (by simp) s hs
  · exact hc s hs x hx y hy ▸ (fut_equivalence _).refl _
  · exact hc s hs y hy x hx ▸ (fut_equivalence _).refl _
  · exact hZ s hs x hx y hy

end Exchange

theorem runOps_append_log (s w : List X) :
    runOps (fun s x => s ++ [x]) s w = s ++ w := by
  induction w generalizing s with
  | nil => simp
  | cons x w ih => exact (ih _).trans (by simp)

theorem perm_invariant_iff_exchangeOn (F : List X → α) :
    (∀ s t : List X, s.Perm t → F s = F t) ↔ ExchangeOn (fun s x => s ++ [x]) F Set.univ Set.univ := by
  constructor
  · intro h s _ x _ y _ w _
    simp only [runOps_append_log, List.append_assoc]
    exact h _ _ (.append_left s (.append_right w (.swap y x [])))
  · intro h s t hp
    simpa [runOps_append_log] using
      perm_futEq (fun _ _ _ _ => trivial) h hp (fun _ _ => trivial) [] trivial [] (by simp)

/-! ## Separating examples: the state is the whole log of Boolean reports. -/

namespace AppendLog

/-- Append the report to the log. -/
def δ : List Bool → Bool → List Bool := fun s x => s ++ [x]

theorem run_eq (s ys : List Bool) : runOps δ s ys = s ++ ys :=
  runOps_append_log s ys

/-- The first report, once at least three reports are in. -/
def Dfirst (s : List Bool) : Option Bool := if 3 ≤ s.length then s.head? else none

theorem diag_exchange_not_enough :
    (∀ s : List Bool, ∀ x y : Bool, Dfirst (δ (δ s x) y) = Dfirst (δ (δ s y) x)) ∧
    [true, false].Perm [false, true] ∧
    ¬ Fut δ Dfirst Set.univ (runOps δ [] [true, false]) (runOps δ [] [false, true]) ∧
    Dfirst (runOps δ [] ([true, false] ++ [true])) ≠ Dfirst (runOps δ [] ([false, true] ++ [true])) := by
  refine ⟨?_, List.Perm.swap false true [], ?_, ?_⟩
  · intro s x y
    cases s <;> simp [Dfirst, δ]
  · intro h
    have := h [true] (by simp)
    simp [δ, Dfirst] at this
  · simp [δ, Dfirst]

/-- The third report, if any. -/
def Dthird (s : List Bool) : Option Bool := s[2]?

theorem initial_exchange_not_enough :
    (∀ x y : Bool, Fut δ Dthird Set.univ (δ (δ [] x) y) (δ (δ [] y) x)) ∧
    [true] ∈ Reachable δ [] ∧
    ¬ Fut δ Dthird Set.univ (δ (δ [true] true) false) (δ (δ [true] false) true) ∧
    [true, true, false].Perm [true, false, true] ∧
    ¬ Fut δ Dthird Set.univ (runOps δ [] [true, true, false]) (runOps δ [] [true, false, true]) := by
  refine ⟨?_, ⟨[true], rfl⟩, ?_, by decide, ?_⟩
  · intro x y ys _
    simp [run_eq, δ, Dthird]
  · intro h
    have := h [] (by simp)
    simp [δ, Dthird] at this
  · intro h
    have := h [] (by simp)
    simp [δ, Dthird] at this

end AppendLog

end Cascade.Dynamics.FutureEquivalence.Exchange
