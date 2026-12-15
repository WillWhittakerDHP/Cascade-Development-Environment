import Mathlib
import Research.B067.Persistence
import Research.B067.Ledger
import Research.B067.Wall
import Research.B067.PositionWeights

/-!
# Critic probes for q6j7kkfz (B067, critic-1)

1. `sep_iff_nonconst`: `Sep π` is just "π is not constant" (H nonempty).
2. `ledger_eq_iff_violSrc_eq`: the fault ledger carries exactly the per-history set of charged
   sources `violSrc xs h`, nothing more (a rival, simpler description of the state).
3. `trans_AC_CA`: under the transmission rule, `[A, C]` and `[C, A]` have the same cost table for
   every `d`, yet after `B` they differ at `DDD` (the exchange witness §4 needs; the card's §2
   forgetting witness `[A, C]` vs `[A', C]` is not an exchange pair).
4. `wed_ACB_d34`: at `d = 3, 4` the Wednesday answers of `CAB` and `ACB` agree (`{false}`),
   contrary to the docstring of `Wall.wed_CAB_ACB` ("changes the present answer at d = 3,4,5,6").
5. `transSkip`: a delivery-grouping rule (runs computed after dropping contentless entries)
   keeps the CAB/ACB order effect but makes withdrawal equal deletion: the card's "exactly when
   the fault model groups by delivery" needs "and a contentless occurrence still breaks a group".
6. `primacy`: an additive, deterministic, pure-update rule whose increment depends only on the
   *set* of earlier reports (first report on a day is charged, later ones on that day are not).
   It has an order effect, forgets nothing, labels nothing at delivery, and is not a
   position-weight rule of §5 (`primacy_not_positional`).
-/

namespace B067.Critic

open B067.Persistence B067.Ledger B067.Wall

/-! ## 1. Sep is non-constancy -/

theorem sep_iff_nonconst {H α : Type*} [Nonempty H] (π : H → α) :
    Sep π ↔ ∃ h k, π h ≠ π k := by
  constructor
  · intro hs
    obtain ⟨h0⟩ := ‹Nonempty H›
    obtain ⟨k, hk⟩ := hs h0
    exact ⟨k, h0, hk⟩
  · rintro ⟨a, b, hab⟩ h
    by_cases ha : π a = π h
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩

/-! ## 2. The ledger is the charged-source map -/

section ledger
variable {H σ : Type*} [DecidableEq σ] (b : H → ℕ) (cost : σ → ℕ)

lemma covers_all_iff (xs : List (LReport H σ)) (h : H) (F : Finset σ) :
    (∀ r ∈ xs, Covers F h r) ↔ violSrc xs h ⊆ F := by
  constructor
  · intro hF s hs
    simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter] at hs
    obtain ⟨r, ⟨hr, hv⟩, rfl⟩ := hs
    exact hF r hr hv
  · intro hsub r hr hv
    apply hsub
    simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨r, ⟨hr, hv⟩, rfl⟩

lemma ledger_eq_ite (xs : List (LReport H σ)) (e : H × Finset σ) :
    ledger b cost xs e =
      if violSrc xs e.1 ⊆ e.2 then ((b e.1 + ∑ s ∈ e.2, cost s : ℕ) : WithTop ℕ) else ⊤ := by
  unfold ledger
  simp only [covers_all_iff]

/-- **Rival.** Two files have the same ledger iff they charge the same set of sources at every
history. The ledger is the map `h ↦ violSrc xs h`, nothing more. -/
theorem ledger_eq_iff_violSrc_eq (xs xs' : List (LReport H σ)) :
    ledger b cost xs = ledger b cost xs' ↔ violSrc xs = violSrc xs' := by
  constructor
  · intro he
    funext h
    have key : ∀ F, violSrc xs h ⊆ F ↔ violSrc xs' h ⊆ F := by
      intro F
      have := congrFun he (h, F)
      rw [ledger_eq_ite, ledger_eq_ite] at this
      constructor
      · intro hs
        by_contra hn
        rw [if_pos hs, if_neg hn] at this
        exact WithTop.coe_ne_top this
      · intro hs
        by_contra hn
        rw [if_neg hn, if_pos hs] at this
        exact WithTop.top_ne_coe this
    exact Finset.Subset.antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)
  · intro he
    funext e
    rw [ledger_eq_ite, ledger_eq_ite, he]

end ledger

/-! ## 3. The exchange witness under transmission -/

theorem trans_AC_CA (d : ℕ) :
    transmission d [A, C] = transmission d [C, A] ∧
      transmission d [A, C, B] DDD ≠ transmission d [C, A, B] DDD := by
  refine ⟨?_, ?_⟩
  · funext h
    simp only [transmission]
    congr 1
    revert h
    decide
  · simp only [transmission, show transPen [A, C, B] DDD = 6 by decide,
      show transPen [C, A, B] DDD = 3 by decide]
    omega

/-! ## 4. Wednesday answers at d = 3, 4 agree -/

theorem wed_ACB_d34 :
    (bestF (transmission 3 [A, C, B])).image wed = {false} ∧
    (bestF (transmission 4 [A, C, B])).image wed = {false} ∧
    (bestF (transmission 3 [C, A, B])).image wed = {false} ∧
    (bestF (transmission 4 [C, A, B])).image wed = {false} ∧
    bestF (transmission 3 [C, A, B]) ≠ bestF (transmission 3 [A, C, B]) ∧
    bestF (transmission 4 [C, A, B]) ≠ bestF (transmission 4 [A, C, B]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 5. Delivery grouping in which a contentless occurrence does not break a run -/

/-- Transmission computed on the log with contentless entries dropped. -/
def transSkip (d : ℕ) (xs : List Report) (h : H) : ℕ :=
  transmission d (xs.filter (fun r => r.content.isSome)) h

theorem transSkip_withdraw_eq_delete :
    transSkip 6 (withdrawAt 1 [A, C, B, X]) = transSkip 6 (deleteAt 1 [A, C, B, X]) := by
  funext h; revert h; decide

theorem transSkip_order_matters :
    (bestF (transSkip 6 [C, A, B])).image wed = {false} ∧
      (bestF (transSkip 6 [A, C, B])).image wed = {true} := by
  constructor <;> decide

/-! ## 6. Primacy: an order effect from a predecessor-set price -/

/-- Increment of report `r` after the set of earlier reports `S`: charged at its source cost if
violated, unless some earlier report (with content) spoke about the same day. -/
def primInc (S : List Report) (r : Report) (h : H) : ℕ :=
  match r.content with
  | none => 0
  | some (dy, _) =>
      if S.any (fun s => match s.content with | some (dy', _) => dy' == dy | none => false)
      then 0 else if r.viol h then r.src.cost else 0

/-- Primacy cost: sum of increments, each depending only on the earlier reports. -/
def primacyAux : List Report → List Report → H → ℕ
  | _, [], _ => 0
  | S, r :: rs, h => primInc S r h + primacyAux (r :: S) rs h

def primacy (xs : List Report) (h : H) : ℕ := primacyAux [] xs h

/-- The increment depends only on the set of earlier reports (membership), not their order. -/
theorem primInc_set {S S' : List Report} (hS : ∀ x, x ∈ S ↔ x ∈ S') (r : Report) (h : H) :
    primInc S r h = primInc S' r h := by
  unfold primInc
  cases r.content with
  | none => rfl
  | some p =>
    obtain ⟨dy, v⟩ := p
    have : (S.any fun s => match s.content with | some (dy', _) => dy' == dy | none => false) =
        (S'.any fun s => match s.content with | some (dy', _) => dy' == dy | none => false) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hS x).1 hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hS x).2 hx, e⟩⟩
    simp only [this]

/-- A Wednesday-wet logger report (contradicts `C` and `X`). -/
def W : Report := ⟨.L2, some (2, true)⟩

/-- Two contradicting Wednesday reports: the first read wins. -/
theorem primacy_order_effect_W :
    ans wed (primacy [C, W]) = {false} ∧ ans wed (primacy [W, C]) = {true} := by
  rw [ans_eq_image, ans_eq_image]
  constructor
  · have : (bestF (primacy [C, W])).image wed = {false} := by decide
    rw [this]; simp
  · have : (bestF (primacy [W, C])).image wed = {true} := by decide
    rw [this]; simp

/-- A contentless entry `Z` (a withdrawn report). -/
def Z : Report := C.withdraw

/-- Violation indicator as an integer. -/
def vZ (r : Report) (h : H) : ℤ := if r.viol h then 1 else 0

/-- **Primacy is not a position-weight rule.** No weights `w : Report → ℕ → ℤ` make
`primacy = Σᵢ w xᵢ i * v xᵢ h` on all logs: `[Z, W, C]` and `[C, W, Z]` put `W` at position 1
and the never-violated `Z` and the dry-correct `C` elsewhere, so at the dry Wednesday history the
position-weight costs agree, while primacy charges `W` in the first and not in the second. -/
theorem primacy_not_positional :
    ¬ ∃ w : Report → ℕ → ℤ, ∀ xs h, (primacy xs h : ℤ) = PositionWeights.cost w vZ h xs := by
  rintro ⟨w, hw⟩
  have e1 := hw [Z, W, C] DDD
  have e2 := hw [C, W, Z] DDD
  have p1 : primacy [Z, W, C] DDD = 3 := by decide
  have p2 : primacy [C, W, Z] DDD = 0 := by decide
  have v1 : vZ Z DDD = 0 := by decide
  have v2 : vZ W DDD = 1 := by decide
  have v3 : vZ C DDD = 0 := by decide
  simp only [PositionWeights.cost, PositionWeights.costFrom, p1, p2, v1, v2, v3] at e1 e2
  push_cast at e1 e2
  linarith

end B067.Critic
