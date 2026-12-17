import Research.B064.PoolingCertificates
import Research.B064.Additions

/-!
# Critic probes for zysrx2x6 (B064)

1. `OrigModel`: a verbatim copy of `PoolingChoices.Plan/run/Wins` (workspace
   pooling-choices-8fb31b) with a translation into `PoolingCertificates.Plan I Bool k`
   that commutes with `run` and `Wins`; hence the original `wins_iff` follows from
   `PoolingCertificates.wins_iff` (claim 4's "case B = all cases").
2. In the four-bay exactly-one background, order-1 agreement already forces equality of
   subfamilies, so every claim (in particular naming the survivor by the mark plan) is
   order-1 locally refutable there; the menu path bound `k * m + 1 = 5` is far from the
   order actually needed (upper bound, not exact).
-/

namespace PoolingCertificates.Critic

open PoolingCertificates

/-! ## 1. Fidelity of the copies -/

namespace OrigModel

variable {I : Type}

inductive Plan (I : Type) : ℕ → Type
  | name {k : ℕ} (i : I) : Plan I k
  | read {k : ℕ} (i : I) (next : Bool → Plan I k) : Plan I (k + 1)

def run {k : ℕ} (p : Plan I k) (x : I → Bool) : I :=
  match p with
  | .name i => i
  | .read i next => run (next (x i)) x

def Covers (d : ℕ) (F G : (I → Bool) → Prop) : Prop :=
  ∀ x, F x → ∀ s : Finset I, s.card ≤ d →
    ∃ y, G y ∧ ∀ i ∈ s, x i = y i

def Same (d : ℕ) (F G : (I → Bool) → Prop) : Prop :=
  Covers d F G ∧ Covers d G F

def Wins {k : ℕ} (p : Plan I k) (F : (I → Bool) → Prop) : Prop :=
  ∀ x, F x → x (run p x) = true

def tr {k : ℕ} : Plan I k → PoolingCertificates.Plan I Bool k
  | .name i => .name i
  | .read i next => .read i fun b => tr (next b)

theorem run_tr {k : ℕ} (p : Plan I k) (x : I → Bool) :
    PoolingCertificates.run (tr p) x = run p x := by
  induction p with
  | name i => rfl
  | read i next ih => simp only [tr, PoolingCertificates.run, run, ih]

theorem wins_tr {k : ℕ} (p : Plan I k) (F : (I → Bool) → Prop) :
    PoolingCertificates.Wins (tr p) F ↔ Wins p F := by
  simp only [PoolingCertificates.Wins, Certain, Succeeds, Wins, run_tr]

theorem same_iff {d : ℕ} {F G : (I → Bool) → Prop} :
    Same d F G ↔ PoolingCertificates.Same d F G := Iff.rfl

/-- The original `PoolingChoices.wins_iff`, recovered from the generalization. -/
theorem wins_iff_orig {k : ℕ} {F G : (I → Bool) → Prop} (h : Same (k + 1) F G)
    (p : Plan I k) : Wins p F ↔ Wins p G := by
  rw [← wins_tr, ← wins_tr]
  exact PoolingCertificates.wins_iff h (tr p)

end OrigModel

/-! ## 2. The exactly-one background: order 1 is already complete -/

namespace MarkOrder

open PoolingCertificates.Mark

theorem locallyRefutable_one (C : Case (Fin 4) Bool → Prop) :
    LocallyRefutable 1 ExactlyOne C := by
  intro x hx hC
  obtain ⟨j, rfl⟩ := exactlyOne_eq hx
  refine ⟨{j}, by simp, fun y hy hCy ha => hC ?_⟩
  obtain ⟨j', rfl⟩ := exactlyOne_eq hy
  have h := ha j (by simp)
  have : j' = j := by simpa [e, eq_comm] using h
  subst this
  exact hCy

/-- Naming the survivor by the mark plan: preserved by order-1 agreement among
exactly-one subfamilies (the menu bound gives only order 5). -/
theorem mark_wins_order1 {F G : Family (Fin 4) Bool} (hF : F ≤ ExactlyOne)
    (hG : G ≤ ExactlyOne) (h : Same 1 F G) :
    MWins ev plan F ↔ MWins ev plan G :=
  (invariant_certain_iff 1 ExactlyOne _).mpr (locallyRefutable_one _) F G hF hG h

/-- The menu bound for the mark, as cited: order `2 * 2 + 1`. -/
theorem mark_menu_bound {F G : Family (Fin 4) Bool} (h : Same (2 * 2 + 1) F G) :
    MWins ev plan F ↔ MWins ev plan G :=
  menu_wins_iff (B := fun _ => True) supp_supported supp_card (fun _ _ => trivial)
    (fun _ _ => trivial) h plan

end MarkOrder

/-! ## 3. Necessity of the background restriction in claim 1:
order-1 agreement among arbitrary families does not preserve `MWins plan`
(the two families leave the exactly-one background). -/

namespace Background

open PoolingCertificates.Mark

/-- All-false case. -/
def z : Case (Fin 4) Bool := fun _ => false

/-- F = {e 0, e 1}; G = F ∪ {all-false}. Same order-1 record; G leaves the background. -/
def F : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1
def G : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1 ∨ x = z

theorem same1 : Same 1 F G := by
  constructor
  · intro x hx s _
    exact ⟨x, by rcases hx with h | h <;> simp [G, h], fun _ _ => rfl⟩
  · intro x hx s hs
    rcases hx with h | h | h
    · exact ⟨x, Or.inl h, fun _ _ => rfl⟩
    · exact ⟨x, Or.inr h, fun _ _ => rfl⟩
    · subst h
      have hs1 := Finset.card_le_one.mp hs
      by_cases h0 : (0 : Fin 4) ∈ s
      · refine ⟨e 1, Or.inr rfl, fun i hi => ?_⟩
        have : i = 0 := hs1 i hi 0 h0
        subst this; decide
      · refine ⟨e 0, Or.inl rfl, fun i hi => ?_⟩
        have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
        simp [z, e, hi0]

theorem F_wins : MWins ev plan F := by
  intro x hx
  rcases hx with rfl | rfl <;> decide

theorem G_not_wins : ¬ MWins ev plan G := by
  intro h
  have := h z (Or.inr (Or.inr rfl))
  revert this; decide

end Background

end PoolingCertificates.Critic
