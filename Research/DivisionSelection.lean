import Research.DutyDivision

/-!
# Selecting a division: which compliant histories a window-local division can keep (B057)

Builds on B055's `B055.DutyDivision.division` (exp:71f0da6c…, imported unchanged) and the
local hull `RR18.LocalHull.H` (card am6vc59s).

A duty assignment `D` is *adequate* for `(Γ, W, circ, Owed)` on windows `u` when it is
window-local, sound on `Γ` for `W`, and *covering*: every owed circumstance `c ∈ Owed` is met
by some compliant admitted history (`x ∈ Γ ∩ ⋂ D` with `circ x = c`).

* `selection`: an adequate `D` exists iff some `S ⊆ Γ ∩ W` covers `Owed` and has
  `Γ ∩ H u S ⊆ W`.
* `compliant_hull_subset`, `hullClosed_compliant`, `HullClosed.inter`: the compliant set of a
  window-local assignment is hull-closed in `Γ`; hull-closed sets are closed under `∩`.
* Examples: `TwoPumps` (T2), `SharedChoice` (T3), `Parity` (T4).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace B057.DivisionSelection

open RR18.LocalHull B055.DutyDivision

section General

variable {ι J Cir : Type} {X : ι → Type} (u : J → Set ι)

/-- Every owed circumstance is met by a compliant admitted history. -/
def Covering (Γ : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir) (Owed : Set Cir)
    (D : J → Set (∀ i, X i)) : Prop :=
  ∀ c ∈ Owed, ∃ x ∈ Γ ∩ ⋂ j, D j, circ x = c

/-- Adequate: window-local, sound, covering. -/
def Adequate (Γ W : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir) (Owed : Set Cir)
    (D : J → Set (∀ i, X i)) : Prop :=
  WindowLocal u D ∧ Sound Γ W D ∧ Covering Γ circ Owed D

/-- `S` is hull-closed in `Γ`. -/
def HullClosed (Γ S : Set (∀ i, X i)) : Prop := S ⊆ Γ ∧ Γ ∩ H u S ⊆ S

theorem hull_mono {S T : Set (∀ i, X i)} (h : S ⊆ T) : H u S ⊆ H u T := by
  intro x hx j
  obtain ⟨d, hd, hxd⟩ := hx j
  exact ⟨d, h hd, hxd⟩

/-- A history that agrees, on each window, with some compliant history is compliant. -/
theorem mem_iInter_of_agree {D : J → Set (∀ i, X i)} (hD : WindowLocal u D) {x : ∀ i, X i}
    (hx : ∀ j, ∃ c ∈ ⋂ j, D j, AgreeOn (u j) x c) : x ∈ ⋂ j, D j :=
  Set.mem_iInter.2 fun j => by
    obtain ⟨c, hc, h⟩ := hx j
    exact (hD j x c h).2 (Set.mem_iInter.1 hc j)

/-- **The compliant set of a window-local assignment is closed under the hull.** -/
theorem compliant_hull_subset {Γ : Set (∀ i, X i)} {D : J → Set (∀ i, X i)}
    (hD : WindowLocal u D) : Γ ∩ H u (Γ ∩ ⋂ j, D j) ⊆ ⋂ j, D j :=
  fun _ hx => hull_subset_of_clears (G := Γ ∩ ⋂ j, D j) u hD (fun _ hy => hy.2) hx.2

theorem hullClosed_compliant {Γ : Set (∀ i, X i)} {D : J → Set (∀ i, X i)}
    (hD : WindowLocal u D) : HullClosed u Γ (Γ ∩ ⋂ j, D j) :=
  ⟨Set.inter_subset_left, fun _ hx => ⟨hx.1, compliant_hull_subset u hD hx⟩⟩

/-- **The intersection of two hull-closed subsets of `Γ` is hull-closed.** -/
theorem HullClosed.inter {Γ S T : Set (∀ i, X i)} (hS : HullClosed u Γ S)
    (hT : HullClosed u Γ T) : HullClosed u Γ (S ∩ T) :=
  ⟨fun _ hx => hS.1 hx.1, fun _ hx =>
    ⟨hS.2 ⟨hx.1, hull_mono u Set.inter_subset_left hx.2⟩,
     hT.2 ⟨hx.1, hull_mono u Set.inter_subset_right hx.2⟩⟩⟩

/-- **Selection theorem.** An adequate assignment exists iff some selection `S ⊆ Γ ∩ W`
covering `Owed` has `Γ ∩ H u S ⊆ W`. -/
theorem selection (Γ W : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir) (Owed : Set Cir) :
    (∃ D : J → Set (∀ i, X i), Adequate u Γ W circ Owed D) ↔
      ∃ S ⊆ Γ ∩ W, (∀ c ∈ Owed, ∃ s ∈ S, circ s = c) ∧ Γ ∩ H u S ⊆ W := by
  constructor
  · rintro ⟨D, hD, hS, hC⟩
    refine ⟨Γ ∩ ⋂ j, D j, fun _ hx => ⟨hx.1, hS hx⟩, hC, ?_⟩
    exact (division u Γ W _).1 ⟨D, hD, fun _ hy => hy.2, hS⟩
  · rintro ⟨S, hSsub, hcov, hH⟩
    refine ⟨canon u S, windowLocal_canon u S, ?_, ?_⟩
    · rw [Sound, iInter_canon]; exact hH
    · intro c hc
      obtain ⟨s, hs, rfl⟩ := hcov c hc
      exact ⟨s, ⟨(hSsub hs).1, by rw [iInter_canon]; exact subset_hull u S hs⟩, rfl⟩

/-- The compliant set of an adequate assignment is a selection as in `selection`. -/
theorem compliant_selection {Γ W : Set (∀ i, X i)} {circ : (∀ i, X i) → Cir} {Owed : Set Cir}
    {D : J → Set (∀ i, X i)} (h : Adequate u Γ W circ Owed D) :
    (Γ ∩ ⋂ j, D j) ⊆ Γ ∩ W ∧ HullClosed u Γ (Γ ∩ ⋂ j, D j) :=
  ⟨fun _ hx => ⟨hx.1, h.2.1 hx⟩, hullClosed_compliant u h.1⟩

theorem sound_mono {Γ W W' : Set (∀ i, X i)} {D : J → Set (∀ i, X i)} (hW : W ⊆ W')
    (h : Sound Γ W D) : Sound Γ W' D := fun _ hx => hW (h hx)

theorem windowLocal_mono {u' : J → Set ι} (huu : ∀ j, u j ⊆ u' j) {D : J → Set (∀ i, X i)}
    (h : WindowLocal u D) : WindowLocal u' D :=
  fun j x y hxy => h j x y fun i hi => hxy i (huu j hi)

theorem adequate_mono {u' : J → Set ι} (huu : ∀ j, u j ⊆ u' j) {Γ W W' : Set (∀ i, X i)}
    (hW : W ⊆ W') {circ : (∀ i, X i) → Cir} {Owed : Set Cir} {D : J → Set (∀ i, X i)}
    (h : Adequate u Γ W circ Owed D) : Adequate u' Γ W' circ Owed D :=
  ⟨windowLocal_mono u huu h.1, sound_mono hW h.2.1, h.2.2⟩

/-- Compliance with a pointwise intersection is compliance with both. -/
theorem compliant_inter (Γ : Set (∀ i, X i)) (D₁ D₂ : J → Set (∀ i, X i)) :
    Γ ∩ ⋂ j, (D₁ j ∩ D₂ j) = (Γ ∩ ⋂ j, D₁ j) ∩ (Γ ∩ ⋂ j, D₂ j) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun h => ⟨⟨h.1, fun j => (h.2 j).1⟩, h.1, fun j => (h.2 j).2⟩,
    fun h => ⟨h.1.1, fun j => ⟨h.1.2 j, h.2.2 j⟩⟩⟩

end General

/-! ## T2: two pumps -/

namespace TwoPumps

/-- Readiness and delivery of pumps `A` and `B`. -/
inductive Coord | rA | rB | dA | dB
  deriving DecidableEq

abbrev Hist := Coord → Bool

/-- `mk a b c d` is the history `(rA, rB, dA, dB) = (a, b, c, d)`. -/
def mk (a b c d : Bool) : Hist
  | .rA => a | .rB => b | .dA => c | .dB => d

@[simp] theorem mk_rA (a b c d : Bool) : mk a b c d .rA = a := rfl
@[simp] theorem mk_rB (a b c d : Bool) : mk a b c d .rB = b := rfl
@[simp] theorem mk_dA (a b c d : Bool) : mk a b c d .dA = c := rfl
@[simp] theorem mk_dB (a b c d : Bool) : mk a b c d .dB = d := rfl

theorem exists_mk (x : Hist) : ∃ a b c d, x = mk a b c d :=
  ⟨x .rA, x .rB, x .dA, x .dB, by funext i; cases i <;> rfl⟩

/-- Split a history into its four bits. -/
macro "hist_cases " x:ident : tactic =>
  `(tactic| (obtain ⟨a, b, c, d, h⟩ := exists_mk $x
             subst h
             cases a <;> cases b <;> cases c <;> cases d))

inductive Pump | A | B
  deriving DecidableEq

/-- Admitted: someone is ready, and only a ready pump delivers. -/
def Γ : Set Hist :=
  {x | (x .rA = true ∨ x .rB = true) ∧ (x .dA = true → x .rA = true) ∧ (x .dB = true → x .rB = true)}

def circ (x : Hist) : Bool × Bool := (x .rA, x .rB)

/-- The three readiness pairs with at least one pump ready. -/
def Owed : Set (Bool × Bool) := {p | p.1 = true ∨ p.2 = true}

def Exactly : Set Hist := {x | xor (x .dA) (x .dB) = true}
def AtLeast : Set Hist := {x | x .dA = true ∨ x .dB = true}

def own : Pump → Set Coord
  | .A => {.rA, .dA}
  | .B => {.rB, .dB}

def asym : Pump → Set Coord
  | .A => {.rA, .dA}
  | .B => {.rA, .rB, .dB}

def full : Pump → Set Coord
  | .A => {.rA, .rB, .dA}
  | .B => {.rA, .rB, .dB}

/-- Agreement of two concrete histories on a concrete window. -/
macro "agree_tac" : tactic =>
  `(tactic| (intro i hi; cases i <;> simp [own, asym, full] at hi ⊢))

theorem exactly_subset_atLeast : Exactly ⊆ AtLeast := by
  intro x; hist_cases x <;> simp [Exactly, AtLeast]

theorem own_subset_full (j : Pump) : own j ⊆ full j := by
  cases j <;> intro i hi <;> simp only [own, full, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢ <;> tauto

theorem asym_subset_full (j : Pump) : asym j ⊆ full j := by
  cases j <;> intro i hi <;> simp only [asym, full, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢ <;> tauto

/-! ### Pinning lemmas: what `Γ`, the service and the readiness pair force -/

theorem pin_ex_10 (x : Hist) (hΓ : x ∈ Γ) (hW : x ∈ Exactly) (h : circ x = (true, false)) :
    x = mk true false true false := by
  revert hΓ hW h; hist_cases x <;> simp [Γ, Exactly, circ]

theorem pin_ex_01 (x : Hist) (hΓ : x ∈ Γ) (hW : x ∈ Exactly) (h : circ x = (false, true)) :
    x = mk false true false true := by
  revert hΓ hW h; hist_cases x <;> simp [Γ, Exactly, circ]

theorem pin_ex_11A (x : Hist) (hW : x ∈ Exactly) (ha : x .rA = true) (hb : x .rB = true)
    (hd : x .dA = true) : x = mk true true true false := by
  revert hW ha hb hd; hist_cases x <;> simp [Exactly]

theorem pin_ex_11B (x : Hist) (hW : x ∈ Exactly) (ha : x .rA = true) (hb : x .rB = true)
    (hd : x .dB = true) : x = mk true true false true := by
  revert hW ha hb hd; hist_cases x <;> simp [Exactly]

theorem pin_ex_noA (x : Hist) (hΓ : x ∈ Γ) (hW : x ∈ Exactly) (ha : x .rA = true)
    (hd : x .dA = false) : x = mk true true false true := by
  revert hΓ hW ha hd; hist_cases x <;> simp [Γ, Exactly]

theorem pin_al_01 (x : Hist) (hΓ : x ∈ Γ) (hW : x ∈ AtLeast) (h : circ x = (false, true)) :
    x = mk false true false true := by
  revert hΓ hW h; hist_cases x <;> simp [Γ, AtLeast, circ]

/-! ### Divisions -/

/-- A is primary: A delivers iff ready; B delivers iff ready and A is not. -/
def primaryA : Pump → Set Hist
  | .A => {x | x .dA = x .rA}
  | .B => {x | x .dB = (x .rB && !x .rA)}

/-- B is primary. -/
def primaryB : Pump → Set Hist
  | .A => {x | x .dA = (x .rA && !x .rB)}
  | .B => {x | x .dB = x .rB}

/-- Each delivers whenever ready. -/
def each : Pump → Set Hist
  | .A => {x | x .rA = true → x .dA = true}
  | .B => {x | x .rB = true → x .dB = true}

/-- Lax, A-covering: A delivers when ready; B must deliver when ready alone. -/
def laxA : Pump → Set Hist
  | .A => {x | x .rA = true → x .dA = true}
  | .B => {x | (x .rB && !x .rA) = true → x .dB = true}

/-- Lax, B-covering. -/
def laxB : Pump → Set Hist
  | .A => {x | (x .rA && !x .rB) = true → x .dA = true}
  | .B => {x | x .rB = true → x .dB = true}

theorem windowLocal_primaryA : WindowLocal asym primaryA := by
  intro j x y h; cases j
  · simp only [primaryA, Set.mem_setOf_eq, h .rA (by simp [asym]), h .dA (by simp [asym])]
  · simp only [primaryA, Set.mem_setOf_eq, h .rA (by simp [asym]), h .rB (by simp [asym]),
      h .dB (by simp [asym])]

theorem windowLocal_primaryB : WindowLocal full primaryB := by
  intro j x y h; cases j
  · simp only [primaryB, Set.mem_setOf_eq, h .rA (by simp [full]), h .rB (by simp [full]),
      h .dA (by simp [full])]
  · simp only [primaryB, Set.mem_setOf_eq, h .rB (by simp [full]), h .dB (by simp [full])]

theorem windowLocal_each : WindowLocal own each := by
  intro j x y h; cases j
  · simp only [each, Set.mem_setOf_eq, h .rA (by simp [own]), h .dA (by simp [own])]
  · simp only [each, Set.mem_setOf_eq, h .rB (by simp [own]), h .dB (by simp [own])]

theorem windowLocal_laxA : WindowLocal full laxA := by
  intro j x y h; cases j
  · simp only [laxA, Set.mem_setOf_eq, h .rA (by simp [full]), h .dA (by simp [full])]
  · simp only [laxA, Set.mem_setOf_eq, h .rA (by simp [full]), h .rB (by simp [full]),
      h .dB (by simp [full])]

theorem windowLocal_laxB : WindowLocal full laxB := by
  intro j x y h; cases j
  · simp only [laxB, Set.mem_setOf_eq, h .rA (by simp [full]), h .rB (by simp [full]),
      h .dA (by simp [full])]
  · simp only [laxB, Set.mem_setOf_eq, h .rB (by simp [full]), h .dB (by simp [full])]

theorem sound_primaryA : Sound Γ Exactly primaryA := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, Exactly, primaryA]

theorem sound_primaryB : Sound Γ Exactly primaryB := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, Exactly, primaryB]

theorem sound_each : Sound Γ AtLeast each := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, AtLeast, each]

theorem sound_laxA : Sound Γ AtLeast laxA := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, AtLeast, laxA]

theorem sound_laxB : Sound Γ AtLeast laxB := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, AtLeast, laxB]

theorem covering_primaryA : Covering Γ circ Owed primaryA := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [Owed] at hc
  · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryA]⟩, rfl⟩
  · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryA]⟩, rfl⟩
  · exact ⟨mk true true true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryA]⟩, rfl⟩

theorem covering_primaryB : Covering Γ circ Owed primaryB := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [Owed] at hc
  · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryB]⟩, rfl⟩
  · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryB]⟩, rfl⟩
  · exact ⟨mk true true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryB]⟩, rfl⟩

theorem covering_each : Covering Γ circ Owed each := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [Owed] at hc
  · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [each]⟩, rfl⟩
  · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [each]⟩, rfl⟩
  · exact ⟨mk true true true true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [each]⟩, rfl⟩

theorem covering_laxA : Covering Γ circ Owed laxA := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [Owed] at hc
  · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxA]⟩, rfl⟩
  · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxA]⟩, rfl⟩
  · exact ⟨mk true true true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxA]⟩, rfl⟩

theorem covering_laxB : Covering Γ circ Owed laxB := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [Owed] at hc
  · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxB]⟩, rfl⟩
  · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxB]⟩, rfl⟩
  · exact ⟨mk true true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxB]⟩, rfl⟩

/-! ### (a) Exactly, own windows: no adequate division -/

theorem exactly_own_none : ¬ ∃ D : Pump → Set Hist, Adequate own Γ Exactly circ Owed D := by
  rintro ⟨D, hL, hS, hC⟩
  obtain ⟨c, hc, hcc⟩ := hC (true, false) (by simp [Owed])
  obtain ⟨c', hc', hcc'⟩ := hC (false, true) (by simp [Owed])
  obtain rfl := pin_ex_10 c hc.1 (hS hc) hcc
  obtain rfl := pin_ex_01 c' hc'.1 (hS hc') hcc'
  have hz : mk true true true true ∈ ⋂ j, D j := mem_iInter_of_agree own hL fun j => by
    cases j
    · exact ⟨_, hc.2, by agree_tac⟩
    · exact ⟨_, hc'.2, by agree_tac⟩
  have := hS ⟨by simp [Γ], hz⟩
  simp [Exactly] at this

/-! ### (b) Exactly, asymmetric windows: A primary exists and is forced -/

theorem adequate_primaryA_asym : Adequate asym Γ Exactly circ Owed primaryA :=
  ⟨windowLocal_primaryA, sound_primaryA, covering_primaryA⟩

theorem exactly_asym_exists : ∃ D : Pump → Set Hist, Adequate asym Γ Exactly circ Owed D :=
  ⟨primaryA, adequate_primaryA_asym⟩

/-- **A is primary is forced** on the asymmetric windows. -/
theorem exactly_asym_forced (D : Pump → Set Hist) (hD : Adequate asym Γ Exactly circ Owed D) :
    (∀ x ∈ Γ ∩ ⋂ j, D j, x .rA = true → x .dA = true) ∧
    (∀ x ∈ Γ ∩ ⋂ j, D j, x .rA = true → x .rB = true → x .dB = false) := by
  obtain ⟨hL, hS, hC⟩ := hD
  have h1 : ∀ x ∈ Γ ∩ ⋂ j, D j, x .rA = true → x .dA = true := by
    intro x hx hxa
    by_contra hxd
    rw [Bool.not_eq_true] at hxd
    obtain rfl := pin_ex_noA x hx.1 (hS hx) hxa hxd
    obtain ⟨c, hc, hcc⟩ := hC (true, false) (by simp [Owed])
    obtain rfl := pin_ex_10 c hc.1 (hS hc) hcc
    have hz : mk true true true true ∈ ⋂ j, D j := mem_iInter_of_agree asym hL fun j => by
      cases j
      · exact ⟨_, hc.2, by agree_tac⟩
      · exact ⟨_, hx.2, by agree_tac⟩
    have := hS ⟨by simp [Γ], hz⟩
    simp [Exactly] at this
  refine ⟨h1, fun x hx hxa _ => ?_⟩
  have hW := hS hx
  have hd := h1 x hx hxa
  revert hW hd; simp only [Exactly, Set.mem_setOf_eq]
  cases x .dA <;> cases x .dB <;> simp

/-! ### (c) Exactly, full windows: two primaries, no keeping both, intersection fails -/

theorem adequate_primaryA_full : Adequate full Γ Exactly circ Owed primaryA :=
  adequate_mono asym asym_subset_full subset_rfl adequate_primaryA_asym

theorem adequate_primaryB_full : Adequate full Γ Exactly circ Owed primaryB :=
  ⟨windowLocal_primaryB, sound_primaryB, covering_primaryB⟩

theorem primaryA_keeps : mk true true true false ∈ Γ ∩ ⋂ j, primaryA j :=
  ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryA]⟩

theorem primaryB_keeps : mk true true false true ∈ Γ ∩ ⋂ j, primaryB j :=
  ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [primaryB]⟩

/-- **No adequate division keeps both alternatives** (full windows, Exactly). -/
theorem exactly_full_not_both :
    ¬ ∃ D : Pump → Set Hist, Adequate full Γ Exactly circ Owed D ∧
      (∃ x ∈ Γ ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ Γ ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, ⟨hL, hS, -⟩, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  obtain rfl := pin_ex_11A x (hS hx) hxa hxb hxd
  obtain rfl := pin_ex_11B y (hS hy) hya hyb hyd
  have hz : mk true true true true ∈ ⋂ j, D j := mem_iInter_of_agree full hL fun j => by
    cases j
    · exact ⟨_, hx.2, by agree_tac⟩
    · exact ⟨_, hy.2, by agree_tac⟩
  have := hS ⟨by simp [Γ], hz⟩
  simp [Exactly] at this

/-- The pointwise intersection of the two primaries is not covering. -/
theorem not_covering_primary_inter :
    ¬ Covering Γ circ Owed (fun j => primaryA j ∩ primaryB j) := by
  intro h
  obtain ⟨x, ⟨-, hx⟩, hc⟩ := h (true, true) (by simp [Owed])
  have hA := Set.mem_iInter.1 hx .A
  simp only [circ, Prod.mk.injEq] at hc
  obtain ⟨ha, hb⟩ := hc
  simp [primaryA, primaryB, ha, hb] at hA

/-! ### (d) AtLeast, own windows -/

theorem adequate_each_own : Adequate own Γ AtLeast circ Owed each :=
  ⟨windowLocal_each, sound_each, covering_each⟩

/-- Every adequate division on the own windows excludes the satisfactory `(1,1,1,0)`. -/
theorem atLeast_own_excludes (D : Pump → Set Hist) (hD : Adequate own Γ AtLeast circ Owed D) :
    mk true true true false ∉ ⋂ j, D j := by
  obtain ⟨hL, hS, hC⟩ := hD
  intro hx
  obtain ⟨c, hc, hcc⟩ := hC (false, true) (by simp [Owed])
  obtain rfl := pin_al_01 c hc.1 (hS hc) hcc
  have hz : mk false true false false ∈ ⋂ j, D j := mem_iInter_of_agree own hL fun j => by
    cases j
    · exact ⟨_, hc.2, by agree_tac⟩
    · exact ⟨_, hx, by agree_tac⟩
  have := hS ⟨by simp [Γ], hz⟩
  simp [AtLeast] at this

theorem mk1110_mem : mk true true true false ∈ Γ ∩ AtLeast := ⟨by simp [Γ], by simp [AtLeast]⟩

/-- No exact division of AtLeast on the own windows. -/
theorem atLeast_own_no_exact :
    ¬ ∃ D : Pump → Set Hist, WindowLocal own D ∧ Γ ∩ ⋂ j, D j = Γ ∩ AtLeast := by
  rintro ⟨D, hL, hEq⟩
  have hS : Sound Γ AtLeast D := fun x hx => by rw [hEq] at hx; exact hx.2
  have hC : Covering Γ circ Owed D := by
    intro c hc
    obtain ⟨s, hs, hsc⟩ := covering_each c hc
    exact ⟨s, by rw [hEq]; exact ⟨hs.1, sound_each hs⟩, hsc⟩
  have h := mk1110_mem
  rw [← hEq] at h
  exact atLeast_own_excludes D ⟨hL, hS, hC⟩ h.2

/-- The same, as a failure of hull-closedness. -/
theorem atLeast_own_not_hullClosed : ¬ (Γ ∩ H own (Γ ∩ AtLeast) ⊆ AtLeast) := by
  rw [← exact_division]; exact atLeast_own_no_exact

/-! ### (e) AtLeast, full windows -/

theorem adequate_laxA_full : Adequate full Γ AtLeast circ Owed laxA :=
  ⟨windowLocal_laxA, sound_laxA, covering_laxA⟩

theorem adequate_laxB_full : Adequate full Γ AtLeast circ Owed laxB :=
  ⟨windowLocal_laxB, sound_laxB, covering_laxB⟩

theorem laxA_keeps : mk true true true false ∈ Γ ∩ ⋂ j, laxA j :=
  ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxA]⟩

theorem laxB_keeps : mk true true false true ∈ Γ ∩ ⋂ j, laxB j :=
  ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [laxB]⟩

/-- No adequate division keeps both `(1,1,1,0)` and `(1,1,0,1)` (full windows, AtLeast). -/
theorem atLeast_full_not_both :
    ¬ ∃ D : Pump → Set Hist, Adequate full Γ AtLeast circ Owed D ∧
      mk true true true false ∈ ⋂ j, D j ∧ mk true true false true ∈ ⋂ j, D j := by
  rintro ⟨D, ⟨hL, hS, -⟩, hx, hy⟩
  have hz : mk true true false false ∈ ⋂ j, D j := mem_iInter_of_agree full hL fun j => by
    cases j
    · exact ⟨_, hy, by agree_tac⟩
    · exact ⟨_, hx, by agree_tac⟩
  have := hS ⟨by simp [Γ], hz⟩
  simp [AtLeast] at this

theorem adequate_each_full : Adequate full Γ AtLeast circ Owed each :=
  adequate_mono own own_subset_full subset_rfl adequate_each_own

/-- "Both deliver when both ready" is the pointwise intersection of the two lax divisions. -/
theorem laxA_inter_laxB : (fun j => laxA j ∩ laxB j) = each := by
  funext j; ext x; cases j <;> hist_cases x <;> simp [laxA, laxB, each]

theorem each_both_deliver (x : Hist) (hx : x ∈ Γ ∩ ⋂ j, each j) (ha : x .rA = true)
    (hb : x .rB = true) : x .dA = true ∧ x .dB = true :=
  ⟨Set.mem_iInter.1 hx.2 .A ha, Set.mem_iInter.1 hx.2 .B hb⟩

end TwoPumps

/-! ## T3: shared choice -/

namespace SharedChoice

open TwoPumps (Pump)

inductive Coord | rA | rB | dA | dB | kA | kB
  deriving DecidableEq

abbrev Hist := Coord → Bool

def mk (a b c d e f : Bool) : Hist
  | .rA => a | .rB => b | .dA => c | .dB => d | .kA => e | .kB => f

@[simp] theorem mk_rA (a b c d e f : Bool) : mk a b c d e f .rA = a := rfl
@[simp] theorem mk_rB (a b c d e f : Bool) : mk a b c d e f .rB = b := rfl
@[simp] theorem mk_dA (a b c d e f : Bool) : mk a b c d e f .dA = c := rfl
@[simp] theorem mk_dB (a b c d e f : Bool) : mk a b c d e f .dB = d := rfl
@[simp] theorem mk_kA (a b c d e f : Bool) : mk a b c d e f .kA = e := rfl
@[simp] theorem mk_kB (a b c d e f : Bool) : mk a b c d e f .kB = f := rfl

theorem exists_mk (x : Hist) : ∃ a b c d e f, x = mk a b c d e f :=
  ⟨x .rA, x .rB, x .dA, x .dB, x .kA, x .kB, by funext i; cases i <;> rfl⟩

/-- Admitted without the law: `kA`, `kB` free. -/
def Γ0 : Set Hist :=
  {x | (x .rA = true ∨ x .rB = true) ∧ (x .dA = true → x .rA = true) ∧ (x .dB = true → x .rB = true)}

/-- Admitted with the law `kA = kB`. -/
def ΓLaw : Set Hist := Γ0 ∩ {x | x .kA = x .kB}

def circ (x : Hist) : Bool × Bool := (x .rA, x .rB)

def Exactly : Set Hist := {x | xor (x .dA) (x .dB) = true}

def win : Pump → Set Coord
  | .A => {.rA, .rB, .dA, .kA}
  | .B => {.rA, .rB, .dB, .kB}

/-- Follow the leader bit: when both are ready, A delivers iff `kA`, B iff `¬kB`. -/
def leader : Pump → Set Hist
  | .A => {x | x .dA = (x .rA && (!x .rB || x .kA))}
  | .B => {x | x .dB = (x .rB && (!x .rA || !x .kB))}

theorem windowLocal_leader : WindowLocal win leader := by
  intro j x y h; cases j
  · simp only [leader, Set.mem_setOf_eq, h .rA (by simp [win]), h .rB (by simp [win]),
      h .dA (by simp [win]), h .kA (by simp [win])]
  · simp only [leader, Set.mem_setOf_eq, h .rA (by simp [win]), h .rB (by simp [win]),
      h .dB (by simp [win]), h .kB (by simp [win])]

theorem sound_leader : Sound ΓLaw Exactly leader := by
  rintro x ⟨hΓ, hD⟩
  have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
  clear hD; revert hΓ hA hB
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_mk x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [ΓLaw, Γ0, Exactly, leader]

theorem covering_leader : Covering ΓLaw circ TwoPumps.Owed leader := by
  rintro ⟨a, b⟩ hc; cases a <;> cases b
  · simp [TwoPumps.Owed] at hc
  · exact ⟨mk false true false true false false, ⟨by simp [ΓLaw, Γ0], Set.mem_iInter.2 fun j => by cases j <;> simp [leader]⟩, rfl⟩
  · exact ⟨mk true false true false false false, ⟨by simp [ΓLaw, Γ0], Set.mem_iInter.2 fun j => by cases j <;> simp [leader]⟩, rfl⟩
  · exact ⟨mk true true true false true true, ⟨by simp [ΓLaw, Γ0], Set.mem_iInter.2 fun j => by cases j <;> simp [leader]⟩, rfl⟩

/-- **With the law `kA = kB`**, an adequate division keeps both alternatives. -/
theorem law_keeps_both :
    ∃ D : Pump → Set Hist, Adequate win ΓLaw Exactly circ TwoPumps.Owed D ∧
      mk true true true false true true ∈ ΓLaw ∩ ⋂ j, D j ∧
      mk true true false true false false ∈ ΓLaw ∩ ⋂ j, D j :=
  ⟨leader, ⟨windowLocal_leader, sound_leader, covering_leader⟩,
    ⟨by simp [ΓLaw, Γ0], Set.mem_iInter.2 fun j => by cases j <;> simp [leader]⟩,
    ⟨by simp [ΓLaw, Γ0], Set.mem_iInter.2 fun j => by cases j <;> simp [leader]⟩⟩

theorem pin_11A (x : Hist) (hW : x ∈ Exactly) (ha : x .rA = true) (hb : x .rB = true)
    (hd : x .dA = true) : x = mk true true true false (x .kA) (x .kB) := by
  revert hW ha hb hd
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_mk x
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Exactly]

theorem pin_11B (x : Hist) (hW : x ∈ Exactly) (ha : x .rA = true) (hb : x .rB = true)
    (hd : x .dB = true) : x = mk true true false true (x .kA) (x .kB) := by
  revert hW ha hb hd
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_mk x
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Exactly]

/-- **Without the law**, no adequate division keeps both alternatives. -/
theorem noLaw_not_both :
    ¬ ∃ D : Pump → Set Hist, Adequate win Γ0 Exactly circ TwoPumps.Owed D ∧
      (∃ x ∈ Γ0 ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ Γ0 ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, ⟨hL, hS, -⟩, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  have ex := pin_11A x (hS hx) hxa hxb hxd
  have ey := pin_11B y (hS hy) hya hyb hyd
  have hx2 := hx.2; have hy2 := hy.2
  rw [ex] at hx2; rw [ey] at hy2
  have hz : mk true true true true (x .kA) (y .kB) ∈ ⋂ j, D j := mem_iInter_of_agree win hL fun j => by
    cases j
    · exact ⟨_, hx2, by intro i hi; cases i <;> simp [win] at hi ⊢⟩
    · exact ⟨_, hy2, by intro i hi; cases i <;> simp [win] at hi ⊢⟩
  have := hS ⟨by simp [Γ0], hz⟩
  simp [Exactly] at this

end SharedChoice

/-! ## T4: two switches and a light (parity) -/

namespace Parity

inductive Coord | s1 | s2 | L
  deriving DecidableEq

abbrev Hist := Coord → Bool

def mk (a b c : Bool) : Hist
  | .s1 => a | .s2 => b | .L => c

@[simp] theorem mk_s1 (a b c : Bool) : mk a b c .s1 = a := rfl
@[simp] theorem mk_s2 (a b c : Bool) : mk a b c .s2 = b := rfl
@[simp] theorem mk_L (a b c : Bool) : mk a b c .L = c := rfl

theorem exists_mk (x : Hist) : ∃ a b c, x = mk a b c :=
  ⟨x .s1, x .s2, x .L, by funext i; cases i <;> rfl⟩

/-- The light shows the parity of the switches. -/
def W : Set Hist := {x | x .L = xor (x .s1) (x .s2)}

def circ (x : Hist) : Bool × Bool := (x .s1, x .s2)

theorem pin (x : Hist) (a b : Bool) (hW : x ∈ W) (h : circ x = (a, b)) : x = mk a b (xor a b) := by
  revert hW h
  obtain ⟨a', b', c', rfl⟩ := exists_mk x
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases c' <;> simp [W, circ]

/-- **No window sees both switches ⇒ no adequate division**, for any family of windows. -/
theorem no_adequate {J : Type} (u : J → Set Coord) (hu : ∀ j, ¬ (Coord.s1 ∈ u j ∧ Coord.s2 ∈ u j)) :
    ¬ ∃ D : J → Set Hist, Adequate u Set.univ W circ Set.univ D := by
  rintro ⟨D, hL, hS, hC⟩
  obtain ⟨c, hc, hcc⟩ := hC (true, false) trivial
  obtain ⟨c', hc', hcc'⟩ := hC (false, true) trivial
  obtain rfl := pin c true false (hS hc) hcc
  obtain rfl := pin c' false true (hS hc') hcc'
  have hz : mk false false true ∈ ⋂ j, D j := mem_iInter_of_agree u hL fun j => by
    by_cases h1 : Coord.s1 ∈ u j
    · refine ⟨_, hc'.2, ?_⟩
      intro i hi; cases i
      · rfl
      · exact absurd ⟨h1, hi⟩ (hu j)
      · rfl
    · refine ⟨_, hc.2, ?_⟩
      intro i hi; cases i
      · exact absurd hi h1
      · rfl
      · rfl
  have := hS ⟨trivial, hz⟩
  simp [W] at this

/-- One window `{s1, s2, L}`. -/
def wholeWin : Unit → Set Coord := fun _ => {.s1, .s2, .L}

/-- **With a window seeing both switches and the light, an adequate division exists.** -/
theorem adequate_whole : Adequate wholeWin Set.univ W circ Set.univ (fun _ => W) := by
  refine ⟨fun _ x y h => ?_, fun x hx => Set.mem_iInter.1 hx.2 (), ?_⟩
  · simp only [W, Set.mem_setOf_eq, h .s1 (by simp [wholeWin]), h .s2 (by simp [wholeWin]),
      h .L (by simp [wholeWin])]
  · rintro ⟨a, b⟩ -
    exact ⟨mk a b (xor a b), ⟨trivial, Set.mem_iInter.2 fun _ => by simp [W]⟩, rfl⟩

theorem exists_adequate_whole : ∃ D : Unit → Set Hist, Adequate wholeWin Set.univ W circ Set.univ D :=
  ⟨_, adequate_whole⟩

end Parity

end B057.DivisionSelection

#print axioms B057.DivisionSelection.selection
#print axioms B057.DivisionSelection.compliant_hull_subset
#print axioms B057.DivisionSelection.HullClosed.inter
#print axioms B057.DivisionSelection.TwoPumps.exactly_own_none
#print axioms B057.DivisionSelection.TwoPumps.exactly_asym_forced
#print axioms B057.DivisionSelection.TwoPumps.exactly_full_not_both
#print axioms B057.DivisionSelection.TwoPumps.not_covering_primary_inter
#print axioms B057.DivisionSelection.TwoPumps.atLeast_own_excludes
#print axioms B057.DivisionSelection.TwoPumps.atLeast_own_not_hullClosed
#print axioms B057.DivisionSelection.TwoPumps.atLeast_full_not_both
#print axioms B057.DivisionSelection.TwoPumps.laxA_inter_laxB
#print axioms B057.DivisionSelection.SharedChoice.law_keeps_both
#print axioms B057.DivisionSelection.SharedChoice.noLaw_not_both
#print axioms B057.DivisionSelection.Parity.no_adequate
#print axioms B057.DivisionSelection.Parity.exists_adequate_whole
