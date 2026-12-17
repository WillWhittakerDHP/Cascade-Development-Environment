/-
Gen 9 recovery, portion A (records A10, F06, J03.1): the port-summary factorization of reach
across an assembly of blocks ("Book II 6.3" of the Gen 9 second draft), which Gen 9 left as paper +
random testing and recorded as an outstanding Lean result.

Mathlib only.  Blocks `B i`, local step relations `Rl i` inside their blocks, `R` their union.
A bearer is *shared* when it lies in two distinct blocks.  The port summary of block `i` is local
reach `(Rl i)*` restricted to shared bearers of `B i`; `PortStep` is the union of the summaries.
-/
import Mathlib.Logic.Relation

namespace Gen9Recovery.PortSummary

open Relation

variable {ι X : Type*}

/-- The union of the local relations. -/
def Glob (Rl : ι → X → X → Prop) (a b : X) : Prop := ∃ i, Rl i a b

/-- A bearer lying in two distinct blocks. -/
def Shared (B : ι → Set X) (p : X) : Prop := ∃ i j, i ≠ j ∧ p ∈ B i ∧ p ∈ B j

/-- The port summary of block `i`: local reach between shared bearers of the block. -/
def Port (B : ι → Set X) (Rl : ι → X → X → Prop) (i : ι) (p q : X) : Prop :=
  Shared B p ∧ Shared B q ∧ p ∈ B i ∧ q ∈ B i ∧ ReflTransGen (Rl i) p q

/-- One step of the summary graph: a port-summary pair of some block. -/
def PortStep (B : ι → Set X) (Rl : ι → X → X → Prop) (p q : X) : Prop := ∃ i, Port B Rl i p q

/-- The factorized form of reach. -/
def Factored (B : ι → Set X) (Rl : ι → X → X → Prop) (x y : X) : Prop :=
  x = y ∨ (∃ i, ReflTransGen (Rl i) x y) ∨
    ∃ i j p q, Shared B p ∧ Shared B q ∧ p ∈ B i ∧ q ∈ B j ∧
      ReflTransGen (Rl i) x p ∧ ReflTransGen (PortStep B Rl) p q ∧ ReflTransGen (Rl j) q y

theorem rtg_mono {r p : X → X → Prop} (hrp : ∀ a b, r a b → p a b) {a b : X}
    (h : ReflTransGen r a b) : ReflTransGen p a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hrp _ _ hs)

theorem local_le_glob {Rl : ι → X → X → Prop} {i : ι} {a b : X}
    (h : ReflTransGen (Rl i) a b) : ReflTransGen (Glob Rl) a b :=
  rtg_mono (fun _ _ hab => ⟨i, hab⟩) h

theorem port_le_glob {B : ι → Set X} {Rl : ι → X → X → Prop} {p q : X}
    (h : ReflTransGen (PortStep B Rl) p q) : ReflTransGen (Glob Rl) p q := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨i, _, _, _, _, hr⟩ := hs
    exact ih.trans (local_le_glob hr)

/-- The end of a nonempty local walk lies in the block. -/
theorem end_mem {B : ι → Set X} {Rl : ι → X → X → Prop}
    (hB : ∀ i a b, Rl i a b → a ∈ B i ∧ b ∈ B i) {i : ι} {a b : X}
    (h : ReflTransGen (Rl i) a b) : a = b ∨ b ∈ B i := by
  rcases h.cases_tail with h | ⟨c, _, hcb⟩
  · exact Or.inl h.symm
  · exact Or.inr (hB i c b hcb).2

/-- **Port-summary factorization.**  Reach across the assembly holds iff the endpoints are equal,
or one block's local relation carries the walk, or the walk leaves the first block at a shared
bearer, runs through port summaries only, and enters the last block at a shared bearer.  So reach
is a function of every block's port summary together with the local relations of the two end
blocks.  The hypothesis `hB` (local relations stay inside their blocks) is the only premise. -/
theorem reach_iff_factored [DecidableEq ι] {B : ι → Set X} {Rl : ι → X → X → Prop}
    (hB : ∀ i a b, Rl i a b → a ∈ B i ∧ b ∈ B i) (x y : X) :
    ReflTransGen (Glob Rl) x y ↔ Factored B Rl x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail z y _ hzy ih =>
      obtain ⟨k, hk⟩ := hzy
      have hzk : z ∈ B k := (hB k z y hk).1
      rcases ih with rfl | ⟨i, hi⟩ | ⟨i, j, p, q, hp, hq, hpi, hqj, hxp, hpq, hqz⟩
      · exact Or.inr (Or.inl ⟨k, ReflTransGen.single hk⟩)
      · by_cases hik : i = k
        · subst hik
          exact Or.inr (Or.inl ⟨i, hi.tail hk⟩)
        · rcases end_mem hB hi with rfl | hzi
          · exact Or.inr (Or.inl ⟨k, ReflTransGen.single hk⟩)
          · have hz : Shared B z := ⟨i, k, hik, hzi, hzk⟩
            exact Or.inr (Or.inr ⟨i, k, z, z, hz, hz, hzi, hzk, hi, ReflTransGen.refl,
              ReflTransGen.single hk⟩)
      · by_cases hjk : j = k
        · subst hjk
          exact Or.inr (Or.inr ⟨i, j, p, q, hp, hq, hpi, hqj, hxp, hpq, hqz.tail hk⟩)
        · rcases end_mem hB hqz with rfl | hzj
          · exact Or.inr (Or.inr ⟨i, k, p, q, hp, hq, hpi, hzk, hxp, hpq,
              ReflTransGen.single hk⟩)
          · have hz : Shared B z := ⟨j, k, hjk, hzj, hzk⟩
            exact Or.inr (Or.inr ⟨i, k, p, z, hp, hz, hpi, hzk, hxp,
              hpq.tail ⟨j, hq, hz, hqj, hzj, hqz⟩, ReflTransGen.single hk⟩)
  · rintro (rfl | ⟨i, hi⟩ | ⟨i, j, p, q, -, -, -, -, hxp, hpq, hqy⟩)
    · exact ReflTransGen.refl
    · exact local_le_glob hi
    · exact (local_le_glob hxp).trans ((port_le_glob hpq).trans (local_le_glob hqy))

/-- **Reuse.**  Two assemblies on the same blocks with the same port summaries, and the same local
reach in every block, have the same reach.  (Sharper: only the end blocks' local reach is read.) -/
theorem reach_congr [DecidableEq ι] {B : ι → Set X} {Rl Rl' : ι → X → X → Prop}
    (hB : ∀ i a b, Rl i a b → a ∈ B i ∧ b ∈ B i)
    (hB' : ∀ i a b, Rl' i a b → a ∈ B i ∧ b ∈ B i)
    (hloc : ∀ i a b, ReflTransGen (Rl i) a b ↔ ReflTransGen (Rl' i) a b) (x y : X) :
    ReflTransGen (Glob Rl) x y ↔ ReflTransGen (Glob Rl') x y := by
  have hport : ∀ p q, PortStep B Rl p q ↔ PortStep B Rl' p q := fun p q =>
    ⟨fun ⟨i, a, b, c, d, e⟩ => ⟨i, a, b, c, d, (hloc i p q).1 e⟩,
     fun ⟨i, a, b, c, d, e⟩ => ⟨i, a, b, c, d, (hloc i p q).2 e⟩⟩
  have hps : ∀ p q, ReflTransGen (PortStep B Rl) p q ↔ ReflTransGen (PortStep B Rl') p q :=
    fun p q => ⟨fun h => rtg_mono (fun a b hab => (hport a b).1 hab) h,
                fun h => rtg_mono (fun a b hab => (hport a b).2 hab) h⟩
  rw [reach_iff_factored hB, reach_iff_factored hB']
  unfold Factored
  simp only [hloc, hps]

/-! ### Membership and ports do not supply the summary

Blocks `{0,1}` and `{1,2}` on `Fin 3`.  In `R1` the second block carries `1 → 2`; in `R2` it
carries nothing.  Same blocks, hence the same shared bearers; different reach. -/

def Bex : Bool → Set (Fin 3)
  | false => fun x => x = 0 ∨ x = 1
  | true => fun x => x = 1 ∨ x = 2

def R1 : Bool → Fin 3 → Fin 3 → Prop
  | false, a, b => a = 0 ∧ b = 1
  | true, a, b => a = 1 ∧ b = 2

def R2 : Bool → Fin 3 → Fin 3 → Prop
  | false, a, b => a = 0 ∧ b = 1
  | true, _, _ => False

theorem mem_Bex_false (x : Fin 3) (h : x = 0 ∨ x = 1) : x ∈ Bex false := h
theorem mem_Bex_true (x : Fin 3) (h : x = 1 ∨ x = 2) : x ∈ Bex true := h

theorem R1_inside : ∀ i a b, R1 i a b → a ∈ Bex i ∧ b ∈ Bex i := by
  intro i a b h
  cases i with
  | false =>
    have h' : a = 0 ∧ b = 1 := h
    exact ⟨mem_Bex_false a (Or.inl h'.1), mem_Bex_false b (Or.inr h'.2)⟩
  | true =>
    have h' : a = 1 ∧ b = 2 := h
    exact ⟨mem_Bex_true a (Or.inl h'.1), mem_Bex_true b (Or.inr h'.2)⟩

theorem R2_inside : ∀ i a b, R2 i a b → a ∈ Bex i ∧ b ∈ Bex i := by
  intro i a b h
  cases i with
  | false =>
    have h' : a = 0 ∧ b = 1 := h
    exact ⟨mem_Bex_false a (Or.inl h'.1), mem_Bex_false b (Or.inr h'.2)⟩
  | true =>
    have h' : False := h
    exact h'.elim

theorem R1_reach : ReflTransGen (Glob R1) 0 2 := by
  have h01 : Glob R1 0 1 := ⟨false, (⟨rfl, rfl⟩ : (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1)⟩
  have h12 : Glob R1 1 2 := ⟨true, (⟨rfl, rfl⟩ : (1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2)⟩
  exact (ReflTransGen.single h01).tail h12

theorem R2_no_reach : ¬ ReflTransGen (Glob R2) 0 2 := by
  have key : ∀ a b : Fin 3, ReflTransGen (Glob R2) a b → a = 0 → b ≠ 2 := by
    intro a b hab
    induction hab with
    | refl => intro h0; rw [h0]; decide
    | @tail c d _ hs _ =>
      intro _ h2
      obtain ⟨i, hi⟩ := hs
      cases i with
      | false =>
        have h' : c = 0 ∧ d = 1 := hi
        have h12 : (1 : Fin 3) = 2 := h'.2.symm.trans h2
        exact absurd h12 (by decide)
      | true =>
        have h' : False := hi
        exact h'.elim
  exact fun h => key 0 2 h rfl rfl

/-- Same blocks, different reach: membership and port identity do not supply the summary. -/
theorem membership_not_summary :
    (∀ i a b, R1 i a b → a ∈ Bex i ∧ b ∈ Bex i) ∧ (∀ i a b, R2 i a b → a ∈ Bex i ∧ b ∈ Bex i) ∧
      ReflTransGen (Glob R1) 0 2 ∧ ¬ ReflTransGen (Glob R2) 0 2 :=
  ⟨R1_inside, R2_inside, R1_reach, R2_no_reach⟩

end Gen9Recovery.PortSummary

open Gen9Recovery.PortSummary in
#print axioms reach_iff_factored
open Gen9Recovery.PortSummary in
#print axioms reach_congr
open Gen9Recovery.PortSummary in
#print axioms membership_not_summary
