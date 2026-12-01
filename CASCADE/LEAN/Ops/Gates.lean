import Ops.Link

/-!
# Ops.Gates — gates compiled over bearer-level variables, polarity, and monotone extremes

A gate of the reduced view mentions attributes of *fixed* descriptions only (the supported
class, `Ops.Class`).  Each atom `attr a d v` then speaks about the bearer-level variable `(a, b_d)`:
either the admitted premises settle it (`const`), or it is one of the `g` unsettled variables and
is read from bit `i` of a mask (`var i`, negated when `v = false`).

`cg_mono` — **monotone extremes**: if every variable occurs with one polarity only (*unate*), then
moving a mask towards each variable's enabling value can only switch edges on.  Hence some mask
gives a route iff the all-enabling mask does, and some mask gives no route iff the all-disabling
mask does (`Ops.Direct`).  This is the polarity condition under which two evaluations replace
`2^g`.  It is a solving plan, proved here; it is not a reduction of the organization.
-/

namespace Ops
open Cascade Prep Reduce Costed

/-- A gate over mask bits. -/
inductive CGate where
  | const (b : Bool)
  | var (i : Nat)
  | not (g : CGate)
  | and (g h : CGate)
  | or (g h : CGate)
  deriving Repr, Inhabited

def CGate.size : CGate → Nat
  | .const _ => 1
  | .var _ => 1
  | .not g => g.size + 1
  | .and g h => g.size + h.size + 1
  | .or g h => g.size + h.size + 1

def cgEval (m : Nat) : CGate → Bool
  | .const b => b
  | .var i => m.testBit i
  | .not g => !cgEval m g
  | .and g h => cgEval m g && cgEval m h
  | .or g h => cgEval m g || cgEval m h

/-- Counted evaluation: one step per node. -/
def cgEvalC (m : Nat) : CGate → Costed Bool
  | .const b => ⟨b, 1⟩
  | .var i => ⟨m.testBit i, 1⟩
  | .not g => let r := cgEvalC m g; ⟨!r.val, r.work + 1⟩
  | .and g h => let r := cgEvalC m g; let s := cgEvalC m h; ⟨r.val && s.val, r.work + s.work + 1⟩
  | .or g h => let r := cgEvalC m g; let s := cgEvalC m h; ⟨r.val || s.val, r.work + s.work + 1⟩

@[simp] theorem cgEvalC_val (m : Nat) : ∀ g : CGate, (cgEvalC m g).val = cgEval m g
  | .const _ => rfl
  | .var _ => rfl
  | .not g => by simp [cgEvalC, cgEval, cgEvalC_val m g]
  | .and g h => by simp [cgEvalC, cgEval, cgEvalC_val m g, cgEvalC_val m h]
  | .or g h => by simp [cgEvalC, cgEval, cgEvalC_val m g, cgEvalC_val m h]

@[simp] theorem cgEvalC_work (m : Nat) : ∀ g : CGate, (cgEvalC m g).work = g.size
  | .const _ => rfl
  | .var _ => rfl
  | .not g => by simp [cgEvalC, CGate.size, cgEvalC_work m g]
  | .and g h => by simp [cgEvalC, CGate.size, cgEvalC_work m g, cgEvalC_work m h]
  | .or g h => by simp [cgEvalC, CGate.size, cgEvalC_work m g, cgEvalC_work m h]

/-! ## Atoms and sizes of source gates -/

def _root_.Prep.Gate.atoms : Gate → List (Nat × Nat × Bool)
  | .always => []
  | .attr a d v => [(a, d, v)]
  | .not g => g.atoms
  | .and g h => g.atoms ++ h.atoms
  | .or g h => g.atoms ++ h.atoms

def _root_.Prep.Gate.gsize : Gate → Nat
  | .always => 1
  | .attr _ _ _ => 1
  | .not g => g.gsize + 1
  | .and g h => g.gsize + h.gsize + 1
  | .or g h => g.gsize + h.gsize + 1

theorem _root_.Prep.Gate.atoms_length_le (g : Gate) : g.atoms.length ≤ g.gsize := by
  induction g with
  | always => simp [Gate.atoms]
  | attr _ _ _ => simp [Gate.atoms, Gate.gsize]
  | not g ih => simp only [Gate.atoms, Gate.gsize]; omega
  | and g h ihg ihh => simp only [Gate.atoms, Gate.gsize, List.length_append]; omega
  | or g h ihg ihh => simp only [Gate.atoms, Gate.gsize, List.length_append]; omega

theorem _root_.Prep.Gate.mem_descs_of_atom {g : Gate} {a d : Nat} {v : Bool} (h : (a, d, v) ∈ g.atoms) :
    d ∈ g.descs := by
  induction g with
  | always => simp [Gate.atoms] at h
  | attr a' d' v' => simp only [Gate.atoms, List.mem_singleton, Prod.mk.injEq] at h; simp [Gate.descs, h.2.1]
  | not g ih => exact ih h
  | and g k ihg ihk =>
    simp only [Gate.atoms, List.mem_append] at h
    simp only [Gate.descs, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ihg h)
    · exact Or.inr (ihk h)
  | or g k ihg ihk =>
    simp only [Gate.atoms, List.mem_append] at h
    simp only [Gate.descs, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ihg h)
    · exact Or.inr (ihk h)

/-! ## Compilation against fixed bearers, settled variables and the variable list -/

/-- Settled bearer-level values, first match. -/
def stLookup (SL : List ((Nat × Nat) × Bool)) (k : Nat × Nat) : Option Bool :=
  (SL.find? (fun p => p.1 == k)).map Prod.snd

/-- Compile one gate. `fb d` is the fixed bearer of `d`, if any. -/
def compile (fb : Nat → Option Nat) (SL : List ((Nat × Nat) × Bool)) (U : List (Nat × Nat)) :
    Gate → CGate
  | .always => .const true
  | .attr a d v =>
    match fb d with
    | none => .const false
    | some b =>
      match stLookup SL (a, b) with
      | some w => .const (w == v)
      | none => if v then .var (U.idxOf (a, b)) else .not (.var (U.idxOf (a, b)))
  | .not g => .not (compile fb SL U g)
  | .and g h => .and (compile fb SL U g) (compile fb SL U h)
  | .or g h => .or (compile fb SL U g) (compile fb SL U h)

/-- Counted compilation: per atom, a fixed-bearer read (1), a scan of the settled list and of
the variable list; per connective, 1. -/
def compileC (fb : Nat → Option Nat) (SL : List ((Nat × Nat) × Bool)) (U : List (Nat × Nat))
    (g : Gate) : Costed CGate :=
  ⟨compile fb SL U g, g.gsize * (SL.length + U.length + 4)⟩

theorem compile_size (fb : Nat → Option Nat) (SL : List ((Nat × Nat) × Bool)) (U : List (Nat × Nat)) :
    ∀ g : Gate, (compile fb SL U g).size ≤ 2 * g.gsize
  | .always => by simp [compile, CGate.size, Gate.gsize]
  | .attr a d v => by
    simp only [compile, Gate.gsize]
    split
    · simp [CGate.size]
    · split
      · simp [CGate.size]
      · split <;> simp [CGate.size]
  | .not g => by simp only [compile, CGate.size, Gate.gsize]; have := compile_size fb SL U g; omega
  | .and g h => by
    simp only [compile, CGate.size, Gate.gsize]
    have := compile_size fb SL U g; have := compile_size fb SL U h; omega
  | .or g h => by
    simp only [compile, CGate.size, Gate.gsize]
    have := compile_size fb SL U g; have := compile_size fb SL U h; omega

/-- **Compilation is exact** in a world that agrees with the fixed bearers, the settled values and
the mask on the gate's atoms. -/
theorem compile_correct (fb : Nat → Option Nat) (SL : List ((Nat × Nat) × Bool))
    (U : List (Nat × Nat)) (W : World) (m : Nat) :
    ∀ g : Gate,
      (∀ a d v, (a, d, v) ∈ g.atoms → ∃ b, fb d = some b ∧ W.ref d = some b ∧
        (∀ w, stLookup SL (a, b) = some w → W.val a b = w) ∧
        (stLookup SL (a, b) = none → (a, b) ∈ U ∧ W.val a b = m.testBit (U.idxOf (a, b)))) →
      (g.Holds W ↔ cgEval m (compile fb SL U g) = true)
  | .always, _ => by simp [Gate.Holds, compile, cgEval]
  | .attr a d v, h => by
    obtain ⟨b, hfb, hr, hs, hu⟩ := h a d v (by simp [Gate.atoms])
    simp only [Gate.Holds, compile, hfb]
    have href : (∃ b', W.ref d = some b' ∧ W.val a b' = v) ↔ W.val a b = v := by
      constructor
      · rintro ⟨b', hb', hv⟩; rw [hr] at hb'; cases hb'; exact hv
      · intro hv; exact ⟨b, hr, hv⟩
    rw [href]
    cases hst : stLookup SL (a, b) with
    | some w =>
      simp only [cgEval, beq_iff_eq]
      rw [hs w hst]
    | none =>
      obtain ⟨_, hv⟩ := hu hst
      rw [hv]
      cases v <;> simp [cgEval]
  | .not g, h => by
    simp only [Gate.Holds, compile, cgEval, Bool.not_eq_true']
    rw [compile_correct fb SL U W m g h]
    simp
  | .and g k, h => by
    simp only [Gate.Holds, compile, cgEval, Bool.and_eq_true]
    rw [compile_correct fb SL U W m g (fun a d v hm => h a d v (by simp [Gate.atoms, hm])),
      compile_correct fb SL U W m k (fun a d v hm => h a d v (by simp [Gate.atoms, hm]))]
  | .or g k, h => by
    simp only [Gate.Holds, compile, cgEval, Bool.or_eq_true]
    rw [compile_correct fb SL U W m g (fun a d v hm => h a d v (by simp [Gate.atoms, hm])),
      compile_correct fb SL U W m k (fun a d v hm => h a d v (by simp [Gate.atoms, hm]))]

/-! ## Polarity and monotonicity -/

/-- Variable occurrences with their polarity (`true` = positive). -/
def cgOcc (pol : Bool) : CGate → List (Nat × Bool)
  | .const _ => []
  | .var i => [(i, pol)]
  | .not g => cgOcc (!pol) g
  | .and g h => cgOcc pol g ++ cgOcc pol h
  | .or g h => cgOcc pol g ++ cgOcc pol h

theorem cgOcc_length_le : ∀ (pol : Bool) (g : CGate), (cgOcc pol g).length ≤ g.size
  | _, .const _ => by simp [cgOcc]
  | _, .var _ => by simp [cgOcc, CGate.size]
  | pol, .not g => by simp only [cgOcc, CGate.size]; have := cgOcc_length_le (!pol) g; omega
  | pol, .and g h => by
    simp only [cgOcc, CGate.size, List.length_append]
    have := cgOcc_length_le pol g; have := cgOcc_length_le pol h; omega
  | pol, .or g h => by
    simp only [cgOcc, CGate.size, List.length_append]
    have := cgOcc_length_le pol g; have := cgOcc_length_le pol h; omega

/-- `m ⊑ m'` relative to a set of occurrences: positive variables may only switch on, negative
variables only off. -/
def MaskLE (occ : List (Nat × Bool)) (m m' : Nat) : Prop :=
  ∀ i, ((i, true) ∈ occ → m.testBit i = true → m'.testBit i = true) ∧
       ((i, false) ∈ occ → m'.testBit i = true → m.testBit i = true)

/-- **Monotonicity**: moving the mask up in the polarity order can only make a positively placed
gate true (and a negatively placed one false). -/
theorem cg_mono {occ : List (Nat × Bool)} {m m' : Nat} (hle : MaskLE occ m m') :
    ∀ (pol : Bool) (g : CGate), (∀ o ∈ cgOcc pol g, o ∈ occ) →
      (pol = true → cgEval m g = true → cgEval m' g = true) ∧
      (pol = false → cgEval m' g = true → cgEval m g = true)
  | _, .const b, _ => ⟨fun _ h => h, fun _ h => h⟩
  | pol, .var i, h => by
    have hi := h (i, pol) (by simp [cgOcc])
    cases pol
    · exact ⟨(fun h => by cases h), fun _ hv => (hle i).2 hi hv⟩
    · exact ⟨fun _ hv => (hle i).1 hi hv, (fun h => by cases h)⟩
  | pol, .not g, h => by
    have ih := cg_mono hle (!pol) g (by simpa [cgOcc] using h)
    simp only [cgEval, Bool.not_eq_true']
    cases pol
    · refine ⟨(fun h => by cases h), fun _ hv => ?_⟩
      cases e : cgEval m g
      · rfl
      · have := ih.1 rfl e; rw [this] at hv; cases hv
    · refine ⟨fun _ hv => ?_, (fun h => by cases h)⟩
      cases e : cgEval m' g
      · rfl
      · have := ih.2 rfl e; rw [this] at hv; cases hv
  | pol, .and g k, h => by
    have ihg := cg_mono hle pol g (fun o ho => h o (by simp [cgOcc, ho]))
    have ihk := cg_mono hle pol k (fun o ho => h o (by simp [cgOcc, ho]))
    simp only [cgEval, Bool.and_eq_true]
    exact ⟨fun hp hab => ⟨ihg.1 hp hab.1, ihk.1 hp hab.2⟩, fun hp hab => ⟨ihg.2 hp hab.1, ihk.2 hp hab.2⟩⟩
  | pol, .or g k, h => by
    have ihg := cg_mono hle pol g (fun o ho => h o (by simp [cgOcc, ho]))
    have ihk := cg_mono hle pol k (fun o ho => h o (by simp [cgOcc, ho]))
    simp only [cgEval, Bool.or_eq_true]
    exact ⟨fun hp hv => hv.elim (fun a => Or.inl (ihg.1 hp a)) (fun b => Or.inr (ihk.1 hp b)),
      fun hp hv => hv.elim (fun a => Or.inl (ihg.2 hp a)) (fun b => Or.inr (ihk.2 hp b))⟩

/-! ## Masks from bit functions -/

/-- The mask whose bit `i < g` is `f i` (and whose higher bits are `0`). -/
def maskOfFn (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | g + 1 => maskOfFn f g + (if f g then 2 ^ g else 0)

theorem maskOfFn_lt (f : Nat → Bool) : ∀ g, maskOfFn f g < 2 ^ g
  | 0 => by simp [maskOfFn]
  | g + 1 => by
    have := maskOfFn_lt f g
    simp only [maskOfFn, Nat.pow_succ]
    split <;> omega

theorem maskOfFn_testBit (f : Nat → Bool) : ∀ g i, i < g → (maskOfFn f g).testBit i = f i
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | g + 1, i, h => by
    have hlt := maskOfFn_lt f g
    simp only [maskOfFn]
    by_cases hi : i < g
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hi, maskOfFn_testBit f g i hi]
      · rw [Nat.add_zero, maskOfFn_testBit f g i hi]
    · have : i = g := by omega
      subst this
      split
      · rename_i hf
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hf]; rfl
      · rename_i hf
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]; simpa using hf

/-- The all-enabling mask for occurrences `occ` (bit `i` set iff `i` occurs positively). -/
def maskTop (occ : List (Nat × Bool)) (g : Nat) : Nat := maskOfFn (fun i => decide ((i, true) ∈ occ)) g
/-- The all-disabling mask (bit `i` set iff `i` occurs negatively). -/
def maskBot (occ : List (Nat × Bool)) (g : Nat) : Nat := maskOfFn (fun i => decide ((i, false) ∈ occ)) g

/-- Unate: no variable occurs with both polarities. -/
def Unate (occ : List (Nat × Bool)) : Prop := ∀ i, ¬ ((i, true) ∈ occ ∧ (i, false) ∈ occ)

theorem maskLE_top {occ : List (Nat × Bool)} {g : Nat} (hu : Unate occ)
    (hlt : ∀ o ∈ occ, o.1 < g) (m : Nat) : MaskLE occ m (maskTop occ g) := by
  intro i
  constructor
  · intro hi _
    rw [maskTop, maskOfFn_testBit _ g i (hlt _ hi)]; simpa using hi
  · intro hi hb
    rw [maskTop, maskOfFn_testBit _ g i (hlt _ hi)] at hb
    exact absurd ⟨by simpa using hb, hi⟩ (hu i)

theorem maskLE_bot {occ : List (Nat × Bool)} {g : Nat} (hu : Unate occ)
    (hlt : ∀ o ∈ occ, o.1 < g) (m : Nat) : MaskLE occ (maskBot occ g) m := by
  intro i
  constructor
  · intro hi hb
    rw [maskBot, maskOfFn_testBit _ g i (hlt _ hi)] at hb
    exact absurd ⟨hi, by simpa using hb⟩ (hu i)
  · intro hi _
    rw [maskBot, maskOfFn_testBit _ g i (hlt _ hi)]; simpa using hi

/-- Counted unateness check (quadratic scan of the occurrence list). -/
def unateC (occ : List (Nat × Bool)) : Costed Bool :=
  let r := anyC (fun o : Nat × Bool =>
    anyC (fun o' : Nat × Bool => ⟨o.1 == o'.1 && o.2 && !o'.2, 3⟩) occ) occ
  ⟨!r.val, r.work + 1⟩

theorem unateC_sound {occ : List (Nat × Bool)} (h : (unateC occ).val = true) : Unate occ := by
  simp only [unateC, val_mk, Bool.not_eq_true', anyC_val, List.any_eq_false] at h
  rintro i ⟨h1, h2⟩
  have := h (i, true) h1
  simp only [Bool.not_eq_true, List.any_eq_false] at this
  exact absurd (by simp : ((i, true).1 == (i, false).1 && (i, true).2 && !(i, false).2) = true)
    (by rw [this (i, false) h2]; simp)

theorem unateC_work_le (occ : List (Nat × Bool)) :
    (unateC occ).work ≤ occ.length * (occ.length * 4 + 2) + 2 := by
  simp only [unateC, work_mk]
  have := anyC_work_le (fun o : Nat × Bool =>
    anyC (fun o' : Nat × Bool => (⟨o.1 == o'.1 && o.2 && !o'.2, 3⟩ : Costed Bool)) occ)
    (occ.length * 4 + 1) occ (fun o _ => by
      have := anyC_work_le (fun o' : Nat × Bool => (⟨o.1 == o'.1 && o.2 && !o'.2, 3⟩ : Costed Bool))
        3 occ (fun _ _ => le_refl _)
      omega)
  rw [show occ.length * 4 + 1 + 1 = occ.length * 4 + 2 by omega] at this
  omega

end Ops
