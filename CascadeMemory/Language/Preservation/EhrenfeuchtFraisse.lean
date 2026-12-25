import CascadeMemory.Dynamics.Bisimulation.PositiveModalFormulas
import CascadeMemory.Language.PatternSummaries.FirstOrderAgreement
import Mathlib.Basic.Finite.Sigma
import Mathlib.ModelTheory.Complexity

/-!
# The Ehrenfeucht–Fraïssé theorem

`L` is a relational first-order language and `R` a set of its relation symbols.  Two tuples of equal length, in two
structures, are related by `Game R k` if `k` rounds can be played from them: they agree on atoms with symbols in `R`,
and an element added on either side has an answer on the other, after which `k - 1` rounds can be played.

If `R` is finite, `k` rounds can be played iff the tuples agree on all formulas over `R` of quantifier rank at most `k`
(`agree_iff_game`); `rank` is that of `PatternSummaries.FirstOrderAgreement`.  There are finitely many such formulas up
to equivalence in all structures (`exists_finite_representatives`).  For any `R`, the tuples agree on all formulas over
`R` iff every number of rounds can be played over every finite part of `R` (`agree_all_iff_game`).

`R` must be finite in the first two.  With infinitely many unary symbols, two structures can agree on all sentences
although one round cannot be played (`InfinitelyManySymbols.agree_without_game`), and the quantifier-free formulas in
one variable need infinitely many representatives (`InfinitelyManySymbols.no_finite_representatives`).
-/

set_option autoImplicit false

namespace Cascade.Language.EhrenfeuchtFraisse

open FirstOrder FirstOrder.Language Dynamics.Bisimulation PatternSummaries.FirstOrderAgreement

variable {L : FirstOrder.Language.{0, 0}} {M N : Type} [L.Structure M] [L.Structure N] {n k : ℕ}

/-- The relation symbols of the formula lie in `R`. -/
def Uses (R : Set (Σ l, L.Relations l)) : ∀ {n}, L.BoundedFormula Empty n → Prop
  | _, .rel (l := l) r _ => ⟨l, r⟩ ∈ R
  | _, .imp φ ψ => Uses R φ ∧ Uses R ψ
  | _, .all φ => Uses R φ
  | _, _ => True

theorem Uses.mono {R R' : Set (Σ l, L.Relations l)} (h : R' ⊆ R) {φ : L.BoundedFormula Empty n} (hu : Uses R' φ) :
    Uses R φ := by
  induction φ with
  | falsum | equal => trivial
  | rel => exact h hu
  | imp _ _ ih ih' => exact ⟨ih hu.1, ih' hu.2⟩
  | all _ ih => exact ih hu

theorem Uses.exists_finite {R : Set (Σ l, L.Relations l)} {φ : L.BoundedFormula Empty n} (hu : Uses R φ) :
    ∃ R' ⊆ R, R'.Finite ∧ Uses R' φ := by
  induction φ with
  | falsum | equal => exact ⟨∅, Set.empty_subset _, Set.finite_empty, trivial⟩
  | rel => exact ⟨{_}, Set.singleton_subset_iff.2 hu, Set.finite_singleton _, rfl⟩
  | imp _ _ ih ih' =>
    obtain ⟨R₁, h₁, hf₁, hu₁⟩ := ih hu.1
    obtain ⟨R₂, h₂, hf₂, hu₂⟩ := ih' hu.2
    exact ⟨R₁ ∪ R₂, Set.union_subset h₁ h₂, hf₁.union hf₂, hu₁.mono Set.subset_union_left,
      hu₂.mono Set.subset_union_right⟩
  | all _ ih => exact ih hu

theorem uses_univ (φ : L.BoundedFormula Empty n) : Uses Set.univ φ := by
  induction φ with
  | imp _ _ ih ih' => exact ⟨ih, ih'⟩
  | all _ ih => exact ih
  | _ => trivial

/-- `k` rounds can be played from the tuples `xs` and `ys`. -/
def Game (R : Set (Σ l, L.Relations l)) : ℕ → ∀ n, (Fin n → M) → (Fin n → N) → Prop
  | 0, n, xs, ys => ∀ φ : L.BoundedFormula Empty n, φ.IsAtomic → Uses R φ →
      (φ.Realize default xs ↔ φ.Realize default ys)
  | k + 1, n, xs, ys => (∀ φ : L.BoundedFormula Empty n, φ.IsAtomic → Uses R φ →
      (φ.Realize default xs ↔ φ.Realize default ys)) ∧
      (∀ x, ∃ y, Game R k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)) ∧
      ∀ y, ∃ x, Game R k (n + 1) (Fin.snoc xs x) (Fin.snoc ys y)

/-! ## Formulas as positive modal formulas over tuples -/

/-- The tuples of a structure, each with a step to every tuple with one more entry. -/
def tuples (M : Type) : LTS (Σ n, Fin n → M) Unit := ⟨fun _ s t => ∃ x, t = ⟨s.1 + 1, Fin.snoc s.2 x⟩⟩

theorem exists_step {a : Unit} {s : Σ n, Fin n → M} {p : (Σ n, Fin n → M) → Prop} :
    (∃ t, (tuples M).step a s t ∧ p t) ↔ ∃ x, p ⟨s.1 + 1, Fin.snoc s.2 x⟩ :=
  ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, h⟩⟩

theorem forall_step {a : Unit} {s : Σ n, Fin n → M} {p : (Σ n, Fin n → M) → Prop} :
    (∀ t, (tuples M).step a s t → p t) ↔ ∀ x, p ⟨s.1 + 1, Fin.snoc s.2 x⟩ :=
  ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, e⟩ => e ▸ h x⟩

variable (L) in
/-- Atomic formulas about tuples of a given length, and their negations. -/
abbrev Lit := Σ n, {φ : L.BoundedFormula Empty n // φ.IsAtomic} × Bool

variable (M) in
/-- The tuples that satisfy a literal; their length is that of the literal. -/
def val (l : Lit L) : Set (Σ n, Fin n → M) :=
  {s | ∃ xs, s = ⟨l.1, xs⟩ ∧ (l.2.1.1.Realize default xs ↔ l.2.2 = true)}

/-- The literals about tuples of length at most `m` with symbols in `R`. -/
def lits (R : Set (Σ l, L.Relations l)) (m : ℕ) : Set (Lit L) := {l | l.1 ≤ m ∧ Uses R l.2.1.1}

@[simp] theorem mem_val {φ : L.BoundedFormula Empty n} {h : φ.IsAtomic} {b : Bool} {xs : Fin n → M} :
    (⟨n, xs⟩ : Σ n, Fin n → M) ∈ val M ⟨n, ⟨φ, h⟩, b⟩ ↔ (φ.Realize default xs ↔ b = true) := by
  constructor
  · rintro ⟨ys, e, h⟩
    cases e
    exact h
  · exact fun h => ⟨xs, rfl, h⟩

theorem finite_lits [L.IsRelational] {R : Set (Σ l, L.Relations l)} (hR : R.Finite) (m : ℕ) : (lits R m).Finite := by
  have := hR.to_subtype
  let atom (n : ℕ) : (Fin n × Fin n ⊕ Σ r : R, Fin r.1.1 → Fin n) → {φ : L.BoundedFormula Empty n // φ.IsAtomic}
    | .inl p => ⟨(&p.1).bdEqual &p.2, .equal _ _⟩
    | .inr ⟨r, f⟩ => ⟨r.1.2.boundedFormula fun i => &(f i), .rel _ _⟩
  refine (Set.finite_range fun x : Σ n : Fin (m + 1), (Fin n × Fin n ⊕ Σ r : R, Fin r.1.1 → Fin n) × Bool =>
    (⟨x.1, atom x.1 x.2.1, x.2.2⟩ : Lit L)).subset ?_
  have var {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : ∃ i, t = &i := by
    obtain (⟨⟨⟩⟩ | i) | f := t
    · exact ⟨i, rfl⟩
    · exact isEmptyElim f
  rintro ⟨n, ⟨φ, hφ⟩, b⟩ ⟨hn : n ≤ m, hu⟩
  cases hφ with
  | equal t u =>
    obtain ⟨i, rfl⟩ := var t
    obtain ⟨j, rfl⟩ := var u
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, .inl (i, j), b⟩, rfl⟩
  | @rel l r ts =>
    choose f hf using fun i => var (ts i)
    obtain rfl : ts = fun i => &(f i) := funext hf
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, .inr ⟨⟨⟨l, r⟩, hu⟩, f⟩, b⟩, rfl⟩

/-- The positive modal formula for `φ`, or for its negation if the second argument is `false`. -/
def toModal : ∀ {n}, L.BoundedFormula Empty n → Bool → PositiveModal.Formula (Lit L) Unit
  | _, .falsum, true => .ff
  | _, .falsum, false => .tt
  | n, .equal t u, b => .lit ⟨n, ⟨.equal t u, .equal t u⟩, b⟩
  | n, .rel r ts, b => .lit ⟨n, ⟨.rel r ts, .rel r ts⟩, b⟩
  | _, .imp φ ψ, true => .or (toModal φ false) (toModal ψ true)
  | _, .imp φ ψ, false => .and (toModal φ true) (toModal ψ false)
  | _, .all φ, true => .box () (toModal φ true)
  | _, .all φ, false => .dia () (toModal φ false)

theorem depth_toModal (φ : L.BoundedFormula Empty n) (b : Bool) : (toModal φ b).depth = rank φ := by
  induction φ generalizing b <;> cases b <;> simp_all [toModal, PositiveModal.Formula.depth, rank]

theorem over_toModal {R : Set (Σ l, L.Relations l)} {φ : L.BoundedFormula Empty n} (hφ : Uses R φ) {m : ℕ}
    (hm : n + rank φ ≤ m) (b : Bool) : (toModal φ b).Over (lits R m) Set.univ := by
  induction φ generalizing b with
  | falsum => cases b <;> trivial
  | equal | rel => exact ⟨(Nat.le_add_right _ _).trans hm, hφ⟩
  | imp φ ψ ih ih' =>
    simp only [rank] at hm
    cases b <;> exact ⟨ih hφ.1 (by omega) _, ih' hφ.2 (by omega) _⟩
  | all φ ih =>
    simp only [rank] at hm
    cases b <;> exact ⟨trivial, ih hφ (by omega) _⟩

theorem holds_toModal (φ : L.BoundedFormula Empty n) (b : Bool) (xs : Fin n → M) :
    (toModal φ b).Holds (tuples M) (val M) ⟨n, xs⟩ ↔ (φ.Realize default xs ↔ b = true) := by
  induction φ generalizing b with
  | falsum => cases b <;> simp [toModal, PositiveModal.Formula.Holds, BoundedFormula.Realize]
  | equal | rel => exact mem_val
  | imp φ ψ ih ih' =>
    cases b <;> simp [toModal, PositiveModal.Formula.Holds, ih, ih', BoundedFormula.Realize, imp_iff_not_or]
  | all φ ih =>
    cases b <;> simp [-Sigma.exists, toModal, PositiveModal.Formula.Holds, exists_step, forall_step, ih,
      BoundedFormula.Realize]

theorem exists_ofModal (R : Set (Σ l, L.Relations l)) (m : ℕ) (χ : PositiveModal.Formula (Lit L) Unit)
    (hχ : χ.Over (lits R m) Set.univ) (n : ℕ) : ∃ φ : L.BoundedFormula Empty n, Uses R φ ∧ rank φ ≤ χ.depth ∧
      ∀ (M : Type) [L.Structure M] (xs : Fin n → M),
        φ.Realize default xs ↔ χ.Holds (tuples M) (val M) ⟨n, xs⟩ := by
  induction χ generalizing n with
  | lit l =>
    obtain ⟨n', ⟨φ, h⟩, b⟩ := l
    rcases eq_or_ne n n' with rfl | hn
    · have hr : rank φ = 0 := by cases h <;> rfl
      cases b
      · exact ⟨φ.not, ⟨hχ.2, trivial⟩, by simp [rank, hr, PositiveModal.Formula.depth],
          fun M _ xs => by simp [PositiveModal.Formula.Holds]⟩
      · exact ⟨φ, hχ.2, hr.le, fun M _ xs => by simp [PositiveModal.Formula.Holds]⟩
    · refine ⟨⊥, trivial, le_rfl, fun M _ xs => iff_of_false id ?_⟩
      rintro ⟨ys, e, -⟩
      exact hn (congrArg Sigma.fst e)
  | tt => exact ⟨⊤, ⟨trivial, trivial⟩, le_rfl, fun M _ xs => iff_of_true (by simp) trivial⟩
  | ff => exact ⟨⊥, trivial, le_rfl, fun M _ xs => Iff.rfl⟩
  | and χ χ' ih ih' =>
    obtain ⟨φ, hu, hr, h⟩ := ih hχ.1 n
    obtain ⟨φ', hu', hr', h'⟩ := ih' hχ.2 n
    refine ⟨φ ⊓ φ', ⟨⟨hu, hu', trivial⟩, trivial⟩, ?_, fun M _ xs => by
      simp [PositiveModal.Formula.Holds, h, h']⟩
    change max (max _ (max _ 0)) 0 ≤ max _ _
    omega
  | or χ χ' ih ih' =>
    obtain ⟨φ, hu, hr, h⟩ := ih hχ.1 n
    obtain ⟨φ', hu', hr', h'⟩ := ih' hχ.2 n
    refine ⟨φ ⊔ φ', ⟨⟨hu, trivial⟩, hu'⟩, ?_, fun M _ xs => by simp [PositiveModal.Formula.Holds, h, h']⟩
    change max (max _ 0) _ ≤ max _ _
    omega
  | dia a χ ih =>
    obtain ⟨φ, hu, hr, h⟩ := ih hχ.2 (n + 1)
    refine ⟨φ.ex, ⟨⟨hu, trivial⟩, trivial⟩, ?_, fun M _ xs => by
      simp [-Sigma.exists, PositiveModal.Formula.Holds, h, exists_step]⟩
    change max (max _ 0 + 1) 0 ≤ _ + 1
    omega
  | box a χ ih =>
    obtain ⟨φ, hu, hr, h⟩ := ih hχ.2 (n + 1)
    exact ⟨φ.all, hu, Nat.succ_le_succ hr, fun M _ xs => by simp [PositiveModal.Formula.Holds, h, forall_step]⟩

theorem rounds_iff_game {R : Set (Σ l, L.Relations l)} {m : ℕ} (hm : n + k ≤ m) {xs : Fin n → M} {ys : Fin n → N} :
    PositiveModal.Rounds (lits R m) Set.univ (tuples M) (val M) (tuples N) (val N) k ⟨n, xs⟩ ⟨n, ys⟩ ↔
      Game R k n xs ys := by
  have atoms (n) (hn : n ≤ m) (xs : Fin n → M) (ys : Fin n → N) :
      (∀ l ∈ lits R m, (⟨n, xs⟩ : Σ n, Fin n → M) ∈ val M l → (⟨n, ys⟩ : Σ n, Fin n → N) ∈ val N l) ↔
      ∀ φ : L.BoundedFormula Empty n, φ.IsAtomic → Uses R φ → (φ.Realize default xs ↔ φ.Realize default ys) := by
    constructor
    · intro h φ ha hu
      have h1 := h ⟨n, ⟨φ, ha⟩, true⟩ ⟨hn, hu⟩
      have h2 := h ⟨n, ⟨φ, ha⟩, false⟩ ⟨hn, hu⟩
      simp only [mem_val, iff_true, Bool.false_eq_true, iff_false] at h1 h2
      exact ⟨h1, not_imp_not.1 h2⟩
    · rintro h ⟨_, ⟨φ, ha⟩, b⟩ ⟨-, hu⟩ ⟨_, e, hb⟩
      cases e
      exact mem_val.2 ((h φ ha hu).symm.trans hb)
  induction k generalizing n with
  | zero => exact atoms n (by omega) xs ys
  | succ k ih =>
    refine and_congr (atoms n (by omega) xs ys) ?_
    simp only [Set.mem_univ, forall_const, exists_step, forall_step, ih (n := n + 1) (by omega)]

variable [L.IsRelational] {R : Set (Σ l, L.Relations l)} {xs : Fin n → M} {ys : Fin n → N}

theorem agree_iff_game (hR : R.Finite) :
    (∀ φ : L.BoundedFormula Empty n, Uses R φ → rank φ ≤ k → (φ.Realize default xs ↔ φ.Realize default ys)) ↔
      Game R k n xs ys := by
  have := (finite_lits hR (n + k)).to_subtype
  rw [← rounds_iff_game le_rfl, ← PositiveModal.carries_iff_rounds]
  constructor
  · intro h χ hχ hk
    obtain ⟨φ, hu, hr, e⟩ := exists_ofModal R _ χ hχ n
    exact fun hs => (e N ys).1 ((h φ hu (hr.trans hk)).1 ((e M xs).2 hs))
  · intro h φ hu hr
    have key (b) := h (toModal φ b) (over_toModal hu (by omega) b) ((depth_toModal φ b).trans_le hr)
    simp only [holds_toModal] at key
    exact ⟨by simpa using key true, not_imp_not.1 (by simpa using key false)⟩

theorem agree_all_iff_game :
    (∀ φ : L.BoundedFormula Empty n, Uses R φ → (φ.Realize default xs ↔ φ.Realize default ys)) ↔
      ∀ R' ⊆ R, R'.Finite → ∀ k, Game R' k n xs ys := by
  refine ⟨fun h R' hR hf k => (agree_iff_game hf).1 fun φ hu _ => h φ (hu.mono hR), fun h φ hu => ?_⟩
  obtain ⟨R', hR, hf, hu'⟩ := hu.exists_finite
  exact (agree_iff_game hf).2 (h R' hR hf (rank φ)) φ hu' le_rfl

theorem exists_finite_representatives (hR : R.Finite) (n k : ℕ) :
    ∃ C : Set (L.BoundedFormula Empty n), C.Finite ∧ (∀ ψ ∈ C, Uses R ψ ∧ rank ψ ≤ k) ∧
      ∀ φ : L.BoundedFormula Empty n, Uses R φ → rank φ ≤ k → ∃ ψ ∈ C, ∀ (M : Type) [L.Structure M] (xs : Fin n → M),
        φ.Realize default xs ↔ ψ.Realize default xs := by
  have := (finite_lits hR (n + k)).to_subtype
  obtain ⟨C, hC, hC', h⟩ := PositiveModal.exists_finite_representatives (lits R (n + k)) (Set.univ : Set Unit) k
  have := hC.to_subtype
  choose f hu hr e using fun χ : C => exists_ofModal R _ χ.1 (hC' χ χ.2).1 n
  refine ⟨Set.range f, Set.finite_range f, ?_, fun φ hφ hk => ?_⟩
  · rintro _ ⟨χ, rfl⟩
    exact ⟨hu χ, (hr χ).trans (hC' χ χ.2).2⟩
  · obtain ⟨χ, hχ, hs⟩ := h (toModal φ true) (over_toModal hφ (by omega) true) ((depth_toModal φ true).trans_le hk)
    refine ⟨_, ⟨⟨χ, hχ⟩, rfl⟩, fun M _ xs => ?_⟩
    rw [e, ← hs _ (tuples M), holds_toModal]
    simp

/-! ## Infinitely many symbols -/

namespace InfinitelyManySymbols

/-- One unary symbol for each number. -/
inductive Symbol : ℕ → Type
  | above (i : ℕ) : Symbol 1

/-- The language with the unary symbols `above i` and nothing else. -/
abbrev thresholds : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Symbol⟩

/-- `above i` holds of the numbers above `i`, and of `⊤`. -/
instance : thresholds.Structure (WithTop ℕ) := ⟨fun f => f.elim, fun | .above i, x => (i : WithTop ℕ) < x 0⟩

/-- `above i` holds of the numbers above `i`. -/
instance : thresholds.Structure ℕ := ⟨fun f => f.elim, fun | .above i, x => i < x 0⟩

theorem exists_equiv (K : ℕ) : ∃ e : WithTop ℕ ≃ ℕ, ∀ i ≤ K, ∀ x, (i : WithTop ℕ) < x ↔ i < e x := by
  let f (x : WithTop ℕ) : ℕ := WithTop.recTopCoe (K + 1) (fun n => if n ≤ K then n else n + 1) x
  let g (n : ℕ) : WithTop ℕ := if n ≤ K then WithTop.some n else if n = K + 1 then ⊤ else WithTop.some (n - 1)
  have top : f ⊤ = K + 1 := rfl
  have coe (n : ℕ) : f (WithTop.some n) = if n ≤ K then n else n + 1 := rfl
  refine ⟨⟨f, g, fun x => ?_, fun n => ?_⟩, fun i hi x => ?_⟩
  · induction x using WithTop.recTopCoe with
    | top => rw [top]; simp only [g]; rw [if_neg (by omega), if_pos trivial]
    | coe n =>
      rw [coe]; simp only [g]
      by_cases h : n ≤ K
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; rfl
  · simp only [g]
    split
    · rw [coe, if_pos ‹_›]
    · split
      · rw [top]; omega
      · rw [coe]; split <;> omega
  · change WithTop.some i < x ↔ i < f x
    induction x using WithTop.recTopCoe with
    | top => rw [top]; exact iff_of_true (WithTop.coe_lt_top i) (by omega)
    | coe n => rw [coe, WithTop.coe_lt_coe]; split <;> omega

theorem realize_iff_of_equiv (e : WithTop ℕ ≃ ℕ) {R : Set (Σ l, thresholds.Relations l)}
    (h : ∀ i : ℕ, ⟨1, Symbol.above i⟩ ∈ R → ∀ x, (i : WithTop ℕ) < x ↔ i < e x)
    {φ : thresholds.BoundedFormula Empty n} (hu : Uses R φ) (xs : Fin n → WithTop ℕ) :
    φ.Realize default xs ↔ φ.Realize default (e ∘ xs) := by
  have term {n} (t : thresholds.Term (Empty ⊕ Fin n)) (xs : Fin n → WithTop ℕ) :
      t.realize (Sum.elim default (e ∘ xs)) = e (t.realize (Sum.elim default xs)) := by
    obtain (⟨⟨⟩⟩ | i) | f := t
    · rfl
    · exact f.elim
  induction φ with
  | falsum => rfl
  | equal t u => simp only [BoundedFormula.Realize, term, e.injective.eq_iff]
  | rel r ts =>
    cases r with
    | above i =>
      simp only [BoundedFormula.Realize, term]
      exact h i hu _
  | imp φ ψ ih ih' => exact imp_congr (ih hu.1 xs) (ih' hu.2 xs)
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    refine (forall_congr' fun x => ih hu _).trans ?_
    simp only [Fin.comp_snoc]
    exact e.forall_congr_left.trans (by simp)

theorem agree_without_game :
    (∀ φ : thresholds.BoundedFormula Empty 0,
        φ.Realize (M := WithTop ℕ) default default ↔ φ.Realize (M := ℕ) default default) ∧
      ¬ Game (L := thresholds) (M := WithTop ℕ) (N := ℕ) Set.univ 1 0 default default := by
  constructor
  · intro φ
    obtain ⟨R, -, hR, hu⟩ := (uses_univ φ).exists_finite
    have inj : Set.InjOn (fun i => (⟨1, Symbol.above i⟩ : Σ l, thresholds.Relations l))
        ((fun i => ⟨1, Symbol.above i⟩) ⁻¹' R) := fun i _ j _ h => by cases h; rfl
    obtain ⟨K, hK⟩ := (hR.preimage inj).bddAbove
    obtain ⟨e, he⟩ := exists_equiv K
    have := realize_iff_of_equiv e (fun i hi => he i (hK hi)) hu default
    rwa [Subsingleton.elim (e ∘ default) default] at this
  · intro h
    obtain ⟨y, hy⟩ := h.2.1 ⊤
    exact lt_irrefl y ((hy (.rel (Symbol.above y) fun _ => &0) (.rel _ _) trivial).1 (WithTop.coe_lt_top y))

theorem no_finite_representatives : ¬ ∃ C : Set (thresholds.BoundedFormula Empty 1), C.Finite ∧
    ∀ φ : thresholds.BoundedFormula Empty 1, rank φ = 0 → ∃ ψ ∈ C, ∀ xs : Fin 1 → ℕ,
      φ.Realize default xs ↔ ψ.Realize default xs := by
  rintro ⟨C, hC, h⟩
  choose ψ hψ e using fun i : ℕ => h (.rel (Symbol.above i) fun _ => &0) rfl
  obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo (fun i _ => hψ i) hC
  exact lt_irrefl j ((e j fun _ => j).2 (he ▸ (e i fun _ => j).1 hij))

end InfinitelyManySymbols

end Cascade.Language.EhrenfeuchtFraisse
