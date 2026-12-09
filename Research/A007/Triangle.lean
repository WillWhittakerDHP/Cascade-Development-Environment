import Research.A007.Joint

/-!
# A007: the starred triangle (computed by `decide`, tied to the generic `J`)

Coordinates take values in `Val = {z, o, s}` (`0`, `1`, `★`); `Γ` = all triples; windows
`e12, e23, e13`. The finite evaluator `JF` is proved equal to the generic `Research.A007.J`
(`JF_coe`), and every statement below is about `J` (sets), discharged through `JF` and `decide`.
-/

namespace Research.A007.Triangle

open Research.A007

/-- Coordinate values: `z = 0`, `o = 1`, `s = ★`. -/
inductive Val | z | o | s
  deriving DecidableEq, Repr

inductive Edge | e12 | e23 | e13
  deriving DecidableEq, Repr

open Val Edge

instance : Fintype Val := ⟨{z, o, s}, by intro x; cases x <;> decide⟩
instance : Fintype Edge := ⟨{e12, e23, e13}, by intro x; cases x <;> decide⟩

abbrev Pair := Val × Val
abbrev Triple := Val × Val × Val

/-- Window projections: `e12 ↦ (x1,x2)`, `e23 ↦ (x2,x3)`, `e13 ↦ (x1,x3)`. -/
def proj : Edge → Triple → Pair
  | e12, (a, b, _) => (a, b)
  | e23, (_, b, c) => (b, c)
  | e13, (a, _, c) => (a, c)

def oddF : Finset Pair := {(z, o), (o, z), (s, s)}
def evenF : Finset Pair := {(z, z), (o, o), (s, s)}

/-- Untwisted windows: every edge allows `{01, 10, ★★}`. -/
def winF : Edge → Finset Pair := fun _ => oddF
/-- Twisted: `e23` allows `{00, 11, ★★}`; the others `{01, 10, ★★}`. -/
def twistF : Edge → Finset Pair
  | e23 => evenF
  | _ => oddF
/-- `00` added to `e13`. -/
def addF : Edge → Finset Pair
  | e13 => insert (z, z) oddF
  | _ => oddF

def win (i : Edge) : Set Pair := (winF i : Set Pair)
def twist (i : Edge) : Set Pair := (twistF i : Set Pair)
def add (i : Edge) : Set Pair := (addF i : Set Pair)

theorem win_eq (i : Edge) : win i = {(z, o), (o, z), (s, s)} := by
  simp [win, winF, oddF]

theorem twist_eq :
    twist e12 = {(z, o), (o, z), (s, s)} ∧ twist e23 = {(z, z), (o, o), (s, s)} ∧
      twist e13 = {(z, o), (o, z), (s, s)} := by
  simp [twist, twistF, oddF, evenF]

theorem add_eq :
    add e12 = {(z, o), (o, z), (s, s)} ∧ add e23 = {(z, o), (o, z), (s, s)} ∧
      add e13 = {(z, z), (z, o), (o, z), (s, s)} := by
  simp [add, addF, oddF]

/-- Finite evaluator for `J` with `Γ` = all triples. -/
def JF (E : Edge → Finset Pair) (D : Finset Edge) : Finset Triple :=
  Finset.univ.filter (fun x => ∀ i, i ∉ D → proj i x ∈ E i)

/-- The evaluator computes `J` exactly. -/
theorem JF_coe (E : Edge → Finset Pair) (D : Finset Edge) :
    ((JF E D : Finset Triple) : Set Triple) =
      J Set.univ proj (fun i => (E i : Set Pair)) (D : Set Edge) := by
  ext x; simp [JF, J]

theorem J_empty_coe (E : Edge → Finset Pair) :
    J Set.univ proj (fun i => (E i : Set Pair)) ∅ = ((JF E ∅ : Finset Triple) : Set Triple) := by
  rw [JF_coe, Finset.coe_empty]

theorem J_single_coe (E : Edge → Finset Pair) (e : Edge) :
    J Set.univ proj (fun i => (E i : Set Pair)) {e} =
      ((JF E {e} : Finset Triple) : Set Triple) := by
  rw [JF_coe, Finset.coe_singleton]

/-! ### Untwisted triangle -/

theorem J_empty : J Set.univ proj win ∅ = {(s, s, s)} := by
  rw [show win = fun i => (winF i : Set Pair) from rfl, J_empty_coe, ← Finset.coe_singleton]
  exact congrArg _ (by decide)

theorem field_e13_J_empty : proj e13 '' J Set.univ proj win ∅ = {(s, s)} := by
  rw [J_empty, Set.image_singleton]; rfl

theorem reading_01_e12_not_extends : (z, o) ∉ proj e12 '' J Set.univ proj win ∅ := by
  rw [J_empty, Set.image_singleton]
  simp [proj]

theorem J_e13 : J Set.univ proj win {e13} = {(z, o, z), (o, z, o), (s, s, s)} := by
  rw [show win = fun i => (winF i : Set Pair) from rfl, J_single_coe]
  rw [show ({(z, o, z), (o, z, o), (s, s, s)} : Set Triple) =
      ((({(z, o, z), (o, z, o), (s, s, s)} : Finset Triple)) : Set Triple) by simp]
  exact congrArg _ (by decide)

theorem field_e13_J_e13 :
    proj e13 '' J Set.univ proj win {e13} = {(z, z), (o, o), (s, s)} := by
  rw [J_e13]; simp [Set.image_insert_eq, proj]

theorem field_e12_J_e13 :
    proj e12 '' J Set.univ proj win {e13} = {(z, o), (o, z), (s, s)} := by
  rw [J_e13]; simp [Set.image_insert_eq, proj]

theorem field_x1_J_e13 : Prod.fst '' J Set.univ proj win {e13} = {z, o, s} := by
  rw [J_e13]; simp [Set.image_insert_eq]

theorem field_x3_J_e13 :
    (fun x : Triple => x.2.2) '' J Set.univ proj win {e13} = {z, o, s} := by
  rw [J_e13]; simp [Set.image_insert_eq]

/-! ### Twisted triangle -/

theorem twist_J_e13 : J Set.univ proj twist {e13} = {(z, o, o), (o, z, z), (s, s, s)} := by
  rw [show twist = fun i => (twistF i : Set Pair) from rfl, J_single_coe]
  rw [show ({(z, o, o), (o, z, z), (s, s, s)} : Set Triple) =
      ((({(z, o, o), (o, z, z), (s, s, s)} : Finset Triple)) : Set Triple) by simp]
  exact congrArg _ (by decide)

theorem twist_field_e13 :
    proj e13 '' J Set.univ proj twist {e13} = {(z, o), (o, z), (s, s)} := by
  rw [twist_J_e13]; simp [Set.image_insert_eq, proj]

theorem twist_field_e13_ne :
    proj e13 '' J Set.univ proj twist {e13} ≠ proj e13 '' J Set.univ proj win {e13} := by
  rw [twist_field_e13, field_e13_J_e13]
  intro h
  have : ((z, o) : Pair) ∈ ({(z, z), (o, o), (s, s)} : Set Pair) := by
    rw [← h]; simp
  simp at this

/-- All three per-coordinate fields coincide between twisted and untwisted. -/
theorem twist_coord_fields_eq :
    Prod.fst '' J Set.univ proj twist {e13} = Prod.fst '' J Set.univ proj win {e13} ∧
    (fun x : Triple => x.2.1) '' J Set.univ proj twist {e13} =
      (fun x : Triple => x.2.1) '' J Set.univ proj win {e13} ∧
    (fun x : Triple => x.2.2) '' J Set.univ proj twist {e13} =
      (fun x : Triple => x.2.2) '' J Set.univ proj win {e13} := by
  rw [twist_J_e13, J_e13]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Set.image_insert_eq, Set.image_singleton]
  · exact Set.insert_comm _ _ _

/-- Surviving window `e12`: fields coincide. -/
theorem twist_field_e12_eq :
    proj e12 '' J Set.univ proj twist {e13} = proj e12 '' J Set.univ proj win {e13} := by
  rw [twist_J_e13, J_e13]; simp [Set.image_insert_eq, proj]

/-- Surviving window `e23`: in each variant the field is the full window (no pruning), and the
two fields differ because the windows differ. -/
theorem twist_field_e23 :
    proj e23 '' J Set.univ proj twist {e13} = twist e23 ∧
    proj e23 '' J Set.univ proj win {e13} = win e23 ∧
    proj e23 '' J Set.univ proj twist {e13} ≠ proj e23 '' J Set.univ proj win {e13} := by
  have h1 : proj e23 '' J Set.univ proj twist {e13} = twist e23 := by
    rw [twist_J_e13, twist_eq.2.1]; simp [Set.image_insert_eq, proj, Set.insert_comm]
  have h2 : proj e23 '' J Set.univ proj win {e13} = win e23 := by
    rw [J_e13, win_eq]; simp [Set.image_insert_eq, proj, Set.insert_comm]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  simp only [twist, win, Ne, Finset.coe_inj]
  decide

/-! ### `00` added to `e13`, nothing withdrawn -/

theorem add_mem_J_empty : ((z, o, z) : Triple) ∈ J Set.univ proj add ∅ := by
  rw [show add = fun i => (addF i : Set Pair) from rfl, J_empty_coe, Finset.mem_coe]
  decide

/-! ### Item 3 on the triangle: reduced windows -/

theorem reduced_win : reduced Set.univ proj win = fun _ => {(s, s)} := by
  funext i
  simp only [reduced, J_empty, Set.image_singleton]
  cases i <;> rfl

theorem reduced_J_e13 :
    J Set.univ proj (reduced Set.univ proj win) {e13} = {(s, s, s)} := by
  rw [reduced_win,
    show (fun _ : Edge => ({(s, s)} : Set Pair)) =
      fun i => (((fun _ : Edge => ({(s, s)} : Finset Pair)) i : Finset Pair) : Set Pair) by
      funext i; simp,
    J_single_coe, ← Finset.coe_singleton]
  exact congrArg _ (by decide)

theorem reduced_J_empty_eq :
    J Set.univ proj (reduced Set.univ proj win) ∅ = J Set.univ proj win ∅ :=
  reduced_empty _ _ _

theorem reduced_field_e13 :
    proj e13 '' J Set.univ proj (reduced Set.univ proj win) {e13} = {(s, s)} := by
  rw [reduced_J_e13, Set.image_singleton]; rfl

theorem reduced_J_e13_ne :
    J Set.univ proj (reduced Set.univ proj win) {e13} ≠ J Set.univ proj win {e13} := by
  intro h
  have h2 := congrArg (proj e13 '' ·) h
  simp only [reduced_field_e13, field_e13_J_e13] at h2
  have : ((z, z) : Pair) ∈ ({(s, s)} : Set Pair) := by rw [h2]; simp
  simp at this

/-- Strictness of `reduced_withdraw_sub` on the triangle. -/
theorem reduced_withdraw_ssub :
    J Set.univ proj (reduced Set.univ proj win) {e13} ⊂ J Set.univ proj win {e13} :=
  lt_of_le_of_ne (reduced_withdraw_sub _ _ _ _) reduced_J_e13_ne

end Research.A007.Triangle
