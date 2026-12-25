import CascadeMemory.Withdrawal.Windows.JointField

/-!
# The starred triangle

Three coordinates take values in `Val = {z, o, s}`, for `0`, `1` and `★`; the carrier is all triples, and the windows
`e12`, `e23`, `e13` read pairs.  `JF` computes `Cascade.Withdrawal.Windows.J` (`JF_coe`).

* If every window allows `01`, `10` and `★★`, only `★★★` is left (`J_empty`), and withdrawing `e13` gives back two more
  triples (`J_e13`).
* If instead `e23` allows `00`, `11` and `★★`, the fields of the single coordinates after withdrawing `e13` are the
  same, and so is that of `e12`, but not that of the withdrawn pair (`twist_coord_fields_eq`, `twist_field_e12_eq`,
  `twist_field_e13_ne`).
* Reduced to what their joint set shows there, the windows of the first case allow only `★★`, and withdrawing `e13`
  then gives nothing back (`reduced_win`, `reduced_J_e13`, `reduced_withdraw_ssub`).
-/

namespace Cascade.Withdrawal.Windows.Examples.StarredTriangle

open Windows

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
def win (i : Edge) : Set Pair := (winF i : Set Pair)
def twist (i : Edge) : Set Pair := (twistF i : Set Pair)
/-- Finite evaluator for `J` with `Γ` = all triples. -/
def JF (E : Edge → Finset Pair) (D : Finset Edge) : Finset Triple :=
  Finset.univ.filter (fun x => ∀ i, i ∉ D → proj i x ∈ E i)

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

theorem J_e13 : J Set.univ proj win {e13} = {(z, o, z), (o, z, o), (s, s, s)} := by
  rw [show win = fun i => (winF i : Set Pair) from rfl, J_single_coe]
  rw [show ({(z, o, z), (o, z, o), (s, s, s)} : Set Triple) =
      ((({(z, o, z), (o, z, o), (s, s, s)} : Finset Triple)) : Set Triple) by simp]
  exact congrArg _ (by decide)

theorem field_e13_J_e13 :
    proj e13 '' J Set.univ proj win {e13} = {(z, z), (o, o), (s, s)} := by
  rw [J_e13]; simp [Set.image_insert_eq, proj]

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

theorem twist_coord_fields_eq :
    Prod.fst '' J Set.univ proj twist {e13} = Prod.fst '' J Set.univ proj win {e13} ∧
    (fun x : Triple => x.2.1) '' J Set.univ proj twist {e13} =
      (fun x : Triple => x.2.1) '' J Set.univ proj win {e13} ∧
    (fun x : Triple => x.2.2) '' J Set.univ proj twist {e13} =
      (fun x : Triple => x.2.2) '' J Set.univ proj win {e13} := by
  rw [twist_J_e13, J_e13]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Set.image_insert_eq, Set.image_singleton]
  · exact Set.insert_comm _ _ _

theorem twist_field_e12_eq :
    proj e12 '' J Set.univ proj twist {e13} = proj e12 '' J Set.univ proj win {e13} := by
  rw [twist_J_e13, J_e13]; simp [Set.image_insert_eq, proj]

/-! ### Reduced windows -/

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

theorem reduced_withdraw_ssub :
    J Set.univ proj (reduced Set.univ proj win) {e13} ⊂ J Set.univ proj win {e13} :=
  lt_of_le_of_ne (reduced_withdraw_sub _ _ _ _) reduced_J_e13_ne

end Cascade.Withdrawal.Windows.Examples.StarredTriangle
