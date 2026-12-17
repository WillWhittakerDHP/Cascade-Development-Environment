import Cascade.Assembly.JoinTree
import Research.B002.CutAbstract

/-!
# B002 — realized halves and independently feasible halves at a tree cut

* T2: `amalg_cut_of_cut_image`, `fieldEq_cut_of_cut_image` — the statements of `Tree.amalg_cut`,
  `Tree.fieldEq_cut` from `Tree.cut_image` through the abstract characterization, without using
  `Tree.amalg_cut` or `Tree.fieldEq_cut` (constant scan at the end of the file).
* T3: `ins_image_cut`, `out_image_cut` — realized halves = feasible halves admitted by the other
  side, from `Forest.fits_append` alone; `cut_image_of_amalg_cut` — `cut_image` back from
  `amalg_cut` and T3 through the abstract characterization.
* T4: `cut_image_at` — the fibre product at any non-root node after `Tree.reroot`; `amalg_at_of_cut_image_at`,
  `ins_image_at`.
-/

namespace Research.B002
open Cascade.Assembly Cascade.TreeFamily

variable {α : Type}

/-! ## T2. Amalgamation and the field equation from the fibre product -/

/-- **`Tree.amalg_cut`, derived from `Tree.cut_image`** through `amalg_of_image_eq_join`. -/
theorem amalg_cut_of_cut_image (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  amalg_of_image_eq_join _ {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y}
    (Tree.cut_image vals F G)

/-- **`Tree.fieldEq_cut`, derived from `Tree.cut_image`.** -/
theorem fieldEq_cut_of_cut_image (vals : List α) (F G : Forest α) (i o : α × Labels α → Prop) :
    FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o :=
  (fieldEq_iff_amalg _).2 (amalg_cut_of_cut_image vals F G) i o

/-! ## T3. The tree-level identification, from `Forest.fits_append` -/

/-- **Realized inside halves are the inside-feasible halves whose root value the outside admits.** -/
theorem ins_image_cut (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x} ∧
        ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y}, x.1 = y.1} := by
  ext ⟨a, l₁⟩
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, e⟩
    simp only [Tree.cut, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₁⟩, (a', (L.splitAt F.len).2), ⟨ha, h₂⟩, rfl⟩
  · rintro ⟨⟨ha, h₁⟩, ⟨b, l₂⟩, ⟨-, h₂⟩, e⟩
    change a = b at e
    subst e
    refine ⟨(a, l₁.append l₂), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_⟩
    show (a, ((l₁.append l₂).splitAt F.len).1) = (a, l₁)
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

/-- **Realized outside halves are the outside-feasible halves whose root value the inside admits.** -/
theorem out_image_cut (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {y | y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y} ∧
        ∃ x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x}, x.1 = y.1} := by
  ext ⟨b, l₂⟩
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, e⟩
    simp only [Tree.cut, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₂⟩, (a', (L.splitAt F.len).1), ⟨ha, h₁⟩, rfl⟩
  · rintro ⟨⟨hb, h₂⟩, ⟨a, l₁⟩, ⟨-, h₁⟩, e⟩
    change a = b at e
    subst e
    refine ⟨(a, l₁.append l₂), ⟨hb, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_⟩
    show (a, ((l₁.append l₂).splitAt F.len).2) = (a, l₂)
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

/-- The identification in its plainest form: an inside half is realized iff it is inside-feasible
and the outside forest admits its root value. -/
theorem ins_image_cut_iff (vals : List α) (F G : Forest α) (x : α × Labels α) :
    x ∈ (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} ↔
      (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ l₂, G.Fits x.1 l₂ := by
  rw [ins_image_cut]
  constructor
  · rintro ⟨hx, y, ⟨-, hy⟩, e⟩; exact ⟨hx, y.2, e ▸ hy⟩
  · rintro ⟨hx, l₂, h₂⟩; exact ⟨hx, (x.1, l₂), ⟨hx.1, h₂⟩, rfl⟩

/-- **`Tree.cut_image` back from `Tree.amalg_cut` and T3** through `image_eq_join_of`: amalgamation of
realized halves plus the tree identification is the fibre product of feasible halves. -/
theorem cut_image_of_amalg_cut (vals : List α) (F G : Forest α) :
    (fun s => ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s, (Tree.cut ⟨vals, F.append G⟩ F.len).out s)) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) :=
  image_eq_join_of _ _ _ (Tree.amalg_cut vals F G) (ins_image_cut vals F G) (out_image_cut vals F G)

/-! ## T4. The fibre product at a non-root node -/

/-- **The fibre product at every node.**  Rerooted at a node `u` other than the root, the family's
image under the cut at `u`'s own subtrees is the join, over the node's value, of `u`'s own subtree
family and the family of "the rest of the tree seen from `u`" (a tree with `u`'s values at its root
and one subtree). -/
theorem cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      (fun s => (((T.reroot p).cut u.kids.len).ins s, ((T.reroot p).cut u.kids.len).out s)) ''
          {s | (T.reroot p).Fits s} =
        join {x | u.Fits x} {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}
          (fun x y => x.1 = y.1) := by
  obtain ⟨c', t', h⟩ := Tree.reroot_kids p T u hne hp
  have hv := Tree.reroot_vals p T u hp
  refine ⟨c', t', h, ?_⟩
  generalize T.reroot p = R at h hv ⊢
  obtain ⟨vals, kids⟩ := R
  simp only at h hv
  subst h; subst hv
  exact Tree.cut_image u.vals u.kids _

/-- `Tree.amalg_at`, derived from `cut_image_at` (no use of `amalg_cut`/`amalg_at`). -/
theorem amalg_at_of_cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u)
    (hne : p ≠ []) : Amalg ((T.reroot p).cut u.kids.len) := by
  obtain ⟨c', t', -, h⟩ := cut_image_at T hp hne
  exact amalg_of_image_eq_join _ _ _ h

/-- **The identification at a node**: the realized inside halves at `u` are the assignments of `u`'s
own subtree whose value at `u` the rest of the tree admits. -/
theorem ins_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      ((T.reroot p).cut u.kids.len).ins '' {s | (T.reroot p).Fits s} =
        {x | x ∈ {x | u.Fits x} ∧
          ∃ y ∈ {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}, x.1 = y.1} := by
  obtain ⟨c', t', hk, h⟩ := cut_image_at T hp hne
  exact ⟨c', t', hk, ins_image_of_image_eq_join _ _ _ h⟩

/-! ## Tests -/

/-- Realized inside halves, read from the explicit enumeration `Tree.joint` (ties evaluation to the
semantic set through `Tree.mem_joint`). -/
theorem ins_image_eq_joint (T : Tree α) (n : ℕ) :
    (T.cut n).ins '' {s | T.Fits s} = {x | x ∈ T.joint.map (T.cut n).ins} := by
  ext x
  simp only [Set.mem_image, List.mem_map, Tree.mem_joint]
  rfl

namespace Example

/-- Root values `0, 1, 2`; first subtree: one child equal to the root, values `0, 1`; second
subtree: one child equal to the root, values `1, 2`. -/
def F : Forest ℕ := .cons (fun p a => p == a) [0, 1] .nil .nil
def G : Forest ℕ := .cons (fun p a => p == a) [1, 2] .nil .nil
def vals : List ℕ := [0, 1, 2]

/-- Computed: the inside-feasible halves are `(0,[0])` and `(1,[1])`. -/
theorem inside_feasible : (⟨vals, F⟩ : Tree ℕ).joint = [(0, .cons 0 .nil .nil), (1, .cons 1 .nil .nil)] := by
  decide

/-- Computed: the realized inside halves are only `(1,[1])` (the outside admits only `1, 2`). -/
theorem realized_eval :
    (⟨vals, F.append G⟩ : Tree ℕ).joint.map (Tree.cut ⟨vals, F.append G⟩ F.len).ins =
      [(1, .cons 1 .nil .nil)] := by
  decide

/-- **Semantic**: realized inside halves = `{(1,[1])}`, a proper subset of the inside-feasible ones,
agreeing with `ins_image_cut`. -/
theorem realized :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree ℕ).Fits s} =
      {(1, .cons 1 .nil .nil)} := by
  rw [ins_image_eq_joint, realized_eval]
  ext x; simp

/-- And `(0,[0])` is inside-feasible but not realized: the identification is not "realized = feasible". -/
theorem feasible_not_realized :
    (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) ∧
      (0, .cons 0 .nil .nil) ∉
        (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree ℕ).Fits s} := by
  refine ⟨(Tree.mem_joint _ _).1 (by decide), ?_⟩
  rw [realized]; simp

/-- Boundary: the outside forest admits no root value (its only child has no values); then nothing is
realized although the inside is feasible, and the fibre product is empty. -/
def G₀ : Forest ℕ := .cons (fun _ _ => true) [] .nil .nil

theorem boundary_empty :
    (Tree.cut ⟨vals, F.append G₀⟩ F.len).ins '' {s | (⟨vals, F.append G₀⟩ : Tree ℕ).Fits s} = ∅ ∧
      (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) := by
  refine ⟨?_, (Tree.mem_joint _ _).1 (by decide)⟩
  rw [ins_image_eq_joint]
  have : (⟨vals, F.append G₀⟩ : Tree ℕ).joint = [] := by decide
  rw [this]; ext x; simp

/-- Boundary: empty outside forest — every inside-feasible half is realized. -/
theorem boundary_nil (vals' : List α) (F' : Forest α) (x : α × Labels α) :
    x ∈ (Tree.cut ⟨vals', F'.append .nil⟩ F'.len).ins '' {s | (⟨vals', F'.append .nil⟩ : Tree α).Fits s} ↔
      (⟨vals', F'⟩ : Tree α).Fits x := by
  rw [ins_image_cut_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, .nil, trivial⟩⟩

end Example

end Research.B002

/-! ## Independence check for T2 (constant scan) -/

open Lean in
/-- Every constant reachable from `root` through statements and proof terms. -/
def Research.B002.reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  for _ in [0:1000000] do
    if todo.isEmpty then break
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet.toList do
        unless seen.contains c do todo := todo.push c
  return seen

open Lean Elab Command in
elab "#b002_scan " root:ident forbidden:ident* : command => do
  let env ← getEnv
  let r := Research.B002.reach env root.getId
  for f in forbidden do
    if r.contains f.getId then
      throwError "{root.getId} reaches {f.getId}"
  logInfo m!"{root.getId}: {r.size} constants reached; none of the forbidden ones"

#b002_scan Research.B002.amalg_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at
#b002_scan Research.B002.fieldEq_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at
#b002_scan Research.B002.amalg_at_of_cut_image_at Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at

-- Control: the scan does detect a forbidden constant (here `fieldEq_cut` reaches `amalg_cut`).
open Lean Elab Command in
elab "#b002_scan_expect_hit " root:ident target:ident : command => do
  let r := Research.B002.reach (← getEnv) root.getId
  unless r.contains target.getId do throwError "control failed"
  logInfo m!"control: {root.getId} reaches {target.getId}"

#b002_scan_expect_hit Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_cut
#b002_scan_expect_hit Research.B002.amalg_cut_of_cut_image Cascade.TreeFamily.Tree.cut_image

#print axioms Research.B002.amalg_cut_of_cut_image
#print axioms Research.B002.fieldEq_cut_of_cut_image
#print axioms Research.B002.cut_image_at
