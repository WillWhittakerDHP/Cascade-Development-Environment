import Cascade.Listed
import Cascade.TreeFamily
import Mathlib.Data.List.Basic

/-!
# Cascade.Decomposition — projections, products and coupled chains of listed families

When a family of situations is assembled from parts, some questions can be answered from a part
alone and some cannot.  All statements are about the generic listed evaluator
`Cascade.Listed.eval`; `Agree` compares verdicts up to the order in which possible answers are
listed.

**Projection and independent products.**

* **Exact projection** (`eval_proj`): for *any* joint family, coupled or not, a question reading
  one coordinate has the verdict it has over the projection of the family.
* **Product locality** (`eval_prod_fst`, `eval_prod_snd`, `eval_cartesian_coord`): over an
  independent product of nonempty factors, a question about one factor has that factor's verdict,
  computed without materializing the product.  The premise is necessary: an empty factor removes
  every situation (`prod_premise_needed`).
* **Marginal products** never produce a wrong *determined* answer on a nonempty joint family
  (`marginal_product_sound`); their failure is a false `underdetermined` verdict
  (`corr_cross_query`).  Evaluating one factor while ignoring the coupling fails differently: when
  the coupled family is empty, a factor alone can give a determined answer where the truth is that
  nothing is admissible (`emptyCoupling_local_vs_joint`, `emptyCoupling_interface`).
* **Under-approximation** (dropping admissible situations) can produce a wrong determined answer
  (`under_wrong_definite`); over-approximation can only hide one (`over_hides_definite`).

**Coupled chains.**  Subsystems `f₀, …, f_{m-1}` coupled by a constraint `c` between neighbours
form the joint family `{as ∈ f₀ × … × f_{m-1} | c(aᵢ, aᵢ₊₁)}` (`joint`), a proper subset of the
product.  A chain is a path, and a path is a tree (`Cascade.TreeFamily`): the chain's results are
the tree's, read on paths.  Backward messages are the exact feasible sets of the path read as a tree
(`heads_eq_feasible`, `mem_heads`); forward messages are the backward messages of the reversed chain
under the converse constraint (`fwd_eq_heads_reverse`, `mem_fwd`).  The chain seen from a position
is a tree with two subtrees, the prefix read backwards and the suffix (`sepTree`); the procedure
`proj` is the tree procedure on it (`proj_eq_feasible`), and the **separator theorem** (`mem_proj`)
— the exact feasible values at any position, from two sides that interact only through the separator
value — is the tree separator theorem (`Cascade.TreeFamily.Tree.mem_feasible`).  Any question about
that position has the verdict it has over this projection (`eval_chain_local`).  The backward pass costs at most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations
(`headsCost_le`).  A cycle is not a chain: closing an odd cycle of "different" constraints leaves
no admissible situation, while the chain procedure, which cannot see the closing constraint,
reports an open question (`odd_cycle_not_chain`).
-/

namespace Cascade.Decomposition
open Cascade.Listed

variable {α β A : Type} [DecidableEq A]

/-! ## Exact projection -/

/-- **Exact projection.**  For any (coupled) joint family, a question that reads only one
coordinate has the same verdict over the family as over its exact projection.  No independence
premise. -/
theorem eval_proj (W : List (α × β)) (q : α → A) :
    eval W (fun p => q p.1) = eval (W.map Prod.fst) q := by
  rw [eval_map]; rfl

theorem eval_proj_snd (W : List (α × β)) (q : β → A) :
    eval W (fun p => q p.2) = eval (W.map Prod.snd) q := by
  rw [eval_map]; rfl

/-- Explicit independent product of two listed families. -/
def lprod (W₁ : List α) (W₂ : List β) : List (α × β) :=
  W₁.flatMap (fun a => W₂.map (fun b => (a, b)))

theorem mem_lprod {W₁ : List α} {W₂ : List β} {p : α × β} :
    p ∈ lprod W₁ W₂ ↔ p.1 ∈ W₁ ∧ p.2 ∈ W₂ := by
  obtain ⟨a, b⟩ := p
  simp [lprod]

theorem length_lprod (W₁ : List α) (W₂ : List β) :
    (lprod W₁ W₂).length = W₁.length * W₂.length := by
  induction W₁ with
  | nil => simp [lprod]
  | cons a as ih => simp only [lprod, List.flatMap_cons, List.length_append, List.length_map] at *; rw [ih]; simp [Nat.succ_mul]; omega

/-- **Two-factor locality.**  Premise: the *other* factor is nonempty. -/
theorem eval_prod_fst (W₁ : List α) {W₂ : List β} (h₂ : W₂ ≠ []) (q : α → A) :
    Agree (eval (lprod W₁ W₂) (fun p => q p.1)) (eval W₁ q) := by
  rw [eval_proj]
  apply eval_agree_of_mem_iff
  intro a
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil W₂ h₂
  constructor
  · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact (mem_lprod.mp hp).1
  · intro h; exact List.mem_map.mpr ⟨(a, b), mem_lprod.mpr ⟨h, hb⟩, rfl⟩

theorem eval_prod_snd {W₁ : List α} (h₁ : W₁ ≠ []) (W₂ : List β) (q : β → A) :
    Agree (eval (lprod W₁ W₂) (fun p => q p.2)) (eval W₂ q) := by
  rw [eval_proj_snd]
  apply eval_agree_of_mem_iff
  intro b
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil W₁ h₁
  constructor
  · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact (mem_lprod.mp hp).2
  · intro h; exact List.mem_map.mpr ⟨(a, b), mem_lprod.mpr ⟨ha, h⟩, rfl⟩

/-- The nonemptiness premise is necessary: with an empty other factor the local answer is
lost to `empty`. -/
theorem prod_premise_needed :
    eval (lprod [true] ([] : List Bool)) (fun p => p.1) = .noAdmissible ∧
    eval [true] id = .determined true := by decide

/-! ## Many factors -/

/-- Explicit Cartesian product of a list of factors (assignments as lists). -/
def cartesian : List (List α) → List (List α)
  | [] => [[]]
  | f :: fs => f.flatMap (fun a => (cartesian fs).map (fun as => a :: as))

theorem mem_cartesian {fs : List (List α)} {as : List α} :
    as ∈ cartesian fs ↔ List.Forall₂ (fun a f => a ∈ f) as fs := by
  induction fs generalizing as with
  | nil => cases as <;> simp [cartesian]
  | cons f fs ih =>
    cases as with
    | nil => simp [cartesian]
    | cons a as => simp [cartesian, ih]

theorem length_cartesian (fs : List (List α)) :
    (cartesian fs).length = (fs.map List.length).prod := by
  induction fs with
  | nil => simp [cartesian]
  | cons f fs ih =>
    simp [cartesian, List.length_flatMap, ih]

/-- Exact coordinate projection of the product: if every factor is nonempty, the values
appearing at coordinate `i` are exactly the members of factor `i`. -/
theorem mem_proj_cartesian [Inhabited α] {fs : List (List α)} (hne : ∀ f ∈ fs, f ≠ [])
    (i : ℕ) (hi : i < fs.length) (a : α) :
    a ∈ (cartesian fs).map (fun as => as.getD i default) ↔ a ∈ fs[i] := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons f fs ih =>
    have hf : f ≠ [] := hne f List.mem_cons_self
    have hfs : ∀ g ∈ fs, g ≠ [] := fun g hg => hne g (List.mem_cons_of_mem _ hg)
    -- every tail factor list has some assignment
    have tailNe : ∃ as, as ∈ cartesian fs := by
      clear ih hne hi
      induction fs with
      | nil => exact ⟨[], by simp [cartesian]⟩
      | cons g gs ihg =>
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil g (hfs g List.mem_cons_self)
        obtain ⟨as, has⟩ := ihg (fun h hh => hfs h (List.mem_cons_of_mem _ hh))
        exact ⟨b :: as, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨as, has, rfl⟩⟩⟩
    cases i with
    | zero =>
      rw [List.getElem_cons_zero]
      constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, hb, hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨as, _, rfl⟩ := List.mem_map.mp hx'
        simpa using hb
      · intro ha
        obtain ⟨as, has⟩ := tailNe
        exact List.mem_map.mpr ⟨a :: as,
          List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨as, has, rfl⟩⟩, by simp⟩
    | succ j =>
      have hj : j < fs.length := by simpa using hi
      rw [List.getElem_cons_succ, ← ih hfs j hj]
      constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, _, hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨as, has, rfl⟩ := List.mem_map.mp hx'
        exact List.mem_map.mpr ⟨as, has, by simp⟩
      · intro h
        obtain ⟨as, has, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil f hf
        exact List.mem_map.mpr ⟨b :: as,
          List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨as, has, rfl⟩⟩, by simp⟩

/-- **n-factor locality.** For any number of nonempty independent factors, a question about
coordinate `i` has the same verdict over the product as over factor `i` alone — computed
without materialising the product. -/
theorem eval_cartesian_coord [Inhabited α] {fs : List (List α)} (hne : ∀ f ∈ fs, f ≠ [])
    (i : ℕ) (hi : i < fs.length) (q : α → A) :
    Agree (eval (cartesian fs) (fun as => q (as.getD i default))) (eval fs[i] q) := by
  have := eval_map (cartesian fs) (fun as => as.getD i default) q
  rw [Function.comp_def] at this
  rw [← this]
  exact eval_agree_of_mem_iff (mem_proj_cartesian hne i hi) q

/-! ## Naive independent decomposition: what can and cannot go wrong -/

/-- The product of the marginals of a joint family. -/
def marginalProduct (W : List (α × β)) : List (α × β) :=
  lprod (W.map Prod.fst) (W.map Prod.snd)

theorem subset_marginalProduct (W : List (α × β)) : ∀ p ∈ W, p ∈ marginalProduct W := by
  intro p hp
  rw [marginalProduct, mem_lprod]
  exact ⟨List.mem_map_of_mem hp, List.mem_map_of_mem hp⟩

/-- **The marginal product never gives a wrong definite answer on a nonempty joint family**
(for *any* question, including cross-factor ones). -/
theorem marginal_product_sound {W : List (α × β)} (hne : W ≠ []) (q : α × β → A) {b : A}
    (h : eval (marginalProduct W) q = .determined b) : eval W q = .determined b :=
  oneSided_of_superset (subset_marginalProduct W) h hne

/-- A correlated joint family `{(0,0),(1,1)}`. -/
def Wcorr : List (Bool × Bool) := [(false, false), (true, true)]

/-- Cross-factor question `left = right`: certain over the joint family, but the marginal
product reports a **false `underdetermined`**. -/
theorem corr_cross_query :
    eval Wcorr (fun p => p.1 == p.2) = .determined true ∧
    ∃ l, eval (marginalProduct Wcorr) (fun p => p.1 == p.2) = .underdetermined l := by
  refine ⟨by decide, ⟨[false, true], by decide⟩⟩

/-- A question reading one coordinate is unaffected by passing to the marginal product
(`eval_proj`). -/
theorem corr_unary_query :
    eval Wcorr (fun p => p.1) = eval (marginalProduct Wcorr) (fun p => p.1) := by decide

/-- **One coupling constraint, empty joint family.** Two nonempty local families and one
cross constraint that no pair satisfies. Locally each factor answers definitely; jointly
there is no admissible interpretation. A naive local procedure reports a definite answer
where the guarded truth is `empty`. -/
def F₁ : List Bool := [true]
def F₂ : List Bool := [true, false]
/-- This filter reads only factor 1: a *local* contradiction placed in the joint filter.  The
genuine cross-factor coupling is `emptyCoupling_interface`. -/
def localContradiction (p : Bool × Bool) : Bool := p.1 && !p.1
def jointC : List (Bool × Bool) := (lprod F₁ F₂).filter localContradiction

theorem emptyCoupling_local_vs_joint :
    eval F₁ id = .determined true ∧ eval jointC (fun p => p.1) = .noAdmissible := by decide

/-- A more realistic coupling: factor 2 forces `false` on a shared interface bit, factor 1
forces `true` on it. Local families nonempty; joint family empty. -/
def S₁ : List (Bool × Bool) := [(true, true), (true, false)]   -- (interface, local)
def S₂ : List (Bool × Bool) := [(false, true), (false, false)] -- (interface, local)
def joinIface (A B : List (Bool × Bool)) : List ((Bool × Bool) × (Bool × Bool)) :=
  (lprod A B).filter (fun p => p.1.1 == p.2.1)

theorem emptyCoupling_interface :
    eval S₁ (fun p => p.1) = .determined true ∧
    eval S₂ (fun p => p.2 || !p.2) = .determined true ∧
    eval (joinIface S₁ S₂) (fun p => p.1.1) = .noAdmissible := by decide

/-! ## Under-approximation -/

/-- Dropping an admissible world can yield a wrong definite answer over a nonempty family:
the true family is `[true,false]` (underdetermined); its under-approximation `[true]` says
certain. -/
theorem under_wrong_definite :
    eval [true] id = .determined true ∧ eval [true, false] id = .underdetermined [true, false] := by
  decide

/-- Over-approximation can hide a definite answer (incompleteness, not unsoundness): the
true family `[false]` is denied; its over-approximation `[false, true]` is underdetermined. -/
theorem over_hides_definite :
    eval [false] id = .determined false ∧ eval [false, true] id = .underdetermined [false, true] ∧
    (∀ x ∈ [false], x ∈ [false, true]) := by decide

/-! ## Coupled chains -/

section Chain
variable (c : α → α → Bool)

/-- Adjacent-pair constraint satisfaction. -/
def chainOK : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => c a b && chainOK (b :: t)

/-- The explicit joint family (reference oracle; exponential in general). -/
def joint (fs : List (List α)) : List (List α) := (cartesian fs).filter (chainOK c)

theorem mem_joint {fs : List (List α)} {as : List α} :
    as ∈ joint c fs ↔ List.Forall₂ (fun a f => a ∈ f) as fs ∧ chainOK c as = true := by
  simp [joint, mem_cartesian]

/-! ## Backward messages -/

def heads : List (List α) → List α
  | [] => []
  | [f] => f
  | f :: g :: fs => let h := heads (g :: fs); f.filter (fun a => h.any (c a))

open Cascade.TreeFamily in
/-- **A path is a tree.**  The admissible assignments of the path through `gs`, hanging from a node
with value `p`, are the chains through `gs` that continue compatibly from `p`. -/
theorem fits_path : ∀ (gs : List (List α)) (p : α) (l : Labels α),
    (Forest.path c gs).Fits p l ↔
      ∃ ys, l = Labels.path ys ∧ List.Forall₂ (fun a f => a ∈ f) ys gs ∧ chainOK c (p :: ys) = true
  | [], p, l => by
    cases l with
    | nil => simp only [Forest.path, Forest.Fits, true_iff]; exact ⟨[], rfl, List.Forall₂.nil, rfl⟩
    | cons a k r =>
      simp only [Forest.path, Forest.Fits, false_iff, not_exists, not_and]
      intro ys h hf; cases hf; simp [Labels.path] at h
  | g :: gs, p, l => by
    cases l with
    | nil =>
      simp only [Forest.path, Forest.Fits, false_iff, not_exists, not_and]
      intro ys h hf; cases hf; simp [Labels.path] at h
    | cons a k r =>
      simp only [Forest.path, Forest.Fits, fits_path gs a k]
      constructor
      · rintro ⟨ha, hpa, ⟨ys, rfl, hy, hc⟩, hr⟩
        cases r with
        | cons _ _ _ => exact hr.elim
        | nil => exact ⟨a :: ys, rfl, List.Forall₂.cons ha hy, by simp [chainOK, hpa, hc]⟩
      · rintro ⟨ys, h, hy, hc⟩
        cases hy with
        | cons hb hy' =>
          rename_i b ys'
          simp only [Labels.path, Labels.cons.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [chainOK, Bool.and_eq_true] at hc
          exact ⟨hb, hc.1, ⟨ys', rfl, hy', hc.2⟩, trivial⟩

open Cascade.TreeFamily in
/-- The backward message of a chain is the exact feasible set at the root of the path read as a
tree. -/
theorem heads_eq_feasible : ∀ (g : List α) (gs : List (List α)),
    heads c (g :: gs) = (⟨g, Forest.path c gs⟩ : Tree α).feasible
  | g, [] => by simp [heads, Tree.feasible, Forest.path, Forest.msgs, admits_nil]
  | g, h :: hs => by
    simp only [heads]
    rw [heads_eq_feasible h hs]
    simp only [Tree.feasible, Forest.msgs_path, admits_single]

open Cascade.TreeFamily in
/-- Backward messages are exact: the path case of `Cascade.TreeFamily.Tree.mem_feasible`. -/
theorem mem_heads : ∀ (fs : List (List α)) (a : α),
    a ∈ heads c fs ↔ ∃ as, List.Forall₂ (fun a f => a ∈ f) (a :: as) fs ∧ chainOK c (a :: as) = true
  | [], a => by simp [heads]
  | g :: gs, a => by
    rw [heads_eq_feasible, Tree.mem_feasible]
    simp only [Tree.Fits, fits_path]
    constructor
    · rintro ⟨l, ha, ys, -, hy, hc⟩; exact ⟨ys, List.Forall₂.cons ha hy, hc⟩
    · rintro ⟨as, h, hc⟩
      cases h with
      | cons ha hy => exact ⟨_, ha, as, rfl, hy, hc⟩

/-! ## Forward messages -/

/-- `fwd acc gs`: feasible last values of chains starting in `acc` and continuing through `gs`. -/
def fwd (acc : List α) : List (List α) → List α
  | [] => acc
  | g :: gs => fwd (g.filter (fun b => acc.any (fun a => c a b))) gs

/-- The backward message of a chain with at least two parts. -/
theorem heads_cons_of_ne_nil (f : List α) {l : List (List α)} (hl : l ≠ []) :
    heads c (f :: l) = f.filter (fun a => (heads c l).any (c a)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons g gs => rfl

/-- Backward messages are computed from the end: the last two parts may be replaced by the
message of their pair. -/
theorem heads_append_pair : ∀ (xs : List (List α)) (g h : List α),
    heads c (xs ++ [g, h]) = heads c (xs ++ [heads c [g, h]])
  | [], _, _ => rfl
  | x :: xs, g, h => by
    rw [List.cons_append, List.cons_append, heads_cons_of_ne_nil c x (by simp),
      heads_cons_of_ne_nil c x (by simp), heads_append_pair xs g h]

open Cascade.TreeFamily in
/-- Forward messages are the backward messages of the reversed chain under the converse
compatibility. -/
theorem fwd_eq_heads_reverse : ∀ (gs : List (List α)) (acc : List α),
    fwd c acc gs = heads (flipRel c) (acc :: gs).reverse
  | [], _ => rfl
  | g :: gs, acc => by
    rw [fwd, fwd_eq_heads_reverse gs]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [heads_append_pair]
    rfl

/-- Extending a chain at its end checks one more neighbour pair. -/
theorem chainOK_snoc_snoc : ∀ (m : List α) (y x : α),
    chainOK c ((m ++ [y]) ++ [x]) = (chainOK c (m ++ [y]) && c y x)
  | [], y, x => by simp [chainOK, Bool.and_comm]
  | [z], y, x => by simp [chainOK]
  | z :: w :: m, y, x => by
    have := chainOK_snoc_snoc (w :: m) y x
    simp only [List.cons_append, chainOK] at this ⊢
    rw [this, Bool.and_assoc]

open Cascade.TreeFamily in
/-- A chain read backwards under the converse constraint. -/
theorem chainOK_flip_reverse : ∀ l : List α, chainOK (flipRel c) l.reverse = chainOK c l
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    have ih := chainOK_flip_reverse (y :: t)
    rw [List.reverse_cons, List.reverse_cons, chainOK_snoc_snoc, ← List.reverse_cons, ih]
    simp only [chainOK, flipRel, Bool.and_comm]

/-- Forward messages are exact: they are the backward messages of the reversed chain under the
converse compatibility (`fwd_eq_heads_reverse`, `mem_heads`). -/
theorem mem_fwd : ∀ (gs : List (List α)) (acc : List α) (b : α),
    b ∈ fwd c acc gs ↔ ∃ a ∈ acc, ∃ as, List.Forall₂ (fun a f => a ∈ f) as gs ∧
      chainOK c (a :: as) = true ∧ (a :: as).getLast (List.cons_ne_nil _ _) = b := by
  intro gs acc b
  rw [fwd_eq_heads_reverse, mem_heads]
  constructor
  · rintro ⟨bs, h, hc⟩
    have h' : List.Forall₂ (fun a f => a ∈ f) (b :: bs).reverse (acc :: gs) := by
      rw [← List.forall₂_reverse_iff, List.reverse_reverse]; exact h
    have hc' : chainOK c (b :: bs).reverse = true := by
      rw [← chainOK_flip_reverse, List.reverse_reverse]; exact hc
    have hl : ∀ hne : (b :: bs).reverse ≠ [], (b :: bs).reverse.getLast hne = b := by
      intro hne; rw [List.getLast_reverse]; rfl
    generalize (b :: bs).reverse = zs at h' hc' hl
    cases h' with
    | cons ha has => exact ⟨_, ha, _, has, hc', hl _⟩
  · rintro ⟨a, ha, as, has, hc, hl⟩
    have hne : (a :: as).reverse ≠ [] := by simp
    obtain ⟨b', bs, hz⟩ : ∃ b' bs, (a :: as).reverse = b' :: bs := by
      cases h : (a :: as).reverse with
      | nil => exact absurd h hne
      | cons b' bs => exact ⟨b', bs, rfl⟩
    have hb : b' = b := by
      rw [← hl, ← List.head_reverse (by simp), List.head_of_mem_head? (by rw [hz]; rfl)]
    subst hb
    refine ⟨bs, ?_, ?_⟩
    · rw [← hz, List.forall₂_reverse_iff]; exact List.Forall₂.cons ha has
    · rw [← hz, chainOK_flip_reverse]; exact hc

/-! ## Splitting at a separator -/

theorem chainOK_append_cons : ∀ (xs : List α) (a : α) (ys : List α),
    chainOK c (xs ++ a :: ys) = (chainOK c (xs ++ [a]) && chainOK c (a :: ys))
  | [], a, ys => by cases ys <;> simp [chainOK]
  | [x], a, ys => by simp [chainOK]
  | x :: y :: xs, a, ys => by
    have := chainOK_append_cons (y :: xs) a ys
    simp only [List.cons_append, chainOK] at this ⊢
    rw [this, Bool.and_assoc]

theorem forall₂_split {xs : List α} {pre : List (List α)} {f : List α} {suf : List (List α)}
    (hlen : xs.length = pre.length) {a : α} {ys : List α} :
    List.Forall₂ (fun a f => a ∈ f) (xs ++ a :: ys) (pre ++ f :: suf) ↔
      List.Forall₂ (fun a f => a ∈ f) xs pre ∧ a ∈ f ∧ List.Forall₂ (fun a f => a ∈ f) ys suf := by
  induction xs generalizing pre with
  | nil =>
    cases pre with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases pre with
    | nil => simp at hlen
    | cons p pre =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, List.forall₂_cons, ih hlen, and_assoc]

/-- Splitting a joint assignment at position `pre.length`. -/
theorem forall₂_decomp {as : List α} {pre : List (List α)} {f : List α} {suf : List (List α)}
    (h : List.Forall₂ (fun a f => a ∈ f) as (pre ++ f :: suf)) :
    ∃ xs a ys, as = xs ++ a :: ys ∧ xs.length = pre.length := by
  induction pre generalizing as with
  | nil =>
    cases h with
    | cons _ _ => exact ⟨[], _, _, rfl, rfl⟩
  | cons p pre ih =>
    cases as with
    | nil => cases h
    | cons x as' =>
    cases h with
    | cons _ h' =>
      obtain ⟨xs, a, ys, rfl, hl⟩ := ih h'
      exact ⟨x :: xs, a, ys, rfl, by simp [hl]⟩

/-- Compatibility of `a` with the prefix (forward messages) and suffix (backward messages). -/
def leftOK (pre : List (List α)) (a : α) : Bool :=
  match pre with
  | [] => true
  | p :: ps => (fwd c p ps).any (fun z => c z a)

def rightOK (suf : List (List α)) (a : α) : Bool :=
  match suf with
  | [] => true
  | _ :: _ => (heads c suf).any (c a)

/-- **Local algorithm**: the separator value set at position `pre.length`. -/
def proj (pre : List (List α)) (f : List α) (suf : List (List α)) : List α :=
  f.filter (fun a => leftOK c pre a && rightOK c suf a)

open Cascade.TreeFamily in
/-- The prefix of a chain, read backwards from the separator, is a path under the converse
compatibility. -/
theorem fits_path_reverse (pre : List (List α)) (a : α) (l : Labels α) :
    (Forest.path (flipRel c) pre.reverse).Fits a l ↔
      ∃ xs, l = Labels.path xs.reverse ∧ List.Forall₂ (fun a f => a ∈ f) xs pre ∧
        chainOK c (xs ++ [a]) = true := by
  rw [fits_path]
  constructor
  · rintro ⟨ys, rfl, hy, hc⟩
    refine ⟨ys.reverse, by rw [List.reverse_reverse], ?_, ?_⟩
    · rw [← List.forall₂_reverse_iff, List.reverse_reverse]; exact hy
    · rw [← chainOK_flip_reverse, List.reverse_append, List.reverse_reverse]; exact hc
  · rintro ⟨xs, rfl, hx, hc⟩
    refine ⟨xs.reverse, rfl, List.forall₂_reverse_iff.mpr hx, ?_⟩
    rw [← chainOK_flip_reverse, List.reverse_append] at hc
    exact hc

open Cascade.TreeFamily in
/-- **The chain seen from a position is a tree**: rooted at the position, with the prefix (read
backwards) and the suffix as its two subtrees. -/
def sepTree (pre : List (List α)) (f : List α) (suf : List (List α)) : Tree α :=
  ⟨f, (Forest.path (flipRel c) pre.reverse).append (Forest.path c suf)⟩

open Cascade.TreeFamily in
/-- The suffix test is admission by the suffix path's message. -/
theorem rightOK_eq (suf : List (List α)) (a : α) : rightOK c suf a = admits (Forest.path c suf).msgs a := by
  cases suf with
  | nil => rfl
  | cons g gs => simp [rightOK, Forest.msgs_path, admits_single, heads_eq_feasible]

open Cascade.TreeFamily in
/-- The prefix test is admission by the message of the prefix read backwards. -/
theorem leftOK_eq (pre : List (List α)) (a : α) :
    leftOK c pre a = admits (Forest.path (flipRel c) pre.reverse).msgs a := by
  cases pre with
  | nil => rfl
  | cons p ps =>
    simp only [leftOK, fwd_eq_heads_reverse]
    cases h : (p :: ps).reverse with
    | nil => simp at h
    | cons r rs =>
      rw [heads_eq_feasible, Forest.msgs_path, admits_single]
      rfl

open Cascade.TreeFamily in
/-- The prefix test is exact: the path case of `Cascade.TreeFamily.Forest.admits_msgs_iff`. -/
theorem leftOK_iff (pre : List (List α)) (a : α) :
    leftOK c pre a = true ↔ ∃ xs, List.Forall₂ (fun a f => a ∈ f) xs pre ∧
      chainOK c (xs ++ [a]) = true := by
  rw [leftOK_eq, Forest.admits_msgs_iff]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨xs, -, hx, hc⟩ := (fits_path_reverse c pre a l).1 hl
    exact ⟨xs, hx, hc⟩
  · rintro ⟨xs, hx, hc⟩
    exact ⟨_, (fits_path_reverse c pre a _).2 ⟨xs, rfl, hx, hc⟩⟩

open Cascade.TreeFamily in
/-- The suffix test is exact: the path case of `Cascade.TreeFamily.Forest.admits_msgs_iff`. -/
theorem rightOK_iff (suf : List (List α)) (a : α) :
    rightOK c suf a = true ↔ ∃ ys, List.Forall₂ (fun a f => a ∈ f) ys suf ∧
      chainOK c (a :: ys) = true := by
  rw [rightOK_eq, Forest.admits_msgs_iff]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨ys, -, hy, hc⟩ := (fits_path c suf a l).1 hl
    exact ⟨ys, hy, hc⟩
  · rintro ⟨ys, hy, hc⟩
    exact ⟨_, (fits_path c suf a _).2 ⟨ys, rfl, hy, hc⟩⟩

open Cascade.TreeFamily in
/-- The chain procedure is the tree procedure on `sepTree`: the separator projection is the exact
feasible set at the root of the chain rerooted at the separator. -/
theorem proj_eq_feasible (pre : List (List α)) (f : List α) (suf : List (List α)) :
    proj c pre f suf = (sepTree c pre f suf).feasible := by
  simp only [proj, sepTree, Tree.feasible, Forest.msgs_append, leftOK_eq, rightOK_eq]
  congr 1
  funext a
  rw [admits_append]

open Cascade.TreeFamily in
/-- **Separator theorem.** `a` is in the computed projection iff some admissible joint
assignment has `a` at position `pre.length`.  This is the tree separator theorem
(`Cascade.TreeFamily.Tree.mem_feasible`) for the chain rooted at the separator (`sepTree`). -/
theorem mem_proj (pre : List (List α)) (f : List α) (suf : List (List α)) (a : α) :
    a ∈ proj c pre f suf ↔
      ∃ as ∈ joint c (pre ++ f :: suf), as.getD pre.length a = a ∧
        ∃ xs ys, as = xs ++ a :: ys ∧ xs.length = pre.length := by
  rw [proj_eq_feasible, Tree.mem_feasible]
  simp only [sepTree, Tree.Fits, Forest.fits_append]
  constructor
  · rintro ⟨l, ha, l₁, l₂, -, h₁, h₂⟩
    obtain ⟨xs, -, hx, hcx⟩ := (fits_path_reverse c pre a l₁).1 h₁
    obtain ⟨ys, -, hy, hcy⟩ := (fits_path c suf a l₂).1 h₂
    have hlen : xs.length = pre.length := hx.length_eq
    refine ⟨xs ++ a :: ys, ?_, ?_, xs, ys, rfl, hlen⟩
    · rw [mem_joint, forall₂_split hlen, chainOK_append_cons, hcx, hcy]
      exact ⟨⟨hx, ha, hy⟩, rfl⟩
    · rw [← hlen]; simp
  · rintro ⟨as, hj, -, xs, ys, rfl, hlen⟩
    rw [mem_joint, forall₂_split hlen, chainOK_append_cons, Bool.and_eq_true] at hj
    obtain ⟨⟨hx, ha, hy⟩, hcx, hcy⟩ := hj
    exact ⟨_, ha, _, _, rfl, (fits_path_reverse c pre a _).2 ⟨xs, rfl, hx, hcx⟩,
      (fits_path c suf a _).2 ⟨ys, rfl, hy, hcy⟩⟩

/-- Values at a position, read from the explicit joint family. -/
def atPos (j : ℕ) [Inhabited α] (as : List α) : α := as.getD j default

theorem mem_map_atPos_iff [Inhabited α] (pre : List (List α)) (f : List α) (suf) (a : α) :
    a ∈ (joint c (pre ++ f :: suf)).map (atPos pre.length) ↔ a ∈ proj c pre f suf := by
  rw [mem_proj]
  simp only [List.mem_map, atPos]
  constructor
  · rintro ⟨as, hj, rfl⟩
    have hF := (mem_joint c).mp hj |>.1
    obtain ⟨xs, b, ys, rfl, hlen⟩ := forall₂_decomp hF
    refine ⟨xs ++ b :: ys, hj, ?_, xs, ys, ?_, hlen⟩
    · rw [← hlen]; simp
    · rw [← hlen]; simp
  · rintro ⟨as, hj, -, xs, ys, rfl, hlen⟩
    exact ⟨_, hj, by rw [← hlen]; simp⟩

/-- **Local verdict theorem for coupled chains**: any question about position `j` has the
same guarded verdict over the joint family as over the separator projection. -/
theorem eval_chain_local [Inhabited α] (pre : List (List α)) (f : List α) (suf)
    (q : α → A) :
    Agree (eval (joint c (pre ++ f :: suf)) (fun as => q (atPos pre.length as)))
      (eval (proj c pre f suf) q) := by
  have := eval_map (joint c (pre ++ f :: suf)) (atPos pre.length) q
  rw [Function.comp_def] at this
  rw [← this]
  exact eval_agree_of_mem_iff (mem_map_atPos_iff c pre f suf) q

/-! ## Cost of the backward pass -/

def headsCost : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | f :: g :: fs => f.length * (heads c (g :: fs)).length + headsCost (g :: fs)

def adjSum : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | f :: g :: fs => f.length * g.length + adjSum (g :: fs)

theorem length_heads_le : ∀ (fs : List (List α)) (f : List α), (heads c (f :: fs)).length ≤ f.length
  | [], f => Nat.le_refl _
  | g :: gs, f => by simp only [heads]; exact List.length_filter_le _ _

/-- **Operation bound**: at most Σ |fᵢ|·|fᵢ₊₁| constraint evaluations (against ∏ |fᵢ| for
enumeration). -/
theorem headsCost_le : ∀ fs : List (List α), headsCost c fs ≤ adjSum fs
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | f :: g :: fs => by
    simp only [headsCost, adjSum]
    have := Nat.mul_le_mul_left f.length (length_heads_le c fs g)
    have := headsCost_le (g :: fs)
    omega

theorem adjSum_append_cons : ∀ (xs : List (List α)) (f : List α) (ys : List (List α)),
    adjSum (xs ++ f :: ys) = adjSum (xs ++ [f]) + adjSum (f :: ys)
  | [], _, _ => by simp [adjSum]
  | [x], f, ys => by simp [adjSum]
  | x :: y :: xs, f, ys => by
    have := adjSum_append_cons (y :: xs) f ys
    simp only [List.cons_append, adjSum] at this ⊢
    omega

theorem adjSum_reverse : ∀ l : List (List α), adjSum l.reverse = adjSum l
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    have ih := adjSum_reverse (y :: t)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      adjSum_append_cons, ← List.reverse_cons, ih]
    simp only [adjSum, Nat.mul_comm x.length y.length]
    omega

open Cascade.TreeFamily in
theorem work_path : ∀ (pv : List α) (gs : List (List α)), (Forest.path c gs).work pv = adjSum (pv :: gs)
  | _, [] => rfl
  | pv, g :: gs => by
    simp only [Forest.path, Forest.work, work_path g gs, adjSum]
    cases gs <;> simp [adjSum]

open Cascade.TreeFamily in
/-- **Counted cost of the chain procedure**: the counted tree procedure on the chain seen from a
position returns `proj`, after at most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations — a bound on the
procedure's own counter. -/
theorem proj_count (pre : List (List α)) (f : List α) (suf : List (List α)) :
    (sepTree c pre f suf).feasibleCount.1 = proj c pre f suf ∧
      (sepTree c pre f suf).feasibleCount.2 ≤ adjSum (pre ++ f :: suf) := by
  refine ⟨by rw [Tree.feasibleCount_fst, proj_eq_feasible], ?_⟩
  refine Nat.le_trans (Tree.feasibleCount_snd_le _) (Nat.le_of_eq ?_)
  simp only [Tree.work, sepTree, Forest.work_append, work_path]
  rw [adjSum_append_cons, ← adjSum_reverse (pre ++ [f])]
  simp

/-! ## Example -/

/-- Three subsystems with 3 local options each; adjacent ones must agree on parity. -/
def parity (a b : ℕ) : Bool := a % 2 == b % 2
def chainFx : List (List ℕ) := [[0, 1, 2], [3, 5, 7], [4, 6, 9]]

theorem chainFx_proj :
    proj parity [[0, 1, 2]] [3, 5, 7] [[4, 6, 9]] = [3, 5, 7] ∧
    proj parity [] [0, 1, 2] [[3, 5, 7], [4, 6, 9]] = [1] ∧
    eval (joint parity chainFx) (fun as => as.getD 0 0 == 1) = .determined true := by decide

end Chain

/-- **An odd cycle is not a chain.**  Three subsystems with values `{0, 1}` and adjacent ones
different: as a chain the first subsystem is open; closing the cycle leaves no admissible
situation. -/
theorem odd_cycle_not_chain :
    (∃ l, eval (proj (fun a b : ℕ => a != b) [] [0, 1] [[0, 1], [0, 1]]) (· == 0) =
      .underdetermined l) ∧
    eval ((joint (fun a b : ℕ => a != b) [[0, 1], [0, 1], [0, 1]]).filter
      (fun as => as.getLastD 0 != as.headD 0)) (fun as => as.headD 0 == 0) = .noAdmissible := by
  refine ⟨⟨[true, false], by decide⟩, by decide⟩

end Cascade.Decomposition
