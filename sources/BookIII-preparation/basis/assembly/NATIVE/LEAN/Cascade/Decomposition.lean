import Cascade.Listed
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
product.  Backward (`heads`) and forward (`fwd`) messages compute the feasible values at the ends
(`mem_heads`, `mem_fwd`); the **separator theorem** (`mem_proj`) computes the exact feasible
values at any position from the two sides, which interact only through the separator value; and
any question about that position has the verdict it has over this projection
(`eval_chain_local`).  The backward pass costs at most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations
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

theorem mem_heads : ∀ (fs : List (List α)) (a : α),
    a ∈ heads c fs ↔ ∃ as, List.Forall₂ (fun a f => a ∈ f) (a :: as) fs ∧ chainOK c (a :: as) = true
  | [], a => by simp [heads]
  | [f], a => by
    simp only [heads]
    constructor
    · intro h; exact ⟨[], List.Forall₂.cons h List.Forall₂.nil, rfl⟩
    · rintro ⟨as, h, _⟩
      cases h with
      | cons h1 h2 => exact h1
  | f :: g :: fs, a => by
    simp only [heads, List.mem_filter, List.any_eq_true, mem_heads (g :: fs)]
    constructor
    · rintro ⟨ha, b, ⟨bs, hb, hbc⟩, hab⟩
      exact ⟨b :: bs, List.Forall₂.cons ha hb, by simp [chainOK, hab, hbc]⟩
    · rintro ⟨as, h, hc⟩
      cases h with
      | cons ha h' =>
        cases as with
        | nil => cases h'
        | cons b bs =>
          simp only [chainOK, Bool.and_eq_true] at hc
          exact ⟨ha, b, ⟨bs, h', hc.2⟩, hc.1⟩

/-! ## Forward messages -/

/-- `fwd acc gs`: feasible last values of chains starting in `acc` and continuing through `gs`. -/
def fwd (acc : List α) : List (List α) → List α
  | [] => acc
  | g :: gs => fwd (g.filter (fun b => acc.any (fun a => c a b))) gs

theorem mem_fwd : ∀ (gs : List (List α)) (acc : List α) (b : α),
    b ∈ fwd c acc gs ↔ ∃ a ∈ acc, ∃ as, List.Forall₂ (fun a f => a ∈ f) as gs ∧
      chainOK c (a :: as) = true ∧ (a :: as).getLast (List.cons_ne_nil _ _) = b
  | [], acc, b => by
    simp only [fwd]
    constructor
    · intro h; exact ⟨b, h, [], List.Forall₂.nil, rfl, rfl⟩
    · rintro ⟨a, ha, as, h, -, hl⟩
      cases h; simpa using hl ▸ ha
  | g :: gs, acc, b => by
    simp only [fwd]
    rw [mem_fwd gs]
    constructor
    · rintro ⟨b', hb', as', h', hc', hl'⟩
      simp only [List.mem_filter, List.any_eq_true] at hb'
      obtain ⟨hb'g, a, ha, hab'⟩ := hb'
      refine ⟨a, ha, b' :: as', List.Forall₂.cons hb'g h', ?_, ?_⟩
      · simp [chainOK, hab', hc']
      · rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl'
    · rintro ⟨a, ha, as, h, hc, hl⟩
      cases as with
      | nil => cases h
      | cons b' as' =>
      cases h with
      | cons hb'g h' =>
        simp only [chainOK, Bool.and_eq_true] at hc
        refine ⟨b', ?_, as', h', hc.2, ?_⟩
        · simp only [List.mem_filter, List.any_eq_true]; exact ⟨hb'g, a, ha, hc.1⟩
        · rw [List.getLast_cons (List.cons_ne_nil _ _)] at hl; exact hl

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

theorem leftOK_iff (pre : List (List α)) (a : α) :
    leftOK c pre a = true ↔ ∃ xs, List.Forall₂ (fun a f => a ∈ f) xs pre ∧
      chainOK c (xs ++ [a]) = true := by
  cases pre with
  | nil =>
    simp only [leftOK, true_iff]
    exact ⟨[], List.Forall₂.nil, rfl⟩
  | cons p ps =>
    simp only [leftOK, List.any_eq_true, mem_fwd]
    constructor
    · rintro ⟨z, ⟨x, hx, as, h, hc, hl⟩, hza⟩
      refine ⟨x :: as, List.Forall₂.cons hx h, ?_⟩
      have key : ∀ (l : List α) (hl : l ≠ []), chainOK c (l ++ [a]) =
          (chainOK c l && c (l.getLast hl) a) := by
        intro l hl
        induction l with
        | nil => exact absurd rfl hl
        | cons y ys ih =>
          cases ys with
          | nil => simp [chainOK]
          | cons y' ys' =>
            simp only [List.cons_append, chainOK] at ih ⊢
            rw [ih (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
              Bool.and_assoc]
      rw [key (x :: as) (List.cons_ne_nil _ _), hc, hl, hza]; rfl
    · rintro ⟨xs, h, hc⟩
      cases xs with
      | nil => cases h
      | cons x as =>
      cases h with
      | cons hx h' =>
        have key : ∀ (l : List α) (hl : l ≠ []), chainOK c (l ++ [a]) =
            (chainOK c l && c (l.getLast hl) a) := by
          intro l hl
          induction l with
          | nil => exact absurd rfl hl
          | cons y ys ih =>
            cases ys with
            | nil => simp [chainOK]
            | cons y' ys' =>
              simp only [List.cons_append, chainOK] at ih ⊢
              rw [ih (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
                Bool.and_assoc]
        rw [key (x :: as) (List.cons_ne_nil _ _), Bool.and_eq_true] at hc
        exact ⟨_, ⟨x, hx, as, h', hc.1, rfl⟩, hc.2⟩

theorem rightOK_iff (suf : List (List α)) (a : α) :
    rightOK c suf a = true ↔ ∃ ys, List.Forall₂ (fun a f => a ∈ f) ys suf ∧
      chainOK c (a :: ys) = true := by
  cases suf with
  | nil =>
    simp only [rightOK, true_iff]
    exact ⟨[], List.Forall₂.nil, rfl⟩
  | cons g gs =>
    simp only [rightOK, List.any_eq_true, mem_heads]
    constructor
    · rintro ⟨b, ⟨bs, h, hc⟩, hab⟩
      exact ⟨b :: bs, h, by simp [chainOK, hab, hc]⟩
    · rintro ⟨ys, h, hc⟩
      cases ys with
      | nil => cases h
      | cons b bs =>
        simp only [chainOK, Bool.and_eq_true] at hc
        exact ⟨b, ⟨bs, h, hc.2⟩, hc.1⟩

/-- **Separator theorem.** `a` is in the computed projection iff some admissible joint
assignment has `a` at position `pre.length`. -/
theorem mem_proj (pre : List (List α)) (f : List α) (suf : List (List α)) (a : α) :
    a ∈ proj c pre f suf ↔
      ∃ as ∈ joint c (pre ++ f :: suf), as.getD pre.length a = a ∧
        ∃ xs ys, as = xs ++ a :: ys ∧ xs.length = pre.length := by
  simp only [proj, List.mem_filter, Bool.and_eq_true, leftOK_iff, rightOK_iff]
  constructor
  · rintro ⟨ha, ⟨xs, hx, hcx⟩, ⟨ys, hy, hcy⟩⟩
    have hlen : xs.length = pre.length := hx.length_eq
    refine ⟨xs ++ a :: ys, ?_, ?_, xs, ys, rfl, hlen⟩
    · rw [mem_joint, forall₂_split hlen, chainOK_append_cons, hcx, hcy]
      exact ⟨⟨hx, ha, hy⟩, rfl⟩
    · rw [← hlen]; simp
  · rintro ⟨as, hj, -, xs, ys, rfl, hlen⟩
    rw [mem_joint, forall₂_split hlen, chainOK_append_cons, Bool.and_eq_true] at hj
    obtain ⟨⟨hx, ha, hy⟩, hcx, hcy⟩ := hj
    exact ⟨ha, ⟨xs, hx, hcx⟩, ⟨ys, hy, hcy⟩⟩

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
