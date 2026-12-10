import Cascade.Assembly
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Admitted conditions, formed presents and viability: a graded family, not a choice (B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.

## The junction

The historical replay's `CoupledFormation.formed_iff_hasSucc` (Second Assembly basis, not transferred
here) treats a *formed present* at input `x` as an admissible condition with an admissible response at
`x`; a deadlocked admissible condition has none.  The preparation questions PA-B04 and PA-G01 ask for
conditions meaningful *before* an exercised response.  This file shows that admission and (the union
over inputs of) the formed present are the first two members of a descending family that viability
theory studies (Aubin; Saint-Pierre's discrete algorithm `K_{n+1} = {x ∈ K_n | ∃u, S(x,u) ∩ K_n ≠ ∅}`),
that the replay's formed present *at a fixed input* is an input-indexed slice of its first stage, and
that the choice among these carriers changes warranted answers.

**Who chooses?**  The independent critic (`CRITIC.md`, finding 6) pointed out that there are at least
four kernels — ∃/∀ input × ∃/∀ response — and that which one fits depends on whether the environment,
the system or nondeterminism chooses.  `Viab` treats inputs as controls (∃ input, ∃ response); `Inv`
below is the *discriminating-kernel* pattern (∀ input, ∃ response; Cardaliaguet), **not** Aubin's
invariance kernel (∀ evolutions), which is `AInv`.  The replay treats inputs as exogenous references.

* `Sys`: admitted conditions `adm` and a step relation indexed by inputs (supplied laws; no claim of
  physical totality).
* `formedAt T x`: the replay's notion, generically — admitted with an admitted response on `x`.
* `pre T K`: admitted with *some* input leading to `K`; `formedN T n`: admitted and able to respond
  admissibly `n` times in succession (`formedN 0 = adm`, `formedN 1 = ⋃ₓ formedAt x`).
* `Viab T`: the **viability kernel**, the union of all viability domains in `adm`.
  - `viab_domain`, `viab_largest`: it is itself a viability domain, and the largest.
  - `viab_fixed`: it is a fixed point of `pre`; `viab_greatest_fixed`: the greatest one.
  - `viab_sub_formedN`, `formedN_antitone`: it lies under the whole descending chain.
  - `viab_eq_of_stable`: once the chain stabilizes it equals the kernel (Saint-Pierre's stopping rule).
  - `viab_eq_iInter`: with finitely many conditions the kernel is the intersection of the chain.
  - `adm_viable_iff`: admission is closed under some continuation iff it equals its kernel.
* `Inv T`: the **discriminating kernel** — conditions that can respond admissibly to every input,
  forever.  `inv_sub_viab` (with an input available) and `Example.inv_strict`.
* `AInv T`: Aubin's **invariance kernel** pattern — every response to every input stays admitted
  (existence of a response not required).  `ainv_domain`.
* `Example.passive_viable`: a passive condition modelled by a stay-put (stutter) response is viable;
  passivity is *not* deadlock.  (The first draft's gloss conflated them — critic finding 8.)
* Without finiteness `viab_eq_iInter` fails: the critic's `CriticProbe.Kernels.root_formed_not_viab`
  gives a condition formed to every finite depth and not viable.
* **The choice changes answers** (`Example.field_changes`): with one deadlocked admitted condition,
  the field of "which condition" over admitted conditions has two values, over formed presents one.
  Making every condition predictive silently removes the deadlocked, passive or terminal conditions
  from the family a whole question is asked over.
* **Realized responses carry more than formed conditions** (`Example.response_not_function`): one
  formed condition, two admissible responses — realized contribution needs its own carrier.

So *admitted condition*, *enabled condition at an input*, *n-step formed*, *viable*, *discriminating*,
*invariant* and *realized edge* are distinct carriers with explicit maps between them.  Which one a question should be
asked over is an interpretive decision that the mathematics exposes rather than settles.
-/

set_option autoImplicit false

namespace B3A08.Formation

open Cascade.Answer

variable {S X : Type}

/-- A relational system: admitted conditions and an input-indexed step relation. -/
structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable (T : Sys S X)

/-- Admitted, with an admitted response at input `x` (the replay's formed present, generically). -/
def formedAt (x : X) : Set S := {s | s ∈ T.adm ∧ ∃ s', T.step s x s' ∧ s' ∈ T.adm}

/-- Admitted, with some input leading into `K`. -/
def pre (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ K}

/-- Admitted, with every input admitting a response into `K`. -/
def preAll (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∀ x, ∃ s', T.step s x s' ∧ s' ∈ K}

/-- `n`-step formation: `0` is admission, `n+1` requires a response into the `n`-step formed. -/
def formedN : ℕ → Set S
  | 0 => T.adm
  | n + 1 => pre T (formedN n)

/-- A viability domain: inside admission, every member has some admissible continuation inside. -/
def ViabDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D

/-- The viability kernel. -/
def Viab : Set S := ⋃₀ {D | ViabDomain T D}

/-- An invariance domain: every member responds inside to every input. -/
def InvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x, ∃ s', T.step s x s' ∧ s' ∈ D

/-- The invariance (discriminating) kernel. -/
def Inv : Set S := ⋃₀ {D | InvDomain T D}

theorem formedN_one : formedN T 1 = ⋃ x, formedAt T x := by
  ext s
  simp only [formedN, pre, formedAt, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hs, x, s', h, h'⟩; exact ⟨x, hs, s', h, h'⟩
  · rintro ⟨x, hs, s', h, h'⟩; exact ⟨hs, x, s', h, h'⟩

theorem pre_mono {K K' : Set S} (h : K ⊆ K') : pre T K ⊆ pre T K' :=
  fun _ ⟨hs, x, s', hst, hk⟩ => ⟨hs, x, s', hst, h hk⟩

theorem pre_sub_adm (K : Set S) : pre T K ⊆ T.adm := fun _ h => h.1

theorem formedN_succ_sub : ∀ n, formedN T (n + 1) ⊆ formedN T n
  | 0 => pre_sub_adm T _
  | n + 1 => pre_mono T (formedN_succ_sub n)

theorem formedN_antitone : Antitone (formedN T) :=
  antitone_nat_of_succ_le (formedN_succ_sub T)

theorem viab_domain : ViabDomain T (Viab T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩
    obtain ⟨x, s', h, h'⟩ := hD.2 s hs
    exact ⟨x, s', h, D, hD, h'⟩

theorem viab_largest {D : Set S} (hD : ViabDomain T D) : D ⊆ Viab T :=
  fun _ hs => ⟨D, hD, hs⟩

/-- **The viability kernel is a fixed point of `pre`.** -/
theorem viab_fixed : pre T (Viab T) = Viab T := by
  apply Set.Subset.antisymm
  · intro s hs
    have hD : ViabDomain T (insert s (Viab T)) := by
      refine ⟨Set.insert_subset hs.1 (viab_domain T).1, ?_⟩
      intro t ht
      rcases ht with rfl | ht
      · obtain ⟨x, s', h, h'⟩ := hs.2
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
      · obtain ⟨x, s', h, h'⟩ := (viab_domain T).2 t ht
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
    exact viab_largest T hD (Set.mem_insert _ _)
  · intro s hs
    exact ⟨(viab_domain T).1 hs, (viab_domain T).2 s hs⟩

/-- **It is the greatest fixed point** (indeed the greatest post-fixed point). -/
theorem viab_greatest_fixed {K : Set S} (hK : K ⊆ pre T K) : K ⊆ Viab T :=
  viab_largest T ⟨fun _ hs => (hK hs).1, fun s hs => (hK hs).2⟩

theorem viab_sub_formedN : ∀ n, Viab T ⊆ formedN T n
  | 0 => (viab_domain T).1
  | n + 1 => by
    rw [← viab_fixed T]
    exact pre_mono T (viab_sub_formedN n)

/-- **Saint-Pierre's stopping rule**: once the chain is stationary, it is the kernel. -/
theorem viab_eq_of_stable {n : ℕ} (h : formedN T (n + 1) = formedN T n) : Viab T = formedN T n := by
  apply Set.Subset.antisymm (viab_sub_formedN T n)
  apply viab_greatest_fixed
  intro s hs
  have : s ∈ formedN T (n + 1) := h ▸ hs
  exact this

/-- **With finitely many conditions, the kernel is the intersection of the chain.** -/
theorem viab_eq_iInter [Finite S] : Viab T = ⋂ n, formedN T n := by
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition (formedN_antitone T)
  rw [viab_eq_of_stable T (hn (n + 1) (Nat.le_succ n)).symm]
  apply Set.Subset.antisymm
  · intro s hs
    refine Set.mem_iInter.2 fun m => ?_
    rcases le_total m n with h | h
    · exact formedN_antitone T h hs
    · exact hn m h ▸ hs
  · exact Set.iInter_subset _ n

/-- **Admission is closed under some continuation exactly when it is its own viability kernel**
(PA-B04 (d): a same-instant admissibility need not be invariant under a step; this measures how far). -/
theorem adm_viable_iff : ViabDomain T T.adm ↔ Viab T = T.adm := by
  constructor
  · intro h
    exact Set.Subset.antisymm (viab_domain T).1 (viab_largest T h)
  · intro h
    rw [← h]
    exact viab_domain T

/-! ### Invariance -/

theorem inv_domain : InvDomain T (Inv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x
    obtain ⟨s', h, h'⟩ := hD.2 s hs x
    exact ⟨s', h, D, hD, h'⟩

/-- With some input available, invariance implies viability. -/
theorem inv_sub_viab [Nonempty X] : Inv T ⊆ Viab T := by
  apply viab_largest
  refine ⟨(inv_domain T).1, fun s hs => ?_⟩
  obtain ⟨s', h, h'⟩ := (inv_domain T).2 s hs (Classical.arbitrary X)
  exact ⟨_, s', h, h'⟩

/-- Aubin's invariance pattern: every response to every input stays inside. -/
def AInvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x s', T.step s x s' → s' ∈ D

def AInv : Set S := ⋃₀ {D | AInvDomain T D}

theorem ainv_domain : AInvDomain T (AInv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x s' h
    exact ⟨D, hD, hD.2 s hs x s' h⟩

/-! ## Examples: the choice of carrier changes answers -/

namespace Example

/-- Two conditions; `true` can stay, `false` is admitted but has no response (a deadlock or a terminal
condition — *not* a passive one, see `passive_viable`).  One input. -/
def T₁ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s = true ∧ s' = true⟩

theorem formed_eq : formedAt T₁ () = {true} := by
  ext s; cases s <;> simp [formedAt, T₁]

theorem viab_eq : Viab T₁ = {true} := by
  apply Set.Subset.antisymm
  · intro s hs
    have := (viab_domain T₁).2 s hs
    obtain ⟨_, _, h, _⟩ := this
    simpa using h.1
  · intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact viab_largest T₁ (D := {true}) ⟨by simp [T₁], fun s hs => ⟨(), true, ⟨hs, rfl⟩, rfl⟩⟩ rfl

/-- **The carrier changes the warranted answer.**  "Which condition?" has two possible answers over
admitted conditions and one over formed presents. -/
theorem field_changes :
    Field T₁.adm id = {true, false} ∧ Field (formedAt T₁ ()) id = {true} := by
  constructor
  · ext b; cases b <;> simp [Field, T₁]
  · rw [formed_eq]; simp [Field]

/-- Two inputs; `true` survives only input `0`. -/
def T₂ : Sys Bool Bool := ⟨Set.univ, fun s x s' => s = true ∧ x = false ∧ s' = true⟩

theorem inv_strict : true ∈ Viab T₂ ∧ true ∉ Inv T₂ := by
  constructor
  · exact viab_largest T₂ (D := {true}) ⟨by simp [T₂], fun s hs => ⟨false, true, ⟨hs, rfl, rfl⟩, rfl⟩⟩ rfl
  · intro h
    obtain ⟨s', hs', -⟩ := (inv_domain T₂).2 true h true
    exact Bool.noConfusion hs'.2.1

/-- One condition with two admissible responses. -/
def T₃ : Sys Bool Unit := ⟨Set.univ, fun s _ _ => s = true⟩

/-- **A realized response is not a function of the formed condition.** -/
theorem response_not_function :
    true ∈ formedAt T₃ () ∧ T₃.step true () true ∧ T₃.step true () false := by
  refine ⟨⟨trivial, true, rfl, trivial⟩, rfl, rfl⟩

/-- A passive condition: nothing switches; each condition persists by a stay-put response. -/
def T₄ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s' = s⟩

/-- **Passivity is not deadlock**: every condition of a stutter system is viable. -/
theorem passive_viable : Viab T₄ = Set.univ :=
  Set.eq_univ_of_forall fun s => viab_largest T₄ (D := Set.univ)
    ⟨fun _ _ => trivial, fun s _ => ⟨(), s, rfl, trivial⟩⟩ trivial

end Example

end B3A08.Formation
