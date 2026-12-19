import B050.Remedy
import B050.Drawer

/-!
# B050 — a König bridge: eventually-settling policies that are closed are bounded

General setting: cases `X`, two-valued tests `t : ι → X → Bool`, responses `Y`. A policy reads the
record of outcomes so far and either asks a test or answers (`Drawer.Policy`, generalized).

*Branch.* `h : ℕ → List Bool` is an (unstopped) branch of `p` over `Γ` when, at every stage `k`,
the policy has not answered at `h k`, and the finite stretch `h 0, …, h k` is the run of some case
of `Γ` (`IsBranch`). *Closed.* `p` is closed on `Γ` when every branch is the whole run of a single
case of `Γ` (`ClosedOn`).

* `closedOn_iff_uniform_bound`: if every case of `Γ` eventually stops, `p` is closed on `Γ` iff
  there is a uniform stage `K` by which every case has stopped (forward: König for binary
  branching, proved directly; converse: `closedOn_of_uniform_bound`).
* `settleable_of_uniform_bound`: a uniform bound turns `p` into a well-founded `Strat` with at most
  `K` readings that settles `Γ`.
* `settleable_of_closed`: hence an eventually-settling closed policy yields `Settleable … K Γ`.
* Drawers: `search` is not closed on `W` (the all-miss branch), and is closed on `univ`
  (realized by `none`), where it fails to settle instead.
-/

namespace B050.Closure

open B050.Remedy
open A009.Settle

variable {X Y ι : Type}

/-- A policy reads the record so far and asks a test (`inl`) or answers (`inr`). -/
def Policy (ι Y : Type) := List Bool → ι ⊕ Y

/-- The record after `k` steps of `p` on case `c` (it stays put once `p` answers). -/
def run (t : ι → X → Bool) (p : Policy ι Y) (c : X) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
      match p (run t p c k) with
      | .inl i => run t p c k ++ [t i c]
      | .inr _ => run t p c k

/-- `p` has answered on `c` by stage `k`. -/
def Stopped (t : ι → X → Bool) (p : Policy ι Y) (c : X) (k : ℕ) : Prop :=
  ∃ y, p (run t p c k) = .inr y

def SettlesEventually (R : X → Y → Prop) (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) :
    Prop :=
  ∀ c ∈ Γ, ∃ k y, p (run t p c k) = .inr y ∧ ∀ c' ∈ Γ, run t p c' k = run t p c k → R c' y

/-- `h` is an unstopped branch of `p` over `Γ`: at every stage `k` the policy has not answered at
`h k`, and the stretch `h 0, …, h k` is the run of some case of `Γ`. -/
def IsBranch (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) (h : ℕ → List Bool) : Prop :=
  ∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, ∀ j ≤ k, run t p c j = h j

/-- `p` is closed on `Γ`: every unstopped branch over `Γ` is the run of a single case of `Γ`. -/
def ClosedOn (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) : Prop :=
  ∀ h, IsBranch t p Γ h → ∃ c ∈ Γ, ∀ k, run t p c k = h k

/-- The coordinator's literal wording: each `h k` separately is an unstopped record of some case
(no coherence between stages required). -/
def IsRunLit (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) (h : ℕ → List Bool) : Prop :=
  ∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, run t p c k = h k

def ClosedLitOn (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) : Prop :=
  ∀ h, IsRunLit t p Γ h → ∃ c ∈ Γ, ∀ k, run t p c k = h k

/-- The literal closure is (at least) as strong as `ClosedOn`, so results assuming `ClosedOn`
apply under it. -/
theorem closedOn_of_closedLitOn {t : ι → X → Bool} {p : Policy ι Y} {Γ : Set X}
    (hl : ClosedLitOn t p Γ) : ClosedOn t p Γ := fun h hb =>
  hl h fun k => ⟨(hb k).1, let ⟨c, hc, hj⟩ := (hb k).2; ⟨c, hc, hj k le_rfl⟩⟩

/-! ## Runs -/

section Runs

variable {t : ι → X → Bool} {p : Policy ι Y} {c : X}

theorem run_succ_inl {k : ℕ} {i : ι} (h : p (run t p c k) = .inl i) :
    run t p c (k + 1) = run t p c k ++ [t i c] := by
  simp only [run, h]

theorem run_succ_inr {k : ℕ} {y : Y} (h : p (run t p c k) = .inr y) :
    run t p c (k + 1) = run t p c k := by
  simp only [run, h]

theorem run_stable {k : ℕ} {y : Y} (h : p (run t p c k) = .inr y) :
    ∀ d, run t p c (k + d) = run t p c k
  | 0 => rfl
  | d + 1 => by
      rw [← Nat.add_assoc, run_succ_inr (y := y) (by rw [run_stable h d]; exact h), run_stable h d]

theorem stopped_mono {j k : ℕ} (hs : Stopped t p c j) (hjk : j ≤ k) : Stopped t p c k := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact ⟨y, by rw [run_stable hy d]; exact hy⟩

theorem run_prefix_succ (k : ℕ) : run t p c k <+: run t p c (k + 1) := by
  cases h : p (run t p c k) with
  | inl i => rw [run_succ_inl h]; exact List.prefix_append _ _
  | inr y => rw [run_succ_inr h]

theorem run_prefix {j : ℕ} : ∀ k, j ≤ k → run t p c j <+: run t p c k
  | 0, hj => by
      have : j = 0 := by omega
      subst this; exact List.prefix_refl _
  | k + 1, hj => by
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (run_prefix k (by omega)).trans (run_prefix_succ k)
      · have : j = k + 1 := by omega
        subst this; exact List.prefix_refl _

theorem exists_inl_of_not_stopped {k : ℕ} (h : ¬ Stopped t p c k) :
    ∃ i, p (run t p c k) = .inl i := by
  cases hp : p (run t p c k) with
  | inl i => exact ⟨i, rfl⟩
  | inr y => exact (h ⟨y, hp⟩).elim

theorem length_run_of_not_stopped : ∀ k, ¬ Stopped t p c k → (run t p c k).length = k
  | 0, _ => rfl
  | k + 1, h => by
      have hk : ¬ Stopped t p c k := fun hs => h (stopped_mono hs (Nat.le_succ k))
      obtain ⟨i, hi⟩ := exists_inl_of_not_stopped hk
      rw [run_succ_inl hi, List.length_append, length_run_of_not_stopped k hk]; rfl

end Runs

/-! ## König: closed + eventually stopping ⇒ uniformly bounded -/

/-- The record `r` is extendable: arbitrarily long unstopped runs of cases of `Γ` pass through
it. -/
def Extendable (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) (r : List Bool) : Prop :=
  ∀ K, ∃ c ∈ Γ, ¬ Stopped t p c (r.length + K) ∧ run t p c r.length = r

theorem extendable_step {t : ι → X → Bool} {p : Policy ι Y} {Γ : Set X} {r : List Bool}
    (hr : Extendable t p Γ r) :
    Extendable t p Γ (r ++ [false]) ∨ Extendable t p Γ (r ++ [true]) := by
  by_cases h0 : Extendable t p Γ (r ++ [false])
  · exact Or.inl h0
  · right
    obtain ⟨K0, hK0⟩ := not_forall.mp h0
    intro K
    obtain ⟨c, hc, hns, hrun⟩ := hr (K0 + K + 1)
    have hns' : ¬ Stopped t p c r.length := fun hs => hns (stopped_mono hs (by omega))
    obtain ⟨i, hi⟩ := exists_inl_of_not_stopped hns'
    have hsucc := run_succ_inl hi
    rw [hrun] at hsucc
    have hlen : ∀ b : Bool, (r ++ [b]).length = r.length + 1 := by simp
    cases hb : t i c with
    | false =>
        exfalso; apply hK0
        refine ⟨c, hc, ?_, ?_⟩
        · rw [hlen]; intro hs; exact hns (stopped_mono hs (by omega))
        · rw [hlen, hsucc, hb]
    | true =>
        refine ⟨c, hc, ?_, ?_⟩
        · rw [hlen]; intro hs; exact hns (stopped_mono hs (by omega))
        · rw [hlen, hsucc, hb]

/-- One step down the extendable tree. -/
noncomputable def nextRec (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) (r : List Bool) :
    List Bool := by
  classical
  exact if Extendable t p Γ (r ++ [false]) then r ++ [false] else r ++ [true]

/-- The branch chosen through the extendable tree. -/
noncomputable def branch (t : ι → X → Bool) (p : Policy ι Y) (Γ : Set X) : ℕ → List Bool
  | 0 => []
  | k + 1 => nextRec t p Γ (branch t p Γ k)

section Branch

variable {t : ι → X → Bool} {p : Policy ι Y} {Γ : Set X}

theorem nextRec_eq (r : List Bool) : ∃ b, nextRec t p Γ r = r ++ [b] := by
  unfold nextRec; split_ifs
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem extendable_nextRec {r : List Bool} (hr : Extendable t p Γ r) :
    Extendable t p Γ (nextRec t p Γ r) := by
  unfold nextRec; split_ifs with h
  · exact h
  · exact (extendable_step hr).resolve_left h

theorem branch_extendable (h0 : Extendable t p Γ []) : ∀ k, Extendable t p Γ (branch t p Γ k)
  | 0 => h0
  | k + 1 => extendable_nextRec (branch_extendable h0 k)

theorem branch_length : ∀ k, (branch t p Γ k).length = k
  | 0 => rfl
  | k + 1 => by
      obtain ⟨b, hb⟩ := nextRec_eq (t := t) (p := p) (Γ := Γ) (branch t p Γ k)
      simp only [branch, hb, List.length_append, branch_length k, List.length_singleton]

theorem branch_prefix {j : ℕ} : ∀ k, j ≤ k → branch t p Γ j <+: branch t p Γ k
  | 0, hj => by
      have : j = 0 := by omega
      subst this; exact List.prefix_refl _
  | k + 1, hj => by
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · obtain ⟨b, hb⟩ := nextRec_eq (t := t) (p := p) (Γ := Γ) (branch t p Γ k)
        refine (branch_prefix k (by omega)).trans ?_
        show branch t p Γ k <+: nextRec t p Γ (branch t p Γ k)
        rw [hb]; exact List.prefix_append _ _
      · have : j = k + 1 := by omega
        subst this; exact List.prefix_refl _

end Branch

/-- A uniform stopping bound closes the policy (no stopping hypothesis is needed for this
direction). -/
theorem closedOn_of_uniform_bound {t : ι → X → Bool} {p : Policy ι Y} {Γ : Set X}
    {K : ℕ} (hK : ∀ c ∈ Γ, Stopped t p c K) : ClosedOn t p Γ := by
  intro h hb
  obtain ⟨hns, c, hc, hj⟩ := hb K
  obtain ⟨y, hy⟩ := hK c hc
  exact (hns y (by rw [← hj K le_rfl]; exact hy)).elim

/-- **König bridge (uniform bound).** If every case of `Γ` eventually stops, then `p` is closed on
`Γ` exactly when some stage `K` bounds every case's stopping time.  The forward direction is König
for binary branching, proved directly; the converse is `closedOn_of_uniform_bound` (critic-2). -/
theorem closedOn_iff_uniform_bound {t : ι → X → Bool} {p : Policy ι Y} {Γ : Set X}
    (hstop : ∀ c ∈ Γ, ∃ k, Stopped t p c k) :
    ClosedOn t p Γ ↔ ∃ K, ∀ c ∈ Γ, Stopped t p c K := by
  refine ⟨fun hcl => ?_, fun ⟨_, hK⟩ => closedOn_of_uniform_bound hK⟩
  by_contra hno
  push Not at hno
  have h0 : Extendable t p Γ [] := fun K => by
    obtain ⟨c, hc, hns⟩ := hno K
    exact ⟨c, hc, by simpa using hns, rfl⟩
  have hb : IsBranch t p Γ (branch t p Γ) := by
    intro k
    obtain ⟨c, hc, hns, hrun⟩ := branch_extendable h0 k 0
    simp only [branch_length, Nat.add_zero] at hns hrun
    refine ⟨fun y hy => hns ⟨y, by rw [hrun]; exact hy⟩, c, hc, fun j hj => ?_⟩
    have hnsj : ¬ Stopped t p c j := fun hs => hns (stopped_mono hs hj)
    have e1 := List.prefix_iff_eq_take.mp (run_prefix (t := t) (p := p) (c := c) k hj)
    have e2 := List.prefix_iff_eq_take.mp (branch_prefix (t := t) (p := p) (Γ := Γ) k hj)
    rw [e1, e2, hrun, length_run_of_not_stopped j hnsj, branch_length]
  obtain ⟨c, hc, hall⟩ := hcl _ hb
  obtain ⟨k, y, hy⟩ := hstop c hc
  exact (hb k).1 y (by rw [← hall k]; exact hy)

/-! ## From a uniform bound to a well-founded strategy -/

/-- Truncate a policy at depth `n`, starting from record `r`. -/
def toStrat [Inhabited Y] (p : Policy ι Y) : ℕ → List Bool → Strat ι Bool Y
  | 0, r => match p r with
    | .inl _ => .stop default
    | .inr y => .stop y
  | n + 1, r => match p r with
    | .inl i => .ask i (fun b => toStrat p n (r ++ [b]))
    | .inr y => .stop y

theorem toStrat_within [Inhabited Y] {p : Policy ι Y} {A : Set ι}
    (hA : ∀ r i, p r = .inl i → i ∈ A) : ∀ n r, (toStrat p n r).Within A n
  | 0, r => by cases h : p r <;> simp [toStrat, h, Strat.Within]
  | n + 1, r => by
      cases h : p r with
      | inl i =>
          simp only [toStrat, h]
          exact ⟨hA r i h, fun b => toStrat_within hA n _⟩
      | inr y => simp only [toStrat, h]; trivial

theorem toStrat_settles [Inhabited Y] {R : X → Y → Prop} {t : ι → X → Bool} {p : Policy ι Y}
    {Γ : Set X} (hset : SettlesEventually R t p Γ) (n : ℕ) :
    ∀ (r : List Bool) (m : ℕ) (Δ : Set X), Δ ⊆ Γ → (∀ c ∈ Δ, run t p c m = r) →
      (∀ c ∈ Δ, Stopped t p c (m + n)) → settles R t (toStrat p n r) Δ := by
  induction n with
  | zero =>
      intro r m Δ hΔ hr hst
      cases h : p r with
      | inl i =>
          simp only [toStrat, h]
          intro c hc
          obtain ⟨y, hy⟩ := hst c hc
          rw [Nat.add_zero, hr c hc, h] at hy
          cases hy
      | inr y =>
          simp only [toStrat, h]
          intro c hc
          obtain ⟨k, y', hk, hall⟩ := hset c (hΔ hc)
          have hm : p (run t p c m) = .inr y := by rw [hr c hc]; exact h
          have hkm : run t p c k = run t p c m := by
            rw [← run_stable hk m, Nat.add_comm, run_stable hm k]
          rw [hkm, hm] at hk
          cases hk
          exact hall c (hΔ hc) rfl
  | succ n ih =>
      intro r m Δ hΔ hr hst
      cases h : p r with
      | inl i =>
          simp only [toStrat, h]
          intro o
          apply ih (r ++ [o]) (m + 1) (cell t Δ i o) (fun c hc => hΔ hc.1)
          · rintro c ⟨hc, hco⟩
            rw [run_succ_inl (by rw [hr c hc]; exact h), hr c hc, hco]
          · rintro c ⟨hc, -⟩
            have := hst c hc
            rwa [show m + (n + 1) = m + 1 + n by omega] at this
      | inr y =>
          simp only [toStrat, h]
          intro c hc
          obtain ⟨k, y', hk, hall⟩ := hset c (hΔ hc)
          have hm : p (run t p c m) = .inr y := by rw [hr c hc]; exact h
          have hkm : run t p c k = run t p c m := by
            rw [← run_stable hk m, Nat.add_comm, run_stable hm k]
          rw [hkm, hm] at hk
          cases hk
          exact hall c (hΔ hc) rfl

/-- A uniform stopping bound `K` makes `Γ` settleable by a well-founded strategy with at most `K`
readings (tests drawn from any `A` containing every test `p` may ask). -/
theorem settleable_of_uniform_bound [Inhabited Y] {R : X → Y → Prop} {t : ι → X → Bool}
    {p : Policy ι Y} {Γ : Set X} {A : Set ι} (hA : ∀ r i, p r = .inl i → i ∈ A)
    (hset : SettlesEventually R t p Γ) {K : ℕ} (hK : ∀ c ∈ Γ, Stopped t p c K) :
    Settleable R t A K Γ :=
  ⟨toStrat p K [], toStrat_within hA K [],
    toStrat_settles hset K [] 0 Γ subset_rfl (fun _ _ => rfl)
      (fun c hc => by simpa using hK c hc)⟩

/-- **König bridge.** A policy that settles `Γ` eventually and is closed on `Γ` yields a
well-founded strategy settling `Γ` within some finite number `K` of readings. -/
theorem settleable_of_closed [Inhabited Y] {R : X → Y → Prop} {t : ι → X → Bool}
    {p : Policy ι Y} {Γ : Set X} {A : Set ι} (hA : ∀ r i, p r = .inl i → i ∈ A)
    (hset : SettlesEventually R t p Γ) (hcl : ClosedOn t p Γ) :
    ∃ K, (∀ c ∈ Γ, Stopped t p c K) ∧ Settleable R t A K Γ := by
  obtain ⟨K, hK⟩ := (closedOn_iff_uniform_bound
    (fun c hc => let ⟨k, y, hk, _⟩ := hset c hc; ⟨k, y, hk⟩)).1 hcl
  exact ⟨K, hK, settleable_of_uniform_bound hA hset hK⟩

/-! ## The drawers -/

namespace DrawerInstance

open B050.Drawer (Case W search)

theorem run_eq (p : Drawer.Policy) (c : Case) :
    ∀ k, run Drawer.t p c k = Drawer.run p c k
  | 0 => rfl
  | k + 1 => by
      have ih := run_eq p c k
      cases h : p (Drawer.run p c k) with
      | inl i =>
          rw [run_succ_inl (p := (p : Policy ℕ Bool)) (by rw [ih]; exact h), ih]
          simp only [Drawer.run, h]
      | inr y =>
          rw [run_succ_inr (p := (p : Policy ℕ Bool)) (by rw [ih]; exact h), ih]
          simp only [Drawer.run, h]

theorem settlesEventually_iff (p : Drawer.Policy) (Γ : Set Case) :
    SettlesEventually Drawer.R Drawer.t p Γ ↔ Drawer.SettlesEventually p Γ := by
  simp only [SettlesEventually, Drawer.SettlesEventually, run_eq]

/-- The all-miss records. -/
def allMiss (k : ℕ) : List Bool := List.replicate k false

/-- The all-miss records form an unstopped branch of `search` over `W`: each stage is the record
of a warranted case (`some k`). -/
theorem isBranch_allMiss_W : IsBranch Drawer.t search W allMiss := by
  intro k
  refine ⟨fun y => by simp [allMiss, search], some k, ⟨k, rfl⟩, fun j hj => ?_⟩
  rw [run_eq]; exact Drawer.run_search_before k j hj

/-- No warranted case realizes the all-miss branch: `some m` hits at stage `m + 1`. -/
theorem allMiss_not_realized_W : ¬ ∃ c ∈ W, ∀ k, run Drawer.t search c k = allMiss k := by
  rintro ⟨_, ⟨m, rfl⟩, hall⟩
  have h := hall (m + 1)
  rw [run_eq, Drawer.run_search_hit] at h
  have : true ∈ allMiss (m + 1) := by rw [← h]; simp
  simp [allMiss] at this

/-- `search` is not closed on `W` (direct witness: the all-miss branch). -/
theorem search_not_closed_W : ¬ ClosedOn Drawer.t search W := fun hcl =>
  allMiss_not_realized_W (hcl _ isBranch_allMiss_W)

/-- The same conclusion through the bridge: `search` settles `W` eventually, but no well-founded
strategy settles `W`, so `search` cannot be closed on `W`.  (A second proof of
`search_not_closed_W`.) -/
example : ¬ ClosedOn Drawer.t search W := fun hcl => by
  obtain ⟨K, -, hK⟩ := settleable_of_closed (A := Set.univ) (fun _ _ _ => trivial)
    ((settlesEventually_iff search W).mpr Drawer.search_settles_eventually) hcl
  exact Drawer.not_settleable_warranted Set.univ K hK

/-- On `W` there is no uniform stopping bound, although every warranted case stops. -/
theorem search_no_uniform_bound_W : ¬ ∃ K, ∀ c ∈ W, Stopped Drawer.t search c K := by
  rintro ⟨K, hK⟩
  exact Drawer.not_settleable_warranted Set.univ K
    (settleable_of_uniform_bound (fun _ _ _ => trivial)
      ((settlesEventually_iff search W).mpr Drawer.search_settles_eventually) hK)

theorem run_search_none : ∀ k, Drawer.run search none k = List.replicate k false
  | 0 => rfl
  | k + 1 => by
      have hs : search (Drawer.run search none k) = .inl k := by
        rw [run_search_none k]; simp [search]
      simp only [Drawer.run, hs]
      rw [run_search_none k, List.replicate_succ']
      simp [Drawer.t]

theorem run_search_of_no_hit (c : Case) :
    ∀ k, true ∉ Drawer.run search c k → Drawer.run search c k = List.replicate k false
  | 0, _ => rfl
  | k + 1, h => by
      by_cases hq : true ∈ Drawer.run search c k
      · exfalso; apply h
        have hs : search (Drawer.run search c k) =
            .inr (decide (Even ((Drawer.run search c k).length - 1))) := by simp [search, hq]
        simp only [Drawer.run, hs]; exact hq
      · have e := run_search_of_no_hit c k hq
        have hs : search (Drawer.run search c k) = .inl k := by rw [e]; simp [search]
        simp only [Drawer.run, hs] at h ⊢
        rw [e] at h ⊢
        have htk : Drawer.t k c = false := by
          cases htk : Drawer.t k c
          · rfl
          · exfalso; apply h; simp [htk]
        rw [htk, List.replicate_succ']

/-- Without the warrant, `search` is closed: every branch is realized by the empty cabinet. -/
theorem search_closed_univ : ClosedOn Drawer.t search Set.univ := by
  intro h hb
  refine ⟨none, trivial, fun k => ?_⟩
  obtain ⟨hns, c, -, hc⟩ := hb k
  have hck := hc k le_rfl
  rw [run_eq] at hck ⊢
  rw [run_search_none, ← hck]
  symm
  apply run_search_of_no_hit
  intro htrue
  apply hns (decide (Even ((h k).length - 1)))
  rw [← hck]; simp [search, htrue]

/-- …and there it fails for the other reason: it does not settle eventually. -/
theorem search_not_settles_univ :
    ¬ SettlesEventually Drawer.R Drawer.t search Set.univ := by
  rw [settlesEventually_iff]; exact Drawer.no_policy_settles_unwarranted search

end DrawerInstance

end B050.Closure
