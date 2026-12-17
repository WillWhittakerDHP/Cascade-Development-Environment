import Research.Representatives.Core
import Research.RR14.OneExcursion

/-!
# Instance: pooling excursion relations as a constructed representative

Members are excursion relations `σ : ℕ → V → V → Prop` (for a fixed inside step relation `Ein`),
the family is `Fm`, the representative is the pool `RR14.pool Fm` (the union of the relations).
For a fixed excursion budget `m`, a question is a triple `(S, T, ℓ)` answered by
`RR14.RouteC Ein σ S T ℓ m`.  Requirements are single excursion edges `(j, x, y)`, read in a member
as `σ j x y` (`edgeSat`).  A walk with `n` excursions is certified by its `n` excursion edges
(`edges_of_csteps`).

* `pool_exact_of_jointUpTo`: if any `m` separately pooled edges lie in one member, pooling is exact
  at budget `m` (criterion (b)).
* RR14's `union_exact_one`, proved again from (b) with `jointUpTo_one` (an `example`: the statement
  has one name, RR14's).
* RR14's `union_exact_le`, proved again from (b), applied to the family of pools of at most `m`
  members (an `example`, likewise).
* `pool_exact_of_directed`: if the family is directed under the questions "contains these edges",
  pooling is exact at every budget (criterion (a) with jointness from (d)).
* `same_walk_of_le_one`: the excursion edges of a pooled walk with at most one excursion lie in a
  single member, so the same walk runs there (witness transfer).
* `Through.*`: a pooled walk `s ⇝ u ⇝ z` using excursions of two different members occurs in no
  member, while a member has `s ⇝ v ⇝ z`: the endpoint question is decided, "passes through `u`"
  is not.
-/

namespace Cascade.Research.Representatives.Pooling

open Cascade.Research.RR14

variable {V : Type}

/-- An excursion requirement `(j, x, y)`: an excursion of length `j` from `x` to `y`. -/
abbrev Edge (V : Type) := ℕ × V × V

/-- A member's reading of an edge requirement. -/
def edgeSat (σ : ℕ → V → V → Prop) (e : Edge V) : Prop := σ e.1 e.2.1 e.2.2

/-- A counted walk is determined by its excursion edges: it runs through any excursion relation
containing them. -/
theorem edges_of_csteps {Ein : V → V → Prop} {σ' : ℕ → V → V → Prop} {n k : ℕ} {a b : V}
    (w : CSteps Ein σ' n k a b) :
    ∃ L : List (Edge V), L.length = n ∧ (∀ e ∈ L, edgeSat σ' e) ∧
      ∀ σ : ℕ → V → V → Prop, (∀ e ∈ L, edgeSat σ e) → CSteps Ein σ n k a b := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, fun _ _ => .nil a⟩
  | inStep he _ ih =>
    obtain ⟨L, hL, h1, h2⟩ := ih
    exact ⟨L, hL, h1, fun σ h => .inStep he (h2 σ h)⟩
  | @exc n j k a m b hs _ ih =>
    obtain ⟨L, hL, h1, h2⟩ := ih
    refine ⟨(j, a, m) :: L, by simp [hL], fun e he => ?_, fun σ h => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact hs
      · exact h1 e he
    · exact .exc (h (j, a, m) (by simp)) (h2 σ fun e he => h e (List.mem_cons_of_mem _ he))

section Budget
variable (Ein : V → V → Prop) (m : ℕ)

/-- A route question at budget `m`: `(S, T, ℓ)`. -/
abbrev RouteQ (V : Type) := (V → Prop) × (V → Prop) × ℕ

/-- A member's (or the pool's) answer to a route question at budget `m`. -/
def routeSat (σ : ℕ → V → V → Prop) (q : RouteQ V) : Prop := RouteC Ein σ q.1 q.2.1 q.2.2 m

variable {Ein m} {Fm : Set (ℕ → V → V → Prop)}

theorem pool_mono {σ : ℕ → V → V → Prop} (hσ : σ ∈ Fm) :
    ∀ j x y, σ j x y → pool Fm j x y := fun _ _ _ h => ⟨σ, hσ, h⟩

/-- The pool is sound: a route in a member is a route in the pool. -/
theorem pool_sound : Sound (routeSat Ein m) Fm Set.univ (routeSat Ein m (pool Fm)) := by
  rintro q - ⟨σ, hσ, r⟩
  exact RouteC.mono_exc (pool_mono hσ) r

/-- The pool is certified by excursion edges, with at most `m` edges. -/
theorem pool_certifiedLe :
    CertifiedLe (routeSat Ein m) Fm edgeSat m Set.univ (routeSat Ein m (pool Fm)) := by
  rintro ⟨S, T, ℓ⟩ - ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
  obtain ⟨L, hL, hpool, hrun⟩ := edges_of_csteps w
  exact ⟨L, by omega, fun e he => hpool e he,
    fun σ _ hσ => ⟨a, c, k, n, ha, hc, h1, h2, hn, hrun σ hσ⟩⟩

/-- **Exactness criterion at budget `m`.**  If any `m` separately pooled excursion edges lie
together in one member, a route with at most `m` excursions exists through the pool iff one
exists through some member. -/
theorem pool_exact_of_jointUpTo (hj : JointUpTo Fm edgeSat m) (S T : V → Prop) (ℓ : ℕ) :
    RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m :=
  ((decides_of_certifiedLe_jointUpTo (pool_sound (Ein := Ein) (m := m))
    (pool_certifiedLe (Ein := Ein) (m := m)) hj) (S, T, ℓ) trivial).symm

/-- **RR14's `union_exact_one`, recovered** from (b): jointness up to one edge holds for every
nonempty family. -/
example {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)} (hne : Fm.Nonempty)
    {S T : V → Prop} {ℓ : ℕ} :
    RouteC Ein (pool Fm) S T ℓ 1 ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ 1 :=
  pool_exact_of_jointUpTo (Ein := Ein) (jointUpTo_one edgeSat hne) S T ℓ

end Budget

/-! ## The family of pools of at most `m` members -/

section MPools
variable {Fm : Set (ℕ → V → V → Prop)}

/-- The pools of lists of at most `m` members. -/
def mPools (Fm : Set (ℕ → V → V → Prop)) (m : ℕ) : Set (ℕ → V → V → Prop) :=
  {τ | ∃ L : List (ℕ → V → V → Prop), L.length ≤ m ∧ (∀ σ ∈ L, σ ∈ Fm) ∧ τ = pool {σ | σ ∈ L}}

/-- Edges each in the pool lie together in the pool of a list of no more members than edges. -/
theorem list_of_edges :
    ∀ L : List (Edge V), (∀ e ∈ L, edgeSat (pool Fm) e) →
      ∃ Ls : List (ℕ → V → V → Prop), Ls.length ≤ L.length ∧ (∀ σ ∈ Ls, σ ∈ Fm) ∧
        ∀ e ∈ L, edgeSat (pool {σ | σ ∈ Ls}) e
  | [], _ => ⟨[], le_rfl, by simp, by simp⟩
  | e :: L, h => by
    obtain ⟨Ls, hlen, hmem, hall⟩ := list_of_edges L fun e' he' => h e' (List.mem_cons_of_mem _ he')
    obtain ⟨σ, hσ, he⟩ := h e (by simp)
    refine ⟨σ :: Ls, by simp only [List.length_cons]; omega, fun τ hτ => ?_, fun e' he' => ?_⟩
    · rcases List.mem_cons.1 hτ with rfl | hτ
      · exact hσ
      · exact hmem τ hτ
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨σ, by simp, he⟩
      · obtain ⟨τ, hτ, h'⟩ := hall e' he'
        exact ⟨τ, List.mem_cons_of_mem _ hτ, h'⟩

theorem edge_pool_of_mPools {m : ℕ} {e : Edge V} :
    (∃ τ ∈ mPools Fm m, edgeSat τ e) → edgeSat (pool Fm) e := by
  rintro ⟨τ, ⟨L, -, hL, rfl⟩, σ, hσ, h⟩
  exact ⟨σ, hL σ hσ, h⟩

theorem mPools_jointUpTo (m : ℕ) : JointUpTo (mPools Fm m) edgeSat m := by
  intro L hL hp
  obtain ⟨Ls, hlen, hmem, hall⟩ := list_of_edges L fun e he => edge_pool_of_mPools (hp e he)
  exact ⟨pool {σ | σ ∈ Ls}, ⟨Ls, by omega, hmem, rfl⟩, hall⟩

/-- **RR14's `union_exact_le`, recovered from (b)**: the pool of the family is a sound,
`m`-edge-certified representative for the family of pools of at most `m` members, which is jointly
satisfiable up to `m` edges.  (Same statement as `RR14.union_exact_le`.) -/
example {Ein : V → V → Prop} {S T : V → Prop} {ℓ m : ℕ} :
    RouteC Ein (pool Fm) S T ℓ m ↔
      ∃ L : List (ℕ → V → V → Prop), L.length ≤ m ∧ (∀ σ ∈ L, σ ∈ Fm) ∧
        RouteC Ein (pool {σ | σ ∈ L}) S T ℓ m := by
  have hs : Sound (routeSat Ein m) (mPools Fm m) Set.univ (routeSat Ein m (pool Fm)) := by
    rintro q - ⟨τ, ⟨L, -, hL, rfl⟩, r⟩
    exact RouteC.mono_exc (fun j x y ⟨σ, hσ, h⟩ => ⟨σ, hL σ hσ, h⟩) r
  have hc : CertifiedLe (routeSat Ein m) (mPools Fm m) edgeSat m Set.univ
      (routeSat Ein m (pool Fm)) := by
    rintro ⟨S, T, ℓ⟩ - ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
    obtain ⟨L, hL, hpool, hrun⟩ := edges_of_csteps w
    refine ⟨L, by omega, fun e he => ?_, fun σ _ hσ => ⟨a, c, k, n, ha, hc, h1, h2, hn, hrun σ hσ⟩⟩
    obtain ⟨σ, hσ, h⟩ := hpool e he
    have : 1 ≤ m := by
      have := List.length_pos_of_mem he
      omega
    exact ⟨pool {τ | τ ∈ [σ]}, ⟨[σ], by simpa using this, by simpa using hσ, rfl⟩, σ, by simp, h⟩
  have hd := decides_of_certifiedLe_jointUpTo hs hc (mPools_jointUpTo m) (S, T, ℓ) trivial
  refine hd.symm.trans ⟨?_, ?_⟩
  · rintro ⟨τ, ⟨L, hlen, hL, rfl⟩, r⟩
    exact ⟨L, hlen, hL, r⟩
  · rintro ⟨L, hlen, hL, r⟩
    exact ⟨_, ⟨L, hlen, hL, rfl⟩, r⟩

end MPools

/-! ## Directed families: exact at every budget -/

section Directed
variable {Fm : Set (ℕ → V → V → Prop)}

/-- The question "contains all these edges". -/
def edgesSat (σ : ℕ → V → V → Prop) (E : List (Edge V)) : Prop := ∀ e ∈ E, edgeSat σ e

theorem edgesSat_append (σ : ℕ → V → V → Prop) (E F : List (Edge V)) :
    edgesSat σ (E ++ F) ↔ edgesSat σ E ∧ edgesSat σ F := by
  simp only [edgesSat, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

/-- Directed under "contains these edges" (and nonempty) gives jointness of single edges. -/
theorem joint_edges_of_directed (hne : Fm.Nonempty) (hD : PairDirected edgesSat Fm Set.univ) :
    Joint Fm edgeSat := by
  have hJ := joint_of_pairDirected (· ++ ·) edgesSat_append hne hD
  intro m L _ hp
  obtain ⟨σ, hσ, h⟩ := hJ L.length (L.map fun e => [e]) (by simp) (by
    intro E hE
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hE
    obtain ⟨σ, hσ, h⟩ := hp e he
    exact ⟨σ, hσ, fun e' he' => by rw [List.mem_singleton.1 he']; exact h⟩)
  exact ⟨σ, hσ, fun e he => h [e] (List.mem_map_of_mem he) e (List.mem_singleton.2 rfl)⟩

/-- **Directed families pool exactly at every budget.**  If the nonempty family is pairwise
directed under the questions "contains these edges", then for every budget a route through the
pool exists iff one exists through some member. -/
theorem pool_exact_of_directed {Ein : V → V → Prop} (hne : Fm.Nonempty)
    (hD : PairDirected edgesSat Fm Set.univ) (m : ℕ) (S T : V → Prop) (ℓ : ℕ) :
    RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m :=
  pool_exact_of_jointUpTo (joint_edges_of_directed hne hD m) S T ℓ

/-- The same for the release's (unbudgeted) route question on summary walks. -/
theorem pool_exact_routeW_of_directed {Ein : V → V → Prop} (hne : Fm.Nonempty)
    (hD : PairDirected edgesSat Fm Set.univ) (S T : V → Prop) (ℓ : ℕ) :
    Cascade.Excursion.RouteW (Cascade.Excursion.Summary Ein (pool Fm)) S T ℓ ↔
      ∃ σ ∈ Fm, Cascade.Excursion.RouteW (Cascade.Excursion.Summary Ein σ) S T ℓ := by
  rw [routeW_iff_exists_routeC]
  constructor
  · rintro ⟨m, r⟩
    obtain ⟨σ, hσ, r⟩ := (pool_exact_of_directed hne hD m S T ℓ).1 r
    exact ⟨σ, hσ, routeW_iff_exists_routeC.2 ⟨m, r⟩⟩
  · rintro ⟨σ, hσ, r⟩
    obtain ⟨m, r⟩ := routeW_iff_exists_routeC.1 r
    exact ⟨m, r.mono_exc (pool_mono hσ)⟩

end Directed

/-! ## Witness transfer -/

/-- **The same walk in one member.**  For a nonempty family, the excursion edges of a pooled walk
with at most one excursion all lie in one member, and the walk (same in-steps, same excursion
edges) runs through that member.  (RR14's `single_of_pool` is the last conjunct's consequence.) -/
theorem same_walk_of_le_one {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)}
    (hne : Fm.Nonempty) {n k : ℕ} {a b : V} (w : CSteps Ein (pool Fm) n k a b) (hn : n ≤ 1) :
    ∃ L : List (Edge V), L.length = n ∧ (∀ e ∈ L, edgeSat (pool Fm) e) ∧
      (∀ σ, (∀ e ∈ L, edgeSat σ e) → CSteps Ein σ n k a b) ∧
      ∃ σ ∈ Fm, ∀ e ∈ L, edgeSat σ e := by
  obtain ⟨L, hL, hpool, hrun⟩ := edges_of_csteps w
  exact ⟨L, hL, hpool, hrun, jointUpTo_one edgeSat hne L (by omega) hpool⟩

namespace Through

/-- Vertices `s = 0`, `u = 1`, `v = 2`, `z = 3`; no inside steps. -/
def Ein : Fin 4 → Fin 4 → Prop := fun _ _ => False

/-- Member A: excursions `s ⇝ u`, `s ⇝ v`, `v ⇝ z` (length 1). -/
def σA : ℕ → Fin 4 → Fin 4 → Prop :=
  fun j x y => j = 1 ∧ ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3))
/-- Member B: excursion `u ⇝ z` (length 1). -/
def σB : ℕ → Fin 4 → Fin 4 → Prop := fun j x y => j = 1 ∧ x = 1 ∧ y = 3

def Fm : Set (ℕ → Fin 4 → Fin 4 → Prop) := {σA, σB}

/-- The endpoint question `s ⇝ z`, length `≤ 2`, at most two excursions. -/
def endpointQ : RouteQ (Fin 4) := ((· = 0), (· = 3), 2)

/-- "Passes through `u`": a nonempty walk `s ⇝ u` followed by a nonempty walk `u ⇝ z`. -/
def viaU (σ : ℕ → Fin 4 → Fin 4 → Prop) : Prop :=
  RouteC Ein σ (· = 0) (· = 1) 1 1 ∧ RouteC Ein σ (· = 1) (· = 3) 1 1

/-- With no inside steps, a walk from a vertex with no excursion out of it is trivial. -/
theorem stuck {σ : ℕ → Fin 4 → Fin 4 → Prop} {a b : Fin 4} (h : ∀ j m, ¬ σ j a m) {n k : ℕ}
    (w : CSteps Ein σ n k a b) : a = b := by
  cases w with
  | nil => rfl
  | inStep he _ => exact False.elim he
  | exc hs _ => exact (h _ _ hs).elim

theorem pool_edge_su : pool Fm 1 0 1 := ⟨σA, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
theorem pool_edge_uz : pool Fm 1 1 3 := ⟨σB, Or.inr rfl, rfl, rfl, rfl⟩

/-- The pooled walk `s ⇝ u ⇝ z` (two excursions, from different members). -/
theorem pooled_walk : CSteps Ein (pool Fm) 2 2 0 3 :=
  .exc (j := 1) (k := 1) pool_edge_su (.exc (j := 1) (k := 0) pool_edge_uz (.nil 3))

/-- No member contains both edges of the pooled walk `s ⇝ u ⇝ z`. -/
theorem no_member_has_pooled_walk : ¬ ∃ σ ∈ Fm, σ 1 0 1 ∧ σ 1 1 3 := by
  rintro ⟨σ, hσ, h1, h2⟩
  rcases hσ with rfl | hσ
  · obtain ⟨-, h⟩ := h2
    simp at h
  · rw [Set.mem_singleton_iff] at hσ; subst hσ
    obtain ⟨-, h, -⟩ := h1
    simp at h

/-- Member A has the walk `s ⇝ v ⇝ z`. -/
theorem member_walk : CSteps Ein σA 2 2 0 3 :=
  .exc (j := 1) (k := 1) ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    (.exc (j := 1) (k := 0) ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ (.nil 3))

/-- **The endpoint question is decided** by the pool here: true in the pool, true in member A. -/
theorem endpoint_decided :
    Decides (routeSat Ein 2) Fm {endpointQ} (routeSat Ein 2 (pool Fm)) := by
  rintro q rfl
  refine ⟨fun h => pool_sound (Ein := Ein) (m := 2) (Fm := Fm) endpointQ trivial h,
    fun _ => ⟨σA, Or.inl rfl, ?_⟩⟩
  exact ⟨0, 3, 2, 2, rfl, rfl, by omega, le_rfl, le_rfl, member_walk⟩

/-- **"Passes through `u`" is not decided** by the pool: true in the pool, in no member. -/
theorem viaU_not_decided : viaU (pool Fm) ∧ ¬ Poss (fun σ (_ : Unit) => viaU σ) Fm () := by
  refine ⟨⟨⟨0, 1, 1, 1, rfl, rfl, le_rfl, le_rfl, le_rfl, .exc (j := 1) (k := 0) pool_edge_su
    (.nil 1)⟩, ⟨1, 3, 1, 1, rfl, rfl, le_rfl, le_rfl, le_rfl, .exc (j := 1) (k := 0) pool_edge_uz
    (.nil 3)⟩⟩, ?_⟩
  rintro ⟨σ, hσ, ⟨a, c, k, n, ha, hc, -, -, -, w⟩, ⟨a', c', k', n', ha', hc', -, -, -, w'⟩⟩
  subst ha hc ha' hc'
  rcases hσ with rfl | hσ
  · -- in member A nothing leaves `u`
    exact absurd (stuck (fun j m h => by obtain ⟨-, h⟩ := h; simp at h) w') (by decide)
  · rw [Set.mem_singleton_iff] at hσ; subst hσ
    -- in member B nothing leaves `s`
    exact absurd (stuck (fun j m h => by obtain ⟨-, h, -⟩ := h; simp at h) w) (by decide)

end Through

end Cascade.Research.Representatives.Pooling
