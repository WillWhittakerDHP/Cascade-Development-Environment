import Mathlib

/-!
# Invariant certificates, fixed cuts, forbidden bundles, profiles (B016)

Self-contained (Mathlib only).

* Part A: per-installation reachability `E σ`; invariant certificates `Cert`,
  partition-measurable certificates, fixed cuts.
* Part B: edge sets `Set (V × V)`, down-closed allowed families, forbidden bundles,
  walks (`Walk`, a vertex sequence; its edge set `Walk.edges`).
* Part C: profiles of installation families, acceptance of endpoint claims,
  pairwise verdicts, withdrawal of sources.
-/

namespace CertCut

open Relation

universe u v w

/-- Invariant lemma: a set closed under the steps of `r` and containing `x`
contains everything `r`-reachable from `x`. -/
theorem rtg_invariant {V : Type u} {r : V → V → Prop} (S : Set V)
    (hS : ∀ x y, r x y → x ∈ S → y ∈ S) {x y : V} (h : ReflTransGen r x y) (hx : x ∈ S) :
    y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact hS _ _ hbc ih

/-! ## Part A -/

section A
variable {V : Type u} {Sel : Type v}

/-- An invariant certificate: every installation is in `I s`, none in `I t`, and
membership of `σ` is carried along the edges of installation `σ`. -/
def Cert (E : Sel → V → V → Prop) (s t : V) (I : V → Set Sel) : Prop :=
  (∀ σ, σ ∈ I s) ∧ (∀ σ, σ ∉ I t) ∧ (∀ σ x y, E σ x y → σ ∈ I x → σ ∈ I y)

/-- A1. A certificate exists iff every installation disconnects `s` from `t`. -/
theorem exists_cert_iff (E : Sel → V → V → Prop) (s t : V) :
    (∃ I, Cert E s t I) ↔ ∀ σ, ¬ ReflTransGen (E σ) s t := by
  constructor
  · rintro ⟨I, hs, ht, hc⟩ σ h
    exact ht σ (rtg_invariant {y | σ ∈ I y} (fun x y hxy hx => hc σ x y hxy hx) h (hs σ))
  · intro h
    refine ⟨fun v => {σ | ReflTransGen (E σ) s v}, fun σ => ReflTransGen.refl,
      fun σ hσ => h σ hσ, ?_⟩
    intro σ x y hxy hx
    exact ReflTransGen.tail hx hxy

/-- `I` is `π`-measurable: each `I v` is a union of fibres of `π`. -/
def FibreMeasurable {B : Type w} (π : Sel → B) (I : V → Set Sel) : Prop :=
  ∀ v σ σ', π σ = π σ' → (σ ∈ I v ↔ σ' ∈ I v)

/-- The pooled graph of block `b`: an edge of some installation in the fibre over `b`. -/
def blockGraph {B : Type w} (E : Sel → V → V → Prop) (π : Sel → B) (b : B) (x y : V) : Prop :=
  ∃ σ, π σ = b ∧ E σ x y

/-- A2 (corrected form). A `π`-measurable certificate exists iff the pooled graph of
every *inhabited* block disconnects `s` from `t`. -/
theorem exists_measurable_cert_iff {B : Type w} (E : Sel → V → V → Prop) (s t : V)
    (π : Sel → B) :
    (∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔
      ∀ σ, ¬ ReflTransGen (blockGraph E π (π σ)) s t := by
  constructor
  · rintro ⟨I, ⟨hs, ht, hc⟩, hm⟩ σ h
    refine ht σ (rtg_invariant {y | σ ∈ I y} ?_ h (hs σ))
    rintro x y ⟨σ', hσ', hxy⟩ hx
    have hx' : σ' ∈ I x := (hm x σ σ' hσ'.symm).1 hx
    exact (hm y σ σ' hσ'.symm).2 (hc σ' x y hxy hx')
  · intro h
    refine ⟨fun v => {σ | ReflTransGen (blockGraph E π (π σ)) s v},
      ⟨fun σ => ReflTransGen.refl, fun σ hσ => h σ hσ, ?_⟩, ?_⟩
    · intro σ x y hxy hx
      exact ReflTransGen.tail hx ⟨σ, rfl, hxy⟩
    · intro v σ σ' hσ
      simp only [Set.mem_ofPred_eq, hσ]

/-- A2 as stated (quantifying over all blocks `b`), valid when `s ≠ t` or `Sel` is
inhabited. -/
theorem exists_measurable_cert_iff_blocks {B : Type w} (E : Sel → V → V → Prop) (s t : V)
    (π : Sel → B) (hst : s ≠ t ∨ Nonempty Sel) :
    (∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔
      ∀ b, ¬ ReflTransGen (blockGraph E π b) s t := by
  rw [exists_measurable_cert_iff]
  refine ⟨fun h b hb => ?_, fun h σ => h (π σ)⟩
  by_cases hfib : ∃ σ, π σ = b
  · obtain ⟨σ, rfl⟩ := hfib
    exact h σ hb
  · have hseq : s = t := by
      refine rtg_invariant (r := blockGraph E π b) {y | s = y} ?_ hb rfl
      rintro x y ⟨σ, hσ, _⟩ _
      exact absurd ⟨σ, hσ⟩ hfib
    rcases hst with hst | hne
    · exact hst hseq
    · obtain ⟨σ⟩ := hne
      subst hseq
      exact h σ ReflTransGen.refl

/-- A2 as literally stated is false: `Sel` empty, `s = t`, one (empty) block. -/
theorem blocks_statement_false :
    ¬ ∀ (V Sel B : Type) (E : Sel → V → V → Prop) (s t : V) (π : Sel → B),
      ((∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔
        ∀ b, ¬ ReflTransGen (blockGraph E π b) s t) := by
  intro h
  have := (h Unit Empty Unit (fun σ => σ.elim) () () (fun σ => σ.elim)).1
    ⟨fun _ => ∅, ⟨fun σ => σ.elim, fun σ => σ.elim, fun σ => σ.elim⟩, fun _ σ => σ.elim⟩
  exact this () ReflTransGen.refl

/-- The pooled graph: an edge of some installation. -/
def pooled (E : Sel → V → V → Prop) (x y : V) : Prop := ∃ σ, E σ x y

/-- A3, cut form: a fixed vertex set closed under all installations' edges separating
`s` from `t` exists iff the pooled graph disconnects `s` from `t`. -/
theorem fixed_cut_iff (E : Sel → V → V → Prop) (s t : V) :
    (∃ S : Set V, s ∈ S ∧ t ∉ S ∧ ∀ σ x y, E σ x y → x ∈ S → y ∈ S) ↔
      ¬ ReflTransGen (pooled E) s t := by
  constructor
  · rintro ⟨S, hs, ht, hc⟩ h
    exact ht (rtg_invariant S (fun x y ⟨σ, hxy⟩ hx => hc σ x y hxy hx) h hs)
  · intro h
    refine ⟨{y | ReflTransGen (pooled E) s y}, ReflTransGen.refl, h, ?_⟩
    intro σ x y hxy hx
    exact ReflTransGen.tail hx ⟨σ, hxy⟩

theorem blockGraph_const (E : Sel → V → V → Prop) :
    blockGraph E (fun _ => ()) () = pooled E := by
  funext x y
  simp [blockGraph, pooled]

/-- A3, certificate form (corollary of A2 with `π` constant): with `Sel` inhabited, a
σ-independent certificate exists iff the pooled graph disconnects `s` from `t`. -/
theorem exists_constant_cert_iff [Nonempty Sel] (E : Sel → V → V → Prop) (s t : V) :
    (∃ I, Cert E s t I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v)) ↔
      ¬ ReflTransGen (pooled E) s t := by
  have key : ∀ I : V → Set Sel, FibreMeasurable (fun _ : Sel => ()) I ↔
      ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v) :=
    fun I => ⟨fun hm v σ σ' => hm v σ σ' rfl, fun hm v σ σ' _ => hm v σ σ'⟩
  obtain ⟨σ0⟩ := ‹Nonempty Sel›
  rw [← blockGraph_const E]
  constructor
  · rintro ⟨I, hI, hm⟩
    exact (exists_measurable_cert_iff E s t (fun _ : Sel => ())).1 ⟨I, hI, (key I).2 hm⟩ σ0
  · intro h
    obtain ⟨I, hI, hm⟩ := (exists_measurable_cert_iff E s t (fun _ : Sel => ())).2
      (fun _ => h)
    exact ⟨I, hI, (key I).1 hm⟩

/-- A3 certificate form fails without `Nonempty Sel`. -/
theorem constant_cert_statement_needs_nonempty :
    ¬ ∀ (V Sel : Type) (E : Sel → V → V → Prop) (s t : V),
      ((∃ I, Cert E s t I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v)) ↔
        ¬ ReflTransGen (pooled E) s t) := by
  intro h
  have := (h Unit Empty (fun σ => σ.elim) () ()).1
    ⟨fun _ => ∅, ⟨fun σ => σ.elim, fun σ => σ.elim, fun σ => σ.elim⟩, fun _ σ => σ.elim⟩
  exact this ReflTransGen.refl

end A

/-- Three-vertex example: `s = 0`, `u = 1`, `t = 2`; installation `true` has only `0 → 1`,
installation `false` only `1 → 2`. -/
def E3 : Bool → Fin 3 → Fin 3 → Prop
  | true, x, y => x = 0 ∧ y = 1
  | false, x, y => x = 1 ∧ y = 2

theorem E3_cert : ∃ I, Cert E3 0 2 I := by
  rw [exists_cert_iff]
  intro σ h
  cases σ with
  | true =>
    have := rtg_invariant (r := E3 true) {v | v ≠ 2}
      (by rintro x y ⟨_, rfl⟩ _; show (1 : Fin 3) ≠ 2; decide) h
      (show (0 : Fin 3) ≠ 2 by decide)
    exact (this : (2 : Fin 3) ≠ 2) rfl
  | false =>
    have := rtg_invariant (r := E3 false) {v | v = 0}
      (by
        rintro x y ⟨rfl, _⟩ hx
        exact absurd hx (show ¬ ((1 : Fin 3) = 0) by decide)) h
      (show (0 : Fin 3) = 0 from rfl)
    exact absurd this (show ¬ ((2 : Fin 3) = 0) by decide)

theorem E3_no_constant_cert :
    ¬ ∃ I, Cert E3 0 2 I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v) := by
  rw [exists_constant_cert_iff]
  intro h
  exact h (ReflTransGen.tail (b := 1)
    (ReflTransGen.single (show pooled E3 0 1 from ⟨true, rfl, rfl⟩))
    (show pooled E3 1 2 from ⟨false, rfl, rfl⟩))

/-! ## Part B -/

section B
variable {V : Type u}

/-- Reachability along an edge set. -/
def Reach (F : Set (V × V)) (x y : V) : Prop := ReflTransGen (fun a b => (a, b) ∈ F) x y

theorem Reach.mono {F G : Set (V × V)} (h : F ⊆ G) {x y : V} (hr : Reach F x y) :
    Reach G x y := by
  unfold Reach at *
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h hbc)

/-- A walk is a finite vertex sequence from `x` to `y` (no edge set imposed). -/
inductive Walk : V → V → Type u
  | nil (v : V) : Walk v v
  | cons {v w : V} (a : V) (p : Walk v w) : Walk a w

/-- The edge set of a walk. -/
def Walk.edges : {x y : V} → Walk x y → Set (V × V)
  | _, _, .nil _ => ∅
  | _, _, @Walk.cons _ v _ a p => insert (a, v) p.edges

theorem Walk.reach {x y : V} (p : Walk x y) : Reach p.edges x y := by
  induction p with
  | nil v => exact ReflTransGen.refl
  | cons a p ih =>
    simp only [Walk.edges]
    exact ReflTransGen.head (Set.mem_insert _ _) (Reach.mono (Set.subset_insert _ _) ih)

theorem Reach.exists_walk {F : Set (V × V)} {x y : V} (h : Reach F x y) :
    ∃ p : Walk x y, p.edges ⊆ F := by
  unfold Reach at h
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _, by simp [Walk.edges]⟩
  | head hab _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.cons _ p, by simp only [Walk.edges]; exact Set.insert_subset hab hp⟩

/-- Down-closed family of edge sets. -/
def DownClosed (A : Set (Set (V × V))) : Prop := ∀ F G, G ⊆ F → F ∈ A → G ∈ A

/-- B1. Over a down-closed family, an allowed edge set reaches `t` from `s` iff some
walk from `s` to `t` has an allowed edge set. -/
theorem exists_reach_iff_exists_walk {A : Set (Set (V × V))} (hA : DownClosed A) (s t : V) :
    (∃ F ∈ A, Reach F s t) ↔ ∃ p : Walk s t, p.edges ∈ A := by
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨p, hp⟩ := h.exists_walk
    exact ⟨p, hA F _ hp hF⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.edges, hp, p.reach⟩

/-- B1, in the form "the witness may be taken to be the edge set of one walk". -/
theorem exists_reach_iff_exists_walk_edgeSet {A : Set (Set (V × V))} (hA : DownClosed A)
    (s t : V) :
    (∃ F ∈ A, Reach F s t) ↔ ∃ F ∈ A, Reach F s t ∧ ∃ p : Walk s t, F = p.edges := by
  rw [exists_reach_iff_exists_walk hA]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.edges, hp, p.reach, p, rfl⟩
  · rintro ⟨F, hF, _, p, rfl⟩
    exact ⟨p, hF⟩

/-- Edge sets containing no forbidden bundle. -/
def AllowedBy (Bs : Set (Set (V × V))) : Set (Set (V × V)) := {F | ∀ B ∈ Bs, ¬ B ⊆ F}

theorem downClosed_allowedBy (U : Set (V × V)) (Bs : Set (Set (V × V))) :
    DownClosed {F | F ⊆ U ∧ F ∈ AllowedBy Bs} := by
  rintro F G hGF ⟨hFU, hF⟩
  exact ⟨hGF.trans hFU, fun B hB hBG => hF B hB (hBG.trans hGF)⟩

/-- B2. Forbidden bundles: an allowed sub-installation of `U` reaches `t` from `s` iff
some walk from `s` to `t` with edges in `U` contains no forbidden bundle. -/
theorem exists_allowedBy_reach_iff_walk (U : Set (V × V)) (Bs : Set (Set (V × V)))
    (s t : V) :
    (∃ F, F ⊆ U ∧ F ∈ AllowedBy Bs ∧ Reach F s t) ↔
      ∃ p : Walk s t, p.edges ⊆ U ∧ ∀ B ∈ Bs, ¬ B ⊆ p.edges := by
  have h := exists_reach_iff_exists_walk (downClosed_allowedBy U Bs) s t
  constructor
  · rintro ⟨F, hFU, hF, hr⟩
    exact h.1 ⟨F, ⟨hFU, hF⟩, hr⟩
  · rintro ⟨p, hpU, hp⟩
    obtain ⟨F, ⟨hFU, hF⟩, hr⟩ := h.2 ⟨p, hpU, hp⟩
    exact ⟨F, hFU, hF, hr⟩

/-- A single bundle is avoided iff one of its edges is omitted. -/
theorem allowedBy_singleton (B F : Set (V × V)) : F ∈ AllowedBy {B} ↔ ∃ e ∈ B, e ∉ F := by
  simp [AllowedBy, Set.not_subset]

/-- B3. Single bundle, monotone property `q`: realizable in an allowed sub-installation
iff realizable in `U` minus one edge of the bundle. (No hypothesis `B ⊆ U` or
`B.Nonempty` is needed.) -/
theorem single_bundle_monotone (U B : Set (V × V)) (q : Set (V × V) → Prop)
    (hq : ∀ F F', F ⊆ F' → q F → q F') :
    (∃ F ⊆ U, (∃ e ∈ B, e ∉ F) ∧ q F) ↔ ∃ e ∈ B, q (U \ {e}) := by
  constructor
  · rintro ⟨F, hFU, ⟨e, heB, heF⟩, hqF⟩
    refine ⟨e, heB, hq F _ ?_ hqF⟩
    intro x hx
    refine ⟨hFU hx, fun hxe => heF ?_⟩
    rw [← Set.mem_singleton_iff.1 hxe]
    exact hx
  · rintro ⟨e, heB, hqe⟩
    exact ⟨U \ {e}, Set.sdiff_subset, ⟨e, heB, fun h => h.2 (Set.mem_singleton e)⟩, hqe⟩

/-- B3 for reachability: no allowed sub-installation reaches `t` iff removing any one
edge of the bundle from `U` disconnects `s` from `t`. -/
theorem unrealized_iff_bridges (U B : Set (V × V)) (s t : V) :
    (¬ ∃ F ⊆ U, (∃ e ∈ B, e ∉ F) ∧ Reach F s t) ↔ ∀ e ∈ B, ¬ Reach (U \ {e}) s t := by
  have h := single_bundle_monotone U B (fun F => Reach F s t)
    (fun F F' hFF' hr => Reach.mono hFF' hr)
  constructor
  · intro hn e he hr
    exact hn (h.2 ⟨e, he, hr⟩)
  · rintro hb ⟨F, hFU, hom, hr⟩
    obtain ⟨e, he, hre⟩ := h.1 ⟨F, hFU, hom, hr⟩
    exact hb e he hre

/-- `e` is an `s`–`t` bridge of `U`. -/
def IsBridge (U : Set (V × V)) (s t : V) (e : V × V) : Prop :=
  Reach U s t ∧ ¬ Reach (U \ {e}) s t

/-- B3 corollary: when the pooled installation `U` reaches `t`, that verdict fails to be
realized by any allowed sub-installation iff every edge of the bundle is a bridge. -/
theorem pooled_unrealized_iff_all_bridges (U B : Set (V × V)) (s t : V) (hU : Reach U s t) :
    (¬ ∃ F ⊆ U, (∃ e ∈ B, e ∉ F) ∧ Reach F s t) ↔ ∀ e ∈ B, IsBridge U s t e := by
  rw [unrealized_iff_bridges]
  exact ⟨fun h e he => ⟨hU, h e he⟩, fun h e he => (h e he).2⟩

end B

/-! ### B4: the fictitious-route example -/

def U3 : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2), (0, 2)}
def B3 : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
def walk012 : Walk (0 : Fin 3) 2 := .cons 0 (.cons 1 (.nil 2))

theorem walk012_edges : walk012.edges = B3 := by
  ext e
  simp [walk012, Walk.edges, B3]

theorem B4_allowed_reaches : ∃ F ⊆ U3, F ∈ AllowedBy {B3} ∧ Reach F 0 2 := by
  refine ⟨{(0, 2)}, ?_, ?_, ReflTransGen.single (Set.mem_singleton _)⟩
  · simp [U3]
  · rw [allowedBy_singleton]
    exact ⟨(0, 1), by simp [B3], by simp⟩

theorem B4_no_allowed_contains_walk :
    ¬ ∃ F ⊆ U3, F ∈ AllowedBy {B3} ∧ walk012.edges ⊆ F := by
  rintro ⟨F, _, hF, hw⟩
  rw [walk012_edges] at hw
  exact hF B3 (Set.mem_singleton _) hw

/-! ## Part C -/

section C
variable {V : Type u}

/-- The reachability relation of an installation. -/
def reachRel (G : Set (V × V)) : V → V → Prop := fun x y => Reach G x y

/-- The profile of a family of installations: its set of reachability relations. -/
def Profile (Gs : Set (Set (V × V))) : Set (V → V → Prop) := reachRel '' Gs

/-- Accepting an endpoint claim `φ`. -/
def accept (φ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Set (Set (V × V)) :=
  Gs ∩ {G | φ (reachRel G)}

def Possible (ψ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Prop :=
  ∃ G ∈ Gs, ψ (reachRel G)

def Necessary (ψ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Prop :=
  ∀ G ∈ Gs, ψ (reachRel G)

/-- C1. -/
theorem profile_accept (φ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) :
    Profile (accept φ Gs) = Profile Gs ∩ {ρ | φ ρ} := by
  ext ρ
  constructor
  · rintro ⟨G, ⟨hG, hφ⟩, rfl⟩
    exact ⟨⟨G, hG, rfl⟩, hφ⟩
  · rintro ⟨⟨G, hG, rfl⟩, hφ⟩
    exact ⟨G, ⟨hG, hφ⟩, rfl⟩

theorem possible_iff_profile {ψ : (V → V → Prop) → Prop} {Gs : Set (Set (V × V))} :
    Possible ψ Gs ↔ ∃ ρ ∈ Profile Gs, ψ ρ := by
  constructor
  · rintro ⟨G, hG, h⟩
    exact ⟨_, ⟨G, hG, rfl⟩, h⟩
  · rintro ⟨_, ⟨G, hG, rfl⟩, h⟩
    exact ⟨G, hG, h⟩

theorem necessary_iff_profile {ψ : (V → V → Prop) → Prop} {Gs : Set (Set (V × V))} :
    Necessary ψ Gs ↔ ∀ ρ ∈ Profile Gs, ψ ρ := by
  constructor
  · rintro h _ ⟨G, hG, rfl⟩
    exact h G hG
  · intro h G hG
    exact h _ ⟨G, hG, rfl⟩

theorem verdicts_eq_of_profile_eq {Gs Gs' : Set (Set (V × V))}
    (h : Profile Gs = Profile Gs') (ψ : (V → V → Prop) → Prop) :
    (Possible ψ Gs ↔ Possible ψ Gs') ∧ (Necessary ψ Gs ↔ Necessary ψ Gs') := by
  rw [possible_iff_profile, possible_iff_profile, necessary_iff_profile,
    necessary_iff_profile, h]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem profile_accept_eq {Gs Gs' : Set (Set (V × V))} (h : Profile Gs = Profile Gs')
    (φ : (V → V → Prop) → Prop) : Profile (accept φ Gs) = Profile (accept φ Gs') := by
  rw [profile_accept, profile_accept, h]

/-- Accepting a finite sequence of endpoint claims, in order. -/
def acceptAll : List ((V → V → Prop) → Prop) → Set (Set (V × V)) → Set (Set (V × V))
  | [], Gs => Gs
  | φ :: l, Gs => acceptAll l (accept φ Gs)

theorem profile_acceptAll (l : List ((V → V → Prop) → Prop)) (Gs : Set (Set (V × V))) :
    Profile (acceptAll l Gs) = Profile Gs ∩ {ρ | ∀ φ ∈ l, φ ρ} := by
  induction l generalizing Gs with
  | nil =>
    ext ρ
    simp [acceptAll]
  | cons φ l ih =>
    rw [acceptAll, ih, profile_accept]
    ext ρ
    simp [and_assoc]

/-- C1, iterated: equal profiles give equal possible and necessary verdicts for every
endpoint claim after any finite sequence of acceptances. -/
theorem verdicts_after_acceptAll {Gs Gs' : Set (Set (V × V))} (h : Profile Gs = Profile Gs')
    (l : List ((V → V → Prop) → Prop)) (ψ : (V → V → Prop) → Prop) :
    (Possible ψ (acceptAll l Gs) ↔ Possible ψ (acceptAll l Gs')) ∧
      (Necessary ψ (acceptAll l Gs) ↔ Necessary ψ (acceptAll l Gs')) :=
  verdicts_eq_of_profile_eq (by rw [profile_acceptAll, profile_acceptAll, h]) ψ

theorem reach_iff_of_trans {F : Set (V × V)}
    (hF : ∀ a b c, (a, b) ∈ F → (b, c) ∈ F → (a, c) ∈ F) (x y : V) :
    Reach F x y ↔ x = y ∨ (x, y) ∈ F := by
  constructor
  · intro h
    unfold Reach at h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | hxb
      · exact Or.inr hbc
      · exact Or.inr (hF _ _ _ hxb hbc)
  · rintro (rfl | h)
    · exact ReflTransGen.refl
    · exact ReflTransGen.single h

theorem reach_empty (x y : V) : Reach (∅ : Set (V × V)) x y ↔ x = y := by
  rw [reach_iff_of_trans (by simp)]
  simp

end C

/-! ### C2: pairwise verdicts are not enough -/

def G01 : Set (Fin 4 × Fin 4) := {(0, 1)}
def G23 : Set (Fin 4 × Fin 4) := {(2, 3)}
def G0123 : Set (Fin 4 × Fin 4) := {(0, 1), (2, 3)}
def Fam : Set (Set (Fin 4 × Fin 4)) := {G01, G23, ∅}
def Fam' : Set (Set (Fin 4 × Fin 4)) := {G0123, ∅}

theorem reach_G01 (x y : Fin 4) : Reach G01 x y ↔ x = y ∨ (x = 0 ∧ y = 1) := by
  rw [reach_iff_of_trans]
  · simp [G01]
  · simp only [G01, Set.mem_singleton_iff, Prod.mk.injEq]
    decide

theorem reach_G23 (x y : Fin 4) : Reach G23 x y ↔ x = y ∨ (x = 2 ∧ y = 3) := by
  rw [reach_iff_of_trans]
  · simp [G23]
  · simp only [G23, Set.mem_singleton_iff, Prod.mk.injEq]
    decide

theorem reach_G0123 (x y : Fin 4) :
    Reach G0123 x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) := by
  rw [reach_iff_of_trans]
  · simp [G0123]
  · simp only [G0123, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    decide

theorem C2_possible_pairs (x y : Fin 4) :
    Possible (fun ρ => ρ x y) Fam ↔ Possible (fun ρ => ρ x y) Fam' := by
  simp only [Possible, Fam, Fam', Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, reachRel, reach_G01, reach_G23, reach_G0123,
    reach_empty]
  revert x y
  decide

theorem C2_necessary_pairs (x y : Fin 4) :
    Necessary (fun ρ => ρ x y) Fam ↔ Necessary (fun ρ => ρ x y) Fam' := by
  simp only [Necessary, Fam, Fam', Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, reachRel, reach_G01, reach_G23, reach_G0123, reach_empty]
  revert x y
  decide

theorem C2_after_accept :
    Possible (fun ρ => ρ 2 3) (accept (fun ρ => ρ 0 1) Fam') ∧
      ¬ Possible (fun ρ => ρ 2 3) (accept (fun ρ => ρ 0 1) Fam) := by
  simp only [Possible, accept, Fam, Fam', Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, and_assoc, exists_eq_or_imp, exists_eq_left,
    reachRel, reach_G01, reach_G23, reach_G0123, reach_empty]
  decide

/-! ### C3: withdrawal separation -/

section C3
variable {V : Type u} {Src : Type v}

/-- Bundles with at least one available supporting source. -/
def active (P : Set (Set (V × V) × Set Src)) (A : Set Src) : Set (Set (V × V)) :=
  {B | ∃ S, (B, S) ∈ P ∧ (S ∩ A).Nonempty}

/-- Installations of presentation `P` with available sources `A`. -/
def Models (U : Set (V × V)) (P : Set (Set (V × V) × Set Src)) (A : Set Src) :
    Set (Set (V × V)) :=
  {F | F ⊆ U ∧ F ∈ AllowedBy (active P A)}

end C3

def P1 : Set (Set (Fin 3 × Fin 3) × Set (Fin 2)) := {(B3, {0})}
def P2 : Set (Set (Fin 3 × Fin 3) × Set (Fin 2)) := {(B3, {0, 1})}

theorem active_sub_of_bundles {Src : Type v} {P : Set (Set (Fin 3 × Fin 3) × Set Src)}
    (hP : ∀ c ∈ P, c.1 = B3) (A : Set Src) : active P A ⊆ {B3} := by
  rintro B ⟨S, hS, _⟩
  exact hP _ hS

theorem P1_bundles : ∀ c ∈ P1, c.1 = B3 := by
  intro c hc
  rw [P1, Set.mem_singleton_iff] at hc
  subst hc
  rfl

theorem P2_bundles : ∀ c ∈ P2, c.1 = B3 := by
  intro c hc
  rw [P2, Set.mem_singleton_iff] at hc
  subst hc
  rfl

theorem reach_U3 (x y : Fin 3) : Reach U3 x y ↔ x = y ∨ (x, y) ∈ U3 :=
  reach_iff_of_trans
    (by simp only [U3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; decide) x y

theorem empty_allowed {Bs : Set (Set (Fin 3 × Fin 3))} (h : Bs ⊆ {B3}) :
    (∅ : Set (Fin 3 × Fin 3)) ∈ AllowedBy Bs := by
  intro B hB hsub
  have := h hB
  rw [Set.mem_singleton_iff] at this
  subst this
  simpa using hsub (show ((0 : Fin 3), (1 : Fin 3)) ∈ B3 by simp [B3])

theorem singleton_allowed {Bs : Set (Set (Fin 3 × Fin 3))} (h : Bs ⊆ {B3})
    (e : Fin 3 × Fin 3) : ({e} : Set (Fin 3 × Fin 3)) ∈ AllowedBy Bs := by
  intro B hB hsub
  have := h hB
  rw [Set.mem_singleton_iff] at this
  subst this
  have h1 : ((0 : Fin 3), (1 : Fin 3)) ∈ ({e} : Set _) := hsub (by simp [B3])
  have h2 : ((1 : Fin 3), (2 : Fin 3)) ∈ ({e} : Set _) := hsub (by simp [B3])
  rw [Set.mem_singleton_iff] at h1 h2
  exact absurd (h1.trans h2.symm) (by decide)

theorem possible_U3 {Bs : Set (Set (Fin 3 × Fin 3))} (h : Bs ⊆ {B3}) (x y : Fin 3) :
    (∃ F, F ⊆ U3 ∧ F ∈ AllowedBy Bs ∧ Reach F x y) ↔ Reach U3 x y := by
  constructor
  · rintro ⟨F, hFU, _, hr⟩
    exact Reach.mono hFU hr
  · intro hr
    rcases (reach_U3 x y).1 hr with rfl | hxy
    · exact ⟨∅, Set.empty_subset _, empty_allowed h, ReflTransGen.refl⟩
    · exact ⟨{(x, y)}, Set.singleton_subset_iff.2 hxy, singleton_allowed h _,
        ReflTransGen.single (Set.mem_singleton _)⟩

theorem models_possible_iff {Src : Type v} {P : Set (Set (Fin 3 × Fin 3) × Set Src)}
    (hP : ∀ c ∈ P, c.1 = B3) (A : Set Src) (x y : Fin 3) :
    (∃ F ∈ Models U3 P A, Reach F x y) ↔ Reach U3 x y := by
  rw [← possible_U3 (active_sub_of_bundles hP A)]
  constructor
  · rintro ⟨F, ⟨hU, hA⟩, hr⟩
    exact ⟨F, hU, hA, hr⟩
  · rintro ⟨F, hU, hA, hr⟩
    exact ⟨F, ⟨hU, hA⟩, hr⟩

theorem models_necessary_iff {Src : Type v} {P : Set (Set (Fin 3 × Fin 3) × Set Src)}
    (hP : ∀ c ∈ P, c.1 = B3) (A : Set Src) (x y : Fin 3) :
    (∀ F ∈ Models U3 P A, Reach F x y) ↔ x = y := by
  constructor
  · intro hn
    exact (reach_empty x y).1
      (hn ∅ ⟨Set.empty_subset _, empty_allowed (active_sub_of_bundles hP A)⟩)
  · rintro rfl F _
    exact ReflTransGen.refl

/-- C3: for every set of available sources and every pair, possible verdicts agree. -/
theorem C3_possible_agree (A : Set (Fin 2)) (x y : Fin 3) :
    (∃ F ∈ Models U3 P1 A, Reach F x y) ↔ (∃ F ∈ Models U3 P2 A, Reach F x y) := by
  rw [models_possible_iff P1_bundles, models_possible_iff P2_bundles]

/-- C3: for every set of available sources and every pair, necessary verdicts agree. -/
theorem C3_necessary_agree (A : Set (Fin 2)) (x y : Fin 3) :
    (∀ F ∈ Models U3 P1 A, Reach F x y) ↔ (∀ F ∈ Models U3 P2 A, Reach F x y) := by
  rw [models_necessary_iff P1_bundles, models_necessary_iff P2_bundles]

theorem active_P1_of_mem (A : Set (Fin 2)) (h0 : (0 : Fin 2) ∈ A) : active P1 A = {B3} := by
  apply Set.Subset.antisymm (active_sub_of_bundles P1_bundles A)
  intro B hB
  rw [Set.mem_singleton_iff] at hB
  subst hB
  exact ⟨{0}, Set.mem_singleton _, 0, Set.mem_singleton _, h0⟩

theorem active_P2_of_mem (A : Set (Fin 2)) (h0 : (0 : Fin 2) ∈ A) : active P2 A = {B3} := by
  apply Set.Subset.antisymm (active_sub_of_bundles P2_bundles A)
  intro B hB
  rw [Set.mem_singleton_iff] at hB
  subst hB
  exact ⟨{0, 1}, Set.mem_singleton _, 0, Set.mem_insert _ _, h0⟩

/-- C3: whenever `σ1` (= `0`) is available, the two presentations have exactly the same
installations; in particular with all sources available. -/
theorem C3_models_eq_of_mem (A : Set (Fin 2)) (h0 : (0 : Fin 2) ∈ A) :
    Models U3 P1 A = Models U3 P2 A := by
  unfold Models
  rw [active_P1_of_mem A h0, active_P2_of_mem A h0]

theorem C3_models_eq_univ : Models U3 P1 Set.univ = Models U3 P2 Set.univ :=
  C3_models_eq_of_mem _ (Set.mem_univ _)

/-- Sources after withdrawing `σ1` (= `0`). -/
def withdrawn : Set (Fin 2) := {0}ᶜ

theorem active_P1_withdrawn : active P1 withdrawn = ∅ := by
  ext B
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨S, hS, x, hxS, hxA⟩
  rw [P1, Set.mem_singleton_iff, Prod.mk.injEq] at hS
  obtain ⟨_, rfl⟩ := hS
  rw [Set.mem_singleton_iff] at hxS
  subst hxS
  exact hxA (Set.mem_singleton _)

theorem B3_active_P2_withdrawn : B3 ∈ active P2 withdrawn :=
  ⟨{0, 1}, Set.mem_singleton _, 1, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    by simp [withdrawn]⟩

/-- C3: after withdrawing `σ1`, the witness walk `0 → 1 → 2` is contained in some
installation of `P1` but in none of `P2`. -/
theorem C3_withdraw :
    (∃ F ∈ Models U3 P1 withdrawn, walk012.edges ⊆ F) ∧
      ¬ ∃ F ∈ Models U3 P2 withdrawn, walk012.edges ⊆ F := by
  refine ⟨⟨U3, ⟨subset_rfl, ?_⟩, ?_⟩, ?_⟩
  · rw [active_P1_withdrawn]
    intro B hB
    simp at hB
  · rw [walk012_edges]
    intro e he
    simp only [B3, U3, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
    tauto
  · rintro ⟨F, ⟨_, hA⟩, hw⟩
    rw [walk012_edges] at hw
    exact hA B3 B3_active_P2_withdrawn hw

theorem reach_sub_U3_01 {F : Set (Fin 3 × Fin 3)} (hF : F ⊆ U3) (h : Reach F 0 1) :
    ((0 : Fin 3), (1 : Fin 3)) ∈ F := by
  by_contra hn
  have := rtg_invariant (r := fun a b => (a, b) ∈ F) {v | v ≠ 1} ?_ h
    (show (0 : Fin 3) ≠ 1 by decide)
  · exact (this : (1 : Fin 3) ≠ 1) rfl
  · intro a b hab ha
    have hU := hF hab
    simp only [U3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hU
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hab hn
    · exact absurd rfl (ha : (1 : Fin 3) ≠ 1)
    · show (2 : Fin 3) ≠ 1
      decide

theorem reach_sub_U3_12 {F : Set (Fin 3 × Fin 3)} (hF : F ⊆ U3) (h : Reach F 1 2) :
    ((1 : Fin 3), (2 : Fin 3)) ∈ F := by
  by_contra hn
  have := rtg_invariant (r := fun a b => (a, b) ∈ F) {v | v = 1} ?_ h
    (show (1 : Fin 3) = 1 from rfl)
  · exact absurd this (show ¬ ((2 : Fin 3) = 1) by decide)
  · intro a b hab ha
    have hU := hF hab
    simp only [U3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hU
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ha (show ¬ ((0 : Fin 3) = 1) by decide)
    · exact absurd hab hn
    · exact absurd ha (show ¬ ((0 : Fin 3) = 1) by decide)

/-- C3, beyond pairs: after withdrawing `σ1` the profiles differ: the full reachability
relation of `U3` is realized in `P1` but not in `P2`. -/
theorem C3_profile_separates :
    reachRel U3 ∈ Profile (Models U3 P1 withdrawn) ∧
      reachRel U3 ∉ Profile (Models U3 P2 withdrawn) := by
  refine ⟨⟨U3, ⟨subset_rfl, ?_⟩, rfl⟩, ?_⟩
  · rw [active_P1_withdrawn]
    intro B hB
    simp at hB
  · rintro ⟨F, ⟨hFU, hA⟩, hFR⟩
    have h01 : Reach F 0 1 := by
      have := congrFun (congrFun hFR 0) 1
      simp only [reachRel] at this
      rw [this]
      exact ReflTransGen.single (by simp [U3])
    have h12 : Reach F 1 2 := by
      have := congrFun (congrFun hFR 1) 2
      simp only [reachRel] at this
      rw [this]
      exact ReflTransGen.single (by simp [U3])
    refine hA B3 B3_active_P2_withdrawn ?_
    intro e he
    simp only [B3, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact reach_sub_U3_01 hFU h01
    · exact reach_sub_U3_12 hFU h12

end CertCut
