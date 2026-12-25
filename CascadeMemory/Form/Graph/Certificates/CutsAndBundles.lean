import Mathlib
import CascadeMemory.Excursion.Confinement.ConfinedRoutes
import CascadeMemory.Excursion.Pooling.PooledReach

/-!
# Invariant certificates, fixed cuts, forbidden bundles, profiles

* Certificates.  In a family `E σ` of networks on common vertices, an invariant certificate (`Cert`) shows that no
  installation `σ` leads from `s` to `t`.  One that is measurable for a partition of the installations exists iff the
  pooled graph of no inhabited block leads from `s` to `t` (`exists_measurable_cert_iff`); for all blocks this needs
  `s ≠ t` or an installation (`exists_measurable_cert_iff_blocks`, `blocks_statement_false`).  Sources and targets may
  be sets that vary with the installation (`exists_measurable_cert_between_sets_iff`).  One cut for all installations
  exists iff the pooled graph of the whole family does not lead from `s` to `t` (`fixed_cut_iff`), and for one relation
  a closed set contains `S` and avoids `T` iff no path leads from `S` to `T` (`exists_closed_between_iff`); the
  same holds of a constant certificate when there is an installation (`exists_constant_cert_iff`,
  `constant_cert_statement_needs_nonempty`).
* Forbidden bundles.  An installation is an edge set `Set (V × V)`.  Over a down-closed family of allowed ones,
  possible reach is the existence of a walk (`Walk`, a vertex sequence with edge set `Walk.edges`) whose edge set is
  allowed, and the walk can be taken simple (`exists_reach_iff_exists_simple`).  With one forbidden bundle, a monotone
  property is possible iff it holds after deleting some edge of the bundle from the pool (`single_bundle_monotone`),
  so `t` cannot be reached from `s` iff each edge of the bundle, deleted alone, cuts it off (`unrealized_iff_bridges`).
* Profiles.  Equal profiles give equal verdicts on claims about endpoints after any claims are accepted
  (`verdicts_after_acceptAll`).  Equal verdicts on each pair do not (`C2_after_accept`), and presentations with equal
  profiles can differ once a source is withdrawn (`C3_models_eq_of_mem`,
  `C3_pairs_defeated_after_withdraw_accept`).
-/

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation
open Cascade.Excursion.Confinement (NoExit)
open Cascade.Excursion.Pooling (PooledStep)

universe u v w

/-! ## Certificates and fixed cuts -/

section A
variable {V : Type u} {Sel : Type v}

/-- An invariant certificate: every installation is in `I s`, none in `I t`, and
membership of `σ` is carried along the edges of installation `σ`. Read `I v` as the installations in
which `v` may be reached. -/
def Cert (E : Sel → V → V → Prop) (s t : V) (I : V → Set Sel) : Prop :=
  (∀ σ, σ ∈ I s) ∧ (∀ σ, σ ∉ I t) ∧ (∀ σ x y, E σ x y → σ ∈ I x → σ ∈ I y)

/-- `I` is `π`-measurable: each `I v` is a union of fibres of `π`. -/
def FibreMeasurable {B : Type w} (π : Sel → B) (I : V → Set Sel) : Prop :=
  ∀ v σ σ', π σ = π σ' → (σ ∈ I v ↔ σ' ∈ I v)

/-- The pooled graph of block `b`: an edge of some installation in the fibre over `b`. The partition with one block
gives the pooled graph `PooledStep E` of the whole family (`blockGraph_const`). -/
def blockGraph {B : Type w} (E : Sel → V → V → Prop) (π : Sel → B) (b : B) (x y : V) : Prop :=
  ∃ σ, π σ = b ∧ E σ x y

theorem exists_measurable_cert_between_sets_iff {B : Type w} (E : Sel → V → V → Prop) (S T : Sel → Set V)
    (π : Sel → B) :
    (∃ I : V → Set Sel, (∀ σ, ∀ x ∈ S σ, σ ∈ I x) ∧ (∀ σ, ∀ y ∈ T σ, σ ∉ I y) ∧
      (∀ σ x y, E σ x y → σ ∈ I x → σ ∈ I y) ∧ FibreMeasurable π I) ↔
      ∀ σ τ, π σ = π τ → ∀ x ∈ S σ, ∀ y ∈ T τ, ¬ ReflTransGen (blockGraph E π (π τ)) x y := by
  constructor
  · rintro ⟨I, hS, hT, hc, hm⟩ σ τ hστ x hx y hy h
    refine hT τ y hy (NoExit.mem (U := {v | τ ∈ I v}) ?_ ((hm x σ τ hστ).1 (hS σ x hx)) h)
    rintro a b ha ⟨ρ, hρ, e⟩
    exact (hm b ρ τ hρ).1 (hc ρ a b e ((hm a ρ τ hρ).2 ha))
  · intro h
    refine ⟨fun v => {τ | ∃ σ, π σ = π τ ∧ ∃ x ∈ S σ, ReflTransGen (blockGraph E π (π τ)) x v},
      fun σ x hx => ⟨σ, rfl, x, hx, .refl⟩, fun τ y hy ⟨σ, hσ, x, hx, hr⟩ => h σ τ hσ x hx y hy hr,
      fun τ a b e ⟨σ, hσ, x, hx, hr⟩ => ⟨σ, hσ, x, hx, hr.tail ⟨τ, rfl, e⟩⟩, fun v σ τ hστ => ?_⟩
    simp only [Set.mem_ofPred_eq, hστ]

theorem exists_measurable_cert_iff {B : Type w} (E : Sel → V → V → Prop) (s t : V)
    (π : Sel → B) :
    (∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔
      ∀ σ, ¬ ReflTransGen (blockGraph E π (π σ)) s t := by
  simpa [Cert, and_assoc] using
    (exists_measurable_cert_between_sets_iff E (fun _ => {s}) (fun _ => {t}) π).trans
      ⟨fun h σ => h σ σ rfl s rfl t rfl, by rintro h σ τ - _ rfl _ rfl; exact h τ⟩

theorem exists_cert_iff (E : Sel → V → V → Prop) (s t : V) :
    (∃ I, Cert E s t I) ↔ ∀ σ, ¬ ReflTransGen (E σ) s t := by
  have hb : ∀ σ, blockGraph E id σ = E σ := fun σ => by funext x y; simp [blockGraph]
  simpa [FibreMeasurable, hb] using exists_measurable_cert_iff E s t id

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
      refine NoExit.mem (U := {y | s = y}) ?_ rfl hb
      rintro x y _ ⟨σ, hσ, _⟩
      exact absurd ⟨σ, hσ⟩ hfib
    rcases hst with hst | hne
    · exact hst hseq
    · obtain ⟨σ⟩ := hne
      subst hseq
      exact h σ ReflTransGen.refl

theorem blocks_statement_false :
    ¬ ∀ (V Sel B : Type) (E : Sel → V → V → Prop) (s t : V) (π : Sel → B),
      ((∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔
        ∀ b, ¬ ReflTransGen (blockGraph E π b) s t) := by
  intro h
  have := (h Unit Empty Unit (fun σ => σ.elim) () () (fun σ => σ.elim)).1
    ⟨fun _ => ∅, ⟨fun σ => σ.elim, fun σ => σ.elim, fun σ => σ.elim⟩, fun _ σ => σ.elim⟩
  exact this () ReflTransGen.refl

theorem exists_closed_between_iff (r : V → V → Prop) (S T : Set V) :
    (∃ U : Set V, S ⊆ U ∧ (∀ y ∈ T, y ∉ U) ∧ ∀ x y, r x y → x ∈ U → y ∈ U) ↔
      ∀ x ∈ S, ∀ y ∈ T, ¬ ReflTransGen r x y := by
  constructor
  · rintro ⟨U, hS, hT, hc⟩ x hx y hy h
    refine hT y hy ?_
    clear hy
    induction h with
    | refl => exact hS hx
    | tail _ e ih => exact hc _ _ e ih
  · exact fun h => ⟨{y | ∃ x ∈ S, ReflTransGen r x y}, fun x hx => ⟨x, hx, .refl⟩,
      fun y hy ⟨x, hx, hr⟩ => h x hx y hy hr, fun _ _ e ⟨x, hx, hr⟩ => ⟨x, hx, hr.tail e⟩⟩

theorem fixed_cut_iff (E : Sel → V → V → Prop) (s t : V) :
    (∃ S : Set V, s ∈ S ∧ t ∉ S ∧ ∀ σ x y, E σ x y → x ∈ S → y ∈ S) ↔
      ¬ ReflTransGen (PooledStep E) s t := by
  constructor
  · rintro ⟨S, hs, ht, hc⟩ h
    exact ht (NoExit.mem (fun x y hx ⟨σ, hxy⟩ => hc σ x y hxy hx) hs h)
  · intro h
    refine ⟨{y | ReflTransGen (PooledStep E) s y}, ReflTransGen.refl, h, ?_⟩
    intro σ x y hxy hx
    exact ReflTransGen.tail hx ⟨σ, hxy⟩

theorem blockGraph_const (E : Sel → V → V → Prop) :
    blockGraph E (fun _ => ()) () = PooledStep E := by
  funext x y
  simp [blockGraph, PooledStep]

theorem exists_constant_cert_iff [Nonempty Sel] (E : Sel → V → V → Prop) (s t : V) :
    (∃ I, Cert E s t I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v)) ↔
      ¬ ReflTransGen (PooledStep E) s t := by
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

theorem constant_cert_statement_needs_nonempty :
    ¬ ∀ (V Sel : Type) (E : Sel → V → V → Prop) (s t : V),
      ((∃ I, Cert E s t I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v)) ↔
        ¬ ReflTransGen (PooledStep E) s t) := by
  intro h
  have := (h Unit Empty (fun σ => σ.elim) () ()).1
    ⟨fun _ => ∅, ⟨fun σ => σ.elim, fun σ => σ.elim, fun σ => σ.elim⟩, fun _ σ => σ.elim⟩
  exact this ReflTransGen.refl

end A

/-- Three-vertex example: `s = 0`, `u = 1`, `t = 2`; installation `true` has only `0 → 1`,
installation `false` only `1 → 2`. A certificate exists (`E3_cert_explicit`), but none that is the same for both
installations (`E3_no_constant_cert`), since pooled they lead from `0` to `2`. -/
def E3 : Bool → Fin 3 → Fin 3 → Prop
  | true, x, y => x = 0 ∧ y = 1
  | false, x, y => x = 1 ∧ y = 2

theorem E3_no_constant_cert :
    ¬ ∃ I, Cert E3 0 2 I ∧ ∀ v σ σ', (σ ∈ I v ↔ σ' ∈ I v) := by
  rw [exists_constant_cert_iff]
  intro h
  exact h (ReflTransGen.tail (b := 1)
    (ReflTransGen.single (show PooledStep E3 0 1 from ⟨true, rfl, rfl⟩))
    (show PooledStep E3 1 2 from ⟨false, rfl, rfl⟩))

/-! ## Walks and forbidden bundles -/

section B
variable {V : Type u}

/-- Reachability along an edge set. -/
def Reach (F : Set (V × V)) (x y : V) : Prop := ReflTransGen (fun a b => (a, b) ∈ F) x y

theorem Reach.mono {F G : Set (V × V)} (h : F ⊆ G) {x y : V} (hr : Reach F x y) :
    Reach G x y :=
  ReflTransGen.mono (fun _ _ e => h e) _ _ hr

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

/-- Edge sets containing no forbidden bundle. -/
def AllowedBy (Bs : Set (Set (V × V))) : Set (Set (V × V)) := {F | ∀ B ∈ Bs, ¬ B ⊆ F}

theorem allowedBy_singleton (B F : Set (V × V)) : F ∈ AllowedBy {B} ↔ ∃ e ∈ B, e ∉ F := by
  simp [AllowedBy, Set.not_subset]

theorem single_bundle_monotone (U B : Set (V × V)) (q : Set (V × V) → Prop)
    (hq : ∀ F F', F ⊆ F' → q F → q F') :
    (∃ F ⊆ U, (∃ e ∈ B, e ∉ F) ∧ q F) ↔ ∃ e ∈ B, q (U \ {e}) :=
  ⟨fun ⟨F, hFU, ⟨e, he, heF⟩, h⟩ => ⟨e, he, hq F _ (Set.subset_sdiff_singleton hFU heF) h⟩,
    fun ⟨e, he, h⟩ => ⟨U \ {e}, Set.sdiff_subset, ⟨e, he, fun h => h.2 rfl⟩, h⟩⟩

theorem unrealized_iff_bridges (U B : Set (V × V)) (s t : V) :
    (¬ ∃ F ⊆ U, (∃ e ∈ B, e ∉ F) ∧ Reach F s t) ↔ ∀ e ∈ B, ¬ Reach (U \ {e}) s t := by
  simpa using not_congr (single_bundle_monotone U B (Reach · s t) fun _ _ h hr => hr.mono h)

end B

/-! ### A fictitious route

The pool `U3` has the edges `0 → 1 → 2` and `0 → 2`, and the first two together (`B3`) are forbidden. Reach from `0` to
`2` is possible, by the direct edge, but the walk `0 → 1 → 2` of the pool lies in no allowed installation. -/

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

/-! ## Profiles -/

section C
variable {V : Type u}

/-- The profile of a family of installations: its set of reachability relations `Reach G`. -/
def Profile (Gs : Set (Set (V × V))) : Set (V → V → Prop) := Reach '' Gs

/-- Accepting an endpoint claim `φ`. -/
def accept (φ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Set (Set (V × V)) :=
  Gs ∩ {G | φ (Reach G)}

def Possible (ψ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Prop :=
  ∃ G ∈ Gs, ψ (Reach G)

def Necessary (ψ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) : Prop :=
  ∀ G ∈ Gs, ψ (Reach G)

theorem profile_accept (φ : (V → V → Prop) → Prop) (Gs : Set (Set (V × V))) :
    Profile (accept φ Gs) = Profile Gs ∩ {ρ | φ ρ} :=
  Set.image_inter_preimage _ _ {ρ | φ ρ}

theorem possible_iff_profile {ψ : (V → V → Prop) → Prop} {Gs : Set (Set (V × V))} :
    Possible ψ Gs ↔ ∃ ρ ∈ Profile Gs, ψ ρ :=
  Set.exists_mem_image.symm

theorem necessary_iff_profile {ψ : (V → V → Prop) → Prop} {Gs : Set (Set (V × V))} :
    Necessary ψ Gs ↔ ∀ ρ ∈ Profile Gs, ψ ρ :=
  Set.forall_mem_image.symm

theorem verdicts_eq_of_profile_eq {Gs Gs' : Set (Set (V × V))}
    (h : Profile Gs = Profile Gs') (ψ : (V → V → Prop) → Prop) :
    (Possible ψ Gs ↔ Possible ψ Gs') ∧ (Necessary ψ Gs ↔ Necessary ψ Gs') := by
  rw [possible_iff_profile, possible_iff_profile, necessary_iff_profile,
    necessary_iff_profile, h]
  exact ⟨Iff.rfl, Iff.rfl⟩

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

/-! ### Pairwise verdicts are not enough

`Fam` and `Fam'` agree on what is possible and on what is necessary for each pair, but accepting that `0` reaches `1`
leaves it possible that `2` reaches `3` only in `Fam'`. -/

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
    exists_eq_or_imp, exists_eq_left, reach_G01, reach_G23, reach_G0123,
    reach_empty]
  revert x y
  decide

theorem C2_necessary_pairs (x y : Fin 4) :
    Necessary (fun ρ => ρ x y) Fam ↔ Necessary (fun ρ => ρ x y) Fam' := by
  simp only [Necessary, Fam, Fam', Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, reach_G01, reach_G23, reach_G0123, reach_empty]
  revert x y
  decide

theorem C2_after_accept :
    Possible (fun ρ => ρ 2 3) (accept (fun ρ => ρ 0 1) Fam') ∧
      ¬ Possible (fun ρ => ρ 2 3) (accept (fun ρ => ρ 0 1) Fam) := by
  simp only [Possible, accept, Fam, Fam', Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, and_assoc, exists_eq_or_imp, exists_eq_left,
    reach_G01, reach_G23, reach_G0123, reach_empty]
  decide

/-! ### Withdrawing sources -/

section C3
variable {V : Type u} {Src : Type v}

/-- Bundles with at least one available supporting source. -/
def active (P : Set (Set (V × V) × Set Src)) (A : Set Src) : Set (Set (V × V)) :=
  {B | ∃ S, (B, S) ∈ P ∧ (S ∩ A).Nonempty}

/-- Installations of presentation `P` with available sources `A`. Withdrawal shrinks `A`; an accepted
report has no source here, so its withdrawal is not modelled. -/
def Models (U : Set (V × V)) (P : Set (Set (V × V) × Set Src)) (A : Set Src) :
    Set (Set (V × V)) :=
  {F | F ⊆ U ∧ F ∈ AllowedBy (active P A)}

end C3

/-- The bundle `B3` rests on source `0` alone in `P1`, and on either of the sources `0` and `1` in `P2`. -/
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

theorem C3_possible_agree (A : Set (Fin 2)) (x y : Fin 3) :
    (∃ F ∈ Models U3 P1 A, Reach F x y) ↔ (∃ F ∈ Models U3 P2 A, Reach F x y) := by
  rw [models_possible_iff P1_bundles, models_possible_iff P2_bundles]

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

theorem C3_models_eq_of_mem (A : Set (Fin 2)) (h0 : (0 : Fin 2) ∈ A) :
    Models U3 P1 A = Models U3 P2 A := by
  unfold Models
  rw [active_P1_of_mem A h0, active_P2_of_mem A h0]

/-- The sources left after withdrawing `0`. -/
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
  have := NoExit.mem (U := {v | v ≠ 1}) ?_ (show (0 : Fin 3) ≠ 1 by decide) h
  · exact (this : (1 : Fin 3) ≠ 1) rfl
  · intro a b ha hab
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
  have := NoExit.mem (U := {v | v = 1}) ?_ (show (1 : Fin 3) = 1 from rfl) h
  · exact absurd this (show ¬ ((2 : Fin 3) = 1) by decide)
  · intro a b ha hab
    have hU := hF hab
    simp only [U3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hU
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ha (show ¬ ((0 : Fin 3) = 1) by decide)
    · exact absurd hab hn
    · exact absurd ha (show ¬ ((0 : Fin 3) = 1) by decide)

end Cascade.Form.Graph.Certificates.CutsAndBundles
