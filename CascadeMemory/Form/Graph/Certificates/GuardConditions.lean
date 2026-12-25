import CascadeMemory.Form.Graph.Certificates.ForbiddenBundles
import CascadeMemory.Form.Graph.Certificates.MergedInstallations
import Form.Pres

/-!
# The conditions a disconnection certificate needs

A certificate whose sources and targets vary with the installation covers the completions of a presentation
(`exists_completion_cert_iff`). The installations that lead from `s` to `v` are a union, over simple walks, of
intersections of the guards `{σ | E σ x y}` of the edges (`reach_eq_iUnion_walks`), so on finitely many vertices the
conditions of a certificate can be taken from any lattice of sets of installations that has the set of all of them and
the guards (`exists_cert_in_lattice`). There need not be a least family of conditions that suffices: for the
installations `splitRoute`, either of two Boolean algebras does and their intersection does not (`no_least_conditions`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

variable {V Sel : Type*}

theorem exists_completion_cert_iff (P : Form.Pres) (S T : List ℕ) :
    (∃ I : ℕ → Set {G // P.Completes G}, (∀ G, ∀ e ∈ G.1.E, (∃ x ∈ S, P.den G.1 x e.1) → G ∈ I e.2) ∧
      (∀ G a, (∃ y ∈ T, P.den G.1 y a) → G ∉ I a) ∧ ∀ G, ∀ e ∈ G.1.E, G ∈ I e.1 → G ∈ I e.2) ↔
      ∀ G, P.Completes G → ∀ ℓ, ¬ P.Ans G S T ℓ := by
  constructor
  · rintro ⟨I, hS, hT, hc⟩ G hG ℓ ⟨a, c, k, ha, hcT, hk, _, w⟩
    have key : ∀ {k a c}, Form.Walk G.E k a c → ⟨G, hG⟩ ∈ I a → ⟨G, hG⟩ ∈ I c := fun w => by
      induction w with
      | nil => exact id
      | cons e _ ih => exact fun h => ih (hc ⟨G, hG⟩ _ e h)
    cases w with
    | nil => simp at hk
    | cons e w => exact hT ⟨G, hG⟩ _ hcT (key w (hS ⟨G, hG⟩ _ e ha))
  · intro h
    obtain ⟨I, h1, h2, h3, _⟩ := (exists_measurable_cert_between_sets_iff
      (fun (G : {G // P.Completes G}) x y => (x, y) ∈ G.1.E)
      (fun G => {y | ∃ x, (x, y) ∈ G.1.E ∧ ∃ r ∈ S, P.den G.1 r x})
      (fun G => {a | ∃ r ∈ T, P.den G.1 r a}) id).2 (by
        rintro G G' hG y ⟨x, e, hx⟩ c hc hr
        obtain rfl : G = G' := hG
        have : ∃ k, Form.Walk G.1.E k y c := by
          clear e
          induction hr using ReflTransGen.head_induction_on with
          | refl => exact ⟨0, .nil _⟩
          | head e' _ ih =>
            obtain ⟨_, rfl, e'⟩ := e'
            obtain ⟨k, w⟩ := ih
            exact ⟨_, .cons e' w⟩
        obtain ⟨k, w⟩ := this
        exact h G.1 G.2 (k + 1) ⟨x, c, k + 1, hx, hc, by omega, le_rfl, .cons e w⟩)
    exact ⟨I, fun G e he hx => h1 G _ ⟨e.1, he, hx⟩, fun G a ha => h2 G a ha,
      fun G e he => h3 G e.1 e.2 he⟩

theorem reach_eq_iUnion_walks (E : Sel → V → V → Prop) (s v : V) :
    {σ | ReflTransGen (E σ) s v} =
      ⋃ p : {p : Walk s v // p.support.Nodup}, ⋂ e ∈ p.1.edges, {σ | E σ e.1 e.2} := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Reach.exists_walk (F := {e | E σ e.1 e.2}) h
    obtain ⟨q, hq, hs⟩ := p.exists_nodup
    exact ⟨⟨q, hq⟩, fun e he => hp (hs he)⟩
  · rintro ⟨p, hp⟩
    exact Reach.mono (G := {e | E σ e.1 e.2}) hp p.1.reach

theorem exists_cert_in_lattice [Finite V] {E : Sel → V → V → Prop} {s t : V}
    (h : ∀ σ, ¬ ReflTransGen (E σ) s t) {L : Set (Set Sel)} (hL : IsSublattice L) (huniv : Set.univ ∈ L)
    (hE : ∀ x y, {σ | E σ x y} ∈ L) : ∃ I, Cert E s t I ∧ ∀ v, I v ∈ L := by
  refine ⟨fun v => {σ | ReflTransGen (E σ) s v}, ⟨fun _ => .refl, h, fun _ _ _ e hr => hr.tail e⟩,
    fun v => ?_⟩
  let guard : Set (V × V) → Set Sel := fun F => ⋂ e ∈ F, {σ | E σ e.1 e.2}
  have hg : ∀ F, guard F ∈ L := fun F => by
    induction F, F.toFinite using Set.Finite.induction_on with
    | empty => simpa [guard] using huniv
    | insert _ _ ih => simpa only [guard, Set.biInter_insert] using hL.infClosed (hE _ _) ih
  obtain ⟨p, hp, _⟩ := (Walk.cons s (.nil v)).exists_nodup
  show {σ | ReflTransGen (E σ) s v} ∈ L
  rw [reach_eq_iUnion_walks, ← Set.sUnion_range]
  exact hL.supClosed.sSup_mem_of_nonempty
    ((Set.finite_range guard).subset (Set.range_subset_iff.2 fun p => ⟨p.1.edges, rfl⟩))
    ⟨_, ⟨p, hp⟩, rfl⟩ (Set.range_subset_iff.2 fun p => hg p.1.edges)

theorem no_least_conditions : ∃ L L' : BooleanSubalgebra (Set (Fin 3)),
    (∃ I, Cert splitRoute 0 2 I ∧ ∀ v, I v ∈ L) ∧ (∃ I, Cert splitRoute 0 2 I ∧ ∀ v, I v ∈ L') ∧
      ¬ ∃ I, Cert splitRoute 0 2 I ∧ ∀ v, I v ∈ L ∧ I v ∈ L' := by
  let L (a b : Fin 3) : BooleanSubalgebra (Set (Fin 3)) :=
    { carrier := {A | a ∈ A ↔ b ∈ A}
      supClosed' := fun _ hA _ hB => or_congr hA hB
      infClosed' := fun _ hA _ hB => and_congr hA hB
      compl_mem' := fun hA => not_congr hA
      bot_mem' := Iff.rfl }
  refine ⟨L 1 2, L 0 2, ⟨![Set.univ, {0}, ∅], ⟨fun _ => trivial, fun _ => id, ?_⟩, ?_⟩,
    ⟨![Set.univ, {0, 2}, ∅], ⟨fun _ => trivial, fun _ => id, ?_⟩, ?_⟩, ?_⟩
  · rintro σ x y (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) h
    exacts [rfl, absurd (show (1 : Fin 3) = 0 from h) (by decide)]
  · exact fun v => match v with
      | 0 => Iff.rfl
      | 1 => show (1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0 by decide
      | 2 => Iff.rfl
  · rintro σ x y (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) h
    exacts [.inl rfl, absurd (show (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2 from h) (by decide)]
  · exact fun v => match v with
      | 0 => Iff.rfl
      | 1 => show ((0 : Fin 3) = 0 ∨ (0 : Fin 3) = 2) ↔ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 2) by decide
      | 2 => Iff.rfl
  rintro ⟨I, ⟨h0, h2, hc⟩, hL⟩
  have h01 := hc 0 0 1 (.inl ⟨rfl, rfl, rfl⟩) (h0 0)
  exact h2 1 (hc 1 1 2 (.inr ⟨rfl, rfl, rfl⟩) ((hL 1).1.2 ((hL 1).2.1 h01)))

end Cascade.Form.Graph.Certificates.CutsAndBundles
