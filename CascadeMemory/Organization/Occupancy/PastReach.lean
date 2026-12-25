import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.Organization.Supplier.ModesWithMeets
import Mathlib.Order.UpperLower.Closure

/-!
# Which tests settle what held before links were lost

A thing stays at its bearer. Each test puts an unknown organization in a state and reads one relation there, and some
of the tests lose for good every link not in effect in that state (`LosingLinks.probing`). A test then reads what
holds with the links that are in effect in its own state and in those of all earlier tests that lost links. Those
states generate an upper set (`imposed`), and upper sets are ordered so that one is below another when it contains it.

* **What a strategy must ask** (`exists_asks_imposed`). If findings leave open whether a key held of the bearer in
  state `j`, every strategy that settles it asks, on some organization fitting the findings, a key equivalent to it, and
  for a reach within `ℓ > 0` steps asks it at a moment when the upper set of the states imposed is that of the states
  above `j` (`Modes.EntailsAt`, both ways). For the other keys the state does not matter.
* **When a past reach is settled** (`settles_reach_tfae`). Some strategy settles whether the bearer reached the whole
  within `ℓ > 0` steps in state `j` iff some test reads that very key in a state at or above `j`, and that test or one
  that loses links imposes a state equivalent to `j`. Then a list of at most two tests settles it. So for a reach
  adaptive choice is never needed, though for other questions about the original links it can be
  (`LosingLinks.original_fixed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.LosingLinks

open Reference FinHigraph Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Organization.Supplier.Readings Cascade.Organization.Supplier.Modes

variable {I ε : Type} {st : ε → I} {key : ε → Key} {loses : ε → Prop}

/-- The tests made where the thing stays, those with `loses` losing links. -/
noncomputable abbrev staying (st : ε → I) (key : ε → Key) (loses : ε → Prop) : Model (Links I × ℕ) ε Prop :=
  probing st key (fun _ _ b => b) loses

theorem read_staying (p : List ε) (e : ε) (x : Links I × ℕ) :
    (staying st key loses).read e ((staying st key loses).final p x) =
      (inEffect x.1.org {a | a ∈ x.1.on (st e) ∧ ∀ e' ∈ p, loses e' → a ∈ x.1.on (st e')}).holds (key e) x.2 := by
  suffices ∀ p : List ε, ∀ x : Links I × ℕ, (staying st key loses).final p x =
      (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ∀ e' ∈ p, loses e' → a ∈ x.1.on (st e')}⟩, x.2) by rw [this]; rfl
  intro p
  induction p with
  | nil => intro x; simp [Model.final_nil]
  | cons e p ih =>
    intro x
    rw [Model.final_cons, ih]
    refine Prod.ext (congrArg (Links.mk x.1.org) (funext fun i => Set.ext fun a => ?_)) rfl
    simp only [Set.mem_ofPred_eq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun e' h h' => (h3 e' h h').1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun e' h h' => ⟨h3 e' h h', h2⟩⟩

variable [Preorder I]

/-- The states at or above that of the test `e`, or of an earlier test in `p` that lost links. -/
def imposed (st : ε → I) (loses : ε → Prop) (p : List ε) (e : ε) : UpperSet I :=
  upperClosure {i | i = st e ∨ ∃ e' ∈ p, loses e' ∧ i = st e'}

/-- The organizations with nested links that fit the findings, the thing being at `b`. -/
def fittingLinks (r : List (I × (Key × ℕ) × Bool)) (b : ℕ) : Set (Links I × ℕ) :=
  {x | x ∈ family I {b} ∧ ∀ e ∈ r, ((inEffect x.1.org (x.1.on e.1)).holds e.2.1.1 e.2.1.2 ↔ e.2.2 = true)}

private theorem Ici_le {i j : I} : UpperSet.Ici i ≤ UpperSet.Ici j ↔ i ≤ j := Set.Ici_subset_Ici

private theorem entailsAt_Ici {i j : I} {k k' : Key} :
    EntailsAt (UpperSet.Ici i) k (UpperSet.Ici j) k' ↔ EntailsAt i k j k' :=
  and_congr_right fun _ => or_congr_right Ici_le

private theorem conflict_Ici (r : List (I × (Key × ℕ) × Bool)) :
    ConflictInModes (r.map fun e => (UpperSet.Ici e.1, e.2)) ↔ ConflictInModes r := by
  unfold ConflictInModes
  rw [List.map_map, show (Prod.snd ∘ fun e : I × (Key × ℕ) × Bool => (UpperSet.Ici e.1, e.2)) = Prod.snd from rfl]
  refine or_congr_left ?_
  simp only [List.mem_map, exists_exists_and_eq_and, entailsAt_Ici]

/-- The links of an organization whose modes are indexed by upper sets of states. -/
private def linksOf (θ : OrgIn (UpperSet I)) : Links I := ⟨θ.1, fun i => {a | a ∈ θ.2 (UpperSet.Ici i)}⟩

omit [Preorder I] in
private theorem holds_congr {O : Org} {E : List (Fin O.n × Fin O.n)} {S : Set (Fin O.n × Fin O.n)}
    (h : ∀ a, a ∈ S ↔ a ∈ E) (k : Key) (b : ℕ) : (inEffect O S).holds k b ↔ (inMode O E).atoms.holds k b := by
  classical
  rw [inEffect, inMode_atoms_congr (E' := E) fun a => by simp [h]]

private theorem mem_imposed {θ : OrgIn (UpperSet I)} (hm : ∀ P Q, P ≤ Q → θ.2 P ⊆ θ.2 Q)
    (h : ∀ i j m, (∀ k, k ≤ i → k ≤ j → k ≤ m) → ∀ e ∈ θ.2 i, e ∈ θ.2 j → e ∈ θ.2 m) (p : List ε) (e : ε) (a) :
    a ∈ θ.2 (imposed st loses p e) ↔
      a ∈ θ.2 (UpperSet.Ici (st e)) ∧ ∀ e' ∈ p, loses e' → a ∈ θ.2 (UpperSet.Ici (st e')) := by
  have low {i : I} (hi : i = st e ∨ ∃ e' ∈ p, loses e' ∧ i = st e') : imposed st loses p e ≤ UpperSet.Ici i :=
    fun _ hx => (imposed st loses p e).upper hx (subset_upperClosure hi)
  refine ⟨fun ha => ⟨hm _ _ (low (.inl rfl)) ha, fun e' he hl => hm _ _ (low (.inr ⟨e', he, hl, rfl⟩)) ha⟩, ?_⟩
  rintro ⟨h0, h1⟩
  induction p with
  | nil => simpa [imposed] using h0
  | cons e' p ih =>
    simp only [List.forall_mem_cons] at h1
    have ih := ih (fun hi => fun _ hx => UpperSet.upper _ hx (subset_upperClosure hi)) h1.2
    by_cases hl : loses e'
    · refine h _ _ _ (fun K h2 h3 => ?_) a ih (h1.1 hl)
      rw [imposed, le_upperClosure] at h2 ⊢
      rintro i (hi | ⟨e'', he, hl', hi⟩)
      · exact h2 (.inl hi)
      · rcases List.mem_cons.1 he with rfl | he
        · exact h3 (hi ▸ le_rfl)
        · exact h2 (.inr ⟨e'', he, hl', hi⟩)
    · have e₀ : imposed st loses (e' :: p) e = imposed st loses p e := by simp [imposed, hl]
      rwa [e₀]

private theorem read_iff {θ : OrgIn (UpperSet I)} (w : θ.1.wellFormed = true) (hm : ∀ P Q, P ≤ Q → θ.2 P ⊆ θ.2 Q)
    (h : ∀ i j m, (∀ k, k ≤ i → k ≤ j → k ≤ m) → ∀ e ∈ θ.2 i, e ∈ θ.2 j → e ∈ θ.2 m) (p : List ε) (e : ε) (b : ℕ) :
    (staying st key loses).read e ((staying st key loses).final p (linksOf θ, b)) ↔
      answer θ (imposed st loses p e, key e, b) = true := by
  rw [read_staying, answer_eq_true_iff w]
  exact holds_congr (fun a => (mem_imposed hm h p e a).symm) _ _

omit [Preorder I] in
private theorem exists_list_asks {X : Type} (M : Model X ε Prop) :
    ∀ t : Tree ε Prop, ∃ S : List (List ε × ε), ∀ x p e, p ++ [e] <+: M.asks t x → (p, e) ∈ S
  | .done _ => ⟨[], fun _ p e h => by simp [Model.asks] at h⟩
  | .ask e₀ k => by
    obtain ⟨S, hS⟩ := exists_list_asks M (k True)
    obtain ⟨S', hS'⟩ := exists_list_asks M (k False)
    refine ⟨([], e₀) :: (S ++ S').map fun q => (e₀ :: q.1, q.2), fun x p e h => ?_⟩
    rw [Model.asks] at h
    rcases p with _ | ⟨a, p⟩
    · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h
      simp
    · obtain ⟨rfl, h⟩ := List.cons_prefix_cons.1 h
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(p, e), List.mem_append.2 ?_, rfl⟩)
      rcases Classical.propComplete (M.read a x) with hr | hr <;> rw [hr] at h
      exacts [.inl (hS _ p e h), .inr (hS' _ p e h)]

theorem exists_asks_imposed {r : List (I × (Key × ℕ) × Bool)} {j : I} {k : Key} {b : ℕ}
    (h : ∀ v, ¬ ConflictInModes ((j, (k, b), v) :: r)) {t : Tree ε Prop}
    (ht : separates (disagreements (· ∈ fittingLinks r b) fun x => (inEffect x.1.org (x.1.on j)).holds k b)
      ((staying st key loses).run t)) :
    ∃ x ∈ fittingLinks r b, ∃ p e, p ++ [e] <+: (staying st key loses).asks t x ∧
      EntailsAt (UpperSet.Ici j) k (imposed st loses p e) (key e) ∧
        EntailsAt (imposed st loses p e) (key e) (UpperSet.Ici j) k := by
  let M := staying st key loses
  obtain ⟨S, hS⟩ := exists_list_asks M t
  let S' : List (UpperSet I × Key × ℕ) := S.map fun q => (imposed st loses q.1 q.2, key q.2, b)
  have h' := fun v => (conflict_Ici ((j, (k, b), v) :: r)).not.2 (h v)
  simp only [List.map_cons] at h'
  obtain ⟨θ₀, h₀, θ₁, h₁, ht₀, ht₁, hs⟩ := exists_twins h' 0 S'
  obtain ⟨θ, hθ, hm, ha⟩ := exists_fitting_meets h₀ ((UpperSet.Ici j, k, b) :: S')
  obtain ⟨θ', hθ', hm', ha'⟩ := exists_fitting_meets h₁ ((UpperSet.Ici j, k, b) :: S')
  have mem : ∀ {θ : OrgIn (UpperSet I)}, θ ∈ fitting (r.map fun e => (UpperSet.Ici e.1, e.2)) 0 →
      (linksOf θ, b) ∈ fittingLinks r b :=
    fun {θ} hθ => ⟨⟨hθ.1, fun i j h => hθ.2.2.2.1 _ _ (Ici_le.2 h), rfl⟩, fun e he =>
      (holds_congr (fun _ => Iff.rfl) _ _).trans
        (hθ.2.2.2.2 (UpperSet.Ici e.1, e.2) (List.mem_map.2 ⟨e, he, rfl⟩))⟩
  refine ⟨_, mem hθ, ?_⟩
  by_contra hno
  push Not at hno
  refine ht _ _ ⟨mem hθ, mem hθ', fun he => ?_⟩ (M.run_eq_of_run_asks
    ((M.run_preset_eq_iff _ _ _).2 fun p e hp => propext ?_)).symm
  · have he : answer θ (UpperSet.Ici j, k, b) = true ↔ answer θ' (UpperSet.Ici j, k, b) = true := by
      rw [answer_eq_true_iff hθ.1, answer_eq_true_iff hθ'.1]
      exact (holds_congr (fun _ => Iff.rfl) _ _).symm.trans
        ((iff_of_eq he).trans (holds_congr (fun _ => Iff.rfl) _ _))
    rw [ha _ (by simp), ha' _ (by simp), ht₀, ht₁] at he
    simp at he
  · have hq : (imposed st loses p e, key e, b) ∈ S' := List.mem_map.2 ⟨(p, e), hS _ p e hp, rfl⟩
    rw [read_iff hθ.1 hθ.2.2.2.1 hm, read_iff hθ'.1 hθ'.2.2.2.1 hm', ha _ (List.mem_cons_of_mem _ hq),
      ha' _ (List.mem_cons_of_mem _ hq), hs _ hq fun hc => hno p e hp hc.2.1 hc.2.2]

theorem settles_reach_tfae {j : I} {X ℓ b : ℕ} (hℓ : ℓ ≠ 0) :
    let D := disagreements (· ∈ family I {b}) fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b
    [(staying st key loses).adaptive D,
      ∃ w : List ε, w.length ≤ 2 ∧ separates D ((staying st key loses).run (preset w)),
      ∃ e, key e = .reaches X ℓ ∧ j ≤ st e ∧ (st e ≤ j ∨ ∃ e', loses e' ∧ j ≤ st e' ∧ st e' ≤ j)].TFAE := by
  intro D
  tfae_have 2 → 1 := fun ⟨w, _, h⟩ => ⟨preset w, h⟩
  tfae_have 1 → 3 := by
    rintro ⟨t, ht⟩
    have hf : (fun x => x ∈ fittingLinks (I := I) [] b) = (· ∈ family I {b}) := by funext x; simp [fittingLinks]
    simp only [D] at ht
    rw [← hf] at ht
    obtain ⟨x, -, p, e, -, h⟩ := exists_asks_imposed (r := []) (fun v => by
      rintro (⟨e, he, e', he', h1, -⟩ | hc)
      · simp only [List.mem_singleton] at he he'; subst he; subst he'; simp_all
      · cases v <;> simp [Conflict, Excludes, Crowds] at hc) ht
    obtain ⟨hk, h1, h2⟩ := (entailsAt_reaches_iff hℓ).1 h
    have up {i : I} (hi : i = st e ∨ ∃ e' ∈ p, loses e' ∧ i = st e') : j ≤ i := h1 (subset_upperClosure hi)
    refine ⟨e, hk, up (.inl rfl), ?_⟩
    obtain ⟨i, hi, hle⟩ := mem_upperClosure.1 (h2 (UpperSet.mem_Ici_iff.2 le_rfl))
    rcases hi with rfl | ⟨e', he', hl, rfl⟩
    exacts [.inl hle, .inr ⟨e', hl, up (.inr ⟨e', he', hl, rfl⟩), hle⟩]
  tfae_have 3 → 2 := by
    rintro ⟨e, hk, hj, h⟩
    obtain ⟨p, hl, hp⟩ : ∃ p : List ε, p.length ≤ 1 ∧ ∀ z ∈ family I {b},
        (staying st key loses).read e ((staying st key loses).final p z) =
          (inEffect z.1.org (z.1.on j)).holds (.reaches X ℓ) b := by
      rcases h with h | ⟨e', hl, h1, h2⟩
      · refine ⟨[], by simp, fun z hz => ?_⟩
        rw [read_staying, hk, hz.2.2]
        congr 2
        ext a
        simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true, Set.mem_ofPred_eq]
        exact ⟨fun h' => hz.2.1 h h', fun h' => hz.2.1 hj h'⟩
      · refine ⟨[e'], by simp, fun z hz => ?_⟩
        rw [read_staying, hk, hz.2.2]
        congr 2
        ext a
        simp only [List.mem_singleton, forall_eq, Set.mem_ofPred_eq]
        exact ⟨fun h => hz.2.1 h2 (h.2 hl), fun h => ⟨hz.2.1 hj h, fun _ => hz.2.1 h1 h⟩⟩
    refine ⟨p ++ [e], by simpa using hl, (separates_iff_resolves _ _ _).2 fun x x' hx hx' hr => ?_⟩
    exact (hp x hx).symm.trans
      ((((staying st key loses).run_preset_eq_iff _ x x').1 hr p e List.prefix_rfl).trans (hp x' hx'))
  tfae_finish

end Cascade.Organization.Occupancy.LosingLinks
