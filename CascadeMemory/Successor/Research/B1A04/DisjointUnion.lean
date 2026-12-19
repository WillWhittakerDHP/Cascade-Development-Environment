import Cascade.Language.Canonical

/-!
# B1-A04 — the disjoint union of a family and positive existential possibility

From Cascade-Development-Environment commit 10fb8a57aaf258befdc4f660e74a36208bfe92d8,
`Research/B1A04/DisjointUnion.lean`, up to the end of section `Union`, followed by the boundary-case
section (`empty_counterexample`, `const_counterexample`, `pair_example`) of the
`lab/formal-b1a04-union` version.

For a family `Γ` of interpretations over a common carrier `E`, `union Γ` is the disjoint union:
carrier `↥Γ × E` (the non-dependent `Σ (I : Γ), E`), domains and extents componentwise, and no
constant denotes.

* `split`: a positive existential formula true in `union Γ` under `ρ` is implied, in every
  interpretation and under every assignment, by finitely many positive existential formulas, each
  true in one component under the projection of `ρ` to that component and with free variables
  only among those `ρ` sends into that component.
* `union_decides_iff`: if no constant denotes in any member, then the union decides "somewhere"
  for every positive existential sentence iff `Γ` is nonempty and positive existentially directed.
* `empty_counterexample`: for `Γ = ∅` directedness holds vacuously while the union satisfies `tt`;
  so the commission's claim fails as stated exactly at the empty family.
* `const_counterexample`: with a denoting constant the claim fails even for a one-member family.
* `pair_example`: two members with different relations are not directed, while the union satisfies
  the conjunction of what each satisfies.
-/

namespace Cascade.Research.B1A04

open Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Free variables -/

/-- `x` occurs free in the term. -/
def freeT (x : ℕ) : Term → Prop
  | .var y => y = x
  | .const _ => False

/-- `x` occurs free in the formula. -/
def free (x : ℕ) : Formula σ → Prop
  | .tt | .ff => False
  | .not φ => free x φ
  | .and φ ψ | .or φ ψ => free x φ ∨ free x ψ
  | .rel _ ts => ∃ t ∈ ts, freeT x t
  | .eq t u => freeT x t ∨ freeT x u
  | .ex y _ φ | .all y _ φ => y ≠ x ∧ free x φ

theorem term_eval_congr {I : Interp σ E} {ρ ρ' : Assign E} :
    ∀ t : Term, (∀ x, freeT x t → ρ x = ρ' x) → t.eval I ρ = t.eval I ρ'
  | .var y, h => h y rfl
  | .const _, _ => rfl

theorem evalList_congr_free {I : Interp σ E} {ρ ρ' : Assign E} :
    ∀ ts : List Term, (∀ x, (∃ t ∈ ts, freeT x t) → ρ x = ρ' x) →
      Term.evalList I ρ ts = Term.evalList I ρ' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.evalList]
    rw [term_eval_congr t (fun x hx => h x ⟨t, List.mem_cons_self .., hx⟩),
      evalList_congr_free ts (fun x ⟨t', ht', hx⟩ => h x ⟨t', List.mem_cons_of_mem _ ht', hx⟩)]

/-- **Satisfaction depends only on the free variables.** -/
theorem sat_congr_free {I : Interp σ E} :
    ∀ (φ : Formula σ) (ρ ρ' : Assign E), (∀ x, free x φ → ρ x = ρ' x) → (sat I ρ φ ↔ sat I ρ' φ)
  | .tt, _, _, _ | .ff, _, _, _ => Iff.rfl
  | .not φ, ρ, ρ', h => not_congr (sat_congr_free φ ρ ρ' h)
  | .and φ ψ, ρ, ρ', h => and_congr (sat_congr_free φ ρ ρ' fun x hx => h x (Or.inl hx))
      (sat_congr_free ψ ρ ρ' fun x hx => h x (Or.inr hx))
  | .or φ ψ, ρ, ρ', h => or_congr (sat_congr_free φ ρ ρ' fun x hx => h x (Or.inl hx))
      (sat_congr_free ψ ρ ρ' fun x hx => h x (Or.inr hx))
  | .rel r ts, ρ, ρ', h => by
    simp only [sat, evalList_congr_free ts h]
  | .eq t u, ρ, ρ', h => by
    simp only [sat, term_eval_congr t (fun x hx => h x (Or.inl hx)),
      term_eval_congr u (fun x hx => h x (Or.inr hx))]
  | .ex y s φ, ρ, ρ', h => by
    simp only [sat]
    refine exists_congr fun e => and_congr_right fun _ => sat_congr_free φ _ _ ?_
    intro x hx
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]; exact h x ⟨Ne.symm hxy, hx⟩
  | .all y s φ, ρ, ρ', h => by
    simp only [sat]
    refine forall_congr' fun e => imp_congr_right fun _ => sat_congr_free φ _ _ ?_
    intro x hx
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]; exact h x ⟨Ne.symm hxy, hx⟩

theorem free_conj {x : ℕ} : ∀ l : List (Formula σ), free x (Formula.conj l) → ∃ θ ∈ l, free x θ
  | [], h => h.elim
  | θ :: l, h => by
    rcases h with h | h
    · exact ⟨θ, List.mem_cons_self .., h⟩
    · obtain ⟨θ', h', hx⟩ := free_conj l h
      exact ⟨θ', List.mem_cons_of_mem _ h', hx⟩

/-! ## The disjoint union -/

/-- **The disjoint union** of a family over a common carrier: carrier `↥Γ × E`, domains and extents
componentwise, no denoting constants.  Tuples on elements outside every domain (ghosts) are carried
over unchanged. -/
def union (Γ : Set (Interp σ E)) : Interp σ (↥Γ × E) where
  dom s := {p | p.2 ∈ p.1.1.dom s}
  const _ := none
  holds r ps := ∃ (k : ↥Γ) (es : List E), ps = es.map (Prod.mk k) ∧ k.1.holds r es

/-- The inclusion of a member without denoting constants. -/
def incl {Γ : Set (Interp σ E)} (k : ↥Γ) (hc : ∀ c, k.1.const c = none) : Hom k.1 (union Γ) where
  toFun a := (k, a)
  dom _ _ h := h
  const c e h := by rw [hc c] at h; cases h
  holds _ es h := ⟨k, es, rfl, h⟩

open Classical in
/-- The projection of an assignment into the union to one component. -/
noncomputable def proj {Γ : Set (Interp σ E)} (k : ↥Γ) (ρ : Assign (↥Γ × E)) : Assign E :=
  fun x => (ρ x).bind fun p => if p.1 = k then some p.2 else none

section Union
variable {Γ : Set (Interp σ E)}

theorem proj_of {k : ↥Γ} {ρ : Assign (↥Γ × E)} {x : ℕ} {a : E} (h : ρ x = some (k, a)) :
    proj k ρ x = some a := by
  simp [proj, h]

theorem proj_empty (k : ↥Γ) : proj k (Assign.empty : Assign (↥Γ × E)) = Assign.empty := by
  funext x; simp [proj, Assign.empty]

theorem proj_update_same (k : ↥Γ) (ρ : Assign (↥Γ × E)) (x : ℕ) (a : E) :
    proj k (Function.update ρ x (some (k, a))) = Function.update (proj k ρ) x (some a) := by
  funext y
  by_cases h : y = x
  · subst h; simp [proj]
  · simp [proj, Function.update_of_ne h]

theorem proj_update_ne (k : ↥Γ) (ρ : Assign (↥Γ × E)) {x y : ℕ} (v : Option (↥Γ × E)) (h : y ≠ x) :
    proj k (Function.update ρ x v) y = proj k ρ y := by
  simp [proj, Function.update_of_ne h]

theorem term_proj {ρ : Assign (↥Γ × E)} {p : ↥Γ × E} :
    ∀ {t : Term}, t.eval (union Γ) ρ = some p →
      t.eval p.1.1 (proj p.1 ρ) = some p.2 ∧ ∀ x, freeT x t → ρ x = some p
  | .var y, h => ⟨proj_of (k := p.1) (a := p.2) h, fun x hx => by
      simp only [freeT] at hx; subst hx; exact h⟩
  | .const _, h => by cases h

theorem list_proj {ρ : Assign (↥Γ × E)} (k : ↥Γ) :
    ∀ {ts : List Term} {ps : List (↥Γ × E)},
      List.Forall₂ (fun t p => t.eval (union Γ) ρ = some p) ts ps →
      ∀ es : List E, ps = es.map (Prod.mk k) →
        List.Forall₂ (fun t e => t.eval k.1 (proj k ρ) = some e) ts es ∧
          ∀ x, (∃ t ∈ ts, freeT x t) → ∃ a, ρ x = some (k, a)
  | _, _, .nil, es, h => by
    cases es with
    | nil => exact ⟨List.Forall₂.nil, fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil⟩
    | cons _ _ => cases h
  | _, _, .cons (a := t) (b := p) h1 h2, es, h => by
    cases es with
    | nil => cases h
    | cons e es =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ht, hf⟩ := term_proj h1
      obtain ⟨ih1, ih2⟩ := list_proj k h2 es rfl
      refine ⟨List.Forall₂.cons ht ih1, ?_⟩
      rintro x ⟨t', ht', hx⟩
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ⟨e, hf x hx⟩
      · exact ih2 x ⟨t', ht', hx⟩

/-- The invariant of a component witness `q = (k, θ)` for an assignment `ρ` into the union. -/
def Good (ρ : Assign (↥Γ × E)) (q : ↥Γ × Formula σ) : Prop :=
  q.2.PosEx ∧ sat q.1.1 (proj q.1 ρ) q.2 ∧ ∀ x, free x q.2 → ∃ a, ρ x = some (q.1, a)

/-- **Splitting.**  A positive existential formula true in the union under `ρ` is implied, in
every interpretation over `E` and under every assignment, by finitely many positive existential
formulas, each true in one component under the projection of `ρ`, whose free variables `ρ` sends
into that component. -/
theorem split : ∀ (φ : Formula σ), φ.PosEx → ∀ ρ : Assign (↥Γ × E), sat (union Γ) ρ φ →
    ∃ L : List (↥Γ × Formula σ), (∀ q ∈ L, Good ρ q) ∧
      ∀ (J : Interp σ E) (τ : Assign E), (∀ q ∈ L, sat J τ q.2) → sat J τ φ
  | .tt, _, _, _ => ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ _ => trivial⟩
  | .ff, _, _, hs => hs.elim
  | .not _, hφ, _, _ => hφ.elim
  | .all _ _ _, hφ, _, _ => hφ.elim
  | .and φ ψ, ⟨p1, p2⟩, ρ, ⟨s1, s2⟩ => by
    obtain ⟨L1, g1, i1⟩ := split φ p1 ρ s1
    obtain ⟨L2, g2, i2⟩ := split ψ p2 ρ s2
    refine ⟨L1 ++ L2, fun q hq => ?_, fun J τ h => ⟨i1 J τ fun q hq => h q (List.mem_append_left _ hq),
      i2 J τ fun q hq => h q (List.mem_append_right _ hq)⟩⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact g1 q hq
    · exact g2 q hq
  | .or φ ψ, ⟨p1, p2⟩, ρ, hs => by
    rcases hs with s | s
    · obtain ⟨L, g, i⟩ := split φ p1 ρ s
      exact ⟨L, g, fun J τ h => Or.inl (i J τ h)⟩
    · obtain ⟨L, g, i⟩ := split ψ p2 ρ s
      exact ⟨L, g, fun J τ h => Or.inr (i J τ h)⟩
  | .rel r ts, _, ρ, ⟨ps, hps, k, es, hes, hk⟩ => by
    obtain ⟨h1, h2⟩ := list_proj k ((evalList_eq_some_iff).1 hps) es hes
    refine ⟨[(k, .rel r ts)], fun q hq => ?_, fun J τ h => h _ (List.mem_singleton.2 rfl)⟩
    rw [List.mem_singleton] at hq; subst hq
    exact ⟨trivial, ⟨es, (evalList_eq_some_iff).2 h1, hk⟩, h2⟩
  | .eq t u, _, ρ, ⟨p, ht, hu⟩ => by
    obtain ⟨t1, t2⟩ := term_proj ht
    obtain ⟨u1, u2⟩ := term_proj hu
    refine ⟨[(p.1, .eq t u)], fun q hq => ?_, fun J τ h => h _ (List.mem_singleton.2 rfl)⟩
    rw [List.mem_singleton] at hq; subst hq
    refine ⟨trivial, ⟨p.2, t1, u1⟩, fun x hx => ⟨p.2, ?_⟩⟩
    rcases hx with hx | hx
    · exact t2 x hx
    · exact u2 x hx
  | .ex x s φ, hφ, ρ, ⟨⟨k0, a⟩, ha, hs⟩ => by
    classical
    obtain ⟨L', g, i⟩ := split φ hφ _ hs
    set ρ' := Function.update ρ x (some (k0, a)) with hρ'
    -- a witness formula of another component does not mention `x`
    have hnx : ∀ q ∈ L', q.1 ≠ k0 → ¬ free x q.2 := by
      intro q hq hne hx
      obtain ⟨b, hb⟩ := (g q hq).2.2 x hx
      rw [hρ', Function.update_self] at hb
      exact hne (congrArg Prod.fst (Option.some.inj hb)).symm
    let G := L'.filter fun q => decide (q.1 = k0)
    let R := L'.filter fun q => decide (q.1 ≠ k0)
    have memG : ∀ q, q ∈ G ↔ q ∈ L' ∧ q.1 = k0 := fun q => by simp [G]
    have memR : ∀ q, q ∈ R ↔ q ∈ L' ∧ q.1 ≠ k0 := fun q => by simp [R]
    refine ⟨(k0, .ex x s (Formula.conj (G.map Prod.snd))) :: R, fun q hq => ?_, fun J τ h => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨conj_posEx _ fun θ hθ => ?_, ⟨a, ha, ?_⟩, ?_⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hθ
          exact (g q ((memG q).1 hq).1).1
        · rw [← proj_update_same, sat_conj]
          intro θ hθ
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hθ
          obtain ⟨hqL, hqk⟩ := (memG q).1 hq
          have := (g q hqL).2.1
          rw [hqk] at this
          exact this
        · rintro y ⟨hxy, hy⟩
          obtain ⟨θ, hθ, hyθ⟩ := free_conj _ hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hθ
          obtain ⟨hqL, hqk⟩ := (memG q).1 hq
          obtain ⟨b, hb⟩ := (g q hqL).2.2 y hyθ
          rw [hρ', Function.update_of_ne (Ne.symm hxy), hqk] at hb
          exact ⟨b, hb⟩
      · obtain ⟨hqL, hqk⟩ := (memR q).1 hq
        obtain ⟨p1, p2, p3⟩ := g q hqL
        have hx := hnx q hqL hqk
        refine ⟨p1, (sat_congr_free q.2 _ _ fun y hy => ?_).1 p2, fun y hy => ?_⟩
        · have hyx : y ≠ x := fun e => hx (e ▸ hy)
          exact proj_update_ne q.1 ρ _ hyx
        · have hyx : y ≠ x := fun e => hx (e ▸ hy)
          obtain ⟨b, hb⟩ := p3 y hy
          rw [hρ', Function.update_of_ne hyx] at hb
          exact ⟨b, hb⟩
    · obtain ⟨b, hb, hsb⟩ := h _ (List.mem_cons_self ..)
      refine ⟨b, hb, i J _ fun q hq => ?_⟩
      by_cases hqk : q.1 = k0
      · exact (sat_conj _).1 hsb q.2 (List.mem_map.2 ⟨q, (memG q).2 ⟨hq, hqk⟩, rfl⟩)
      · have hx := hnx q hq hqk
        refine (sat_congr_free q.2 _ _ fun y hy => ?_).2 (h q (List.mem_cons_of_mem _ ((memR q).2 ⟨hq, hqk⟩)))
        have hyx : y ≠ x := fun e => hx (e ▸ hy)
        exact Function.update_of_ne hyx _ _

/-- **Positive existential directedness** of a family: two positive existential sentences each
true in some member are true together in some member. -/
def Directed (Γ : Set (Interp σ E)) : Prop :=
  ∀ φ ψ : Formula σ, φ.PosEx → ψ.PosEx → (∃ I ∈ Γ, sat I Assign.empty φ) →
    (∃ I ∈ Γ, sat I Assign.empty ψ) → ∃ I ∈ Γ, sat I Assign.empty (.and φ ψ)

/-- **The union decides "somewhere"** for the family. -/
def UnionDecides (Γ : Set (Interp σ E)) : Prop :=
  ∀ φ : Formula σ, φ.PosEx → ((∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat (union Γ) Assign.empty φ)

theorem joint (hne : Γ.Nonempty) (hD : Directed Γ) :
    ∀ L : List (↥Γ × Formula σ), (∀ q ∈ L, q.2.PosEx ∧ sat q.1.1 Assign.empty q.2) →
      ∃ I ∈ Γ, ∀ q ∈ L, sat I Assign.empty q.2
  | [], _ => ⟨hne.some, hne.some_mem, fun _ h => absurd h List.not_mem_nil⟩
  | q :: L, h => by
    obtain ⟨I0, hI0, h0⟩ := joint hne hD L fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    obtain ⟨p, s⟩ := h q (List.mem_cons_self ..)
    obtain ⟨I, hI, s1, s2⟩ := hD q.2 (Formula.conj (L.map Prod.snd)) p
      (conj_posEx _ fun θ hθ => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hθ
        exact (h q' (List.mem_cons_of_mem _ hq')).1)
      ⟨q.1.1, q.1.2, s⟩
      ⟨I0, hI0, (sat_conj _).2 fun θ hθ => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hθ
        exact h0 q' hq'⟩
    refine ⟨I, hI, fun q' hq' => ?_⟩
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact s1
    · exact (sat_conj _).1 s2 q'.2 (List.mem_map.2 ⟨q', hq', rfl⟩)

/-- **The substantive direction**, with no hypothesis on constants: over a nonempty directed
family, a positive existential sentence true in the union is true in some member. -/
theorem exists_of_union (hne : Γ.Nonempty) (hD : Directed Γ) {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat (union Γ) Assign.empty φ) : ∃ I ∈ Γ, sat I Assign.empty φ := by
  obtain ⟨L, g, i⟩ := split φ hφ Assign.empty hs
  obtain ⟨I, hI, hL⟩ := joint hne hD L fun q hq => by
    obtain ⟨p1, p2, -⟩ := g q hq
    rw [proj_empty] at p2
    exact ⟨p1, p2⟩
  exact ⟨I, hI, i I Assign.empty hL⟩

/-- Members without denoting constants: what holds in a member holds in the union. -/
theorem union_of_exists (hc : ∀ I ∈ Γ, ∀ c, I.const c = none) {φ : Formula σ} (hφ : φ.PosEx)
    (h : ∃ I ∈ Γ, sat I Assign.empty φ) : sat (union Γ) Assign.empty φ := by
  obtain ⟨I, hI, hs⟩ := h
  exact (incl ⟨I, hI⟩ (hc I hI)).sentence_of_posEx hφ hs

/-- The forward direction, unconditionally. -/
theorem directed_of_decides (h : UnionDecides Γ) : Directed Γ := by
  intro φ ψ hφ hψ h1 h2
  exact (h (.and φ ψ) ⟨hφ, hψ⟩).2 ⟨(h φ hφ).1 h1, (h ψ hψ).1 h2⟩

theorem nonempty_of_decides (h : UnionDecides Γ) : Γ.Nonempty := by
  obtain ⟨I, hI, -⟩ := (h .tt trivial).2 trivial
  exact ⟨I, hI⟩

/-- **Main theorem.**  When no constant denotes in any member, the disjoint union decides
"somewhere" for every positive existential sentence iff the family is nonempty and positive
existentially directed. -/
theorem union_decides_iff (hc : ∀ I ∈ Γ, ∀ c, I.const c = none) :
    UnionDecides Γ ↔ Γ.Nonempty ∧ Directed Γ :=
  ⟨fun h => ⟨nonempty_of_decides h, directed_of_decides h⟩,
    fun ⟨hne, hD⟩ φ hφ => ⟨union_of_exists hc hφ, exists_of_union hne hD hφ⟩⟩

/-- **The commission's claim, repaired**: for a nonempty family without denoting constants. -/
theorem claim_of_nonempty (hc : ∀ I ∈ Γ, ∀ c, I.const c = none) (hne : Γ.Nonempty) :
    UnionDecides Γ ↔ Directed Γ :=
  (union_decides_iff hc).trans ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩

end Union

/-! ## Boundary cases -/

/-- **The claim fails as stated at the empty family** (any signature, any carrier): directedness
holds vacuously, but the union satisfies `tt` while no member does. -/
theorem empty_counterexample :
    Directed (∅ : Set (Interp σ E)) ∧ ¬ UnionDecides (∅ : Set (Interp σ E)) := by
  refine ⟨fun _ _ _ _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _), fun h => ?_⟩
  obtain ⟨_, h, -⟩ := (h .tt trivial).2 trivial
  exact Set.notMem_empty _ h

/-- A signature with one sort and one unary symbol. -/
def sig1 : Signature := ⟨Unit, Unit, fun _ => [()]⟩

/-- One element, named by constant `0`. -/
def named : Interp sig1 Unit := ⟨fun _ => Set.univ, fun c => if c = 0 then some () else none,
  fun _ _ => False⟩

/-- **Constants matter**: for a one-member family whose member names an element, the family is
directed but the union (which has no denoting constants) misses `0 = 0`. -/
theorem const_counterexample :
    Directed ({named} : Set (Interp sig1 Unit)) ∧ ¬ UnionDecides ({named} : Set (Interp sig1 Unit)) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ _ - - ⟨I, hI, h1⟩ ⟨J, hJ, h2⟩
    rw [Set.mem_singleton_iff] at hI hJ; subst hI; subst hJ
    exact ⟨_, rfl, h1, h2⟩
  · have := (h (.eq (.const 0) (.const 0)) trivial).1 ⟨named, rfl, (), by simp [named, Term.eval]⟩
    obtain ⟨_, h1, -⟩ := this
    cases h1

/-! ## A hand-built example: two members with different relations -/

/-- One sort, two unary symbols. -/
def sig2 : Signature := ⟨Unit, Bool, fun _ => [()]⟩

/-- Member where `true` holds of the one element. -/
def onlyT : Interp sig2 Unit := ⟨fun _ => Set.univ, fun _ => none, fun r _ => r = true⟩
/-- Member where `false` holds of the one element. -/
def onlyF : Interp sig2 Unit := ⟨fun _ => Set.univ, fun _ => none, fun r _ => r = false⟩

/-- `∃x R x`. -/
def someR (r : Bool) : Formula sig2 := .ex 0 () (.rel r [.var 0])

theorem sat_someR (I : Interp sig2 Unit) (r : Bool) :
    sat I Assign.empty (someR r) ↔ ∃ e ∈ I.dom (), I.holds r [e] := by
  simp [someR, sat, Term.evalList, Term.eval]

/-- The pair is not directed: each of `∃x T x`, `∃x F x` holds somewhere, never together, while the
union satisfies their conjunction. -/
theorem pair_example :
    ¬ Directed ({onlyT, onlyF} : Set (Interp sig2 Unit)) ∧
      sat (union ({onlyT, onlyF} : Set (Interp sig2 Unit))) Assign.empty
        (.and (someR true) (someR false)) := by
  constructor
  · intro hD
    obtain ⟨I, hI, h1, h2⟩ := hD (someR true) (someR false) trivial trivial
      ⟨onlyT, Or.inl rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩
      ⟨onlyF, Or.inr rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩
    obtain ⟨_, -, h1⟩ := (sat_someR _ _).1 h1
    obtain ⟨_, -, h2⟩ := (sat_someR _ _).1 h2
    rcases hI with rfl | rfl
    · cases h2
    · cases h1
  · refine ⟨(union_of_exists (fun I hI c => by rcases hI with rfl | rfl <;> rfl) trivial
      ⟨onlyT, Or.inl rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩),
      (union_of_exists (fun I hI c => by rcases hI with rfl | rfl <;> rfl) trivial
      ⟨onlyF, Or.inr rfl, (sat_someR _ _).2 ⟨(), trivial, rfl⟩⟩)⟩

end Cascade.Research.B1A04
