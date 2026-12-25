import CascadeMemory.Form.LeafClaim.AttributeCells

/-!
# The cell encoding is exact for leaf claims

Let `r` be an open holder of a well-formed presentation `P`, and give the cells new and distinct names (`ExposeOK`).
Leaf claims extended by the atoms "the leaf bound to `i` is owned by `r` and its value satisfies `q`" translate into
leaf claims over the cells of `r`, with the same truth at a completion with leaf values and at the completion in which
each leaf of `r` is owned by the cell of its value (`holds_toClaim`).  The leaves and connections are the same on both
sides, every completion of the cells arises in this way (`exists_reown`), and it determines the owners of the leaves
and the value of every leaf of `r` (`reown_determines`).  So completions with leaf values correspond one to one to
completions of the cells, when owners off the leaves and values off the leaves of `r` are ignored, and exactly the
same claims are possible (`possible_iff`).  Quantifiers, negation and distinctness are all allowed; holders named by a
claim are declared in `P`.

The attributes can also be read from connections to `k` declared points (`markers_carry`), without a holder for each of
the `2 ^ k` values.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.AttributeCells
open _root_.Form _root_.Form.Pres _root_.Form.LeafClaim

/-- Leaf claims with attribute atoms at the leaves owned by one holder. -/
inductive AClaim (A : Type) where
  | has (q : A → Bool) (i : ℕ)
  | claim (φ : Claim)
  | ex (i x : ℕ) (φ : AClaim A)
  | all (i x : ℕ) (φ : AClaim A)
  | not (φ : AClaim A)
  | and (φ ψ : AClaim A)
  | or (φ ψ : AClaim A)

namespace AClaim
variable {A : Type}

/-- Truth in the completion `G` of `P`, the leaves owned by `r` having the values `w`. -/
def holds (P : Pres) (r : ℕ) (G : Comp) (w : ℕ → A) : Env → AClaim A → Prop
  | ρ, has q i => ∃ a ∈ G.leaves, ρ i = some a ∧ G.owner a = some r ∧ q (w a) = true
  | ρ, claim φ => φ.holds P G ρ
  | ρ, ex i x φ => ∃ a, leafOf P G some x a ∧ holds P r G w (Function.update ρ i (some a)) φ
  | ρ, all i x φ => ∀ a, leafOf P G some x a → holds P r G w (Function.update ρ i (some a)) φ
  | ρ, not φ => ¬ holds P r G w ρ φ
  | ρ, and φ ψ => holds P r G w ρ φ ∧ holds P r G w ρ ψ
  | ρ, or φ ψ => holds P r G w ρ φ ∨ holds P r G w ρ ψ

/-- The referents a claim names. -/
def names : AClaim A → List ℕ
  | has _ _ => []
  | claim φ => φ.names
  | ex _ x φ | all _ x φ => x :: names φ
  | not φ => names φ
  | and φ ψ | or φ ψ => names φ ++ names ψ

/-- The claim over the cells. -/
noncomputable def toClaim [Fintype A] (name : A → ℕ) : AClaim A → Claim
  | has q i => AttributeCells.has name q i
  | claim φ => φ
  | ex i x φ => .ex i x (toClaim name φ)
  | all i x φ => .all i x (toClaim name φ)
  | not φ => .not (toClaim name φ)
  | and φ ψ => .and (toClaim name φ) (toClaim name ψ)
  | or φ ψ => .or (toClaim name φ) (toClaim name ψ)

end AClaim

theorem holds_congr_names {P Q : Pres} {G H : Comp} (hl : H.leaves = G.leaves) (hE : H.E = G.E)
    (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) : ∀ (φ : Claim) (ρ : Env),
      (∀ x ∈ φ.names, ∀ a ∈ G.leaves, (Q.den H x a ↔ P.den G x a)) → (φ.holds Q H ρ ↔ φ.holds P G ρ) := by
  have leaf : ∀ {x a}, (∀ a ∈ G.leaves, (Q.den H x a ↔ P.den G x a)) → (leafOf Q H some x a ↔ leafOf P G some x a) := by
    intro x a h
    simp only [leafOf, hl, Option.some.injEq, exists_eq_left']
    exact and_congr_right (h a)
  intro φ
  induction φ with
  | tt | ff | base => exact fun _ _ => Iff.rfl
  | reach s t ℓ =>
    intro ρ h
    simp only [Claim.holds, PF.holds, hE]
    refine RouteP.congr_on hG (fun a ha => ?_) fun a ha => ?_
    · cases s with
      | var i => exact Iff.rfl
      | names xs =>
        simp only [End.mem_names_some]
        exact exists_congr fun x => and_congr_right fun hx => h x (by simp [PF.names, hx]) a ha
    · cases t with
      | var i => exact Iff.rfl
      | names xs =>
        simp only [End.mem_names_some]
        exact exists_congr fun x => and_congr_right fun hx => h x (by simp [PF.names, hx]) a ha
  | within i x => exact fun ρ h => exists_congr fun a => and_congr_right fun _ => leaf (h x (by simp [PF.names]))
  | same i j => exact fun _ _ => Iff.rfl
  | ex i x φ ih =>
    exact fun ρ h => exists_congr fun a => and_congr (leaf (h x (by simp [PF.names])))
      (ih _ fun y hy => h y (List.mem_cons_of_mem _ hy))
  | all i x φ ih =>
    exact fun ρ h => forall_congr' fun a => imp_congr (leaf (h x (by simp [PF.names])))
      (ih _ fun y hy => h y (List.mem_cons_of_mem _ hy))
  | not φ ih => exact fun ρ h => not_congr (ih ρ h)
  | and φ ψ ih ih' =>
    exact fun ρ h => and_congr (ih ρ fun x hx => h x (List.mem_append_left _ hx))
      (ih' ρ fun x hx => h x (List.mem_append_right _ hx))
  | or φ ψ ih ih' =>
    exact fun ρ h => or_congr (ih ρ fun x hx => h x (List.mem_append_left _ hx))
      (ih' ρ fun x hx => h x (List.mem_append_right _ hx))

variable {A : Type} [Fintype A] {P : Pres} {r : ℕ} {name : A → ℕ} {G : Comp} {w : ℕ → A}

theorem holds_toClaim (h : ExposeOK P r (names name)) (hinj : Function.Injective name) (hG : P.Completes G) :
    ∀ (φ : AClaim A) (ρ : Env), (∀ x ∈ φ.names, x ∈ P.refs) →
      ((φ.toClaim name).holds (cells P r name) (reown r name G w) ρ ↔ φ.holds P r G w ρ) := by
  have leaf : ∀ {x a}, x ∈ P.refs →
      (leafOf (cells P r name) (reown r name G w) some x a ↔ leafOf P G some x a) := by
    intro x a hx
    simp only [leafOf, Option.some.injEq, exists_eq_left']
    exact and_congr_right fun ha => den_reown h hG hx ha
  intro φ
  induction φ with
  | has q i =>
    intro ρ _
    refine (holds_has h (reown_completes h hG) q i ρ).trans
      (exists_congr fun a => and_congr_right fun ha => and_congr_right fun _ => ?_)
    by_cases e : G.owner a = some r
    · simp only [reown, e, if_true, Option.some.injEq, hinj.eq_iff, true_and]
      exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun h => ⟨_, h, rfl⟩⟩
    · simp only [reown, e, if_false, false_and, iff_false]
      rintro ⟨p, -, ho⟩
      exact h.fresh _ (name_mem p) (mem_refs_of_isHolder _ (hG.own a ha _ ho).1)
  | claim φ =>
    exact fun ρ hn => holds_congr_names (G := G) (H := reown r name G w) rfl rfl hG.edges φ ρ
      fun x hx a ha => den_reown h hG (hn x hx) ha
  | ex i x φ ih =>
    exact fun ρ hn => exists_congr fun a => and_congr (leaf (hn x (by simp [AClaim.names])))
      (ih _ fun y hy => hn y (List.mem_cons_of_mem _ hy))
  | all i x φ ih =>
    exact fun ρ hn => forall_congr' fun a => imp_congr (leaf (hn x (by simp [AClaim.names])))
      (ih _ fun y hy => hn y (List.mem_cons_of_mem _ hy))
  | not φ ih => exact fun ρ hn => not_congr (ih ρ hn)
  | and φ ψ ih ih' =>
    exact fun ρ hn => and_congr (ih ρ fun x hx => hn x (List.mem_append_left _ hx))
      (ih' ρ fun x hx => hn x (List.mem_append_right _ hx))
  | or φ ψ ih ih' =>
    exact fun ρ hn => or_congr (ih ρ fun x hx => hn x (List.mem_append_left _ hx))
      (ih' ρ fun x hx => hn x (List.mem_append_right _ hx))

theorem exists_reown [Nonempty A] (h : ExposeOK P r (names name)) {H : Comp} (hH : (cells P r name).Completes H) :
    ∃ G w, P.Completes G ∧ H.leaves = G.leaves ∧ H.E = G.E ∧
      ∀ a ∈ G.leaves, H.owner a = (reown r name G w).owner a := by
  classical
  have ups := cells_ups (P := P) (r := r) (name := name)
  have hE : (P.expose r (names name) true false).Completes H := by
    refine ⟨hH.edges, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
    · have hor : o ≠ r := fun e => owner_ne h hH ha (e ▸ ho)
      have := hH.own a ha o ho
      have ho' : o ∈ (cells P r name).openI ↔ o ∈ (P.expose r (names name) true false).openI := by
        simp [cells, hor]
      simp only [isHolder, isPoint, ho'] at this ⊢
      exact this
    · obtain ⟨a, ha, o, ho, hd⟩ := hH.pres x hx hu
      exact ⟨a, ha, o, ho, ups o ▸ hd⟩
    · rw [← cells_lic]; exact hH.lic e he
    · obtain ⟨f, hf, ⟨o, ho, h1⟩, o', ho', h2⟩ := hH.kn e he
      exact ⟨f, hf, ⟨o, ho, ups o ▸ h1⟩, o', ho', ups o' ▸ h2⟩
  let w : ℕ → A := fun a => if h : ∃ p, H.owner a = some (name p) then h.choose else Classical.arbitrary A
  refine ⟨redC r (names name) H, w, expose_red h hE, rfl, rfl, fun a ha => ?_⟩
  cases ho : H.owner a with
  | none => simp [reown, redC, ho]
  | some o =>
    by_cases hn : o ∈ names name
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hn
      have hp : ∃ p, H.owner a = some (name p) := ⟨p, ho⟩
      have hw : H.owner a = some (name (w a)) := by simp only [w, dif_pos hp]; exact hp.choose_spec
      simp [reown, redC, ho, hn, ← hw]
    · have : o ≠ r := fun e => owner_ne h hH ha (e ▸ ho)
      simp [reown, redC, ho, hn, this]

theorem reown_determines (h : ExposeOK P r (names name)) (hinj : Function.Injective name) {G' : Comp} {w' : ℕ → A}
    (hG : P.Completes G) (hG' : P.Completes G') (hl : G.leaves = G'.leaves)
    (ho : ∀ a ∈ G.leaves, (reown r name G w).owner a = (reown r name G' w').owner a) :
    ∀ a ∈ G.leaves, G.owner a = G'.owner a ∧ (G.owner a = some r → w a = w' a) := by
  intro a ha
  have key := ho a ha
  have f1 : ∀ p, G.owner a ≠ some (name p) := fun p e =>
    h.fresh _ (name_mem p) (mem_refs_of_isHolder _ (hG.own a ha _ e).1)
  have f2 : ∀ p, G'.owner a ≠ some (name p) := fun p e =>
    h.fresh _ (name_mem p) (mem_refs_of_isHolder _ (hG'.own a (hl ▸ ha) _ e).1)
  by_cases e : G.owner a = some r <;> by_cases e' : G'.owner a = some r <;>
    simp only [reown, e, e', if_true, if_false] at key
  · exact ⟨e.trans e'.symm, fun _ => hinj (Option.some.inj key)⟩
  · exact absurd key.symm (f2 _)
  · exact absurd key (f1 _)
  · exact ⟨key, fun h => absurd h e⟩

theorem possible_iff [Nonempty A] (h : ExposeOK P r (names name)) (hinj : Function.Injective name) (φ : AClaim A)
    (hφ : ∀ x ∈ φ.names, x ∈ P.refs) : (∃ G w, P.Completes G ∧ φ.holds P r G w Env.empty) ↔
      ∃ H, (cells P r name).Completes H ∧ (φ.toClaim name).holds (cells P r name) H Env.empty := by
  constructor
  · rintro ⟨G, w, hG, hφ'⟩
    exact ⟨_, reown_completes h hG, (holds_toClaim h hinj hG φ _ hφ).2 hφ'⟩
  · rintro ⟨H, hH, hφ'⟩
    obtain ⟨G, w, hG, hl, hE, ho⟩ := exists_reown h hH
    refine ⟨G, w, hG, (holds_toClaim h hinj hG φ _ hφ).1 ?_⟩
    exact (holds_congr_names (G := reown r name G w) hl hE hG.edges _ _ fun x _ a ha => by
      simp only [den, ho a ha]).1 hφ'

/-! ## Connections as carriers -/

/-- An open holder `0` and `k` points of unsettled existence. -/
def markers (k : ℕ) : Pres := ⟨List.range (k + 1), [], [0], [], (List.range k).map (· + 1), [], [], []⟩

theorem markers_carry {k : ℕ} {V : List ℕ} (hV : V ≠ []) (hk : ∀ a ∈ V, k < a) {E : List Edge}
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (w : ℕ → ℕ → Bool) : ∃ G, (markers k).Completes G ∧
      (∀ a ∈ G.leaves, (markers k).den G 0 a ↔ a ∈ V) ∧
      (∀ a b, b ∈ V → ((a, b) ∈ G.E ↔ (a, b) ∈ E)) ∧ (∀ e ∈ G.E, e.1 ∈ V) ∧
      ∀ a ∈ V, ∀ j < k, ∀ i ρ, ρ i = some a →
        (Claim.holds (markers k) G ρ (.reach (.var i) (.names [j + 1]) 1) ↔ w j a = true) := by
  have ups : ∀ o, (markers k).ups o = [o] := fun o => by simp [Pres.ups, markers, upsF, parentOf]
  have V0 : 0 ∉ V := fun h => absurd (hk 0 h) (Nat.not_lt_zero _)
  have Vj : ∀ j < k, j + 1 ∉ V := fun j hj h => absurd (hk _ h) (by omega)
  let G : Comp := ⟨V ++ (List.range k).map (· + 1), fun a => if a ∈ V then some 0 else some a,
    E ++ V.flatMap fun a => ((List.range k).filter (w · a)).map fun j => (a, j + 1)⟩
  have mE : ∀ e, e ∈ G.E ↔ e ∈ E ∨ ∃ a ∈ V, ∃ j < k, w j a = true ∧ e = (a, j + 1) := by
    intro e
    simp only [G, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, and_assoc,
      @eq_comm _ e]
  have mL : ∀ a, a ∈ G.leaves ↔ a ∈ V ∨ ∃ j < k, a = j + 1 := by simp [G, eq_comm]
  have oV : ∀ a ∈ V, G.owner a = some 0 := fun a ha => if_pos ha
  have oj : ∀ j < k, G.owner (j + 1) = some (j + 1) := fun j hj => if_neg (Vj j hj)
  have den : ∀ x a, (markers k).den G x a ↔ G.owner a = some x := fun x a => by simp [Pres.den, ups, eq_comm]
  refine ⟨G, ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e _ => by simp [lic, excl, markers],
    by simp [markers]⟩, fun a ha => ?_, fun a b hb => ?_, fun e he => ?_, fun a ha j hj i ρ hi => ?_⟩
  · rcases (mE e).1 he with he | ⟨a, ha, j, hj, -, rfl⟩
    · exact (hE e he).imp (fun h => (mL _).2 (.inl h)) fun h => (mL _).2 (.inl h)
    · exact ⟨(mL _).2 (.inl ha), (mL _).2 (.inr ⟨j, hj, rfl⟩)⟩
  · rcases (mL a).1 ha with ha | ⟨j, hj, rfl⟩
    · obtain rfl := Option.some.inj ((oV a ha).symm.trans ho); simp [isHolder, isPoint, markers]
    · obtain rfl := Option.some.inj ((oj j hj).symm.trans ho); simp [isHolder, hasChild, markers, hj]
  · obtain rfl : x = 0 := by
      cases x with
      | zero => rfl
      | succ j => simp [markers] at hx hu; omega
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil V hV
    exact ⟨a, (mL a).2 (.inl ha), (den 0 a).2 (oV a ha)⟩
  · rw [den]
    refine ⟨fun h => ((mL a).1 ha).resolve_right ?_, oV a⟩
    rintro ⟨j, hj, rfl⟩
    simp [oj j hj] at h
  · refine (mE _).trans (or_iff_left ?_)
    rintro ⟨a', -, j, hj, -, e⟩
    exact Vj j hj ((Prod.mk.inj e).2 ▸ hb)
  · rcases (mE e).1 he with he | ⟨a, ha, j, hj, -, rfl⟩
    exacts [(hE e he).1, ha]
  · have : Claim.holds (markers k) G ρ (.reach (.var i) (.names [j + 1]) 1) ↔ (a, j + 1) ∈ G.E := by
      simp only [Claim.holds, PF.holds]
      constructor
      · rintro ⟨b, c, n, hb, hc, h1, h2, h⟩
        obtain rfl : n = 1 := by omega
        obtain ⟨m, h, h'⟩ := h.unsnoc
        cases h
        obtain rfl := Option.some.inj (hi.symm.trans hb)
        obtain ⟨y, hy, hd⟩ := (End.mem_names_some ..).1 hc
        obtain rfl := List.mem_singleton.1 hy
        have hd := (den _ _).1 hd
        by_cases hcV : c ∈ V
        · simp [oV c hcV] at hd
        · have : G.owner c = some c := if_neg hcV
          rw [this, Option.some.injEq] at hd; exact hd ▸ h'
      · exact fun h => ⟨a, _, 1, hi, (End.mem_names_some ..).2 ⟨_, by simp, (den _ _).2 (oj j hj)⟩, le_rfl, le_rfl,
          .cons h (.nil _)⟩
    rw [this, mE]
    constructor
    · rintro (h | ⟨a', -, j', -, hw, e⟩)
      · exact absurd (hE _ h).2 (Vj j hj)
      · simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at e
        rw [e.1, e.2]; exact hw
    · exact fun h => .inr ⟨a, ha, j, hj, h, rfl⟩

end Cascade.Form.LeafClaim.AttributeCells
