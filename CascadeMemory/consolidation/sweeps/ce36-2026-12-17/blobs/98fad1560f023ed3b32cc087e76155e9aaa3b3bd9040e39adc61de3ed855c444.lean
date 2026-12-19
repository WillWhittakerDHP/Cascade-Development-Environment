import Cascade.Language.Routes
import Form.LeafClaim

/-!
# Cascade.Language.LeafClaims — leaf claims are formulas of the completion signature

The completion signature (`Cascade.Language.Completions.compSig`) has one sort of leaves, a binary
symbol `edge` and, for every declared referent `y`, a unary symbol `den y`.  Every leaf claim
(`Form.LeafClaim.PF`) is translated into a formula of this signature (`tr`, `translate`):

* a quantifier over the leaves of the holder named `x` is the sorted quantifier over leaves,
  relativized to `den y` for the referent `y` that `x` resolves to (to `ff` if it resolves to nothing);
* `within i x` is the atom `den y (i)`, and `same i j` is equality of the two variables;
* a route atom is a finite disjunction, over the lengths `1 … ℓ`, of walks through **fresh**
  variables, numbered from a bound `n` above every variable of the claim, so that the walk never
  captures a leaf variable; an endpoint bound to a variable is reached by equality with it.

**Exact translation** (`tr_correct`, `translate_correct`, `Claim.translate_correct`): in every complete
structure whose connections join its leaves, the translation is satisfied exactly when the claim
holds, for every environment.  **Positive existential claims translate to positive existential
formulas** (`tr_posEx`, `Claim.translate_posEx`), so every completion's map into the top
(`toTopHom`) carries them forward, and their possible `yes` is decided at the top
(`Claim.possYes_iff_top`): the existential half of extremal decision (§12).

**Conservativity of the translation** (`Claim.translate_route_iff`): the route question, read as the
leaf claim `reach (names S) (names T) ℓ`, is satisfied exactly where the route sentence
`routeFml S T ℓ` of `Cascade.Language.Routes` is: on route questions the two translations agree.
-/

namespace Cascade.Language.Completions
open Form Form.LeafClaim

variable {β : Type}

/-! ## The translation -/

/-- "The leaf bound to `v` lies in the endpoint." -/
def endF (res : ℕ → Option ℕ) : End → ℕ → Formula compSig
  | .names xs, v => anyDen (xs.filterMap res) v
  | .var j, v => .eq (.var v) (.var j)

/-- A walk of exactly `k` connections from the leaf bound to `cur`, through the fresh variables
`nxt, nxt + 1, …`, to a leaf satisfying `tgt`. -/
def walkF (tgt : ℕ → Formula compSig) : ℕ → ℕ → ℕ → Formula compSig
  | 0, cur, _ => tgt cur
  | k + 1, cur, nxt =>
    .ex nxt CSort.leaf (.and (.rel CRel.edge [.var cur, .var nxt]) (walkF tgt k nxt (nxt + 1)))

/-- A walk of exactly `k + 1` connections from the source endpoint. -/
def srcF (res : ℕ → Option ℕ) (n : ℕ) (tgt : ℕ → Formula compSig) (k : ℕ) : End → Formula compSig
  | .names xs => .ex n CSort.leaf (.and (anyDen (xs.filterMap res) n) (walkF tgt (k + 1) n (n + 1)))
  | .var i => walkF tgt (k + 1) i n

/-- The route atom: walks of `1 … ℓ` connections, fresh variables from `n`. -/
def reachF (res : ℕ → Option ℕ) (n : ℕ) (s t : End) (ℓ : ℕ) : Formula compSig :=
  bigOr (fun k => srcF res n (endF res t) k s) (List.range ℓ)

/-- "The leaf bound to `i` is a leaf of the holder named `x`." -/
def denF (res : ℕ → Option ℕ) (x i : ℕ) : Formula compSig :=
  match res x with
  | some y => .rel (CRel.den y) [.var i]
  | none => .ff

/-- **The translation** of a leaf claim, with fresh walk variables from `n` and base atoms
translated by `tb`. -/
def tr (res : ℕ → Option ℕ) (tb : β → Formula compSig) (n : ℕ) : PF β → Formula compSig
  | .tt => .tt
  | .ff => .ff
  | .base b => tb b
  | .reach s t ℓ => reachF res n s t ℓ
  | .within i x => denF res x i
  | .same i j => .eq (.var i) (.var j)
  | .ex i x φ => .ex i CSort.leaf (.and (denF res x i) (tr res tb n φ))
  | .all i x φ => .all i CSort.leaf (.or (.not (denF res x i)) (tr res tb n φ))
  | .not φ => .not (tr res tb n φ)
  | .and φ ψ => .and (tr res tb n φ) (tr res tb n ψ)
  | .or φ ψ => .or (tr res tb n φ) (tr res tb n ψ)

/-- A bound above every variable of a claim. -/
def vbound (φ : PF β) : ℕ := φ.vars.foldr max 0 + 1

theorem lt_vbound (φ : PF β) : ∀ i ∈ φ.vars, i < vbound φ := by
  intro i hi
  unfold vbound
  suffices h : ∀ l : List ℕ, i ∈ l → i ≤ l.foldr max 0 by have := h _ hi; omega
  intro l hl
  induction l with
  | nil => simp at hl
  | cons y l ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih hl) (le_max_right _ _)

/-- **The translation of a claim**, with walk variables above all of its variables. -/
def translate (res : ℕ → Option ℕ) (tb : β → Formula compSig) (φ : PF β) : Formula compSig :=
  tr res tb (vbound φ) φ

/-! ## Exactness -/

section Exact
variable {P : Pres} {G : Comp} (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
include hG

theorem sat_walkF (n : ℕ) (ρ0 : Assign ℕ) (tgt : ℕ → Formula compSig) (T : ℕ → Prop)
    (htgt : ∀ (ρ : Assign ℕ) (v c : ℕ), (∀ j < n, ρ j = ρ0 j) → ρ v = some c → c ∈ G.leaves →
      (sat (compInterp P G) ρ (tgt v) ↔ T c)) :
    ∀ (k cur nxt : ℕ) (ρ : Assign ℕ) (a : ℕ), n ≤ nxt → cur < nxt → (∀ j < n, ρ j = ρ0 j) →
      ρ cur = some a → (k = 0 → a ∈ G.leaves) →
      (sat (compInterp P G) ρ (walkF tgt k cur nxt) ↔ ∃ c, Walk G.E k a c ∧ T c)
  | 0, cur, nxt, ρ, a, _, _, hag, hcur, hleaf => by
    rw [walkF, htgt ρ cur a hag hcur (hleaf rfl)]
    constructor
    · intro h; exact ⟨a, .nil a, h⟩
    · rintro ⟨c, w, h⟩; cases w; exact h
  | k + 1, cur, nxt, ρ, a, hn, hc, hag, hcur, _ => by
    rw [walkF, sat]
    have hcur' : ∀ b, Function.update ρ nxt (some b) cur = some a := fun b => by
      rw [Function.update_of_ne (by omega)]; exact hcur
    have hag' : ∀ b, ∀ j < n, Function.update ρ nxt (some b) j = ρ0 j := fun b j hj => by
      rw [Function.update_of_ne (by omega)]; exact hag j hj
    constructor
    · rintro ⟨b, hb, ⟨es, hes, he⟩, hw⟩
      simp only [Term.evalList, Term.eval, hcur' b, Function.update_self] at hes
      cases hes
      obtain ⟨c, w, hT⟩ := (sat_walkF n ρ0 tgt T htgt k nxt (nxt + 1) _ b (by omega) (by omega)
        (hag' b) (by simp) (fun _ => hb)).1 hw
      exact ⟨c, .cons he w, hT⟩
    · rintro ⟨c, w, hT⟩
      cases w with
      | cons he w =>
        rename_i m
        have hm := (hG _ he).2
        refine ⟨m, hm, ⟨[a, m], by simp only [Term.evalList, Term.eval, hcur' m, Function.update_self], he⟩, ?_⟩
        exact (sat_walkF n ρ0 tgt T htgt k nxt (nxt + 1) _ m (by omega) (by omega) (hag' m) (by simp)
          (fun _ => hm)).2 ⟨c, w, hT⟩

omit hG in
theorem sat_endF (res : ℕ → Option ℕ) (n : ℕ) (ρ0 : Assign ℕ) (t : End) (ht : ∀ j ∈ t.vars, j < n) :
    ∀ (ρ : Assign ℕ) (v c : ℕ), (∀ j < n, ρ j = ρ0 j) → ρ v = some c → c ∈ G.leaves →
      (sat (compInterp P G) ρ (endF res t v) ↔ t.mem P G res ρ0 c) := by
  intro ρ v c hag hv hc
  cases t with
  | names xs =>
    simp only [endF, sat_anyDen hv, End.mem, hc, true_and]
  | var j =>
    simp only [endF, sat, Term.eval, hv, End.mem]
    rw [← hag j (ht j (by simp [End.vars]))]
    constructor
    · rintro ⟨e, he, hj⟩; cases he; exact hj
    · intro hj; exact ⟨c, rfl, hj⟩

theorem sat_reachF (res : ℕ → Option ℕ) (n : ℕ) (ρ : Assign ℕ) (s t : End) (ℓ : ℕ)
    (hs : ∀ i ∈ s.vars, i < n) (ht : ∀ j ∈ t.vars, j < n) :
    sat (compInterp P G) ρ (reachF res n s t ℓ) ↔ RouteP G.E (s.mem P G res ρ) (t.mem P G res ρ) ℓ := by
  have hw := sat_walkF hG n ρ (endF res t) (t.mem P G res ρ) (sat_endF (P := P) res n ρ t ht)
  have hsrc : ∀ k, sat (compInterp P G) ρ (srcF res n (endF res t) k s) ↔
      ∃ a, s.mem P G res ρ a ∧ ∃ c, Walk G.E (k + 1) a c ∧ t.mem P G res ρ c := by
    intro k
    cases s with
    | names xs =>
      simp only [srcF, sat]
      constructor
      · rintro ⟨a, ha, hS, hW⟩
        obtain ⟨-, y, hy, hd⟩ := (sat_anyDen (a := a) (by simp) _).1 hS
        exact ⟨a, ⟨y, hy, hd⟩, (hw (k + 1) n (n + 1) (Function.update ρ n (some a)) a (by omega)
          (by omega) (fun j hj => by rw [Function.update_of_ne (by omega)]) (by simp) (by omega)).1 hW⟩
      · rintro ⟨a, ⟨y, hy, hd⟩, c, w, hT⟩
        obtain ⟨m, hm⟩ := w.src_mem
        have ha := (hG _ hm).1
        refine ⟨a, ha, (sat_anyDen (a := a) (by simp) _).2 ⟨ha, y, hy, hd⟩, ?_⟩
        exact (hw (k + 1) n (n + 1) (Function.update ρ n (some a)) a (by omega) (by omega)
          (fun j hj => by rw [Function.update_of_ne (by omega)]) (by simp) (by omega)).2 ⟨c, w, hT⟩
    | var i =>
      have hi : i < n := hs i (by simp [End.vars])
      simp only [srcF, End.mem]
      cases hρ : ρ i with
      | none =>
        simp only [reduceCtorEq, false_and, exists_false, iff_false]
        rw [walkF, sat]
        rintro ⟨b, -, ⟨es, hes, -⟩, -⟩
        have : Function.update ρ n (some b) i = none := by
          rw [Function.update_of_ne (by omega)]; exact hρ
        simp [Term.evalList, Term.eval, this] at hes
      | some a =>
        rw [hw (k + 1) i n ρ a le_rfl hi (fun _ _ => rfl) hρ (by omega)]
        constructor
        · intro h; exact ⟨a, rfl, h⟩
        · rintro ⟨a', ha', h⟩; cases ha'; exact h
  rw [reachF, sat_bigOr]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨a, hS, c, w, hT⟩ := (hsrc k).1 h
    exact ⟨a, c, k + 1, hS, hT, by omega, by have := List.mem_range.1 hk; omega, w⟩
  · rintro ⟨a, c, k, hS, hT, h1, h2, w⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨k, List.mem_range.2 (by omega), (hsrc k).2 ⟨a, hS, c, w, hT⟩⟩

omit hG in
theorem sat_denF (res : ℕ → Option ℕ) (x i : ℕ) (ρ : Assign ℕ) :
    sat (compInterp P G) ρ (denF res x i) ↔ ∃ a, ρ i = some a ∧ leafOf P G res x a := by
  unfold denF leafOf
  cases hx : res x with
  | none => simp [sat]
  | some y =>
    simp only [sat, Term.evalList, Term.eval]
    cases hi : ρ i with
    | none => simp
    | some a => simp [compInterp, compHolds]

/-- **Exact translation.** In a structure whose connections join its leaves, the translation of a
claim is satisfied exactly when the claim holds, provided the walk variables start above every
variable of the claim and the base atoms are translated exactly. -/
theorem tr_correct (res : ℕ → Option ℕ) {B : β → Prop} {tb : β → Formula compSig}
    (htb : ∀ b (ρ : Assign ℕ), sat (compInterp P G) ρ (tb b) ↔ B b) (n : ℕ) :
    ∀ (φ : PF β) (ρ : Assign ℕ), (∀ i ∈ φ.vars, i < n) →
      (sat (compInterp P G) ρ (tr res tb n φ) ↔ PF.holds P G res B ρ φ)
  | .tt, _, _ => by simp [tr, sat, PF.holds]
  | .ff, _, _ => by simp [tr, sat, PF.holds]
  | .base b, ρ, _ => by simp only [tr, PF.holds, htb]
  | .reach s t ℓ, ρ, hv => by
    simp only [tr, PF.holds]
    exact sat_reachF hG res n ρ s t ℓ (fun i hi => hv i (by simp [PF.vars, hi]))
      (fun j hj => hv j (by simp [PF.vars, hj]))
  | .within i x, ρ, _ => by simp only [tr, PF.holds, sat_denF (P := P)]
  | .same i j, ρ, _ => by simp [tr, sat, PF.holds, Term.eval]
  | .ex i x φ, ρ, hv => by
    simp only [tr, sat, PF.holds]
    have ih := fun ρ' => tr_correct res htb n φ ρ' (fun j hj => hv j (by simp [PF.vars, hj]))
    constructor
    · rintro ⟨a, -, hd, h⟩
      obtain ⟨a', ha', hp⟩ := (sat_denF (P := P) res x i _).1 hd
      simp only [Function.update_self, Option.some.injEq] at ha'; subst ha'
      exact ⟨a, hp, (ih _).1 h⟩
    · rintro ⟨a, hp, h⟩
      exact ⟨a, hp.1, (sat_denF (P := P) res x i _).2 ⟨a, by simp, hp⟩, (ih _).2 h⟩
  | .all i x φ, ρ, hv => by
    simp only [tr, sat, PF.holds]
    have ih := fun ρ' => tr_correct res htb n φ ρ' (fun j hj => hv j (by simp [PF.vars, hj]))
    constructor
    · intro h a hp
      rcases h a hp.1 with hn | h'
      · exact absurd ((sat_denF (P := P) res x i _).2 ⟨a, by simp, hp⟩) hn
      · exact (ih _).1 h'
    · intro h a ha
      by_cases hd : sat (compInterp P G) (Function.update ρ i (some a)) (denF res x i)
      · obtain ⟨a', ha', hp⟩ := (sat_denF (P := P) res x i _).1 hd
        simp only [Function.update_self, Option.some.injEq] at ha'; subst ha'
        exact Or.inr ((ih _).2 (h a hp))
      · exact Or.inl hd
  | .not φ, ρ, hv => by
    simp only [tr, sat, PF.holds]
    exact not_congr (tr_correct res htb n φ ρ (fun j hj => hv j (by simp [PF.vars, hj])))
  | .and φ ψ, ρ, hv => by
    simp only [tr, sat, PF.holds]
    exact and_congr (tr_correct res htb n φ ρ (fun j hj => hv j (by simp [PF.vars, hj])))
      (tr_correct res htb n ψ ρ (fun j hj => hv j (by simp [PF.vars, hj])))
  | .or φ ψ, ρ, hv => by
    simp only [tr, sat, PF.holds]
    exact or_congr (tr_correct res htb n φ ρ (fun j hj => hv j (by simp [PF.vars, hj])))
      (tr_correct res htb n ψ ρ (fun j hj => hv j (by simp [PF.vars, hj])))

-- REUSE whole-goal probe: Cascade.Language.Completions.translate_correct
set_option maxHeartbeats 80000 in
#time example (res : ℕ → Option ℕ) {B : β → Prop} {tb : β → Formula compSig}
    (htb : ∀ b (ρ : Assign ℕ), sat (compInterp P G) ρ (tb b) ↔ B b) (φ : PF β) (ρ : Assign ℕ) :
    sat (compInterp P G) ρ (translate res tb φ) ↔ PF.holds P G res B ρ φ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Language.Completions.translate_correct
/-- **The translation of a claim is exact**, for every environment. -/
theorem translate_correct (res : ℕ → Option ℕ) {B : β → Prop} {tb : β → Formula compSig}
    (htb : ∀ b (ρ : Assign ℕ), sat (compInterp P G) ρ (tb b) ↔ B b) (φ : PF β) (ρ : Assign ℕ) :
    sat (compInterp P G) ρ (translate res tb φ) ↔ PF.holds P G res B ρ φ :=
  tr_correct hG res htb (vbound φ) φ ρ (lt_vbound φ)

end Exact

/-! ## Positive existential claims translate to positive existential formulas -/

-- REUSE whole-goal probe: Cascade.Language.Completions.walkF_posEx
set_option maxHeartbeats 80000 in
#time example {tgt : ℕ → Formula compSig} (h : ∀ v, (tgt v).PosEx) :
    ∀ k cur nxt, (walkF tgt k cur nxt).PosEx := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Language.Completions.walkF_posEx
theorem walkF_posEx {tgt : ℕ → Formula compSig} (h : ∀ v, (tgt v).PosEx) :
    ∀ k cur nxt, (walkF tgt k cur nxt).PosEx
  | 0, cur, _ => h cur
  | k + 1, _, nxt => ⟨trivial, walkF_posEx h k nxt (nxt + 1)⟩

theorem bigOr_posEx {α : Type} {f : α → Formula compSig} (h : ∀ a, (f a).PosEx) :
    ∀ xs : List α, (bigOr f xs).PosEx
  | [] => trivial
  | a :: xs => ⟨h a, bigOr_posEx h xs⟩

theorem endF_posEx (res : ℕ → Option ℕ) (t : End) (v : ℕ) : (endF res t v).PosEx := by
  cases t with
  | names xs => exact anyDen_posEx _ v
  | var j => trivial

theorem reachF_posEx (res : ℕ → Option ℕ) (n : ℕ) (s t : End) (ℓ : ℕ) : (reachF res n s t ℓ).PosEx := by
  refine bigOr_posEx (fun k => ?_) _
  cases s with
  | names xs => exact ⟨anyDen_posEx _ n, walkF_posEx (endF_posEx res t) _ _ _⟩
  | var i => exact walkF_posEx (endF_posEx res t) _ _ _

theorem denF_posEx (res : ℕ → Option ℕ) (x i : ℕ) : (denF res x i).PosEx := by
  unfold denF; cases res x <;> trivial

/-- **Positive existential claims translate to positive existential formulas.** -/
theorem tr_posEx (res : ℕ → Option ℕ) {tb : β → Formula compSig} (htb : ∀ b, (tb b).PosEx) (n : ℕ) :
    ∀ φ : PF β, φ.PosEx → (tr res tb n φ).PosEx
  | .tt, _ | .ff, _ | .same _ _, _ => trivial
  | .base b, _ => htb b
  | .reach s t ℓ, _ => reachF_posEx res n s t ℓ
  | .within i x, _ => denF_posEx res x i
  | .ex i x φ, h => ⟨denF_posEx res x i, tr_posEx res htb n φ h⟩
  | .and φ ψ, h | .or φ ψ, h => ⟨tr_posEx res htb n φ h.1, tr_posEx res htb n ψ h.2⟩
  | .all _ _ _, h | .not _, h => h.elim

/-! ## Claims over a presentation -/

/-- The translation of a claim of the leaf language over a presentation. -/
def Claim.translate (φ : Claim) : Formula compSig :=
  Cascade.Language.Completions.translate some (fun e => e.elim) φ

theorem Claim.translate_correct {P : Pres} {G : Comp} (hG : P.Completes G) (φ : Claim) (ρ : Assign ℕ) :
    sat (compInterp P G) ρ (Claim.translate φ) ↔ Claim.holds P G ρ φ :=
  Cascade.Language.Completions.translate_correct hG.edges some (B := noBase) (fun b _ => b.elim) φ ρ

theorem Claim.translate_posEx {φ : Claim} (h : φ.PosEx) : (Claim.translate φ).PosEx :=
  tr_posEx some (fun b => b.elim) _ φ h

-- REUSE whole-goal probe: Cascade.Language.Completions.Claim.possYes_iff_top
set_option maxHeartbeats 80000 in
#time example (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true) {φ : Claim}
    (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔
      sat (compInterp P P.top) Assign.empty (Claim.translate φ) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Language.Completions.Claim.possYes_iff_top
/-- **Possible yes at the top, by extremal decision.** Over the completions of a presentation that
has one, a positive existential claim holds somewhere iff its translation holds in the top: every
completion maps into the top (`toTopHom`) and positive existential formulas are carried along
homomorphisms (`Hom.sentence_of_posEx`). -/
theorem Claim.possYes_iff_top (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true) {φ : Claim}
    (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔
      sat (compInterp P P.top) Assign.empty (Claim.translate φ) := by
  have htop := P.top_completes h1 h2
  constructor
  · rintro ⟨G, hG, h⟩
    exact (toTopHom hG).sentence_of_posEx (Claim.translate_posEx hφ)
      ((Claim.translate_correct hG φ Assign.empty).2 h)
  · intro h; exact ⟨_, htop, (Claim.translate_correct htop φ Assign.empty).1 h⟩

/-- **Conservativity of the translation on route questions**: the route question read as a leaf
claim and the route sentence of `Cascade.Language.Routes` are satisfied in exactly the same
completions. -/
theorem Claim.translate_route_iff {P : Pres} {G : Comp} (hG : P.Completes G) (S T : List ℕ) (ℓ : ℕ)
    (ρ : Assign ℕ) :
    sat (compInterp P G) ρ (Claim.translate (.reach (.names S) (.names T) ℓ)) ↔
      sat (compInterp P G) Assign.empty (routeFml S T ℓ) := by
  rw [Claim.translate_correct hG, ← ans_iff_sat hG, Claim.holds, holds_reach_names]

end Cascade.Language.Completions
