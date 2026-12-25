import CascadeMemory.Organization.Supplier.ModesNotFromAtoms
import CascadeMemory.State.Present.OrganizationModes

/-!
# What two bearers can reach at once

Two bearers reach a whole at once if they do so on disjoint sets of edges (`CarriesBoth`). Readings of one bearer at a
time do not settle this (`Examples.SharedLoad.same_readings_different_joint`), but the joint readings of pairs obey a
law about three.

* **Exchange** (`carriesBoth_exchange`). If `b` and `d` can reach the whole at once, then any `c` that reaches it can
  do so at once with `d` or at once with `b`. So among the bearers that reach a whole, not reaching it at once is
  transitive. The law is one about walks in any relation (`exists_disjoint_exchange`): follow the walk of `c` until it
  meets one of the two others and go on along that one.
* **No further law** (`exists_org_carriesBoth_iff`). On finitely many bearers, a relation is that of reaching some
  whole of some well-formed organization at once, all of them reaching it, exactly when it is symmetric and obeys the
  exchange.
* **A conflict of three** (`Examples.minimal_conflict`). Three joint readings of three bearers that reach a whole can
  be such that some organization gives any two of them and none gives all three.
-/

set_option autoImplicit false

namespace Cascade.State.Present.JointReach

open Relation (ReflTransGen)
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open Cascade.Organization.Supplier.Realization (constituentOf_iff organizational_atoms reaches_mono)
open Cascade.Organization.Supplier.ModesNotFromAtoms (flat)
open OrganizationModes OrganizationModes.Examples.SharedLoad

/-! ## Walks in a relation -/

theorem exists_disjoint_exchange {V : Type*} {E F G : V → V → Prop} {b c d x : V} (hF : F ≤ E) (hG : G ≤ E)
    (hd : ∀ u v, F u v → ¬ G u v) (hb : ReflTransGen F b x) (hdx : ReflTransGen G d x) (hc : ReflTransGen E c x) :
    ∃ H ≤ E, ReflTransGen H c x ∧ ((∃ G' ≤ G, (∀ u v, H u v → ¬ G' u v) ∧ ReflTransGen G' d x) ∨
      ∃ F' ≤ F, (∀ u v, H u v → ¬ F' u v) ∧ ReflTransGen F' b x) := by
  -- the links of `P` from which `P` goes on to `x`
  let T (P : V → V → Prop) (u v : V) : Prop := P u v ∧ ReflTransGen P v x
  have trim {P : V → V → Prop} {a : V} (h : ReflTransGen P a x) : ReflTransGen (T P) a x := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h h' ih => exact .head ⟨h, h'⟩ ih
  have key : ReflTransGen (fun u v => E u v ∧ ¬ T G u v) c x ∨ ReflTransGen (fun u v => E u v ∧ ¬ T F u v) c x := by
    induction hc using ReflTransGen.head_induction_on with
    | refl => exact .inl .refl
    | @head u v h _ ih =>
      by_cases h1 : T G u v
      · exact .inr (ReflTransGen.mono (r := G) (fun _ _ g => ⟨hG _ _ g, fun f => hd _ _ f.1 g⟩) _ _ (.head h1.1 h1.2))
      by_cases h2 : T F u v
      · exact .inl (ReflTransGen.mono (r := F) (fun _ _ f => ⟨hF _ _ f, fun g => hd _ _ f g.1⟩) _ _ (.head h2.1 h2.2))
      · exact ih.imp (.head ⟨h, h1⟩) (.head ⟨h, h2⟩)
  rcases key with h | h
  · exact ⟨_, fun _ _ h => h.1, h, .inl ⟨T G, fun _ _ h => h.1, fun _ _ h => h.2, trim hdx⟩⟩
  · exact ⟨_, fun _ _ h => h.1, h, .inr ⟨T F, fun _ _ h => h.1, fun _ _ h => h.2, trim hb⟩⟩

/-! ## Two bearers of an organization -/

private theorem reaches_iff {O : Org} {E : List (Fin O.n × Fin O.n)} {b X : ℕ} (hX : X < O.n) :
    (∃ ℓ, (inMode O E).atoms.reaches b X ℓ) ↔
      ∃ a, ConstituentOf O.H O.μ a b ∧ ReflTransGen (fun u v => (u, v) ∈ E) a ⟨X, hX⟩ := by
  have e : effective (N := Fin O.n) ⟨⟨fun u v => (u, v) ∈ E⟩, fun _ _ => true⟩ = fun u v => (u, v) ∈ E := by
    funext u v; exact propext ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  rw [exists_reaches_iff (O := O) (E := E) (p := ⟨⟨fun u v => (u, v) ∈ E⟩, fun _ _ => true⟩)
    fun u v => iff_of_eq (congrFun (congrFun e u) v)]
  exact ⟨fun ⟨_, a, h, h'⟩ => ⟨a, h, e ▸ h'⟩, fun ⟨a, h, h'⟩ => ⟨hX, a, h, e.symm ▸ h'⟩⟩

theorem exists_carriesBoth_iff {O : Org} (w : O.wellFormed = true) {E : List (Fin O.n × Fin O.n)} {b b' X : ℕ}
    (hX : X < O.n) : (∃ ℓ, CarriesBoth O E b b' X ℓ) ↔
      ∃ a a', ConstituentOf O.H O.μ a b ∧ ConstituentOf O.H O.μ a' b' ∧ ∃ F G : Fin O.n → Fin O.n → Prop,
        (∀ u v, F u v → (u, v) ∈ E) ∧ (∀ u v, G u v → (u, v) ∈ E) ∧ (∀ u v, F u v → ¬ G u v) ∧
          ReflTransGen F a ⟨X, hX⟩ ∧ ReflTransGen G a' ⟨X, hX⟩ := by
  classical
  constructor
  · rintro ⟨ℓ, E₁, E₂, h1, h2, hd, r1, r2⟩
    obtain ⟨a, ha, r1⟩ := (reaches_iff hX).1 ⟨ℓ, r1⟩
    obtain ⟨a', ha', r2⟩ := (reaches_iff hX).1 ⟨ℓ, r2⟩
    exact ⟨a, a', ha, ha', _, _, fun _ _ h => h1 h, fun _ _ h => h2 h, fun _ _ h => hd _ h, r1, r2⟩
  · rintro ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩
    have mem (P : Fin O.n → Fin O.n → Prop) (hP : ∀ u v, P u v → (u, v) ∈ E) (u v) :
        (u, v) ∈ E.filter (fun e => P e.1 e.2) ↔ P u v := by simpa using hP u v
    obtain ⟨ℓ, r1⟩ := (reaches_iff (E := E.filter fun e => F e.1 e.2) hX).2
      ⟨a, ha, by simpa only [mem F hF] using r1⟩
    obtain ⟨ℓ', r2⟩ := (reaches_iff (E := E.filter fun e => G e.1 e.2) hX).2
      ⟨a', ha', by simpa only [mem G hG] using r2⟩
    exact ⟨max ℓ ℓ', E.filter fun e => F e.1 e.2, E.filter fun e => G e.1 e.2,
      fun _ h => (List.mem_filter.1 h).1, fun _ h => (List.mem_filter.1 h).1,
      fun ⟨u, v⟩ h h' => hd u v ((mem F hF u v).1 h) ((mem G hG u v).1 h'),
      reaches_mono (organizational_atoms (inMode_wellFormed w _)) (le_max_left _ _) r1,
      reaches_mono (organizational_atoms (inMode_wellFormed w _)) (le_max_right _ _) r2⟩

theorem carriesBoth_symm {O : Org} {E : List (Fin O.n × Fin O.n)} {b b' X ℓ : ℕ} (h : CarriesBoth O E b b' X ℓ) :
    CarriesBoth O E b' b X ℓ :=
  let ⟨E₁, E₂, h1, h2, hd, r1, r2⟩ := h
  ⟨E₂, E₁, h2, h1, fun e h h' => hd e h' h, r2, r1⟩

theorem carriesBoth_exchange {O : Org} (w : O.wellFormed = true) {E : List (Fin O.n × Fin O.n)} {b c d X : ℕ}
    (h : ∃ ℓ, CarriesBoth O E b d X ℓ) (hc : ∃ ℓ, (inMode O E).atoms.reaches c X ℓ) :
    (∃ ℓ, CarriesBoth O E c d X ℓ) ∨ ∃ ℓ, CarriesBoth O E c b X ℓ := by
  have hX : X < O.n := hc.elim fun _ h => h.1
  obtain ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩ := (exists_carriesBoth_iff w hX).1 h
  obtain ⟨m, hm, r⟩ := (reaches_iff hX).1 hc
  obtain ⟨H, hH, h1, ⟨G', h2, h3, h4⟩ | ⟨F', h2, h3, h4⟩⟩ := exists_disjoint_exchange hF hG hd r1 r2 r
  · exact .inl ((exists_carriesBoth_iff w hX).2
      ⟨m, a', hm, ha', H, G', hH, fun u v h => hG u v (h2 u v h), h3, h1, h4⟩)
  · exact .inr ((exists_carriesBoth_iff w hX).2
      ⟨m, a, hm, ha, H, F', hH, fun u v h => hF u v (h2 u v h), h3, h1, h4⟩)

/-! ## No further law -/

private theorem flat_wellFormed {n : ℕ} {μ : Fin n → List ℕ} {E : List (Fin n × Fin n)}
    (h : ∀ x y, x ≠ y → ∀ b ∈ μ x, b ∉ μ y) : (flat n μ E).wellFormed = true := by
  have hc : (flat n μ E).H.acyclicCheck = true := (flat n μ E).H.check_of_acyclic
    ((flat n μ E).H.acyclic_of_rank (r := fun _ => 0) fun _ _ h => absurd h List.not_mem_nil)
  simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq]
  refine ⟨⟨hc, fun _ _ h => absurd h List.not_mem_nil⟩, ?_⟩
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [Bool.or_eq_true]
    exact .inr (List.all_eq_true.2 fun b hb => decide_eq_true (h x y hxy b hb))

private theorem flat_constituent {n : ℕ} {μ : Fin n → List ℕ} {E : List (Fin n × Fin n)} {a : Fin n} {b : ℕ} :
    ConstituentOf (flat n μ E).H (flat n μ E).μ a b ↔ b ∈ μ a :=
  (constituentOf_iff _ _ _ _).trans
    ⟨fun h => h.elim And.right fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun h => .inl ⟨rfl, h⟩⟩

private theorem to_zero {n : ℕ} {F : Fin (n + 1) → Fin (n + 1) → Prop} (hF : ∀ u v, F u v → u ≠ 0 ∧ v = 0)
    {a : Fin (n + 1)} : ReflTransGen F a 0 ↔ a = 0 ∨ F a 0 := by
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with rfl | ⟨v, hv, -⟩
    · exact .inl rfl
    · obtain rfl := (hF _ _ hv).2; exact .inr hv
  · rintro (rfl | h)
    exacts [.refl, .single h]

theorem exists_org_carriesBoth {B : Finset ℕ} {J : ℕ → ℕ → Prop} (sym : ∀ b ∈ B, ∀ c ∈ B, J b c → J c b)
    (law : ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, J b d → J c d ∨ J c b) :
    ∃ O : Org, O.wellFormed = true ∧ ∀ b ∈ B, (∃ ℓ, O.atoms.reaches b 0 ℓ) ∧
      ∀ c ∈ B, ((∃ ℓ, CarriesBoth O O.H.edge b c 0 ℓ) ↔ J b c) := by
  classical
  -- a bearer carried with itself lies in the whole, the others in a blob for each class of bearers not carried together
  let rep : ℕ → ℕ := fun b => if h : ∃ c, c ∈ B ∧ ¬ J b c then Nat.find h else 0
  have rep_mem : ∀ {b}, b ∈ B → ¬ J b b → rep b ∈ B ∧ ¬ J b (rep b) := fun {b} hb h => by
    have e : ∃ c, c ∈ B ∧ ¬ J b c := ⟨b, hb, h⟩
    simp only [rep, dite_eq_left e]; exact Nat.find_spec e
  have same : ∀ {b c}, b ∈ B → c ∈ B → ¬ J b b → ¬ J c c → (rep b = rep c ↔ ¬ J b c) := fun {b c} hb hc h h' => by
    constructor
    · intro e hj
      have h1 := (rep_mem hb h).2
      have h2 := rep_mem hc h'
      rw [e] at h1
      exact (law b hb _ h2.1 c hc hj).elim (fun k => h2.2 (sym _ h2.1 _ hc k)) fun k => h1 (sym _ h2.1 _ hb k)
    · intro hj
      have : ∀ c', (c' ∈ B ∧ ¬ J b c') ↔ (c' ∈ B ∧ ¬ J c c') := fun c' => and_congr_right fun hc' =>
        not_congr ⟨fun k => (law b hb c hc c' hc' k).resolve_right fun k => hj (sym _ hc _ hb k),
          fun k => (law c hc b hb c' hc' k).resolve_right hj⟩
      simp only [rep, this]
  let n := B.sup id + 1
  let μ : Fin (n + 1) → List ℕ := fun x => if x = 0 then B.toList.filter fun b => J b b
    else B.toList.filter fun b => ¬ J b b ∧ rep b + 1 = x.val
  let E : List (Fin (n + 1) × Fin (n + 1)) := (List.finRange n).map fun i => (i.succ, 0)
  have memE : ∀ u v, (u, v) ∈ E ↔ u ≠ 0 ∧ v = 0 := fun u v => by
    simp only [E, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨h1 ▸ Fin.succ_ne_zero i, h2.symm⟩, fun ⟨h1, h2⟩ =>
      ⟨u.pred h1, Fin.succ_pred u h1, h2.symm⟩⟩
  have memμ : ∀ {x b}, b ∈ μ x ↔ b ∈ B ∧ ((x = 0 ∧ J b b) ∨ (x ≠ 0 ∧ ¬ J b b ∧ rep b + 1 = x.val)) := fun {x b} => by
    by_cases hx : x = 0 <;> simp [μ, hx]
  have uniq : ∀ x y, x ≠ y → ∀ b ∈ μ x, b ∉ μ y := fun x y hne b h h' => by
    rcases (memμ.1 h).2 with ⟨rfl, k⟩ | ⟨h1, k, e⟩ <;> rcases (memμ.1 h').2 with ⟨rfl, k'⟩ | ⟨h1', k', e'⟩
    exacts [hne rfl, k' k, k k', hne (Fin.ext (e.symm.trans e'))]
  have place : ∀ {b}, b ∈ B → ∃ x, b ∈ μ x := fun {b} hb => by
    by_cases h : J b b
    · exact ⟨0, memμ.2 ⟨hb, .inl ⟨rfl, h⟩⟩⟩
    · have := Finset.le_sup (f := id) (rep_mem hb h).1
      refine ⟨⟨rep b + 1, by simp only [n, id] at this ⊢; omega⟩, memμ.2 ⟨hb, .inr ⟨?_, h, rfl⟩⟩⟩
      exact fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)
  have w : (flat (n + 1) μ E).wellFormed = true := flat_wellFormed uniq
  refine ⟨flat (n + 1) μ E, w, fun b hb => ⟨?_, fun c hc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := place hb
    refine (reaches_iff (O := flat (n + 1) μ E) (E := E) (Nat.succ_pos n)).2 ⟨x, flat_constituent.2 hx, ?_⟩
    refine (to_zero (F := fun u v => (u, v) ∈ E) fun u v => (memE u v).1).2 ?_
    exact or_iff_not_imp_left.2 fun h => (memE x 0).2 ⟨h, rfl⟩
  · refine (exists_carriesBoth_iff w (Nat.succ_pos n)).trans ⟨?_, fun hj => ?_⟩
    · rintro ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩
      have ha := (memμ.1 (flat_constituent.1 ha)).2
      have ha' := (memμ.1 (flat_constituent.1 ha')).2
      have r1 := (to_zero fun u v h => (memE u v).1 (hF u v h)).1 r1
      have r2 := (to_zero fun u v h => (memE u v).1 (hG u v h)).1 r2
      rcases ha with ⟨-, k⟩ | ⟨h1, k, e⟩
      · exact (law b hb c hc b hb k).elim (sym _ hc _ hb) (sym _ hc _ hb)
      rcases ha' with ⟨-, k'⟩ | ⟨h1', k', e'⟩
      · exact (law c hc b hb c hc k').elim id id
      by_contra hn
      obtain rfl : a = a' := Fin.ext (by rw [← e, ← e', (same hb hc k k').2 hn])
      exact hd _ _ (r1.resolve_left h1) (r2.resolve_left h1')
    · obtain ⟨x, hx⟩ := place hb
      obtain ⟨y, hy⟩ := place hc
      refine ⟨x, y, flat_constituent.2 hx, flat_constituent.2 hy, fun u v => (u, v) ∈ E ∧ u = x,
        fun u v => (u, v) ∈ E ∧ u = y, fun _ _ h => h.1, fun _ _ h => h.1, ?_, ?_, ?_⟩
      · rintro u v ⟨h, rfl⟩ ⟨-, rfl⟩
        have hu := ((memE _ _).1 h).1
        obtain ⟨-, k, e⟩ := (memμ.1 hx).2.resolve_left fun h => hu h.1
        obtain ⟨-, k', e'⟩ := (memμ.1 hy).2.resolve_left fun h => hu h.1
        exact (same hb hc k k').1 (by omega) hj
      · exact (to_zero (F := fun u v => (u, v) ∈ E ∧ u = x) fun u v h => (memE u v).1 h.1).2
          (or_iff_not_imp_left.2 fun h => ⟨(memE x 0).2 ⟨h, rfl⟩, rfl⟩)
      · exact (to_zero (F := fun u v => (u, v) ∈ E ∧ u = y) fun u v h => (memE u v).1 h.1).2
          (or_iff_not_imp_left.2 fun h => ⟨(memE y 0).2 ⟨h, rfl⟩, rfl⟩)

theorem exists_org_carriesBoth_iff {B : Finset ℕ} {J : ℕ → ℕ → Prop} :
    (∃ (O : Org) (X : ℕ), O.wellFormed = true ∧ ∀ b ∈ B, (∃ ℓ, O.atoms.reaches b X ℓ) ∧
      ∀ c ∈ B, ((∃ ℓ, CarriesBoth O O.H.edge b c X ℓ) ↔ J b c)) ↔
      (∀ b ∈ B, ∀ c ∈ B, J b c → J c b) ∧ ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, J b d → J c d ∨ J c b := by
  refine ⟨fun ⟨O, X, w, h⟩ => ⟨fun b hb c hc hj => ?_, fun b hb c hc d hd hj => ?_⟩, fun ⟨sym, law⟩ =>
    (exists_org_carriesBoth sym law).imp fun _ h => ⟨0, h⟩⟩
  · exact ((h c hc).2 b hb).1 ((((h b hb).2 c hc).2 hj).imp fun _ => carriesBoth_symm)
  · exact (carriesBoth_exchange w (((h b hb).2 d hd).2 hj) (h c hc).1).imp ((h c hc).2 d hd).1 ((h c hc).2 b hb).1

namespace Examples

theorem minimal_conflict :
    let r : List ((ℕ × ℕ) × Bool) := [((0, 1), true), ((0, 2), false), ((1, 2), false)]
    let Fits (O : Org) (s : List ((ℕ × ℕ) × Bool)) : Prop := O.wellFormed = true ∧
      (∀ b ∈ [0, 1, 2], ∃ ℓ, O.atoms.reaches b 0 ℓ) ∧
        ∀ e ∈ s, ((∃ ℓ, CarriesBoth O O.H.edge e.1.1 e.1.2 0 ℓ) ↔ e.2 = true)
    (∀ e ∈ r, ∃ O, Fits O (r.erase e)) ∧ ¬ ∃ O, Fits O r := by
  intro r Fits
  have ex (cl : ℕ → ℕ) (s : List ((ℕ × ℕ) × Bool)) (hs : ∀ e ∈ s, e ∈ r ∧ (cl e.1.1 ≠ cl e.1.2 ↔ e.2 = true)) :
      ∃ O, Fits O s := by
    obtain ⟨O, w, h⟩ := exists_org_carriesBoth (B := {0, 1, 2}) (J := fun b c => cl b ≠ cl c)
      (fun _ _ _ _ => Ne.symm) (fun b _ c _ d _ h => by by_contra! hn; exact h (hn.2.symm.trans hn.1))
    refine ⟨O, w, fun b hb => (h b (by simpa using hb)).1, fun e he => ?_⟩
    have hr : ∀ e ∈ r, e.1.1 ∈ ({0, 1, 2} : Finset ℕ) ∧ e.1.2 ∈ ({0, 1, 2} : Finset ℕ) := by decide
    exact ((h _ (hr e (hs e he).1).1).2 _ (hr e (hs e he).1).2).trans (hs e he).2
  refine ⟨?_, fun ⟨O, w, hO, h⟩ => ?_⟩
  · simp only [r, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ex (fun _ => 0) _ (by decide), ex (fun b => if b = 0 then 0 else 1) _ (by decide),
      ex (fun b => if b = 1 then 1 else 0) _ (by decide)⟩
  · simp only [r, List.forall_mem_cons, iff_true, Bool.false_eq_true, iff_false] at h
    exact (carriesBoth_exchange w h.1 (hO 2 (by simp))).elim (fun k => h.2.2.1 (k.imp fun _ => carriesBoth_symm))
      fun k => h.2.1 (k.imp fun _ => carriesBoth_symm)

end Examples

end Cascade.State.Present.JointReach
