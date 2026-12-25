import CascadeMemory.Organization.Supplier.Readings
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Pairing

/-!
# Readings of one unknown organization in several states

In a state some of the edges of an organization are in effect (`inMode`), and what reaches a whole is read along those.
The states are given with a preorder, `i ≤ j` meaning that the edges in effect in `i` are in effect in `j`; in the
greatest state `⊤` all edges are, so a reading there is one of the organization as equipped.  A state may add a greatest
one that nobody reads (`WithTop`).

* **Realization** (`exists_org_modes`).  Lawful suppliers that share constituents, members and components, with a reach
  that grows with the state, are at finitely many states, keys and bearers one well-formed organization in nested modes.
  The edges in effect both in `i` and in `j` are in effect in any `m` above every listed state that is below both.
  A mode satisfies the reflexive disjointness clause exactly when the organization does (`inMode_disjointStar`), and the
  organization can be taken to satisfy it when no bearer is in two components of a whole.
* **When readings fit** (`nonempty_fitting_iff`).  Some organization in nested modes fits a list of readings, each made
  in a state, exactly when the list has none of these conflicts (`ConflictInModes`).
  - A key read true in `i` and one it entails read false of the same bearer in `j`, where the first key entails being a
    constituent, or `i ≤ j` (`EntailsAt`).  Every key does so but reaching in one step or more.
  - Two bearers, or three readings of one bearer, that conflict in `Readings.Conflict`, whatever the states.

  Readings made in one state conflict as readings of one organization do (`conflictInModes_const_iff`).  For readings
  of reach alone what remains is: reached in `i` within `ℓ` steps, not reached in `j` within `ℓ' ≥ ℓ`, with `ℓ = 0` or
  `i ≤ j`.  That is the condition for any reading that grows with the state and the steps, and says nothing special to
  organizations; the other conflicts do.
* **What a plan must ask** (`exists_asks`).  If findings leave open whether a key holds of a bearer in a state, every
  adaptive plan that answers it for all organizations fitting them asks, on some of them, that very question or one
  equivalent to it.  For reaching in one step or more that is the same key, at the same bearer, in a state equivalent in
  the order (`entailsAt_reaches_iff`): no reading in other states takes its place.  The plan matters only through the
  finitely many questions it can put: for any finite list there are two organizations that fit the findings, answer all
  questions of the list alike but the equivalent ones, and differ on the question (`exists_twins`).
* **Limits of edges** (`amount_modes_iff`).  Let the states be amounts in `ℕ`, more being lower.  Modes nested in this
  order, with all edges in effect at `0`, are those in which an edge is in effect up to a limit in `ℕ∞` of its own.

**Stress** here is a definition and nothing more: a state is a demand, the order is fixed in advance, and more demand
leaves fewer edges in effect.  So a state is a function of the demand.  Where the same demand can find different edges in
effect, as after a breaker has tripped, the readings must be given with the state itself.  Each reading is about one
bearer; what two bearers can use at once is not read (`State.Present.OrganizationModes.Examples.SharedLoad`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.Modes
open Cascade Cascade.Reference Cascade.FinHigraph Realization Readings
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-- The organization with the edges `E` in effect. -/
def inMode (O : Org) (E : List (Fin O.n × Fin O.n)) : Org := ⟨O.n, ⟨O.H.sub, O.H.comp, E⟩, O.μ⟩

/-- The supplier `A` with reach `r`. -/
def withReach (A : Atoms) (r : ℕ → ℕ → ℕ → Prop) : Atoms := ⟨A.constituent, A.member, A.inComponent, r⟩

/-! ## What a mode leaves as it is -/

theorem means_of_means {n : ℕ} {sub : Fin n → List (Fin n)} {comp : Fin n → Fin n → ℕ} {E E' : List (Fin n × Fin n)}
    {μ : Fin n → List ℕ} {x : Fin n} {v : Value ℕ} (h : OrdMeans ⟨sub, comp, E⟩ μ x v) :
    OrdMeans ⟨sub, comp, E'⟩ μ x v := by
  induction h using OrdMeans.rec (motive_2 := fun x cs vs _ => OrdMeansTup ⟨sub, comp, E'⟩ μ x cs vs) with
  | atom h1 h2 => exact .atom h1 h2
  | union h1 h2 h3 _ ih => exact .union h1 h2 h3 ih
  | prod h1 _ ih => exact .prod h1 ih
  | nil => exact .nil
  | cons h1 _ _ ih1 ih2 => exact .cons h1 ih1 ih2

theorem inMode_atoms (O : Org) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).atoms = withReach O.atoms (inMode O E).atoms.reaches := by
  have hm : (inMode O E).atoms.member = O.atoms.member := by
    funext X b
    exact propext ⟨fun ⟨h, m⟩ => ⟨h, means_of_means m⟩, fun ⟨h, m⟩ => ⟨h, means_of_means m⟩⟩
  show (⟨_, (inMode O E).atoms.member, _, _⟩ : Atoms) = _
  rw [hm]; rfl

theorem inMode_acyclic {O : Org} (w : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).H.acyclicCheck = true :=
  (inMode O E).H.check_of_acyclic fun x hx => O.H.acyclic_of_check (O.acyclic_of_wellFormed w) x hx

theorem mem_desc_inMode {O : Org} (w : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) (x a : Fin O.n) :
    a ∈ (inMode O E).H.desc x ↔ a ∈ O.H.desc x :=
  ((inMode O E).H.mem_desc_iff (inMode_acyclic w E) x a).trans
    (O.H.mem_desc_iff (O.acyclic_of_wellFormed w) x a).symm

theorem inMode_wellFormed {O : Org} (w : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).wellFormed = true := by
  have hc := inMode_acyclic w E
  have hd := mem_desc_inMode w E
  simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq] at w ⊢
  exact ⟨⟨hc, fun x y hy z hz hne a ha ha' => w.1.2 x y hy z hz hne a ((hd y a).1 ha) ((hd z a).1 ha')⟩, w.2⟩

theorem inMode_disjointStar {O : Org} (w : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).H.disjointStar = true ↔ O.H.disjointStar = true := by
  have hd (x a : Fin O.n) : a ∈ x :: (inMode O E).H.desc x ↔ a ∈ x :: O.H.desc x :=
    List.mem_cons.trans ((or_congr_right (mem_desc_inMode w E x a)).trans List.mem_cons.symm)
  simp only [disjointStar, decide_eq_true_eq]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => forall_congr' fun z =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun a =>
      imp_congr (hd y a) (not_congr (hd z a))

theorem reaches_of_subset {O : Org} {E E' : List (Fin O.n × Fin O.n)} (hE : E ⊆ E') {b X ℓ : ℕ}
    (h : (inMode O E).atoms.reaches b X ℓ) : (inMode O E').atoms.reaches b X ℓ := by
  have hw : ∀ {k x y}, (inMode O E).H.Walk k x y → (inMode O E').H.Walk k x y := by
    intro k x y h
    induction h with
    | nil x => exact .nil x
    | snoc _ he ih => exact .snoc ih (hE he)
  obtain ⟨hX, y, a, h1, h2, h3, k, hk, h⟩ := h
  exact ⟨hX, y, a, h1, h2, h3, k, hk, hw h⟩

theorem inMode_atoms_congr {O : Org} {E E' : List (Fin O.n × Fin O.n)} (h : ∀ e, e ∈ E ↔ e ∈ E') :
    (inMode O E).atoms = (inMode O E').atoms := by
  rw [inMode_atoms O E, inMode_atoms O E']
  congr 1
  funext b X ℓ
  exact propext ⟨reaches_of_subset fun e => (h e).1, reaches_of_subset fun e => (h e).2⟩

theorem holds_inMode {O : Org} (w : O.wellFormed = true) {E E' : List (Fin O.n × Fin O.n)} {k : Key} {b : ℕ}
    (h : Entails k (.constituent k.whole) ∨ E ⊆ E') (hk : (inMode O E).atoms.holds k b) :
    (inMode O E').atoms.holds k b := by
  cases k with
  | reaches X ℓ =>
    rcases h with ⟨-, rfl⟩ | h
    · have hc : (inMode O E).atoms.constituent X b :=
        ((organizational_atoms (inMode_wellFormed w E)).reaches_zero X b).1 hk
      exact ((organizational_atoms (inMode_wellFormed w E')).reaches_zero X b).2 hc
    · exact reaches_of_subset h hk
  | _ => rw [inMode_atoms] at hk ⊢; exact hk

/-! ## Laying the edges anew -/

section Chains
variable {J : Type} (code : ℕ → J → ℕ → ℕ) (M L : ℕ)

/-- A step down the chain of the whole `X` and an index in `P`, or from its last blob to `X`. -/
def Step (P : J → Prop) (u v : ℕ) : Prop :=
  ∃ X j m, X < M ∧ m < L ∧ P j ∧ u = code X j m ∧ ((m = 0 ∧ v = X) ∨ ∃ m', m = m' + 1 ∧ v = code X j m')

open Classical in
noncomputable def edges (O : Org) (P : J → Prop) : List (Fin O.n × Fin O.n) :=
  (Finset.univ.filter fun e : Fin O.n × Fin O.n => Step code M L P e.1 e.2).toList

variable {code M L}

theorem mem_edges {O : Org} {P : J → Prop} {e : Fin O.n × Fin O.n} :
    e ∈ edges code M L O P ↔ Step code M L P e.1 e.2 := by
  classical simp [edges]

variable (hge : ∀ X j m, M ≤ code X j m)
  (inj : ∀ {X j m X' j' m'}, code X j m = code X' j' m' → X = X' ∧ j = j' ∧ m = m')
include hge inj

theorem walk_chain {O : Org} {P : J → Prop} {k a z} (hw : (inMode O (edges code M L O P)).H.Walk k a z) :
    (z.val < M → (k = 0 ∧ a = z) ∨ ∃ j m, P j ∧ m < L ∧ k = m + 1 ∧ a.val = code z.val j m) ∧
      ∀ X j m, z.val = code X j m → (k = 0 ∧ a = z) ∨ (a.val = code X j (m + k) ∧ m + k < L) := by
  induction hw with
  | nil => exact ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ => .inl ⟨rfl, rfl⟩⟩
  | @snoc ℓ a y z _ he ih =>
    obtain ⟨X, j, m, hX, hm, hP, hy, hz⟩ := mem_edges.1 he
    simp only at hy hz
    have ha : a.val = code X j (m + ℓ) ∧ m + ℓ < L := by
      rcases ih.2 X j m hy with ⟨rfl, rfl⟩ | h
      · exact ⟨hy, hm⟩
      · exact h
    rcases hz with ⟨rfl, hz⟩ | ⟨m', rfl, hz⟩
    · refine ⟨fun _ => .inr ⟨j, ℓ, hP, by omega, rfl, ?_⟩, fun X' j' m' h => ?_⟩
      · rw [hz, ha.1, Nat.zero_add]
      · have := hge X' j' m'; omega
    · refine ⟨fun h => ?_, fun X' j' m'' h => .inr ?_⟩
      · have := hge X j m'; omega
      · obtain ⟨rfl, rfl, rfl⟩ := inj (hz.symm.trans h)
        rw [show m' + (ℓ + 1) = m' + 1 + ℓ by omega]; exact ha

omit hge inj in
theorem chain_walk {O : Org} {P : J → Prop} {X : ℕ} {j : J} (hX : X < M) (hP : P j)
    (hn : ∀ m < L, code X j m < O.n) : ∀ (k m : ℕ) (a z : Fin O.n), m + k < L → a.val = code X j (m + k) →
      z.val = code X j m → (inMode O (edges code M L O P)).H.Walk k a z := by
  intro k
  induction k with
  | zero => intro m a z _ ha hz; obtain rfl : a = z := Fin.ext (ha.trans hz.symm); exact .nil a
  | succ k ih =>
    intro m a z hL ha hz
    refine .snoc (ih (m + 1) a ⟨_, hn (m + 1) (by omega)⟩ (by omega) (by rw [ha]; congr 1; omega) rfl) ?_
    exact mem_edges.2 ⟨X, j, m + 1, hX, by omega, hP, rfl, .inr ⟨m, rfl, hz⟩⟩

theorem reaches_iff {O : Org} {P : J → Prop} {X : ℕ} (hX : X < M) (hXn : X < O.n)
    (hn : ∀ j, ∀ m < L, code X j m < O.n) (b ℓ : ℕ) :
    (inMode O (edges code M L O P)).atoms.reaches b X ℓ ↔ O.atoms.constituent X b ∨
      ∃ j m, P j ∧ m < L ∧ m + 1 ≤ ℓ ∧ O.atoms.constituent (code X j m) b := by
  constructor
  · rintro ⟨_, y, a, h1, h2, h3, k, hk, hw⟩
    rcases (walk_chain hge inj hw).1 hX with ⟨-, rfl⟩ | ⟨j, m, hP, hm, rfl, ha⟩
    · exact .inl ⟨hXn, y, h3, h1, h2⟩
    · obtain ⟨a, ha'⟩ := a
      obtain rfl : a = _ := ha
      exact .inr ⟨j, m, hP, hm, hk, ha', y, h3, h1, h2⟩
  · rintro (⟨_, y, h3, h1, h2⟩ | ⟨j, m, hP, hm, hk, h, y, h3, h1, h2⟩)
    · exact ⟨hXn, y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩
    · refine ⟨hXn, y, _, h1, h2, h3, m + 1, hk, .snoc (y := ⟨code X j 0, hn j 0 (by omega)⟩)
        (chain_walk hX hP (hn j) m 0 _ _ (by omega) (by rw [Nat.zero_add]) rfl) ?_⟩
      exact mem_edges.2 ⟨X, j, 0, hX, by omega, hP, rfl, .inl ⟨rfl, rfl⟩⟩

end Chains

/-! ## Realization -/

variable {I : Type} [Preorder I]

theorem exists_org_modes [OrderTop I] {A : Atoms} {r : I → ℕ → ℕ → ℕ → Prop}
    (hr : ∀ i, Organizational (withReach A (r i))) (hmono : ∀ i j, i ≤ j → ∀ b X ℓ, r i b X ℓ → r j b X ℓ)
    (states : List I) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧
      (ComponentsDisjoint A → O.H.disjointStar = true) ∧ E ⊤ = O.H.edge ∧ (∀ i j, i ≤ j → E i ⊆ E j) ∧
      (∀ i j m, (∀ k ∈ states, k ≤ i → k ≤ j → k ≤ m) → ∀ e, e ∈ E i → e ∈ E j → e ∈ E m) ∧
      ∀ i ∈ states, ∀ k ∈ keys, ∀ b ∈ bearers,
        ((inMode O (E i)).atoms.holds k b ↔ (withReach A (r i)).holds k b) := by
  classical
  let J := {i // i ∈ states}
  have : Finite J := (List.finite_toSet states).to_subtype
  have : Fintype J := Fintype.ofFinite J
  let len : Key → ℕ := fun k => match k with | .reaches _ ℓ => ℓ | _ => 0
  let M := (keys.map Key.whole).sum + 1
  let L := (keys.map len).sum
  have hM : ∀ k ∈ keys, k.whole < M := fun k hk =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) hk))
  have hL : ∀ k ∈ keys, len k ≤ L := fun k hk =>
    List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := len) hk)
  let code : ℕ → J → ℕ → ℕ := fun X j m => M + Nat.pair X (Nat.pair (Fintype.equivFin J j) m)
  have hge : ∀ X j m, M ≤ code X j m := fun _ _ _ => Nat.le_add_right _ _
  have inj : ∀ {X j m X' j' m'}, code X j m = code X' j' m' → X = X' ∧ j = j' ∧ m = m' := fun h => by
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.add_left_cancel h)
    obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.1 h2
    exact ⟨h1, (Fintype.equivFin J).injective (Fin.ext h2), h3⟩
  let T := M + (Finset.univ : Finset (Fin M × J × Fin L)).sup (fun x => code x.1 x.2.1 x.2.2) + 1
  have hT : ∀ {X j m}, X < M → m < L → code X j m < T := fun {X j m} hX hm => by
    have := Finset.le_sup (f := fun x : Fin M × J × Fin L => code x.1 x.2.1 x.2.2)
      (Finset.mem_univ (⟨X, hX⟩, j, ⟨m, hm⟩))
    simp only at this
    omega
  -- the wholes as they are, and a whole for each blob of a chain
  let S : ℕ → ℕ → Prop := fun Y b => (Y < M ∧ A.constituent Y b) ∨ ∃ X j m, Y = code X j m ∧ r j.1 b X (m + 1)
  have hB : Organizational ⟨S, fun Y b => Y < M ∧ A.member Y b, fun Y c b => Y < M ∧ A.inComponent Y c b,
      fun b Y _ => S Y b⟩ := by
    refine ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun X b h => .inl ⟨h.1, (hr ⊤).constituent_of_member X b h.2⟩, ?_,
      fun X b _ _ _ h₁ h₂ h₃ => (hr ⊤).overlap X b _ _ _ h₁.2 h₂.2 h₃.2⟩
    rintro X ⟨c, b₀, hX, h⟩ b
    have hc := (hr ⊤).components X ⟨c, b₀, h⟩ b
    refine ⟨fun h' => hc.1 h'.2, ?_, fun ⟨c', _, h'⟩ => .inl ⟨hX, hc.2.2 ⟨c', h'⟩⟩⟩
    rintro (⟨-, h'⟩ | ⟨X', j, m, e, -⟩)
    · exact (hc.2.1 h').elim fun c' h' => ⟨c', hX, h'⟩
    · have := hge X' j m; omega
  obtain ⟨O, w, hN, hs, ag⟩ := exists_org_agree hB (keys ++ (List.range T).map .constituent) bearers (N + T)
  have agc : ∀ {Y b}, Y < T → b ∈ bearers → (O.atoms.constituent Y b ↔ S Y b) := fun hY hb =>
    ag (.constituent _) (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hY, rfl⟩)) _ hb
  have port : ∀ {X b}, X < M → b ∈ bearers → (O.atoms.constituent X b ↔ A.constituent X b) := fun {X b} hX hb => by
    refine (agc (by omega) hb).trans ⟨?_, fun h => .inl ⟨hX, h⟩⟩
    rintro (h | ⟨X', j, m, e, -⟩)
    · exact h.2
    · have := hge X' j m; omega
  have node : ∀ {X j m b}, X < M → m < L → b ∈ bearers →
      (O.atoms.constituent (code X j m) b ↔ r j.1 b X (m + 1)) := fun {X j m b} hX hm hb => by
    refine (agc (hT hX hm) hb).trans ⟨?_, fun h => .inr ⟨X, j, m, rfl, h⟩⟩
    rintro (h | ⟨X', j', m', e, h⟩)
    · have := hge X j m; omega
    · obtain ⟨rfl, rfl, rfl⟩ := inj e; exact h
  let E : I → List (Fin O.n × Fin O.n) := fun i => edges code M L O fun j => j.1 ≤ i
  refine ⟨inMode O (E ⊤), E, inMode_wellFormed w _, ?_, fun hd =>
    (inMode_disjointStar w _).2 (hs fun X b _ _ h₁ h₂ => hd X b _ _ h₁.2 h₂.2), rfl,
    fun i j hij e he => ?_, fun i j m h e he he' => ?_, fun i hi k hk b hb => ?_⟩
  · show N ≤ O.n; omega
  · obtain ⟨X, j', m, h1, h2, h3, h4⟩ := mem_edges.1 he
    exact mem_edges.2 ⟨X, j', m, h1, h2, h3.trans hij, h4⟩
  · obtain ⟨X, j₁, m₁, h1, h2, h3, h4, h5⟩ := mem_edges.1 he
    obtain ⟨X', j₂, m₂, -, -, h3', h4', -⟩ := mem_edges.1 he'
    obtain ⟨-, rfl, -⟩ := inj (h4.symm.trans h4')
    exact mem_edges.2 ⟨X, j₁, m₁, h1, h2, h j₁.1 j₁.2 h3 h3', h4, h5⟩
  show (inMode O (E i)).atoms.holds k b ↔ _
  have hX := hM k hk
  cases k with
  | constituent X => exact port hX hb
  | member X =>
    rw [inMode_atoms]
    exact (ag _ (List.mem_append_left _ hk) b hb).trans ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩
  | inComponent X c => exact (ag _ (List.mem_append_left _ hk) b hb).trans ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩
  | reaches X ℓ =>
    have hℓ : ℓ ≤ L := hL _ hk
    have hX : X < M := hX
    refine (reaches_iff hge inj hX (by omega) (fun j m hm => lt_of_lt_of_le (hT hX hm) (by omega)) b ℓ).trans ?_
    rw [port hX hb]
    constructor
    · rintro (h | ⟨j, m, hj, hm, hmℓ, h⟩)
      · exact reaches_mono (hr i) (Nat.zero_le ℓ) (((hr i).reaches_zero X b).2 h)
      · exact reaches_mono (hr i) hmℓ (hmono _ _ hj _ _ _ ((node hX hm hb).1 h))
    · intro h
      rcases ℓ with _ | m
      · exact .inl (((hr i).reaches_zero X b).1 h)
      · exact .inr ⟨⟨i, hi⟩, m, le_rfl, hℓ, le_rfl, (node hX hℓ hb).2 h⟩

/-! ## When readings fit -/

/-- What holds of a bearer with the first key in `i` holds of it with the second in `j`. -/
def EntailsAt (i : I) (k : Key) (j : I) (k' : Key) : Prop :=
  Entails k k' ∧ (Entails k (.constituent k.whole) ∨ i ≤ j)

/-- The conflicts of readings made in states. -/
def ConflictInModes (r : List (I × (Key × ℕ) × Bool)) : Prop :=
  (∃ e ∈ r, ∃ e' ∈ r, (e.2.2 = true ∧ e'.2.2 = false) ∧ e.2.1.2 = e'.2.1.2 ∧
    EntailsAt e.1 e.2.1.1 e'.1 e'.2.1.1) ∨
  Conflict ((r.map Prod.snd).filter Prod.snd)

/-- An organization and the edges in effect in each state. -/
abbrev OrgIn (I : Type) := Σ O : Org, I → List (Fin O.n × Fin O.n)

/-- The well-formed organizations with at least `N` blobs, in nested modes, that give every listed reading. -/
def fitting [OrderTop I] (r : List (I × (Key × ℕ) × Bool)) (N : ℕ) : Set (OrgIn I) :=
  {θ | θ.1.wellFormed = true ∧ N ≤ θ.1.n ∧ θ.2 ⊤ = θ.1.H.edge ∧ (∀ i j, i ≤ j → θ.2 i ⊆ θ.2 j) ∧
    ∀ e ∈ r, ((inMode θ.1 (θ.2 e.1)).atoms.holds e.2.1.1 e.2.1.2 ↔ e.2.2 = true)}

theorem EntailsAt.trans {i j m : I} {k k' k'' : Key} (h : EntailsAt i k j k') (h' : EntailsAt j k' m k'') :
    EntailsAt i k m k'' := by
  refine ⟨h.1.trans h'.1, h.2.elim .inl fun hij => h'.2.imp (fun hc => ?_) hij.trans⟩
  rw [h.1.whole]
  exact h.1.trans hc

theorem entailsAt_reaches_iff {i j : I} {X ℓ : ℕ} {k : Key} (hℓ : ℓ ≠ 0) :
    EntailsAt i (.reaches X ℓ) j k ∧ EntailsAt j k i (.reaches X ℓ) ↔ k = .reaches X ℓ ∧ i ≤ j ∧ j ≤ i := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    cases k with
    | reaches Y m =>
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨-, h3⟩ := h3
      obtain rfl : ℓ = m := le_antisymm h1 h3
      exact ⟨rfl, h2.resolve_left fun h => hℓ h.2, h4.resolve_left fun h => hℓ h.2⟩
    | constituent Y => exact absurd h1.2 hℓ
    | _ => exact h1.elim
  · rintro ⟨rfl, h, h'⟩
    exact ⟨⟨Entails.refl _, .inr h⟩, Entails.refl _, .inr h'⟩

theorem conflictInModes_const_iff (i : I) (r : List ((Key × ℕ) × Bool)) :
    ConflictInModes (r.map (Prod.mk i)) ↔ Conflict r := by
  have e : (r.map (Prod.mk i)).map Prod.snd = r := by simp
  unfold ConflictInModes
  rw [e]
  constructor
  · rintro (⟨_, he, _, he', ht, hb, hE, -⟩ | ⟨e, he, e', he', ht, -⟩ | h)
    · obtain ⟨e, h1, rfl⟩ := List.mem_map.1 he
      obtain ⟨e', h2, rfl⟩ := List.mem_map.1 he'
      exact .inl ⟨e, h1, e', h2, ht, hb, hE⟩
    · have := (List.mem_filter.1 he').2
      rw [ht.2] at this; cases this
    · rcases h with ⟨e, he, e', he', h⟩ | ⟨e, he, e', he', e'', he'', h⟩
      · exact .inr (.inl ⟨e, List.mem_of_mem_filter he, e', List.mem_of_mem_filter he', h⟩)
      · exact .inr (.inr ⟨e, List.mem_of_mem_filter he, e', List.mem_of_mem_filter he', e'',
          List.mem_of_mem_filter he'', h⟩)
  · rintro (⟨e, he, e', he', ht, hb, hE⟩ | ⟨e, he, e', he', ht, h⟩ | ⟨e, he, e', he', e'', he'', ht, h⟩)
    · exact .inl ⟨_, List.mem_map_of_mem he, _, List.mem_map_of_mem he', ht, hb, hE, .inr le_rfl⟩
    · exact .inr (.inr (.inl ⟨e, List.mem_filter.2 ⟨he, ht.1⟩, e', List.mem_filter.2 ⟨he', ht.2⟩, ht, h⟩))
    · exact .inr (.inr (.inr ⟨e, List.mem_filter.2 ⟨he, ht.1⟩, e', List.mem_filter.2 ⟨he', ht.2.1⟩, e'',
        List.mem_filter.2 ⟨he'', ht.2.2⟩, ht, h⟩))

theorem nonempty_fitting_iff [OrderTop I] (r : List (I × (Key × ℕ) × Bool)) (N : ℕ) :
    (fitting r N).Nonempty ↔ ¬ ConflictInModes r := by
  constructor
  · rintro ⟨⟨O, E⟩, w, -, -, hm, hf⟩ (⟨e, he, e', he', ⟨ht, hf'⟩, hb, hE, h⟩ | h)
    · have h1 := holds_inMode w (h.imp_right (hm _ _)) ((hf e he).2 ht)
      have h2 := (hf e' he').1 (hb ▸ holds_of_entails (organizational_atoms (inMode_wellFormed w _)) hE h1)
      rw [hf'] at h2; cases h2
    · refine not_conflict_of_fits (organizational_atoms (inMode_wellFormed w (E ⊤))) (fun x hx => ?_) h
      obtain ⟨hx, ht⟩ := List.mem_filter.1 hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact iff_of_true (holds_inMode w (.inr (hm _ _ le_top)) ((hf e he).2 ht)) ht
  intro h
  -- the readings that do not depend on the state, and what was not reached
  let s := (r.map Prod.snd).filter fun x => !x.2 || decide (Entails x.1.1 (.constituent x.1.1.whole))
  have mem_s : ∀ {x}, x ∈ s ↔ (∃ i, (i, x) ∈ r) ∧ (x.2 = false ∨ Entails x.1.1 (.constituent x.1.1.whole)) := by
    intro x; simp [s]
  have hs : ¬ Conflict s := by
    have yes : ∀ {x}, x ∈ s → x.2 = true → x ∈ (r.map Prod.snd).filter Prod.snd := fun hx ht =>
      List.mem_filter.2 ⟨List.mem_of_mem_filter hx, ht⟩
    rintro (⟨e, he, e', he', ⟨ht, hf⟩, hb, hE⟩ | ⟨e, he, e', he', ht, h'⟩ | ⟨e, he, e', he', e'', he'', ht, h'⟩)
    · obtain ⟨⟨i, hi⟩, h1⟩ := mem_s.1 he
      obtain ⟨⟨j, hj⟩, -⟩ := mem_s.1 he'
      exact h (.inl ⟨_, hi, _, hj, ⟨ht, hf⟩, hb, hE, .inl (h1.resolve_left (by simp [ht]))⟩)
    · exact h (.inr (.inr (.inl ⟨e, yes he ht.1, e', yes he' ht.2, ht, h'⟩)))
    · exact h (.inr (.inr (.inr ⟨e, yes he ht.1, e', yes he' ht.2.1, e'', yes he'' ht.2.2, ht, h'⟩)))
  obtain ⟨O₀, w₀, -, f₀⟩ := (exists_fits_iff_not_conflict s 0).2 hs
  have law := organizational_atoms w₀
  let ρ : I → ℕ → ℕ → ℕ → Prop := fun i b X m =>
    O₀.atoms.constituent X b ∨ ∃ j ℓ, (j, (.reaches X ℓ, b), true) ∈ r ∧ j ≤ i ∧ ℓ ≤ m
  have hρ : ∀ i, Organizational (withReach O₀.atoms (ρ i)) := fun i => by
    refine ⟨fun X b => ⟨?_, .inl⟩, fun X b ℓ => Or.imp_right fun ⟨j, ℓ', h, hj, hℓ⟩ => ⟨j, ℓ', h, hj, by omega⟩,
      law.constituent_of_member, law.components, law.overlap⟩
    rintro (h | ⟨j, ℓ, h, -, hℓ⟩)
    · exact h
    · obtain rfl : ℓ = 0 := by omega
      exact (law.reaches_zero X b).1 ((f₀ _ (mem_s.2 ⟨⟨j, h⟩, .inr ⟨rfl, rfl⟩⟩)).2 rfl)
  obtain ⟨O, E, w, hN, -, htop, hm, -, ag⟩ := exists_org_modes hρ
    (fun i i' hi b X ℓ => Or.imp_right fun ⟨j, ℓ', h, hj, hℓ⟩ => ⟨j, ℓ', h, hj.trans hi, hℓ⟩)
    (r.map (·.1)) (r.map (·.2.1.1)) (r.map (·.2.1.2)) N
  refine ⟨⟨O, E⟩, w, hN, htop, hm, ?_⟩
  rintro ⟨i, ⟨k, b⟩, v⟩ he
  refine (ag i (List.mem_map.2 ⟨_, he, rfl⟩) k (List.mem_map.2 ⟨_, he, rfl⟩) b (List.mem_map.2 ⟨_, he, rfl⟩)).trans ?_
  cases k with
  | constituent X => exact f₀ _ (mem_s.2 ⟨⟨i, he⟩, .inr rfl⟩)
  | member X => exact f₀ _ (mem_s.2 ⟨⟨i, he⟩, .inr rfl⟩)
  | inComponent X c => exact f₀ _ (mem_s.2 ⟨⟨i, he⟩, .inr rfl⟩)
  | reaches X ℓ =>
    cases v with
    | true => exact iff_of_true (.inr ⟨i, ℓ, he, le_rfl, le_rfl⟩) rfl
    | false =>
      refine iff_of_false ?_ Bool.false_ne_true
      rintro (hc | ⟨j, ℓ', h', hj, hℓ⟩)
      · exact Bool.false_ne_true ((f₀ _ (mem_s.2 ⟨⟨i, he⟩, .inl rfl⟩)).1
          (reaches_mono law (Nat.zero_le ℓ) ((law.reaches_zero X b).2 hc)))
      · exact h (.inl ⟨_, h', _, he, ⟨rfl, rfl⟩, rfl, ⟨rfl, hℓ⟩, .inr hj⟩)

/-- Readings of reach alone. -/
example (r : List (I × (Key × ℕ) × Bool)) (hr : ∀ e ∈ r, ∃ X ℓ, e.2.1.1 = .reaches X ℓ) :
    ConflictInModes r ↔ ∃ i j b X ℓ ℓ', (i, (.reaches X ℓ, b), true) ∈ r ∧ (j, (.reaches X ℓ', b), false) ∈ r ∧
      ℓ ≤ ℓ' ∧ (ℓ = 0 ∨ i ≤ j) := by
  have hr' : ∀ x ∈ (r.map Prod.snd).filter Prod.snd, ∃ X ℓ, x.1.1 = .reaches X ℓ := fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx); exact hr e he
  constructor
  · rintro (⟨⟨i, ⟨k, b⟩, v⟩, he, ⟨j, ⟨k', b'⟩, v'⟩, he', ⟨rfl, rfl⟩, hb, hE, h⟩ | ⟨e, he, e', he', ht, -⟩ |
      ⟨e, he, e', -, -, h⟩ | ⟨e, he, e', -, e'', -, -, -, h⟩)
    · obtain ⟨X, ℓ, rfl⟩ : ∃ X ℓ, k = .reaches X ℓ := hr _ he
      obtain ⟨X', ℓ', rfl⟩ : ∃ X ℓ, k' = .reaches X ℓ := hr _ he'
      obtain rfl : b = b' := hb
      obtain ⟨rfl, hℓ⟩ := hE
      exact ⟨i, j, b, X, ℓ, ℓ', he, he', hℓ, h.imp_left fun h => h.2⟩
    · have := (List.mem_filter.1 he').2
      rw [ht.2] at this; cases this
    · obtain ⟨X, ℓ, hk⟩ := hr' e he
      rw [hk] at h; exact h.elim
    · obtain ⟨X, ℓ, hk⟩ := hr' e he
      rw [hk] at h; exact h.elim
  · rintro ⟨i, j, b, X, ℓ, ℓ', h1, h2, hℓ, h⟩
    exact .inl ⟨_, h1, _, h2, ⟨rfl, rfl⟩, rfl, ⟨rfl, hℓ⟩, h.imp_left fun h => ⟨rfl, h⟩⟩

/-! ## What a plan must ask -/

/-- The answer to a question: a state, a key and a bearer. -/
def answer (θ : OrgIn I) (d : I × Key × ℕ) : Bool := (inMode θ.1 (θ.2 d.1)).decider.test d.2.1 d.2.2

theorem answer_eq [OrderTop I] {r : List (I × (Key × ℕ) × Bool)} {N : ℕ} {θ : OrgIn I} (hθ : θ ∈ fitting r N)
    {d : I × Key × ℕ} {v : Bool} (h : (d.1, d.2, v) ∈ r) : answer θ d = v :=
  Bool.eq_iff_iff.2 ((Org.decider_decides _ (Org.acyclic_of_wellFormed _ (inMode_wellFormed hθ.1 _)) _ _).trans
    (hθ.2.2.2.2 _ h))

theorem exists_twins [OrderTop I] {r : List (I × (Key × ℕ) × Bool)} {i : I} {k : Key} {b : ℕ}
    (h : ∀ v, ¬ ConflictInModes ((i, (k, b), v) :: r)) (N : ℕ) (S : List (I × Key × ℕ)) :
    ∃ θ ∈ fitting r N, ∃ θ' ∈ fitting r N, answer θ (i, k, b) = true ∧ answer θ' (i, k, b) = false ∧
      ∀ d ∈ S, ¬ (d.2.2 = b ∧ EntailsAt i k d.1 d.2.1 ∧ EntailsAt d.1 d.2.1 i k) → answer θ d = answer θ' d := by
  classical
  -- the answers to the list: what the findings and the question entail, and nothing else
  let V : I × Key × ℕ → Prop := fun d =>
    ∃ j₀ k₀, (j₀, (k₀, d.2.2), true) ∈ (i, (k, b), true) :: r ∧ EntailsAt j₀ k₀ d.1 d.2.1
  let S' := (S.filter fun d => ¬ (d.2.2 = b ∧ EntailsAt i k d.1 d.2.1 ∧ EntailsAt d.1 d.2.1 i k)).map fun d =>
    (d.1, d.2, decide (V d))
  have memS : ∀ {j k' b' v}, (j, (k', b'), v) ∈ S' →
      ¬ (b' = b ∧ EntailsAt i k j k' ∧ EntailsAt j k' i k) ∧ decide (V (j, k', b')) = v := by
    intro j k' b' v he
    obtain ⟨⟨_, _, _⟩, hd, e⟩ := List.mem_map.1 he
    cases e
    exact ⟨of_decide_eq_true (List.mem_filter.1 hd).2, rfl⟩
  have trues : ∀ {l : List (I × (Key × ℕ) × Bool)} {x : Key × ℕ},
      (x, true) ∈ (l.map Prod.snd).filter Prod.snd ↔ ∃ j, (j, x, true) ∈ l := by simp
  have key : ∀ v, ¬ ConflictInModes ((i, (k, b), v) :: (r ++ S')) := by
    intro v
    have yes : ∀ {j k' b'}, (j, (k', b'), true) ∈ (i, (k, b), v) :: (r ++ S') → V (j, k', b') := by
      intro j k' b' he
      rcases List.mem_cons.1 he with e | he
      · cases e; exact ⟨i, k, List.mem_cons_self, Entails.refl k, .inr le_rfl⟩
      rcases List.mem_append.1 he with he | he
      · exact ⟨j, k', List.mem_cons_of_mem _ he, Entails.refl _, .inr le_rfl⟩
      · exact of_decide_eq_true (memS he).2
    rintro (⟨⟨j₁, ⟨k₁, b₁⟩, v₁⟩, he, ⟨j₂, ⟨k₂, b₂⟩, v₂⟩, he', ⟨rfl, rfl⟩, hb, hE⟩ | hc)
    · obtain rfl : b₁ = b₂ := hb
      obtain ⟨j₀, k₀, hk₀, e₀⟩ := yes he
      rcases List.mem_cons.1 he' with e' | he'
      · -- the question itself, answered no
        cases e'
        rcases List.mem_cons.1 he with e | he
        · cases e
        have old : ∀ {j₀ k₀}, (j₀, (k₀, b), true) ∈ r → ¬ EntailsAt j₀ k₀ i k := fun hk e =>
          h false (.inl ⟨_, List.mem_cons_of_mem _ hk, _, List.mem_cons_self, ⟨rfl, rfl⟩, rfl, e⟩)
        rcases List.mem_append.1 he with he | he
        · exact old he hE
        rcases List.mem_cons.1 hk₀ with e | hk₀
        · cases e; exact (memS he).1 ⟨rfl, e₀, hE⟩
        · exact old hk₀ (e₀.trans hE)
      rcases List.mem_append.1 he' with he' | he'
      · exact h true (.inl ⟨_, hk₀, _, List.mem_cons_of_mem _ he', ⟨rfl, rfl⟩, rfl, e₀.trans hE⟩)
      · exact of_decide_eq_false (memS he').2 ⟨j₀, k₀, hk₀, e₀.trans hE⟩
    · refine h true (.inr ?_)
      rcases hc with ⟨_, -, e', he', ht, -⟩ | ⟨⟨⟨k₁, b₁⟩, v₁⟩, he, ⟨⟨k₂, b₂⟩, v₂⟩, he', ⟨rfl, rfl⟩, hX⟩ |
        ⟨⟨⟨k₁, b₁⟩, v₁⟩, he, ⟨⟨k₂, b₂⟩, v₂⟩, he', ⟨⟨k₃, b₃⟩, v₃⟩, he'', ⟨rfl, rfl, rfl⟩, ⟨hb, hb'⟩, hC⟩
      · have := (List.mem_filter.1 he').2
        rw [ht.2] at this; cases this
      · obtain ⟨_, k₀, hk₀, e₀⟩ := yes (trues.1 he).choose_spec
        obtain ⟨_, k₀', hk₀', e₀'⟩ := yes (trues.1 he').choose_spec
        obtain rfl := hX.eq_of_entails e₀.1
        obtain rfl := hX.symm.eq_of_entails e₀'.1
        exact .inr (.inl ⟨_, trues.2 ⟨_, hk₀⟩, _, trues.2 ⟨_, hk₀'⟩, ⟨rfl, rfl⟩, hX⟩)
      · obtain rfl : b₁ = b₂ := hb
        obtain rfl : b₁ = b₃ := hb'
        obtain ⟨_, k₀, hk₀, e₀⟩ := yes (trues.1 he).choose_spec
        obtain ⟨_, k₀', hk₀', e₀'⟩ := yes (trues.1 he').choose_spec
        obtain ⟨_, k₀'', hk₀'', e₀''⟩ := yes (trues.1 he'').choose_spec
        obtain rfl := hC.eq_of_entails e₀.1
        obtain rfl := hC.swap.eq_of_entails e₀'.1
        obtain rfl := hC.rotate.eq_of_entails e₀''.1
        exact .inr (.inr ⟨_, trues.2 ⟨_, hk₀⟩, _, trues.2 ⟨_, hk₀'⟩, _, trues.2 ⟨_, hk₀''⟩, ⟨rfl, rfl, rfl⟩,
          ⟨rfl, rfl⟩, hC⟩)
  have ex : ∀ v, ∃ θ ∈ fitting r N, answer θ (i, k, b) = v ∧ ∀ d ∈ S,
      ¬ (d.2.2 = b ∧ EntailsAt i k d.1 d.2.1 ∧ EntailsAt d.1 d.2.1 i k) → answer θ d = decide (V d) := by
    intro v
    obtain ⟨θ, hθ⟩ := (nonempty_fitting_iff _ N).2 (key v)
    refine ⟨θ, ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, fun e he =>
      hθ.2.2.2.2 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))⟩, answer_eq hθ List.mem_cons_self,
      fun d hd hn => answer_eq hθ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))⟩
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, decide_eq_true hn⟩, rfl⟩
  obtain ⟨θ, hθ, h1, hs⟩ := ex true
  obtain ⟨θ', hθ', h0, hs'⟩ := ex false
  exact ⟨θ, hθ, θ', hθ', h1, h0, fun d hd hn => (hs d hd hn).trans (hs' d hd hn).symm⟩

theorem exists_asks [OrderTop I] {r : List (I × (Key × ℕ) × Bool)} {i : I} {k : Key} {b : ℕ}
    (h : ∀ v, ¬ ConflictInModes ((i, (k, b), v) :: r)) (N : ℕ) {T : Tree (I × Key × ℕ) Bool Bool}
    (hT : T.Answers answer (fitting r N) fun θ => answer θ (i, k, b)) :
    ∃ θ ∈ fitting r N, ∃ j k', (EntailsAt i k j k' ∧ EntailsAt j k' i k) ∧ (j, k', b) ∈ T.path answer θ := by
  obtain ⟨S, hS⟩ := exists_list_path (answer (I := I)) T
  obtain ⟨θ, hθ, θ', hθ', h1, h0, hs⟩ := exists_twins h N S
  refine ⟨θ, hθ, ?_⟩
  by_contra hno
  push Not at hno
  have hrun := (T.run_eq_of_agree answer (θ := θ) (θ' := θ') fun d hd => by
    refine (hs d (hS θ d hd) ?_).symm
    obtain ⟨j, k', b'⟩ := d
    rintro ⟨rfl, h2, h3⟩
    exact hno j k' ⟨h2, h3⟩ hd).1
  exact Bool.false_ne_true (h0.symm.trans (((hT θ' hθ').symm.trans (hrun.trans (hT θ hθ))).trans h1))

/-! ## Limits of edges -/

open OrderDual (toDual ofDual) in
theorem amount_modes_iff {O : Org} (E : ℕᵒᵈ → List (Fin O.n × Fin O.n)) :
    ((∀ e, e ∈ E ⊤ ↔ e ∈ O.H.edge) ∧ ∀ i j, i ≤ j → E i ⊆ E j) ↔
      ∃ c : Fin O.n × Fin O.n → ℕ∞, ∀ (q : ℕ) (e), e ∈ E (toDual q) ↔ e ∈ O.H.edge ∧ (q : ℕ∞) ≤ c e := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun e => ⨆ q : {q : ℕ // e ∈ E (toDual q)}, (q.1 : ℕ∞), fun q e =>
      ⟨fun hq => ⟨(h0 e).1 (h _ _ le_top hq), le_iSup_of_le ⟨q, hq⟩ le_rfl⟩, fun ⟨he, hq⟩ => ?_⟩⟩
    by_contra hn
    rcases q with _ | q
    · exact hn ((h0 e).2 he)
    · have : (⨆ q : {q : ℕ // e ∈ E (toDual q)}, (q.1 : ℕ∞)) ≤ q := iSup_le fun ⟨q', h'⟩ => by
        have : q' ≤ q := by
          by_contra hlt
          exact hn (h _ _ (OrderDual.toDual_le_toDual.2 (show q + 1 ≤ q' by omega)) h')
        exact_mod_cast this
      have := hq.trans this
      norm_cast at this
      omega
  · rintro ⟨c, hc⟩
    refine ⟨fun e => (hc 0 e).trans (by simp), fun i j hij e he => (hc (ofDual j) e).2 ?_⟩
    have := (hc (ofDual i) e).1 he
    exact ⟨this.1, le_trans (by exact_mod_cast hij) this.2⟩

end Cascade.Organization.Supplier.Modes
