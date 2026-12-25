import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import CascadeMemory.Form.Pres.CommonCut
import CascadeMemory.Form.Pres.HolderLeaves
import CascadeMemory.Form.Pres.SymmetricConnections

/-!
# Holders promised to be connected inside

A presentation can declare a holder a point, through which every route in and every route out compose
(`ans_trans_of_point`), or open, and then for every completion another answers each route question alike and gives the
holder two leaves with no path between them (`exists_unconnected`).  The promise that all leaves of a holder reach one
another is a condition on completions (`Connected`).

Assume sound containment, resolution, and that connections between leaves of a promised holder are licensed.  Then the
bottom, with the leaves of each promised holder joined in a directed cycle, is an admitted completion
(`botCycles_admitted`) and has just those paths, of any length, that every admitted completion has
(`forall_reach_iff`).  With nothing promised this is the bottom itself.  For questions with a bound on the length no
admitted completion need do this (`no_least_for_bounds`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P : Pres} {G : Comp} {C : List ℕ}

/-- For each `h` in `C`, every leaf of `h` in `G`, its declared parts' leaves included, has a path to every other. -/
def Connected (P : Pres) (G : Comp) (C : List ℕ) : Prop :=
  ∀ h ∈ C, ∀ a ∈ G.leaves, ∀ b ∈ G.leaves, P.den G h a → P.den G h b → ∃ k, Walk G.E k a b

theorem ans_addLeaves (hG : P.Completes G) {L : List ℕ} {o : Option ℕ} (hL : ∀ a ∈ L, a ∉ G.leaves)
    (S T : List ℕ) (ℓ : ℕ) : P.Ans (addLeaves G L o) S T ℓ ↔ P.Ans G S T ℓ := by
  have key : ∀ x, ∀ a ∈ G.leaves, (P.den (addLeaves G L o) x a ↔ P.den G x a) := fun x a ha => by
    have : a ∉ L := fun h => hL a h ha
    simp [den, addLeaves, this]
  exact RouteP.congr_on hG.edges (fun a ha => by simp only [key _ a ha]) fun a ha => by simp only [key _ a ha]

theorem exists_unconnected (hG : P.Completes G) {h : ℕ} (hh : P.isHolder h = true) (hp : P.isPoint h = false) :
    ∃ H, P.Completes H ∧ (∀ S T ℓ, P.Ans H S T ℓ ↔ P.Ans G S T ℓ) ∧ ¬ Connected P H [h] := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ G.leaves, a < n := ⟨_, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  have hL : ∀ a ∈ [n, n + 1], a ∉ G.leaves := fun a ha h => by have := hn a h; simp at ha; omega
  have hd : ∀ a ∈ [n, n + 1], P.den (addLeaves G [n, n + 1] (some h)) h a := fun a ha =>
    ⟨h, if_pos ha, P.self_mem_ups h⟩
  refine ⟨addLeaves G [n, n + 1] (some h),
    addLeaves_completes hG hL fun w e => by cases e; exact ⟨hh, by simp [hp]⟩, ans_addLeaves hG hL, fun hc => ?_⟩
  obtain ⟨k, w⟩ := hc h (by simp) n (by simp [addLeaves]) (n + 1) (by simp [addLeaves]) (hd n (by simp))
    (hd (n + 1) (by simp))
  generalize hm : n + 1 = m at w
  cases w with
  | nil => omega
  | cons he _ => exact hL n (by simp) (hG.edges _ he).1

/-- The connections of the directed cycle through the entries of `l`. -/
def cycle (l : List ℕ) : List Edge :=
  (List.range l.length).map fun i => (l.getD i 0, l.getD ((i + 1) % l.length) 0)

theorem cycle_mem {l : List ℕ} {e : Edge} (he : e ∈ cycle l) : e.1 ∈ l ∧ e.2 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi := List.mem_range.1 hi
  have := Nat.mod_lt (i + 1) (by omega : 0 < l.length)
  simp [hi, this]

theorem cycle_walk {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) : ∃ k, Walk (cycle l) k a b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have key : ∀ m, ∃ k, Walk (cycle l) k l[i] (l.getD ((i + m) % l.length) 0) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa [Nat.mod_eq_of_lt hi, hi] using Walk.nil _⟩
    | succ m ih =>
      obtain ⟨k, w⟩ := ih
      refine ⟨_, w.snoc (List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt (i + m) (by omega)), ?_⟩)⟩
      simp [Nat.add_assoc]
  obtain ⟨k, w⟩ := key (l.length - i + j)
  rw [show i + (l.length - i + j) = j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at w
  exact ⟨k, by simpa [hj] using w⟩

/-- The bottom with the leaves of each `h` in `C`, attachment and core leaves alike, on a directed cycle. -/
def botCycles (P : Pres) (C : List ℕ) : Comp :=
  addEdges P.bot (C.flatMap fun h => cycle (P.botLeaves.filter (P.denB P.bot h)))

theorem mem_cycles {e : Edge} (he : e ∈ C.flatMap fun h => cycle (P.botLeaves.filter (P.denB P.bot h))) :
    ∃ h ∈ C, (e.1 ∈ P.botLeaves ∧ P.den P.bot h e.1) ∧ e.2 ∈ P.botLeaves ∧ P.den P.bot h e.2 := by
  obtain ⟨h, hh, he⟩ := List.mem_flatMap.1 he
  exact ⟨h, hh, by simpa [P.denB_iff] using cycle_mem he⟩

theorem botCycles_admitted (hr : P.resolved = true)
    (hl : ∀ h ∈ C, ∀ o ∈ P.holders, ∀ o' ∈ P.holders, h ∈ P.ups o → h ∈ P.ups o' → P.lic (some o) (some o') = true) :
    P.Completes (botCycles P C) ∧ Connected P (botCycles P C) C := by
  have hb := P.bot_completes hr
  refine ⟨addEdges_completes hb fun e he => ?_, fun h hh a ha b hb' hda hdb => ?_⟩
  · obtain ⟨h, hh, ⟨h1, o, ho, hx⟩, h2, o', ho', hx'⟩ := mem_cycles he
    refine ⟨h1, h2, ?_⟩
    rw [ho, ho']
    exact hl h hh o (P.mem_holders.2 (hb.own _ h1 o ho).1) o' (P.mem_holders.2 (hb.own _ h2 o' ho').1) hx hx'
  · obtain ⟨k, w⟩ := cycle_walk (l := P.botLeaves.filter (P.denB P.bot h))
      (List.mem_filter.2 ⟨ha, P.denB_iff.2 hda⟩) (List.mem_filter.2 ⟨hb', P.denB_iff.2 hdb⟩)
    exact ⟨k, w.mono fun e he => List.mem_append_right _ (List.mem_flatMap.2 ⟨h, hh, he⟩)⟩

theorem forall_reach_iff (hs : P.struct = true) (hr : P.resolved = true)
    (hl : ∀ h ∈ C, ∀ o ∈ P.holders, ∀ o' ∈ P.holders, h ∈ P.ups o → h ∈ P.ups o' → P.lic (some o) (some o') = true)
    (S T : List ℕ) :
    (∀ G, P.Completes G → Connected P G C → Reach P G S T) ↔ Reach P (botCycles P C) S T := by
  refine ⟨fun h => h _ (botCycles_admitted hr hl).1 (botCycles_admitted hr hl).2, ?_⟩
  rintro ⟨a, ha, c, hc, ⟨x, hx, hxa⟩, ⟨y, hy, hyc⟩, k, w⟩ G hG hC
  obtain ⟨f, -, hE, hd⟩ := P.bot_hom hs hG
  refine ⟨f a, (hd a ha).1, f c, (hd c hc).1, ⟨x, hx, (hd a ha).2 x hxa⟩, ⟨y, hy, (hd c hc).2 y hyc⟩, ?_⟩
  clear hxa hyc ha hc
  induction w with
  | nil => exact ⟨0, .nil _⟩
  | cons he _ ih =>
    obtain ⟨k, w⟩ := ih
    obtain he | he := List.mem_append.1 he
    · exact ⟨_, .cons (hE _ he) w⟩
    · obtain ⟨h, hh, ⟨h1, h1'⟩, h2, h2'⟩ := mem_cycles he
      obtain ⟨j, w'⟩ := hC h hh _ (hd _ h1).1 _ (hd _ h2).1 ((hd _ h1).2 h h1') ((hd _ h2).2 h h2')
      exact ⟨_, w'.append w⟩

theorem no_least_for_bounds :
    let P : Pres := ⟨[1, 2, 3], [], [2], [], [], [(1, 2), (2, 3)], [], []⟩
    (∀ G, P.Completes G → Connected P G [2] → ∃ ℓ, P.Ans G [1] [3] ℓ) ∧
      ∀ ℓ, ∃ G, P.Completes G ∧ Connected P G [2] ∧ ¬ P.Ans G [1] [3] ℓ := by
  intro P
  refine ⟨fun G hG hC => ?_, fun n => ?_⟩
  · obtain ⟨⟨a, x⟩, he, ha, hx⟩ := hG.kn (1, 2) (by simp [P])
    obtain ⟨⟨y, c⟩, he', hy, hc⟩ := hG.kn (2, 3) (by simp [P])
    obtain ⟨k, w⟩ := hC 2 (by simp) x (hG.edges _ he).2 y (hG.edges _ he').1 hx hy
    exact ⟨_, a, c, _, ⟨1, by simp, ha⟩, ⟨3, by simp, hc⟩, by omega, le_rfl, (Walk.cons he w).snoc he'⟩
  · let E : List Edge := (1, 4) :: (4 + n, 3) :: (4 + n, 4) :: (List.range n).map fun i => (4 + i, 4 + i + 1)
    let G : Comp := ⟨1 :: 3 :: (List.range (n + 1)).map (4 + ·),
      fun a => some (if a = 1 then 1 else if a = 3 then 3 else 2), E⟩
    have ups : ∀ o, P.ups o = [o] := fun o => by simp [Pres.ups, P, upsF, parentOf]
    have den : ∀ x a, P.den G x a ↔ x = if a = 1 then 1 else if a = 3 then 3 else 2 := fun x a => by
      simp [Pres.den, G, ups]
    have big : ∀ i, 4 + i ≠ 1 ∧ 4 + i ≠ 3 := fun i => by omega
    have leaf : ∀ a, a ∈ G.leaves ↔ a = 1 ∨ a = 3 ∨ ∃ i ≤ n, 4 + i = a := by simp [G, Nat.lt_succ_iff]
    have edge : ∀ e, e ∈ G.E ↔ e = (1, 4) ∨ e = (4 + n, 3) ∨ e = (4 + n, 4) ∨ ∃ i < n, (4 + i, 4 + i + 1) = e := by
      simp [G, E]
    have up : ∀ i j, i + j ≤ n → Walk E j (4 + i) (4 + (i + j)) := by
      intro i j
      induction j with
      | zero => exact fun _ => .nil _
      | succ j ih => exact fun h => (ih (by omega)).snoc ((edge _).2 (.inr (.inr (.inr ⟨i + j, by omega, rfl⟩))))
    refine ⟨G, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      simp only [leaf]
      obtain rfl | rfl | rfl | ⟨i, hi, rfl⟩ := (edge e).1 he
      · exact ⟨.inl rfl, .inr (.inr ⟨0, by omega, rfl⟩)⟩
      · exact ⟨.inr (.inr ⟨n, le_rfl, rfl⟩), .inr (.inl rfl)⟩
      · exact ⟨.inr (.inr ⟨n, le_rfl, rfl⟩), .inr (.inr ⟨0, by omega, rfl⟩)⟩
      · exact ⟨.inr (.inr ⟨i, hi.le, rfl⟩), .inr (.inr ⟨i + 1, hi, rfl⟩)⟩
    · rintro a - o ho
      obtain rfl := Option.some.inj ho
      split_ifs with h1 h3 <;> simp_all +decide [P]
    · intro x hx _
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [leaf, den]
      obtain rfl | rfl | rfl := hx
      exacts [⟨1, by simp⟩, ⟨4, .inr (.inr ⟨0, by simp⟩), by simp⟩, ⟨3, by simp⟩]
    · intro e _
      simp [lic, excl, P]
    · intro e he
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain rfl | rfl := he
      · exact ⟨_, (edge _).2 (.inl rfl), by simp [den], by simp [den]⟩
      · exact ⟨_, (edge _).2 (.inr (.inl rfl)), by simp [den, big], by simp [den]⟩
    · intro h hh a ha b hb hda hdb
      cases List.mem_singleton.1 hh
      rw [den] at hda hdb
      obtain rfl | rfl | ⟨i, hi, rfl⟩ := (leaf a).1 ha <;> simp [big] at hda
      obtain rfl | rfl | ⟨j, hj, rfl⟩ := (leaf b).1 hb <;> simp [big] at hdb
      have w := up i (n - i) (by omega)
      rw [show i + (n - i) = n by omega] at w
      have w' := up 0 j (by omega)
      rw [Nat.zero_add] at w'
      exact ⟨_, (w.snoc ((edge _).2 (.inr (.inr (.inl rfl))))).append w'⟩
    · rintro ⟨a, c, k, ⟨_, h1, ha⟩, ⟨_, h3, hc⟩, -, hk, w⟩
      cases List.mem_singleton.1 h1
      cases List.mem_singleton.1 h3
      rw [den] at ha hc
      let φ : ℕ → ℕ := fun a => if a = 1 then 0 else if a = 3 then n + 2 else a - 3
      have key : ∀ {k a c}, Walk G.E k a c → φ c ≤ φ a + k := by
        intro k a c w
        induction w with
        | nil => omega
        | cons he _ ih =>
          refine ih.trans ?_
          have he := (edge _).1 he
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ := he <;> simp only [φ] <;> split_ifs <;> omega
      have := key w
      have e1 : a = 1 := by by_contra h; split_ifs at ha <;> omega
      have e3 : c = 3 := by split_ifs at hc <;> omega
      subst e1 e3
      simp [φ] at this
      omega

end Cascade.Form.Pres
