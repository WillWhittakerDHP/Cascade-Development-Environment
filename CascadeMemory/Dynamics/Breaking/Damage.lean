import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Closure
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parts that break under demands

Under a demand `d`, with the parts `F` already gone, the parts `breaks d F` give way.  Two laws are asked: a greater
demand saves no part, and a greater loss saves none.  Broken parts stay broken.

* `damage d F` is the least set of lost parts containing `F` at which nothing further gives way (`damage_subset`,
  `stable_damage`).  Parts that give way one at a time reach it in every order (`run_order_irrelevant`), and with
  finitely many parts some order does (`exists_run`).  If a loss can relieve another part, the order can decide what is
  left (`Examples.relief_order_matters`).
* A lighter demand leaves no trace once a heavier one has followed (`damage_absorbs`, `history_concat_of_le`), and a
  history of demands below `e` damages no more than `e` once (`history_subset_damage`).
* Demands that keep recurring reach the least state stable under all of them, in whatever order they come
  (`repeated_limit`); a common upper bound does at least as much damage (`joint_subset_damage`).
* When losses pass nothing on, damage is the union of what is lost and what the demand breaks
  (`damage_of_independent`), and a history adds these up (`history_of_independent`).
* The damage done to the intact thing, as a function of the demand, can be any monotone one, already without passing
  anything on (`exists_damage_iff_monotone`).  So single demands on intact things never show whether losses are passed
  on; one history can (`Examples.histories_tell`).
* Separate, successive and simultaneous demands can do different damage, and the order of two demands can matter
  (`Examples.separations`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics

/-- Parts `P` under demands `D`: `breaks d F` are the parts that give way under `d` once the parts `F` are gone. -/
structure Breaking (D P : Type*) [Preorder D] where
  breaks : D → Set P → Set P
  mono_demand : ∀ ⦃d e : D⦄, d ≤ e → ∀ F, breaks d F ⊆ breaks e F
  mono_loss : ∀ (d : D) ⦃F G : Set P⦄, F ⊆ G → breaks d F ⊆ G ∪ breaks d G

namespace Breaking

variable {D P : Type*} [Preorder D] (T : Breaking D P)

/-- Nothing further gives way under `d` once the parts `F` are gone.  `Stable d ∅` says `d` is harmless. -/
def Stable (d : D) (F : Set P) : Prop := T.breaks d F ⊆ F

/-- The damage done by `d` to the state `F`: the least stable state containing `F`. -/
def damage (d : D) : ClosureOperator (Set P) :=
  ClosureOperator.ofCompletePred (T.Stable d) fun s hs p hp => by
    refine Set.mem_sInter.2 fun G hG => ?_
    rcases T.mono_loss d (Set.sInter_subset_of_mem hG) hp with h | h
    exacts [h, hs G hG h]

/-- The least state containing `F` that is stable under every demand of `Δ` at once (not under their sum). -/
def joint (Δ : Set D) : ClosureOperator (Set P) :=
  ClosureOperator.ofCompletePred (fun G => ∀ d ∈ Δ, T.Stable d G) fun s hs d hd p hp => by
    refine Set.mem_sInter.2 fun G hG => ?_
    rcases T.mono_loss d (Set.sInter_subset_of_mem hG) hp with h | h
    exacts [h, hs G hG d hd h]

/-- The state after the demands of `l` have been applied one after another; broken parts stay broken. -/
def history (F : Set P) (l : List D) : Set P := l.foldl (fun G d => T.damage d G) F

theorem subset_damage (d : D) (F : Set P) : F ⊆ T.damage d F := (T.damage d).le_closure F

theorem stable_damage (d : D) (F : Set P) : T.Stable d (T.damage d F) := (T.damage d).isClosed_closure F

theorem damage_subset {d : D} {F G : Set P} (h : F ⊆ G) (hG : T.Stable d G) : T.damage d F ⊆ G :=
  (show (T.damage d).IsClosed G from hG).closure_le_iff.2 h

theorem damage_eq_self {d : D} {F : Set P} (h : T.Stable d F) : T.damage d F = F :=
  (T.damage_subset subset_rfl h).antisymm (T.subset_damage d F)

theorem Stable.of_le {d e : D} {F : Set P} (h : d ≤ e) (hF : T.Stable e F) : T.Stable d F :=
  (T.mono_demand h F).trans hF

theorem damage_mono_demand {d e : D} (h : d ≤ e) (F : Set P) : T.damage d F ⊆ T.damage e F :=
  T.damage_subset (T.subset_damage e F) (Stable.of_le T h (T.stable_damage e F))

theorem damage_absorbs {d e : D} (h : d ≤ e) (F : Set P) : T.damage e (T.damage d F) = T.damage e F :=
  (T.damage_subset (T.damage_mono_demand h F) (T.stable_damage e F)).antisymm
    ((T.damage e).monotone (T.subset_damage d F))

/-- The parts of `l` can give way one at a time, in this order, starting from `F`. -/
def IsRun (d : D) : Set P → List P → Prop
  | _, [] => True
  | F, p :: l => p ∈ T.breaks d F ∧ p ∉ F ∧ IsRun d (insert p F) l

theorem run_subset_damage {d : D} {F : Set P} {l : List P} (h : T.IsRun d F l) :
    F ∪ {p | p ∈ l} ⊆ T.damage d F := by
  induction l generalizing F with
  | nil => simpa using T.subset_damage d F
  | cons q l ih =>
    have hq : q ∈ T.damage d F := by
      rcases T.mono_loss d (T.subset_damage d F) h.1 with h' | h'
      exacts [h', T.stable_damage d F h']
    have hi : insert q F ⊆ T.damage d F := Set.insert_subset hq (T.subset_damage d F)
    have := (ih h.2.2).trans (T.damage_subset hi (T.stable_damage d F))
    rintro p (hp | hp)
    · exact this (Or.inl (Set.mem_insert_of_mem _ hp))
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [hq, this (Or.inr hp)]

theorem run_order_irrelevant {d : D} {F : Set P} {l : List P} (h : T.IsRun d F l)
    (hs : T.Stable d (F ∪ {p | p ∈ l})) : F ∪ {p | p ∈ l} = T.damage d F :=
  (T.run_subset_damage h).antisymm (T.damage_subset Set.subset_union_left hs)

theorem exists_run [Finite P] (d : D) (F : Set P) :
    ∃ l, T.IsRun d F l ∧ T.Stable d (F ∪ {p | p ∈ l}) := by
  induction F using WellFoundedGT.induction with
  | ind F ih =>
    by_cases h : T.Stable d F
    · exact ⟨[], trivial, by simpa using h⟩
    obtain ⟨p, hp, hpF⟩ := Set.not_subset.1 h
    obtain ⟨l, hl, hs⟩ := ih (insert p F) (Set.ssubset_insert hpF)
    refine ⟨p :: l, ⟨hp, hpF, hl⟩, ?_⟩
    have e : F ∪ {q | q ∈ p :: l} = insert p F ∪ {q | q ∈ l} := by
      ext q; simp; tauto
    rwa [e]

theorem subset_history (F : Set P) (l : List D) : F ⊆ T.history F l := by
  induction l generalizing F with
  | nil => exact subset_rfl
  | cons d l ih => exact (T.subset_damage d F).trans (ih _)

theorem history_subset_of_stable {F G : Set P} {l : List D} (h : F ⊆ G) (hl : ∀ d ∈ l, T.Stable d G) :
    T.history F l ⊆ G := by
  induction l generalizing F with
  | nil => exact h
  | cons d l ih =>
    exact ih (T.damage_subset h (hl d List.mem_cons_self)) fun e he => hl e (List.mem_cons_of_mem _ he)

theorem history_subset_damage {e : D} {l : List D} (h : ∀ d ∈ l, d ≤ e) (F : Set P) :
    T.history F l ⊆ T.damage e F :=
  T.history_subset_of_stable (T.subset_damage e F) fun d hd => Stable.of_le T (h d hd) (T.stable_damage e F)

theorem history_subset_joint {Δ : Set D} {l : List D} (h : ∀ d ∈ l, d ∈ Δ) (F : Set P) :
    T.history F l ⊆ T.joint Δ F :=
  T.history_subset_of_stable ((T.joint Δ).le_closure F) fun d hd =>
    (show ∀ d ∈ Δ, T.Stable d (T.joint Δ F) from (T.joint Δ).isClosed_closure F) d (h d hd)

theorem joint_subset {Δ : Set D} {F G : Set P} (h : F ⊆ G) (hG : ∀ d ∈ Δ, T.Stable d G) : T.joint Δ F ⊆ G :=
  (show (T.joint Δ).IsClosed G from hG).closure_le_iff.2 h

theorem joint_subset_damage {Δ : Set D} {e : D} (h : ∀ d ∈ Δ, d ≤ e) (F : Set P) :
    T.joint Δ F ⊆ T.damage e F :=
  T.joint_subset (T.subset_damage e F) fun d hd => Stable.of_le T (h d hd) (T.stable_damage e F)

theorem damage_of_independent {d : D} (h : ∀ F G, T.breaks d F = T.breaks d G) (F : Set P) :
    T.damage d F = F ∪ T.breaks d ∅ := by
  refine (T.damage_subset Set.subset_union_left ?_).antisymm (Set.union_subset (T.subset_damage d F) ?_)
  · rw [Stable, h _ ∅]
    exact Set.subset_union_right
  · rw [h ∅ (T.damage d F)]
    exact T.stable_damage d F

theorem exists_damage_iff_monotone {dead : D → Set P} :
    (∃ T : Breaking D P, (∀ d F G, T.breaks d F = T.breaks d G) ∧ ∀ d, T.damage d ∅ = dead d) ↔ Monotone dead := by
  refine ⟨fun ⟨T, _, h⟩ d e hde => h d ▸ h e ▸ T.damage_mono_demand hde ∅, fun h => ?_⟩
  let T : Breaking D P := ⟨fun d _ => dead d, fun _ _ hde _ => h hde, fun _ _ _ _ => Set.subset_union_right⟩
  exact ⟨T, fun _ _ _ => rfl, fun d => (T.damage_of_independent (fun _ _ => rfl) ∅).trans (Set.empty_union _)⟩

theorem history_of_independent (h : ∀ d F G, T.breaks d F = T.breaks d G) (F : Set P) (l : List D) :
    T.history F l = F ∪ ⋃ d ∈ l, T.breaks d ∅ := by
  induction l generalizing F with
  | nil => simp [history]
  | cons d l ih =>
    rw [show T.history F (d :: l) = T.history (T.damage d F) l from rfl, ih, T.damage_of_independent (h d)]
    simp [Set.union_assoc]

theorem history_concat_of_le {e : D} {l : List D} (h : ∀ d ∈ l, d ≤ e) (F : Set P) :
    T.history F (l ++ [e]) = T.damage e F := by
  rw [history, List.foldl_append]
  exact (T.damage_subset (T.history_subset_damage h F) (T.stable_damage e F)).antisymm
    ((T.damage e).monotone (T.subset_history F l))

theorem repeated_limit [Finite P] {Δ : Set D} (s : ℕ → D) (hs : ∀ n, s n ∈ Δ)
    (hrec : ∀ d ∈ Δ, ∀ N, ∃ n ≥ N, s n = d) (F : Set P) :
    ∃ N, ∀ n ≥ N, T.history F ((List.range n).map s) = T.joint Δ F := by
  let a : ℕ → Set P := fun n => T.history F ((List.range n).map s)
  have step : ∀ n, a (n + 1) = T.damage (s n) (a n) := fun n => by
    simp [a, history, List.range_succ, List.foldl_append]
  have mono : Monotone a := monotone_nat_of_le_succ fun n => by
    rw [step]; exact T.subset_damage _ _
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (⟨a, mono⟩ : ℕ →o Set P)
  replace hN : ∀ m ≥ N, a N = a m := hN
  refine ⟨N, fun n hn => ?_⟩
  show a n = _
  rw [← hN n hn]
  refine (T.history_subset_joint (fun d hd => ?_) F).antisymm (T.joint_subset (T.subset_history F _) fun d hd => ?_)
  · obtain ⟨m, _, rfl⟩ := List.mem_map.1 hd
    exact hs m
  · obtain ⟨n, hn, rfl⟩ := hrec d hd N
    have e : T.damage (s n) (a N) = a N := by
      conv_lhs => rw [hN n hn]
      rw [← step, ← hN (n + 1) (le_trans hn n.le_succ)]
    show T.Stable (s n) (a N)
    rw [← e]; exact T.stable_damage _ _

open Classical in
/-- The bearer whose part `p` gives way when its load exceeds `cap p`; loads rise with demand and with loss. -/
noncomputable def ofLoad (load : D → Set P → P → ℚ) (cap : P → ℚ)
    (hd : ∀ ⦃d e : D⦄, d ≤ e → ∀ F p, load d F p ≤ load e F p)
    (hF : ∀ d, ∀ ⦃F G : Set P⦄, F ⊆ G → ∀ p ∉ G, load d F p ≤ load d G p) : Breaking D P where
  breaks d F := {p | cap p < load d F p}
  mono_demand _ _ h F p hp := lt_of_lt_of_le hp (hd h F p)
  mono_loss d F G h p hp := by
    by_cases hG : p ∈ G
    exacts [Or.inl hG, Or.inr (lt_of_lt_of_le hp (hF d h p hG))]

end Breaking

namespace Breaking.Examples

theorem relief_order_matters :
    let br : Set Bool → Set Bool := fun F => {p | (!p) ∉ F}
    (true ∈ br ∅ ∧ br {true} ⊆ {true}) ∧ (false ∈ br ∅ ∧ br {false} ⊆ {false}) := by
  intro br
  refine ⟨⟨by simp [br], fun p hp => ?_⟩, by simp [br], fun p hp => ?_⟩ <;> cases p <;> simp_all [br]

open Classical in
/-- Demands `(x, y)`.  Part 0 carries `x` and has no strength; part 1 carries `y`, doubled once part 0 is gone;
part 2 carries `x + y`. -/
noncomputable def triad : Breaking (ℕ × ℕ) (Fin 3) :=
  Breaking.ofLoad (fun d F p => ![(d.1 : ℚ), (d.2 : ℚ) * (if 0 ∈ F then 2 else 1), d.1 + d.2] p) ![0, 1, 1]
    (fun d e h F p => by
      have h1 : (d.1 : ℚ) ≤ e.1 := by exact_mod_cast h.1
      have h2 : (d.2 : ℚ) ≤ e.2 := by exact_mod_cast h.2
      fin_cases p
      · simpa using h1
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; split <;> linarith
      · simpa using add_le_add h1 h2)
    (fun d F G h p _ => by
      have h2 : (0 : ℚ) ≤ d.2 := Nat.cast_nonneg _
      fin_cases p
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        by_cases h0 : (0 : Fin 3) ∈ F
        · rw [ite_eq_left h0, ite_eq_left (h h0)]
        · rw [ite_eq_right h0]; split <;> linarith
      · simp)

theorem separations :
    triad.damage (1, 0) ∅ = {0} ∧ triad.damage (0, 1) ∅ = ∅ ∧
    triad.joint {(1, 0), (0, 1)} ∅ = {0, 1} ∧ triad.damage (1, 1) ∅ = Set.univ ∧
    triad.history ∅ [(1, 0), (0, 1)] = {0, 1} ∧ triad.history ∅ [(0, 1), (1, 0)] = {0} := by
  have s10 : triad.Stable (1, 0) {0} := fun p hp => by
    fin_cases p <;> simp [triad, ofLoad] at hp ⊢ ; norm_num at hp
  have s01 : triad.Stable (0, 1) ∅ := fun p hp => by
    fin_cases p <;> simp [triad, ofLoad] at hp ⊢
  have s10' : triad.Stable (1, 0) {0, 1} := fun p hp => by
    fin_cases p <;> simp [triad, ofLoad] at hp ⊢
  have s01' : triad.Stable (0, 1) {0, 1} := fun p hp => by
    fin_cases p <;> simp [triad, ofLoad] at hp ⊢
  have d10 : triad.damage (1, 0) ∅ = {0} := by
    have r : triad.IsRun (1, 0) ∅ [0] := by simp [IsRun, triad, ofLoad]
    have e : (∅ : Set (Fin 3)) ∪ {p | p ∈ [(0 : Fin 3)]} = {0} := by ext p; simp
    rw [← triad.run_order_irrelevant r (e ▸ s10), e]
  have d01 : triad.damage (0, 1) ∅ = ∅ := triad.damage_eq_self s01
  have d01' : triad.damage (0, 1) {0} = {0, 1} := by
    have r : triad.IsRun (0, 1) {0} [1] := by simp [IsRun, triad, ofLoad]
    have e : ({0} : Set (Fin 3)) ∪ {p | p ∈ [(1 : Fin 3)]} = {0, 1} := by ext p; simp [or_comm]
    rw [← triad.run_order_irrelevant r (e ▸ s01'), e]
  have h1 : triad.history ∅ [(1, 0), (0, 1)] = {0, 1} := by simp [history, d10, d01']
  have h2 : triad.history ∅ [(0, 1), (1, 0)] = {0} := by simp [history, d10, d01]
  refine ⟨d10, d01, ?_, ?_, h1, h2⟩
  · refine (triad.joint_subset (Set.empty_subset _) ?_).antisymm ?_
    · rintro d (rfl | rfl)
      exacts [s10', s01']
    · rw [← h1]
      exact triad.history_subset_joint (by simp) ∅
  · have r : triad.IsRun (1, 1) ∅ [0, 1, 2] := by
      simp [IsRun, triad, ofLoad]
    have e : (∅ : Set (Fin 3)) ∪ {p | p ∈ [(0 : Fin 3), 1, 2]} = Set.univ := by
      ext p; fin_cases p <;> simp
    rw [← triad.run_order_irrelevant r (e ▸ fun _ _ => Set.mem_univ _), e]

theorem histories_tell : ∃ T : Breaking (ℕ × ℕ) (Fin 3), (∀ d, T.damage d ∅ = triad.damage d ∅) ∧
    T.history ∅ [(1, 0), (0, 1)] ≠ triad.history ∅ [(1, 0), (0, 1)] := by
  obtain ⟨T, hT, h⟩ := exists_damage_iff_monotone.2 fun _ _ hde => triad.damage_mono_demand hde ∅
  have b (d) : T.breaks d ∅ = triad.damage d ∅ := by
    rw [← h, T.damage_of_independent (hT d), Set.empty_union]
  refine ⟨T, h, ?_⟩
  rw [T.history_of_independent hT, separations.2.2.2.2.1]
  intro e
  have : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  rw [← e] at this
  simp [b, separations.1, separations.2.1] at this

end Breaking.Examples

end Cascade.Dynamics
