import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# What later additions and deletions of named items can reveal

A state is a set of named items, and operations add or delete one item.  Suppose that more items never yield fewer
consequences, and that two states look alike exactly if the items of each follow from the other.  Then they stay alike
under later edits exactly if each item in one of them alone still follows from the other after any finitely many allowed
deletions; which additions are allowed does not matter (`fut_edit_iff`).  Every closure operator, observed whole, is
such a case (`fut_closure_iff`).  Links observed through the groups they connect
are another (`fut_links_iff`).  For graphs with every deletion allowed, the ends of an edge in one graph alone must
stay joined in the other after any finite set of deletions (`fut_edges_iff`); on finitely many vertices the graphs are
then equal (`fut_edges_finite_iff`), also when single edges are deleted from the graphs themselves
(`fut_deletions_iff`).

On finitely many items with every deletion allowed, an observation unaffected by the items that it cannot see alone
recovers each item that it can see alone (`fut_edit_finite_iff`).  If only a present item can be deleted and a refusal
is reported, the futures tell any two states apart (`fut_delete_present_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.NamedEdits

open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)
open SimpleGraph

variable {ι O V : Type*}

/-- Add (`true`) or delete (`false`) the item of that name.  Adding an item already there, or deleting one that is not,
changes nothing. -/
def edit (S : Set ι) (e : Bool × ι) : Set ι := if e.1 then insert e.2 S else S \ {e.2}

theorem mem_edit {S : Set ι} {b : Bool} {i j : ι} :
    i ∈ edit S (b, j) ↔ i = j ∧ b = true ∨ i ≠ j ∧ i ∈ S := by
  cases b <;> by_cases h : i = j <;> simp [edit, h]

theorem runOps_delete (S : Set ι) (w : List ι) : runOps edit S (w.map (false, ·)) = S \ {i | i ∈ w} := by
  induction w generalizing S with
  | nil => simp [runOps]
  | cons j w ih => exact (ih _).trans (by ext i; simp [edit]; tauto)

theorem fut_edit_iff {cl : Set ι → Set ι} (mono : Monotone cl) {obs : Set ι → O}
    (hobs : ∀ S T, obs S = obs T ↔ S ⊆ cl T ∧ T ⊆ cl S) {Ω : Set (Bool × ι)} {S T : Set ι} :
    Fut edit obs Ω S T ↔
      ∀ F : Finset ι, (∀ i ∈ F, (false, i) ∈ Ω) → S \ T ⊆ cl (T \ F) ∧ T \ S ⊆ cl (S \ F) := by
  classical
  constructor
  · intro h F hF
    have key : ∀ i, S \ (F.erase i : Set ι) ⊆ cl (T \ (F.erase i : Set ι)) ∧
        T \ (F.erase i : Set ι) ⊆ cl (S \ (F.erase i : Set ι)) := fun i => by
      have := h ((F.erase i).toList.map (false, ·)) (by simp; grind)
      simpa only [runOps_delete, hobs, Finset.mem_toList, ← Finset.mem_coe, Set.ofPred_mem_eq] using this
    have out : ∀ {U : Set ι} {i}, i ∉ U → U \ (F.erase i : Set ι) ⊆ U \ F := fun hi j hj =>
      ⟨hj.1, fun hF => hj.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hi (e ▸ hj.1), hF⟩))⟩
    exact ⟨fun i hi => mono (out hi.2) ((key i).1 ⟨hi.1, by simp⟩),
      fun i hi => mono (out hi.2) ((key i).2 ⟨hi.1, by simp⟩)⟩
  · refine le_fut (fun S T => ∀ F : Finset ι, (∀ i ∈ F, (false, i) ∈ Ω) →
      S \ T ⊆ cl (T \ F) ∧ T \ S ⊆ cl (S \ F)) (fun S T h => (hobs S T).2 ?_) ?_
    · have h0 := h ∅ (by simp)
      simp only [Finset.coe_empty, Set.sdiff_empty] at h0
      have refl : ∀ U, U ⊆ cl U := fun U => ((hobs U U).1 rfl).1
      exact ⟨fun i hi => if hT : i ∈ T then refl _ hT else h0.1 ⟨hi, hT⟩,
        fun i hi => if hS : i ∈ S then refl _ hS else h0.2 ⟨hi, hS⟩⟩
    · rintro S T ⟨b, j⟩ hj h F hF
      have step : ∀ {S T : Set ι}, (∀ F : Finset ι, (∀ i ∈ F, (false, i) ∈ Ω) → S \ T ⊆ cl (T \ F)) →
          edit S (b, j) \ edit T (b, j) ⊆ cl (edit T (b, j) \ F) := fun {S T} h i hi => by
        have hij : i ≠ j := by rintro rfl; exact hi.2 (mem_edit.2 (by simpa [mem_edit] using hi.1))
        have hi' : i ∈ S \ T := by simpa [mem_edit, hij] using hi
        cases b
        · refine mono ?_ (h (insert j F) (by simpa using ⟨hj, hF⟩) hi')
          rintro k ⟨hk, hkF⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or] at hkF
          exact ⟨by simpa [mem_edit, hkF.1] using hk, hkF.2⟩
        · exact mono (Set.sdiff_subset_sdiff_left (by simp [edit])) (h F hF hi')
      exact ⟨step (fun F hF => (h F hF).1), step (fun F hF => (h F hF).2)⟩

theorem fut_closure_iff (cl : ClosureOperator (Set ι)) {Ω : Set (Bool × ι)} {S T : Set ι} :
    Fut edit cl Ω S T ↔
      ∀ F : Finset ι, (∀ i ∈ F, (false, i) ∈ Ω) → S \ T ⊆ cl (T \ F) ∧ T \ S ⊆ cl (S \ F) :=
  fut_edit_iff cl.monotone fun S T => by
    have le {A B : Set ι} : cl A ≤ cl B ↔ A ⊆ cl B :=
      ⟨(cl.le_closure A).trans, fun h => (cl.monotone h).trans (cl.idempotent B).le⟩
    rw [le_antisymm_iff, le, le]

theorem fut_edit_finite_iff [Finite ι] {obs : Set ι → O} (h0 : ∀ S, obs S = obs {i ∈ S | obs {i} ≠ obs ∅})
    {Ω : Set (Bool × ι)} (hΩ : ∀ i, (false, i) ∈ Ω) {S T : Set ι} :
    Fut edit obs Ω S T ↔ ∀ i, obs {i} ≠ obs ∅ → (i ∈ S ↔ i ∈ T) := by
  constructor
  · intro h i hi
    have := h ((Set.toFinite {i}ᶜ).toFinset.toList.map (false, ·)) (by simp [hΩ])
    simp only [runOps_delete, Finset.mem_toList, Set.Finite.mem_toFinset, Set.ofPred_mem_eq] at this
    have e1 : ∀ {U : Set ι}, i ∈ U → U \ {i}ᶜ = {i} := fun h => by simpa [Set.sdiff_compl] using h
    have e0 : ∀ {U : Set ι}, i ∉ U → U \ {i}ᶜ = ∅ := fun h => by simpa [Set.sdiff_compl] using h
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · exact iff_of_true hS hT
    · exact (hi (by rwa [e1 hS, e0 hT] at this)).elim
    · exact (hi (by rw [e0 hS, e1 hT] at this; exact this.symm)).elim
    · exact iff_of_false hS hT
  · refine le_fut (fun S T => ∀ i, obs {i} ≠ obs ∅ → (i ∈ S ↔ i ∈ T)) (fun S T h => ?_) ?_
    · rw [h0 S, h0 T]
      exact congrArg obs (Set.ext fun i => and_congr_left (h i))
    · rintro S T ⟨b, j⟩ - h i hi
      rw [mem_edit, mem_edit, h i hi]

theorem fut_delete_present_iff (obs : Set ι → O) {S T : Set ι} :
    Fut (fun x i => x.bind fun S => open Classical in if i ∈ S then some (S \ {i}) else none) (Option.map obs)
      Set.univ (some S) (some T) ↔ S = T := by
  refine ⟨fun h => Set.ext fun i => ?_, fun h _ _ => h ▸ rfl⟩
  have := congrArg Option.isSome (h [i] (by simp))
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [runOps]

/-! ## Undirected links -/

theorem reachable_eq_iff (A B : Set (Sym2 V)) : (fromEdgeSet A).Reachable = (fromEdgeSet B).Reachable ↔
    A ⊆ {e | ∀ u v, e = s(u, v) → (fromEdgeSet B).Reachable u v} ∧
      B ⊆ {e | ∀ u v, e = s(u, v) → (fromEdgeSet A).Reachable u v} := by
  have ext : ∀ (A : Set (Sym2 V)) {u v}, s(u, v) ∈ A → (fromEdgeSet A).Reachable u v := fun A u v h => by
    by_cases e : u = v
    · exact e ▸ .rfl
    · exact Adj.reachable ((fromEdgeSet_adj A).2 ⟨h, e⟩)
  have le : ∀ {A B : Set (Sym2 V)}, (A ⊆ {e | ∀ u v, e = s(u, v) → (fromEdgeSet B).Reachable u v}) →
      ∀ u v, (fromEdgeSet A).Reachable u v → (fromEdgeSet B).Reachable u v := by
    rintro A B h u v ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons a _ ih => exact (h ((fromEdgeSet_adj A).1 a).1 _ _ rfl).trans ih
  constructor
  · intro h
    exact ⟨fun e he u v huv => h ▸ ext A (huv ▸ he), fun e he u v huv => h ▸ ext B (huv ▸ he)⟩
  · exact fun h => funext₂ fun u v => propext ⟨le h.1 u v, le h.2 u v⟩

theorem fut_links_iff (ends : ι → Sym2 V) {Ω : Set (Bool × ι)} {S T : Set ι} :
    Fut edit (fun S => (fromEdgeSet (ends '' S)).Reachable) Ω S T ↔
      ∀ F : Finset ι, (∀ i ∈ F, (false, i) ∈ Ω) → ∀ i u v, ends i = s(u, v) →
        (i ∈ S \ T → (fromEdgeSet (ends '' (T \ F))).Reachable u v) ∧
          (i ∈ T \ S → (fromEdgeSet (ends '' (S \ F))).Reachable u v) := by
  rw [fut_edit_iff (cl := fun T => {i | ∀ u v, ends i = s(u, v) → (fromEdgeSet (ends '' T)).Reachable u v})
    (fun A B h i hi u v e => (hi u v e).mono (fromEdgeSet_mono (Set.image_mono h)))
    (fun S T => (reachable_eq_iff _ _).trans (by simp only [Set.image_subset_iff]; rfl))]
  exact forall₂_congr fun F _ => ⟨fun h i u v e => ⟨fun hi => h.1 hi u v e, fun hi => h.2 hi u v e⟩,
    fun h => ⟨fun i hi u v e => (h i u v e).1 hi, fun i hi u v e => (h i u v e).2 hi⟩⟩

theorem fut_edges_iff (G H : SimpleGraph V) {Ω : Set (Bool × Sym2 V)} (hΩ : ∀ e, (false, e) ∈ Ω) :
    Fut edit (fun S => (fromEdgeSet S).Reachable) Ω G.edgeSet H.edgeSet ↔
      ∀ u v, (G.Adj u v → ¬ H.Adj u v → H.IsEdgeReachable ⊤ u v) ∧
        (H.Adj u v → ¬ G.Adj u v → G.IsEdgeReachable ⊤ u v) := by
  have e : ∀ (G : SimpleGraph V) (F : Set (Sym2 V)), fromEdgeSet (G.edgeSet \ F) = G.deleteEdges F := fun G F => by
    ext; simp [deleteEdges_adj]; grind
  have := fut_links_iff (V := V) id (Ω := Ω) (S := G.edgeSet) (T := H.edgeSet)
  simp only [Set.image_id, e, hΩ, implies_true, true_imp_iff] at this
  rw [this]
  constructor
  · intro h u v
    have fin : ∀ {s : Set (Sym2 V)}, s.encard < ⊤ → ∃ F : Finset (Sym2 V), s = F := fun hs =>
      ⟨(Set.encard_lt_top_iff.1 hs).toFinset, by simp⟩
    refine ⟨fun a b s hs => ?_, fun a b s hs => ?_⟩ <;> obtain ⟨F, rfl⟩ := fin hs
    exacts [(h F _ u v rfl).1 ⟨a, b⟩, (h F _ u v rfl).2 ⟨a, b⟩]
  · rintro h F _ u v rfl
    have hF : (F : Set (Sym2 V)).encard < ⊤ := Set.encard_lt_top_iff.2 F.finite_toSet
    exact ⟨fun a => (h u v).1 a.1 a.2 hF, fun a => (h u v).2 a.1 a.2 hF⟩

theorem fut_edges_finite_iff [Finite V] (G H : SimpleGraph V) {Ω : Set (Bool × Sym2 V)}
    (hΩ : ∀ e, (false, e) ∈ Ω) :
    Fut edit (fun S => (fromEdgeSet S).Reachable) Ω G.edgeSet H.edgeSet ↔ G = H := by
  refine ⟨fun h => ?_, fun h _ _ => h ▸ rfl⟩
  have none : ∀ (G : SimpleGraph V) {u v}, G.IsEdgeReachable ⊤ u v → u = v := fun G u v h => by
    simpa [deleteEdges_eq_bot.2 subset_rfl] using h (Set.encard_lt_top_iff.2 (Set.toFinite G.edgeSet))
  have h := (fut_edges_iff G H hΩ).1 h
  ext u v
  by_contra hne
  by_cases a : G.Adj u v <;> by_cases b : H.Adj u v
  · exact hne (iff_of_true a b)
  · exact a.ne (none _ ((h u v).1 a b))
  · exact b.ne (none _ ((h u v).2 b a))
  · exact hne (iff_of_false a b)

theorem runOps_deleteEdges (G : SimpleGraph V) (w : List (Sym2 V)) :
    (runOps (fun G e => G.deleteEdges {e}) G w).edgeSet = runOps edit G.edgeSet (w.map (false, ·)) := by
  induction w generalizing G with
  | nil => rfl
  | cons e w ih => exact (ih _).trans (by rw [edgeSet_deleteEdges]; rfl)

theorem fut_deletions_iff [Finite V] (G H : SimpleGraph V) :
    Fut (fun G e => G.deleteEdges {e}) SimpleGraph.Reachable Set.univ G H ↔ G = H := by
  refine ⟨fun h => (fut_edges_finite_iff G H (Ω := {o | o.1 = false}) fun _ => rfl).1 fun w hw => ?_,
    fun h _ _ => h ▸ rfl⟩
  have e : w = (w.map Prod.snd).map (false, ·) := by
    rw [List.map_map]
    exact (List.map_id'' (fun _ => rfl) w).symm.trans (List.map_congr_left fun o ho => Prod.ext (hw o ho) rfl)
  have := h (w.map Prod.snd) (by simp)
  rw [e]
  simpa only [← runOps_deleteEdges, fromEdgeSet_edgeSet] using this

end Cascade.Dynamics.FutureEquivalence.NamedEdits
