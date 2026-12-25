import Cascade.TreeFamily
import Cascade.Assembly.JoinTree

/-!
# The recursion of the messages

The values that satisfy the separator recursion are the root values of the admissible assignments, for every tree
(`Tree.eq_root_values_of_separator`).

If every value of a node has a compatible value at each child, every root value is feasible
(`Tree.mem_feasible_of_downward`).  In a tree of relations with running intersection every root tuple then extends to
the full join (`RelTree.exists_fullJoin_of_downward`).  Tuples below the root need not
(`downward_not_enough`), and without running intersection the full join can be empty (`Gap.consistent_without_join`).

At an edge whose compatibility is equality of an interface value, two subtrees send the same interface values exactly
when, under a parent with any values, interface reading and other subtrees, an admissible assignment exists with one iff
it exists with the other (`Tree.image_feasible_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.TreeFamily

variable {α : Type}

theorem Tree.induction_trees {P : Tree α → Prop} (h : ∀ T : Tree α, (∀ e ∈ T.kids.trees, P e.2) → P T) (T : Tree α) :
    P T := by
  have all : ∀ F : Forest α, ∀ e ∈ F.trees, P e.2 := by
    intro F
    induction F with
    | nil => simp [Forest.trees]
    | cons c v k r ih₁ ih₂ => simpa [Forest.trees] using ⟨h ⟨v, k⟩ ih₁, by simpa using ih₂⟩
  exact h T (all _)

theorem Tree.eq_root_values_of_separator (R : Tree α → Set α)
    (h : ∀ T a, a ∈ R T ↔ a ∈ T.vals ∧ ∀ e ∈ T.kids.trees, ∃ b ∈ R e.2, e.1 a b = true) (T : Tree α) :
    R T = {a | ∃ l, T.Fits (a, l)} := by
  induction T using Tree.induction_trees with
  | h T ih =>
    ext a
    rw [h, Set.mem_ofPred_eq, Tree.separator_fits]
    refine and_congr_right fun _ => forall₂_congr fun e he => ?_
    simp only [ih e he, Set.mem_ofPred_eq, and_comm]

theorem Forest.exists_nth_of_mem_trees : ∀ (F : Forest α) {e : (α → α → Bool) × Tree α}, e ∈ F.trees →
    ∃ i, F.nth i = some e
  | .cons c v k r, e, h => by
    rw [Forest.trees, List.mem_cons] at h
    obtain rfl | h := h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := exists_nth_of_mem_trees r h
      exact ⟨i + 1, hi⟩

theorem Tree.mem_feasible_of_downward (T : Tree α) (h : ∀ p w i c u, T.sub p = some w → w.kids.nth i = some (c, u) →
    ∀ a ∈ w.vals, ∃ b ∈ u.vals, c a b = true) {a : α} (ha : a ∈ T.vals) : a ∈ T.feasible := by
  induction T using Tree.induction_trees generalizing a with
  | h T ih =>
    refine (Tree.separator T a).2 ⟨ha, fun e he => ?_⟩
    obtain ⟨i, hi⟩ := Forest.exists_nth_of_mem_trees _ he
    obtain ⟨b, hb, hab⟩ := h [] T i e.1 e.2 rfl hi a ha
    exact ⟨b, ih e he (fun p w j c u hw => h (i :: p) w j c u (by rw [Tree.sub, hi]; exact hw)) hb, hab⟩

theorem Tree.image_feasible_eq_iff {I : Type} [DecidableEq I] (ι : α → I) (u u' : Tree α) :
    ι '' {b | b ∈ u.feasible} = ι '' {b | b ∈ u'.feasible} ↔ ∀ (vals : List α) (κ : α → I) (rest : Forest α),
      (∃ s, (⟨vals, .cons (fun a b => κ a = ι b) u.vals u.kids rest⟩ : Tree α).Fits s) ↔
        ∃ s, (⟨vals, .cons (fun a b => κ a = ι b) u'.vals u'.kids rest⟩ : Tree α).Fits s := by
  have key (u : Tree α) (vals : List α) (κ : α → I) (rest : Forest α) :
      (∃ s, (⟨vals, .cons (fun a b => κ a = ι b) u.vals u.kids rest⟩ : Tree α).Fits s) ↔
        ∃ a ∈ vals, κ a ∈ ι '' {b | b ∈ u.feasible} ∧ ∃ l, rest.Fits a l := by
    rw [Prod.exists]
    refine exists_congr fun a => ?_
    rw [Tree.separator_fits, Forest.trees, List.forall_mem_cons, Forest.exists_fits_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Tree.mem_feasible, decide_eq_true_eq, eq_comm (a := κ a), and_comm]
  constructor
  · intro h vals κ rest
    rw [key, key, h]
  · intro h
    have sub (u u' : Tree α) (h : ∀ (vals : List α) (κ : α → I) (rest : Forest α),
        (∃ s, (⟨vals, .cons (fun a b => κ a = ι b) u.vals u.kids rest⟩ : Tree α).Fits s) →
          ∃ s, (⟨vals, .cons (fun a b => κ a = ι b) u'.vals u'.kids rest⟩ : Tree α).Fits s) :
        ι '' {b | b ∈ u.feasible} ⊆ ι '' {b | b ∈ u'.feasible} := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, h, -⟩ := (key u' _ _ _).1
        (h [b] ι .nil ((key u _ _ _).2 ⟨b, by simp, ⟨b, hb, rfl⟩, .nil, trivial⟩))
      exact List.mem_singleton.1 ha ▸ h
    exact (sub u u' fun _ _ _ => (h _ _ _).1).antisymm (sub u' u fun _ _ _ => (h _ _ _).2)

end Cascade.TreeFamily

namespace Cascade.JoinTree

open TreeFamily

variable {K V : Type} [DecidableEq K] [DecidableEq V]

theorem RelTree.exists_fullJoin_of_downward (T : RelTree K V) (hT : T.RunningIntersection)
    (h : ∀ p W i U, T.sub p = some W → W.kids.nth i = some U →
      ∀ t ∈ W.R, ∃ t' ∈ U.R, ∀ k ∈ W.S, k ∈ U.S → t k = t' k) {t : K → V} (ht : t ∈ T.R) :
    ∃ u ∈ T.FullJoin, ∀ k ∈ T.S, u k = t k := by
  have hf := T.toTree.mem_feasible_of_downward (a := t) (fun p w i c u hw hi a ha => by
    rw [RelTree.sub_toTree, Option.map_eq_some_iff] at hw
    obtain ⟨W, hW, rfl⟩ := hw
    rw [RelTree.toTree, RelForest.nth_toForest, Option.map_eq_some_iff] at hi
    obtain ⟨U, hU, e⟩ := hi
    cases e
    obtain ⟨b, hb, hab⟩ := h p W i U hW hU a ha
    exact ⟨b, hb, shared_iff.2 hab⟩) ht
  obtain ⟨l, hl⟩ := (Tree.mem_feasible _ _).1 hf
  obtain ⟨hu, ha, -⟩ := T.fullJoin_of_fits t hT _ hl
  exact ⟨_, hu, fun k hk => (ha k hk).symm⟩

end Cascade.JoinTree
