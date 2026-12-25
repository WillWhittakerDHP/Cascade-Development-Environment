import Cascade.Assembly.JoinTree
import CascadeMemory.Assembly.FieldLocality.CutImage

/-!
# Realized halves and independently feasible halves at a tree cut

* `ins_image_cut`, `ins_image_cut_iff`: the realized inside halves are the feasible ones that the other side admits.
  A root value is feasible in a glued tree iff it is feasible in both parts (`feasible_append`).
* `cut_image_at`: the fibre product at any non-root node after `Tree.reroot`.
* `Examples.RealizedHalves.feasible_not_realized`: a feasible inside half that is not realized.
-/

namespace Cascade.Assembly.TreeCut
open Cascade.Assembly Cascade.TreeFamily

variable {α : Type}

/-! ## The realized halves -/

theorem ins_image_cut (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x} ∧
        ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y}, x.1 = y.1} :=
  CutImage.ins_image_of_image_eq_join _ _ _ (Tree.cut_image vals F G)

theorem ins_image_cut_iff (vals : List α) (F G : Forest α) (x : α × Labels α) :
    x ∈ (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} ↔
      (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ l₂, G.Fits x.1 l₂ := by
  rw [ins_image_cut]
  constructor
  · rintro ⟨hx, y, ⟨-, hy⟩, e⟩; exact ⟨hx, y.2, e ▸ hy⟩
  · rintro ⟨hx, l₂, h₂⟩; exact ⟨hx, (x.1, l₂), ⟨hx.1, h₂⟩, rfl⟩

theorem feasible_append (vals : List α) (F G : Forest α) (a : α) :
    a ∈ (⟨vals, F.append G⟩ : Tree α).feasible ↔
      a ∈ (⟨vals, F⟩ : Tree α).feasible ∧ a ∈ (⟨vals, G⟩ : Tree α).feasible := by
  simp only [Tree.feasible, Forest.msgs_append, List.mem_filter, admits_append, Bool.and_eq_true]
  tauto

/-! ## The fibre product at a non-root node -/

theorem cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      (fun s => (((T.reroot p).cut u.kids.len).ins s, ((T.reroot p).cut u.kids.len).out s)) ''
          {s | (T.reroot p).Fits s} =
        join {x | u.Fits x} {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}
          (fun x y => x.1 = y.1) := by
  obtain ⟨c', t', h⟩ := Tree.reroot_kids p T u hne hp
  have hv := Tree.reroot_vals p T u hp
  refine ⟨c', t', h, ?_⟩
  generalize T.reroot p = R at h hv ⊢
  obtain ⟨vals, kids⟩ := R
  simp only at h hv
  subst h; subst hv
  exact Tree.cut_image u.vals u.kids _

/-! ## The realized halves of a small tree -/

theorem ins_image_eq_joint (T : Tree α) (n : ℕ) :
    (T.cut n).ins '' {s | T.Fits s} = {x | x ∈ T.joint.map (T.cut n).ins} := by
  ext x
  simp only [Set.mem_image, List.mem_map, Tree.mem_joint]
  rfl

namespace Examples.RealizedHalves

/-- Root values `0, 1, 2`; first subtree: one child equal to the root, values `0, 1`; second
subtree: one child equal to the root, values `1, 2`. -/
def F : Forest ℕ := .cons (fun p a => p == a) [0, 1] .nil .nil
def G : Forest ℕ := .cons (fun p a => p == a) [1, 2] .nil .nil
def vals : List ℕ := [0, 1, 2]

theorem inside_feasible :
    (⟨vals, F⟩ : Tree ℕ).joint = [(0, .cons 0 .nil .nil), (1, .cons 1 .nil .nil)] := by
  decide

theorem realized_eval :
    (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).joint.map
        (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins =
      [(1, .cons 1 .nil .nil)] := by
  decide

theorem realized :
    (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins ''
        {s | (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).Fits s} =
      {(1, .cons 1 .nil .nil)} := by
  rw [ins_image_eq_joint, realized_eval]
  ext x; simp

theorem feasible_not_realized :
    (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) ∧
      (0, .cons 0 .nil .nil) ∉
        (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins ''
          {s | (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).Fits s} := by
  refine ⟨(Tree.mem_joint _ _).1 (by decide), ?_⟩
  rw [realized]; simp

/-- An outside forest that admits no root value, because its only child has no values: nothing is realized although
the inside is feasible, and the fibre product is empty. -/
def G₀ : Forest ℕ := .cons (fun _ _ => true) [] .nil .nil

theorem boundary_empty :
    (Tree.cut ⟨vals, F.append G₀⟩ F.len).ins '' {s | (⟨vals, F.append G₀⟩ : Tree ℕ).Fits s} = ∅ ∧
      (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) := by
  refine ⟨?_, (Tree.mem_joint _ _).1 (by decide)⟩
  rw [ins_image_eq_joint]
  have : (⟨vals, F.append G₀⟩ : Tree ℕ).joint = [] := by decide
  rw [this]; ext x; simp

end Examples.RealizedHalves

end Cascade.Assembly.TreeCut
