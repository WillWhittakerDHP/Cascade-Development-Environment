import Cascade.Correspondence.Harel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Which Harel higraphs have a finite presentation, and what a presentation adds

Every Harel higraph on the blobs `Fin n` is the source of some `FinHigraph n` (`toSource_surjective`).  Two
presentations have the same source iff they list the same subblobs of each blob, divide them into the same components,
and have the same edges (`toSource_eq_iff`).  So the correspondence of meanings, `setMeans_iff_exists_ordMeans`, holds
of every Harel higraph on `Fin n` and every model of it with finite extensions (`exists_ordMeans_presentation`).

The ordered meaning reads more than the source.  It does not depend on the numbers that label the components: with the
same lists of subblobs and the same components it is the same (`ordMeans_iff_of_sub_eq`).  It does depend on the order
of the lists: listing the two components of one blob in the other order keeps the source and changes the ordered
meaning (`Examples.TwoOrders.same_source_ordMeans_ne`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel

open Cascade.FinHigraph
open Cascade.PriorArt.Harel (Higraph Model SetMeans atoms)

theorem higraph_ext {B : Type} {K K' : Higraph B} (hσ : K.σ = K'.σ)
    (hπ : ∀ x y z (hy : y ∈ K.σ x) (hz : z ∈ K.σ x) (hy' : y ∈ K'.σ x) (hz' : z ∈ K'.σ x),
      K.π x ⟨y, hy⟩ ⟨z, hz⟩ ↔ K'.π x ⟨y, hy'⟩ ⟨z, hz'⟩)
    (hE : K.E = K'.E) : K = K' := by
  obtain ⟨σ, π, E⟩ := K
  obtain ⟨σ', π', E'⟩ := K'
  subst hσ hE
  have : π = π' := funext fun x => Setoid.ext fun a b => hπ x a.1 b.1 a.2 b.2 a.2 b.2
  rw [this]

theorem toSource_eq_iff {n : ℕ} (H H' : FinHigraph n) :
    toSource H = toSource H' ↔ (∀ x y, y ∈ H.sub x ↔ y ∈ H'.sub x) ∧
      (∀ x, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y = H.comp x z ↔ H'.comp x y = H'.comp x z) ∧
      ∀ e, e ∈ H.edge ↔ e ∈ H'.edge := by
  constructor
  · intro h
    have hs x y : y ∈ H.sub x ↔ y ∈ H'.sub x := iff_of_eq (congrArg (fun K : Higraph (Fin n) => y ∈ K.σ x) h)
    refine ⟨hs, fun x y hy z hz => ?_, fun e => iff_of_eq (congrArg (fun K : Higraph (Fin n) => e ∈ K.E) h)⟩
    have key (K K' : Higraph (Fin n)) (e : K = K') (hy : y ∈ K.σ x) (hz : z ∈ K.σ x) (hy' : y ∈ K'.σ x)
        (hz' : z ∈ K'.σ x) : K.π x ⟨y, hy⟩ ⟨z, hz⟩ ↔ K'.π x ⟨y, hy'⟩ ⟨z, hz'⟩ := by subst e; rfl
    exact key _ _ h hy hz ((hs x y).1 hy) ((hs x z).1 hz)
  · rintro ⟨hs, hc, he⟩
    exact higraph_ext (funext fun x => Set.ext (hs x)) (fun x y z hy hz _ _ => hc x y hy z hz) (Set.ext he)

theorem toSource_surjective (n : ℕ) : Function.Surjective (toSource : FinHigraph n → Higraph (Fin n)) := by
  classical
  intro K
  have hf x : ∃ f : Quotient (K.π x) → ℕ, Function.Injective f :=
    let ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (K.π x))
    ⟨fun q => e q, Fin.val_injective.comp e.injective⟩
  choose f hf using hf
  refine ⟨⟨fun x => (Set.toFinite (K.σ x)).toFinset.toList,
    fun x y => if h : y ∈ K.σ x then f x (Quotient.mk (K.π x) ⟨y, h⟩) else 0, (Set.toFinite K.E).toFinset.toList⟩,
    higraph_ext ?_ (fun x y z _ _ hy hz => ?_) ?_⟩
  · funext x; ext y; simp [toSource]
  · change dite _ _ _ = dite _ _ _ ↔ _
    rw [dite_eq_left hy, dite_eq_left hz, (hf x).eq_iff]
    exact Quotient.eq
  · ext e; simp [toSource]

theorem exists_ordMeans_presentation {n : ℕ} {D : Type} (K : Higraph (Fin n)) (M : Model K D)
    (hM : ∀ a, (M.μ a).Finite) :
    ∃ (H : FinHigraph n) (μ : Fin n → List D), toSource H = K ∧
      ∀ x w, SetMeans K M x w ↔ ∃ v, OrdMeans H μ x v ∧ toSVal v = w := by
  classical
  obtain ⟨H, rfl⟩ := toSource_surjective n K
  let μ : Fin n → List D := fun x => if h : x ∈ atoms (toSource H) then (hM ⟨x, h⟩).toFinset.toList else []
  have mem x (h : x ∈ atoms (toSource H)) d : d ∈ μ x ↔ d ∈ M.μ ⟨x, h⟩ := by simp [μ, h]
  have disj : ∀ x y : Fin n, H.sub x = [] → H.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y := by
    intro x y hx hy hne d hdx hdy
    have ax := (mem_atoms_iff H x).2 hx
    have ay := (mem_atoms_iff H y).2 hy
    exact Set.disjoint_left.1 (M.disjoint ⟨x, ax⟩ ⟨y, ay⟩ fun e => hne (congrArg Subtype.val e))
      ((mem x ax d).1 hdx) ((mem y ay d).1 hdy)
  have hμ : toModel H μ disj = M := by
    obtain ⟨Mμ, Md⟩ := M
    unfold toModel
    congr 1
    funext a; ext d; exact mem a.1 a.2 d
  exact ⟨H, μ, rfl, fun x w => hμ ▸ setMeans_iff_exists_ordMeans H μ disj x w⟩

/-! ## The order of the lists -/

private theorem forall₂_dedup {α : Type} (f g : α → ℕ) (S : List α) (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    ∀ l : List α, (∀ a ∈ l, a ∈ S) →
      List.Forall₂ (fun c d => ∀ y ∈ S, f y = c ↔ g y = d) (l.map f).dedup (l.map g).dedup
  | [], _ => by simp
  | a :: l, hl => by
    have ha := hl a List.mem_cons_self
    have hl' := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ih := forall₂_dedup f g S h l hl'
    have hm : f a ∈ l.map f ↔ g a ∈ l.map g := by
      simp only [List.mem_map]
      exact exists_congr fun b => and_congr_right fun hb => h b (hl' b hb) a ha
    simp only [List.map_cons]
    by_cases hc : f a ∈ l.map f
    · rw [List.dedup_cons_of_mem hc, List.dedup_cons_of_mem (hm.1 hc)]; exact ih
    · rw [List.dedup_cons_of_notMem hc, List.dedup_cons_of_notMem (mt hm.2 hc)]
      exact .cons (fun y hy => h y hy a ha) ih

variable {n : ℕ} {D : Type} {G G' : FinHigraph n} {ν : Fin n → List D}

private theorem ordMeans_of_sub_eq (hs : G.sub = G'.sub)
    (hk : ∀ x, ∀ y ∈ G.sub x, ∀ z ∈ G.sub x, G.comp x y = G.comp x z ↔ G'.comp x y = G'.comp x z)
    {x : Fin n} {v : Value D} (h : OrdMeans G ν x v) : OrdMeans G' ν x v := by
  have hl x : List.Forall₂ (fun c d => ∀ y ∈ G.sub x, G.comp x y = c ↔ G'.comp x y = d) (G.labels x) (G'.labels x) := by
    unfold FinHigraph.labels
    rw [← hs]
    exact forall₂_dedup (G.comp x) (G'.comp x) (G.sub x) (hk x) (G.sub x) fun _ h => h
  have hp x : G'.partitioned x = G.partitioned x := by simp only [FinHigraph.partitioned, (hl x).length_eq]
  induction h using OrdMeans.rec (motive_2 := fun x cs vs _ => ∀ ds,
      List.Forall₂ (fun c d => ∀ y ∈ G.sub x, G.comp x y = c ↔ G'.comp x y = d) cs ds → OrdMeansTup G' ν x ds vs) with
  | atom h hd => exact .atom (hs ▸ h) hd
  | union h1 h2 hy _ ih => exact .union (hs ▸ h1) (by rw [hp]; exact h2) (hs ▸ hy) ih
  | prod h1 _ ih => exact .prod (by rw [hp]; exact h1) (ih _ (hl _))
  | nil =>
    rename_i ds h
    cases h
    exact .nil
  | cons hy _ _ ih1 ih2 =>
    rename_i x y c cs w ws _ _ ds h
    cases h with
    | @cons _ d _ ds' hcd hrest =>
      rw [mem_component_iff] at hy
      refine .cons (y := y) ?_ ih1 (ih2 _ hrest)
      rw [mem_component_iff]
      exact ⟨hs ▸ hy.1, (hcd y hy.1).1 hy.2⟩

theorem ordMeans_iff_of_sub_eq (hs : G.sub = G'.sub)
    (hk : ∀ x, ∀ y ∈ G.sub x, ∀ z ∈ G.sub x, G.comp x y = G.comp x z ↔ G'.comp x y = G'.comp x z)
    {x : Fin n} {v : Value D} : OrdMeans G ν x v ↔ OrdMeans G' ν x v :=
  ⟨ordMeans_of_sub_eq hs hk, ordMeans_of_sub_eq hs.symm fun x y hy z hz => (hk x y (hs ▸ hy) z (hs ▸ hz)).symm⟩

namespace Examples.TwoOrders

/-- The blob `0` with the atomic subblobs `l`, each a component by itself. -/
def H (l : List (Fin 3)) : FinHigraph 3 := ⟨fun x => if x = 0 then l else [], fun _ y => y, []⟩

/-- The extension of `1` is `{true}` and that of `2` is `{false}`. -/
def μ : Fin 3 → List Bool := fun x => if x = 1 then [true] else [false]

theorem same_source_ordMeans_ne :
    toSource (H [1, 2]) = toSource (H [2, 1]) ∧ OrdMeans (H [1, 2]) μ 0 (.tup [.atom true, .atom false]) ∧
      ¬ OrdMeans (H [2, 1]) μ 0 (.tup [.atom true, .atom false]) := by
  refine ⟨(toSource_eq_iff _ _).2 ⟨fun x y => ?_, fun _ _ _ _ _ => .rfl, fun _ => .rfl⟩, .prod (by decide) ?_, ?_⟩
  · by_cases hx : x = 0 <;> simp [H, hx, or_comm]
  · show OrdMeansTup (H [1, 2]) μ 0 [1, 2] _
    exact .cons (y := 1) (by decide) (.atom (by decide) (by decide))
      (.cons (y := 2) (by decide) (.atom (by decide) (by decide)) .nil)
  · intro h
    cases h with
    | union _ h2 _ _ => exact absurd h2 (by decide)
    | prod _ ht =>
      rw [show (H [2, 1]).labels 0 = [2, 1] by decide] at ht
      cases ht with
      | cons hy hv _ =>
        rw [show (H [2, 1]).component 0 2 = [2] by decide, List.mem_singleton] at hy
        subst hy
        cases hv with
        | atom _ hd => exact absurd hd (by decide)
        | union h1 _ _ _ => exact h1 (by decide)

end Examples.TwoOrders

end Cascade.Correspondence.Harel
