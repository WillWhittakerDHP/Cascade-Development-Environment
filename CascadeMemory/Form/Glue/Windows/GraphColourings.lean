import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Colourings as wholes

The windows are the edges of a graph and each local set asks for different colours at the two ends.  With at least
two colours this family is compatible (`differ_compatible`), its wholes are the proper colourings (`mem_wholes_iff`),
and if the graph has an edge it is exactly realized iff a proper colouring exists (`exactlyRealized_iff_colouring`).
The windows are directed by inclusion iff there is at most one edge (`directed_window_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.GraphColourings

open JoinDependency ExactRealization

variable {P C : Type} (G : SimpleGraph P)

/-- The two ends of an edge. -/
def window (d : G.edgeSet) : Set P := {p | p ∈ d.1}

/-- The two ends of an edge have different colours. -/
def differ (d : G.edgeSet) : Set (window G d → C) := {x | Function.Injective x}

theorem differ_compatible [Nontrivial C] : PairwiseCompatible (V := fun _ => C) (window G) (differ G) := by
  classical
  refine Agreement.Rejoining.Factorization.pairwiseCompatible_of_agree fun d d' x hx => ?_
  by_cases hd : d = d'
  · subst hd
    exact ⟨x, hx, fun _ _ _ => rfl⟩
  -- distinct edges share at most one end `r`, and the other end takes another colour
  obtain ⟨r, hr', only⟩ : ∃ r ∈ window G d', ∀ q ∈ window G d, q ∈ window G d' → q = r := by
    by_cases h : ∃ r ∈ window G d, r ∈ window G d'
    · obtain ⟨r, hr, hr'⟩ := h
      exact ⟨r, hr', fun q hq hq' => by_contra fun hne => hd (Subtype.ext
        (((Sym2.mem_and_mem_iff hne).1 ⟨hq, hr⟩).trans ((Sym2.mem_and_mem_iff hne).1 ⟨hq', hr'⟩).symm))⟩
    · exact ⟨_, Sym2.out_fst_mem d'.1, fun q hq hq' => (h ⟨q, hq, hq'⟩).elim⟩
  obtain ⟨a, ha⟩ : ∃ a, ∀ h : r ∈ window G d, a = x ⟨r, h⟩ := by
    by_cases h : r ∈ window G d
    exacts [⟨x ⟨r, h⟩, fun _ => rfl⟩, ⟨Classical.arbitrary C, fun h' => (h h').elim⟩]
  obtain ⟨b, hb⟩ := exists_ne a
  refine ⟨fun q => if q.1 = r then a else b, fun q q' h => Subtype.ext ?_, fun q hq hq' => ?_⟩
  · by_cases h1 : q.1 = r <;> by_cases h2 : q'.1 = r <;> simp only [h1, h2, if_true, if_false] at h
    exacts [h1.trans h2.symm, (hb h.symm).elim, (hb h).elim,
      ((Sym2.mem_iff.1 (show q'.1 ∈ s(q.1, r) from
        (Sym2.mem_and_mem_iff h1).1 ⟨q.2, hr'⟩ ▸ q'.2)).resolve_right h2).symm]
  · obtain rfl := only q hq hq'
    simpa using ha hq

theorem mem_wholes_iff (g : P → C) :
    g ∈ canon (V := fun _ => C) Set.univ (window G) (differ G) ↔ ∀ u v, G.Adj u v → g u ≠ g v := by
  refine ⟨fun h u v huv e => huv.ne ?_, fun h => ⟨trivial, ?_⟩⟩
  · exact congrArg Subtype.val (@h.2 ⟨s(u, v), huv⟩ ⟨u, by simp [window]⟩ ⟨v, by simp [window]⟩ e)
  · rintro ⟨d, hd⟩ ⟨p, hp⟩ ⟨q, hq⟩ e
    by_contra hne
    have hne : p ≠ q := fun h => hne (Subtype.ext h)
    obtain rfl := (Sym2.mem_and_mem_iff hne).1 ⟨hp, hq⟩
    exact h p q hd e

theorem exactlyRealized_iff_colouring [Nontrivial C] (hG : G ≠ ⊥) :
    ExactlyRealized (V := fun _ => C) (window G) (differ G) ↔ Nonempty (G.Coloring C) := by
  classical
  obtain ⟨u₀, v₀, h₀⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hG
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne C
    obtain ⟨g, hg, -⟩ := h ⟨s(u₀, v₀), h₀⟩ (fun q => if q.1 = u₀ then a else b) fun ⟨q, hq⟩ ⟨q', hq'⟩ e => by
      obtain rfl | rfl := Sym2.mem_iff.1 hq <;> obtain rfl | rfl := Sym2.mem_iff.1 hq' <;>
        simp_all [h₀.ne', eq_comm]
    exact ⟨.mk g fun {u v} => (mem_wholes_iff G g).1 ⟨trivial, hg⟩ u v⟩
  · rintro ⟨c⟩ ⟨d, hd⟩ x hx
    induction d with | _ u v =>
    -- permute the colours so that the edge is coloured as `x` asks
    have hx' : x ⟨u, by simp [window]⟩ ≠ x ⟨v, by simp [window]⟩ := fun e =>
      SimpleGraph.Adj.ne hd (congrArg Subtype.val (hx e))
    obtain ⟨τ, h1, h2⟩ : ∃ τ : Equiv.Perm C, τ (c u) = x ⟨u, by simp [window]⟩ ∧ τ (c v) = x ⟨v, by simp [window]⟩ := by
      let s := Equiv.swap (c u) (x ⟨u, by simp [window]⟩)
      have hs : s (c u) = x ⟨u, by simp [window]⟩ := Equiv.swap_apply_left _ _
      refine ⟨s.trans (Equiv.swap (s (c v)) (x ⟨v, by simp [window]⟩)), ?_, by simp⟩
      rw [Equiv.trans_apply, hs]
      exact Equiv.swap_apply_of_ne_of_ne (hs ▸ fun e => c.valid hd (s.injective e)) hx'
    refine ⟨fun p => τ (c p), ((mem_wholes_iff G _).2 fun u v h e => c.valid h (τ.injective e)).2, ?_⟩
    funext ⟨p, hp⟩
    obtain rfl | rfl := Sym2.mem_iff.1 hp
    exacts [h1, h2]

theorem directed_window_iff : Directed (· ⊆ ·) (window G) ↔ Subsingleton G.edgeSet := by
  have key : ∀ a b, window G a ⊆ window G b → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    induction a with | _ u v =>
    exact Subtype.ext ((Sym2.mem_and_mem_iff (SimpleGraph.Adj.ne ha)).1
      ⟨hab (by simp [window]), hab (by simp [window])⟩).symm
  refine ⟨fun h => ⟨fun d d' => ?_⟩, fun _ d d' =>
    ⟨d, subset_rfl, (congrArg (window G) (Subsingleton.elim d' d)).subset⟩⟩
  obtain ⟨k, h, h'⟩ := h d d'
  rw [key d k h, key d' k h']

end Cascade.Form.Glue.Windows.GraphColourings
