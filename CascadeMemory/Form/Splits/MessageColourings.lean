import CascadeMemory.Form.Splits.BlockProfiles
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Messages for a verdict on admitted states

A partial verdict `T` takes the value `none` at inadmissible states.  At one cut, a message of `u` together with the
whole state `v` determines the verdict on admitted pairs iff it is a proper colouring of the graph `conflict T`
(`exists_decoder_iff`).  If all pairs are admitted, two states conflict exactly when their rows of verdicts differ
(`conflict_adj_iff_of_total`).  Every graph is a conflict graph (`exists_conflict_eq`).

Over a tree of blocks, messages are right on admitted states iff they are a scheme for some total verdict `F` that
extends `T` (`exists_isScheme_iff`).  When each divided block is the disjoint union of finitely many children, the
response profiles of `F` are such a scheme (`isScheme_blockProf`), and every scheme for `F` refines them at each block
of the tree (`IsScheme.refines`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

/-- Two states conflict when some partner admits both, with different verdicts. -/
def conflict {U V O : Type*} (T : U → V → Option O) : SimpleGraph U where
  Adj u u' := ∃ v, ∃ o ∈ T u v, ∃ o' ∈ T u' v, o ≠ o'
  symm := ⟨fun _ _ ⟨v, o, ho, o', ho', h⟩ => ⟨v, o', ho', o, ho, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, ho, _, ho', h⟩ => h (Option.mem_unique ho ho')⟩

theorem exists_decoder_iff {U V O M : Type*} [Nonempty O] (T : U → V → Option O) (m : U → M) :
    (∃ d : M → V → O, ∀ u v, ∀ o ∈ T u v, d (m u) v = o) ↔ ∃ c : (conflict T).Coloring M, ⇑c = m := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨.mk m ?_, rfl⟩
    rintro u u' ⟨v, o, ho, o', ho', h⟩ e
    exact h ((hd u v o ho).symm.trans (e ▸ hd u' v o' ho'))
  · rintro ⟨c, rfl⟩
    refine ⟨fun μ v => if h : ∃ o u, c u = μ ∧ o ∈ T u v then h.choose else Classical.arbitrary O, fun u v o ho => ?_⟩
    have h : ∃ o u', c u' = c u ∧ o ∈ T u' v := ⟨o, u, rfl, ho⟩
    obtain ⟨u', hu, ho'⟩ := h.choose_spec
    simp only [dif_pos h]
    exact by_contra fun hne => c.valid ⟨v, _, ho', o, ho, hne⟩ hu

theorem conflict_adj_iff_of_total {U V O : Type*} {T : U → V → Option O} (hT : ∀ u v, (T u v).isSome) {u u' : U} :
    (conflict T).Adj u u' ↔ T u ≠ T u' := by
  constructor
  · rintro ⟨v, o, ho, o', ho', h⟩ e
    exact h (Option.mem_unique ho (e ▸ ho'))
  · intro h
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hT u v)
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (hT u' v)
    exact ⟨v, o, ho, o', ho', fun e => hv (by rw [ho, ho', e])⟩

theorem exists_conflict_eq {U : Type*} (G : SimpleGraph U) : ∃ T : U → U → Option Bool, conflict T = G := by
  classical
  refine ⟨fun u v => if u = v then some true else if G.Adj u v then some false else none, ?_⟩
  ext u u'
  simp only [conflict, Option.mem_def]
  refine ⟨fun ⟨v, o, ho, o', ho', h⟩ => ?_, fun h => ⟨u, true, by simp, false, by simp [h.symm, h.ne'], by simp⟩⟩
  split_ifs at ho ho' <;> simp_all [G.adj_comm]

theorem exists_isScheme_iff {J O : Type*} [Nonempty O] {Y : J → Type*} (T : (∀ j, Y j) → Option O)
    {kids : Set J → Set (Set J)} {M : Set J → Type*} (m : ∀ S, (∀ j, Y j) → M S) :
    (∃ F : (∀ j, Y j) → O, (∀ y, ∀ o ∈ T y, F y = o) ∧ IsScheme F kids m) ↔
      (∀ S y y', (∀ j ∈ S, y j = y' j) → m S y = m S y') ∧
      (∀ S y y', (kids S).Nonempty → (∀ U ∈ kids S, m U y = m U y') → m S y = m S y') ∧
      ∃ d : M Set.univ → O, ∀ y, ∀ o ∈ T y, d (m Set.univ y) = o := by
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨fun _ _ _ => h.reads, fun _ _ _ => h.combines, ?_⟩
    obtain ⟨d, hd⟩ := (Function.factorsThrough_iff (g := F) (f := m Set.univ)).1 fun _ _ => h.recovers
    exact ⟨d, fun y o ho => (congrFun hd y).symm.trans (hF y o ho)⟩
  · rintro ⟨hr, hc, d, hd⟩
    exact ⟨_, hd, ⟨hr _ _ _, hc _ _ _, congrArg d⟩⟩

end Cascade.Form.Splits.ProfileTrees
