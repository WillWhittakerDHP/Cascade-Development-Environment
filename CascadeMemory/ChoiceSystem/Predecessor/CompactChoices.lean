import CascadeMemory.ChoiceSystem.Predecessor.Limits
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compactness of the enabled choices

`V = L` exactly when at each state of `L` the enabled choices carry some compact topology in which, for
every horizon, those answered inside that horizon are closed.  If states and choices carry topologies,
the choices a compact one, then closed admission, a closed enabling relation and lower hemicontinuous
responses make every horizon closed, and `V = L`.  For viability it is enough that the constraint set is
compact and the one-step relation closed; neither the states nor the inputs need be compact.
-/

set_option autoImplicit false

open Topology

namespace Cascade.ChoiceSystem.Predecessor

variable {S C : Type} (M : ChoiceSys S C)

theorem V_eq_L_iff_exists_compactSpace : V M = L M ↔ ∀ s ∈ L M,
    ∃ _ : TopologicalSpace {c // M.en s c}, CompactSpace {c // M.en s c} ∧
      ∀ n, IsClosed {c : {c // M.en s c} | M.resp s c ⊆ iter M n} := by
  rw [V_eq_L_iff]
  constructor
  · intro h s hs
    obtain ⟨-, c, hc, hr⟩ := h hs
    let : TopologicalSpace {c // M.en s c} :=
      { IsOpen := fun U => ⟨c, hc⟩ ∈ U → U = Set.univ
        isOpen_univ := fun _ => rfl
        isOpen_inter := fun U W hU hW h => by rw [hU h.1, hW h.2, Set.inter_self]
        isOpen_sUnion := fun 𝒰 h ⟨U, hU, hc⟩ =>
          Set.univ_subset_iff.1 (h U hU hc ▸ Set.subset_sUnion_of_mem hU) }
    refine ⟨inferInstance, ⟨isCompact_of_finite_subcover fun U hU h => ?_⟩, fun n => ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h (Set.mem_univ ⟨c, hc⟩))
      exact ⟨{i}, by simp [show U i = Set.univ from hU i hi]⟩
    · exact ⟨fun h => (h (hr.trans (Set.iInter_subset _ n))).elim⟩
  · intro h s hs
    obtain ⟨_, _, hcl⟩ := h s hs
    obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n _ h => Set.Subset.trans h (iter_succ_sub M n))
      (fun n => let ⟨_, c, hc, hr⟩ := Set.mem_iInter.1 hs (n + 1); ⟨⟨c, hc⟩, hr⟩)
      (hcl 0).isCompact hcl
    exact ⟨Set.mem_iInter.1 hs 0, c, c.2, Set.subset_iInter (Set.mem_iInter.1 hc)⟩

theorem V_viabChoice_eq_L_of_isCompact {X : Type} [TopologicalSpace S]
    (T : Viability.FormedPresents.Sys S X)
    (h : ∀ s ∈ L (Viability.FormedPresents.viabChoice T), IsCompact (Viability.succSet T s) ∧
      ∀ n, ∃ Z, IsClosed Z ∧ Viability.succSet T s ∩ Z =
        Viability.succSet T s ∩ iter (Viability.FormedPresents.viabChoice T) n) :
    V (Viability.FormedPresents.viabChoice T) = L (Viability.FormedPresents.viabChoice T) := by
  refine (V_eq_L_iff_exists_compactSpace _).2 fun s hs => ?_
  let f : {c // (Viability.FormedPresents.viabChoice T).en s c} → S := fun c => c.1.2
  have hf : ∀ c, f c ∈ Viability.succSet T s := fun c => ⟨c.2.2, _, c.2.1⟩
  have hr : f '' Set.univ = Viability.succSet T s := by
    ext t
    exact ⟨fun ⟨c, _, h⟩ => h ▸ hf c, fun ⟨ht, x, hx⟩ => ⟨⟨(x, t), hx, ht⟩, trivial, rfl⟩⟩
  refine ⟨.induced f inferInstance, ?_, fun n => ?_⟩
  · let : TopologicalSpace {c // (Viability.FormedPresents.viabChoice T).en s c} :=
      .induced f inferInstance
    exact ⟨(IsInducing.induced f).isCompact_iff.2 (hr ▸ (h s hs).1)⟩
  · obtain ⟨Z, hZ, e⟩ := (h s hs).2 n
    refine isClosed_induced_iff.2 ⟨Z, hZ, Set.ext fun c => ?_⟩
    have := Set.ext_iff.1 e (f c)
    simp only [Set.mem_inter_iff, hf c, true_and] at this
    exact this.trans Set.singleton_subset_iff.symm

theorem isClosed_iter_viabChoice_and_V_eq_L {X : Type} [TopologicalSpace S]
    (T : Viability.FormedPresents.Sys S X) (ha : IsCompact T.adm)
    (hg : IsClosed {p : S × S | ∃ x, T.step p.1 x p.2}) :
    (∀ n, ∃ Z, IsClosed Z ∧ iter (Viability.FormedPresents.viabChoice T) n = T.adm ∩ Z) ∧
      V (Viability.FormedPresents.viabChoice T) = L (Viability.FormedPresents.viabChoice T) := by
  have hi : ∀ n, ∃ Z, IsClosed Z ∧ iter (Viability.FormedPresents.viabChoice T) n = T.adm ∩ Z := by
    intro n
    induction n with
    | zero => exact ⟨Set.univ, isClosed_univ, (Set.inter_univ _).symm⟩
    | succ n ih =>
      obtain ⟨Z, hZ, e⟩ := ih
      have : CompactSpace ↥(T.adm ∩ Z) := isCompact_iff_compactSpace.1 (ha.inter_right hZ)
      refine ⟨_, isClosedMap_fst_of_compactSpace (Y := ↥(T.adm ∩ Z)) _
        (hg.preimage (f := fun p : S × ↥(T.adm ∩ Z) => (p.1, p.2.1)) (by fun_prop)), Set.ext fun s => ?_⟩
      change (_ ∧ _) ↔ _
      rw [e]
      constructor
      · rintro ⟨h, ⟨x, t⟩, ⟨h1, -⟩, h3⟩
        exact ⟨h, (s, ⟨t, h3 rfl⟩), ⟨x, h1⟩, rfl⟩
      · rintro ⟨h, ⟨⟨_, t⟩, ⟨x, h1⟩, rfl⟩⟩
        exact ⟨h, (x, t.1), ⟨h1, t.2.1⟩, Set.singleton_subset_iff.2 t.2⟩
  refine ⟨hi, V_viabChoice_eq_L_of_isCompact T fun s _ =>
    ⟨ha.inter_right (hg.preimage (Continuous.prodMk_right s)), fun n => ?_⟩⟩
  obtain ⟨Z, hZ, e⟩ := hi n
  exact ⟨Z, hZ, by
    rw [e, ← Set.inter_assoc, Set.inter_eq_left.2 (show Viability.succSet T s ⊆ T.adm from fun _ h => And.left h)]⟩

theorem isClosed_iter_and_V_eq_L [TopologicalSpace S] [TopologicalSpace C] [CompactSpace C]
    (ha : IsClosed M.adm) (he : IsClosed {p : S × C | M.en p.1 p.2})
    (hr : LowerHemicontinuous fun p : S × C => M.resp p.1 p.2) :
    (∀ n, IsClosed (iter M n)) ∧ V M = L M := by
  have hsub : ∀ D, IsClosed D → IsClosed {p : S × C | M.resp p.1 p.2 ⊆ D} := fun D hD =>
    isClosed_iff_frequently.2 fun p => hr.frequently p D hD
  have hc : ∀ n, IsClosed (iter M n) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih =>
      convert ha.inter (isClosedMap_fst_of_compactSpace _ (he.inter (hsub _ ih))) using 1
      ext s
      exact ⟨fun ⟨hs, c, h⟩ => ⟨hs, (s, c), h, rfl⟩, by rintro ⟨hs, ⟨_, c⟩, h, rfl⟩; exact ⟨hs, c, h⟩⟩
  refine ⟨hc, (V_eq_L_iff_exists_compactSpace M).2 fun s _ => ⟨inferInstance, ?_, fun n => ?_⟩⟩
  · exact isCompact_iff_compactSpace.1 (he.preimage (Continuous.prodMk_right s)).isCompact
  · exact (hsub _ (hc n)).preimage ((Continuous.prodMk_right s).comp continuous_subtype_val)

end Cascade.ChoiceSystem.Predecessor
