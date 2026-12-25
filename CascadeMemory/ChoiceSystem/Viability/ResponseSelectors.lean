import CascadeMemory.ChoiceSystem.Predecessor.Limits
import CascadeMemory.ChoiceSystem.Viability.Countdown
import CascadeMemory.ChoiceSystem.Viability.Invariance

/-!
# The discriminating kernel as a choice system

`Inv` asks for some response to every input.  It is the kernel of one choice system, whose choices are
functions giving an admitted response to each input.  Finite witnesses hold at a state exactly when the
admitted responses to every input include all the admitted responses to some input that has finitely many,
so if this is so at every state of the limit, `Inv` is the limit of its horizons.  Without it the inclusion
can be strict with a single input, where `Inv` is the viability kernel.  Without any input every admitted
state is in `Inv` and none is viable.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability

open FormedPresents
open Predecessor (ChoiceSys P V L Defeats FW)

variable {S X : Type} (T : Sys S X)

/-- A choice is a function selecting an admitted response to every input; its response set is the set of
all the selected responses.  With infinitely many inputs one choice can hold infinitely many responses. -/
def invChoice : ChoiceSys S (X → S) where
  adm := T.adm
  en s f := ∀ x, T.step s x (f x) ∧ f x ∈ T.adm
  resp _ f := Set.range f

variable {T}

theorem P_invChoice {D : Set S} (hD : D ⊆ T.adm) : P (invChoice T) D = preAll T D := by
  ext s
  refine and_congr_right fun _ => ⟨fun ⟨f, hf, hr⟩ x => ⟨f x, (hf x).1, hr ⟨x, rfl⟩⟩, fun h => ?_⟩
  choose f hf hr using h
  exact ⟨f, fun x => ⟨hf x, hD (hr x)⟩, Set.range_subset_iff.2 hr⟩

variable (T)

theorem V_invChoice : V (invChoice T) = Inv T := by
  refine congrArg Set.sUnion (Set.ext fun D => ⟨fun h => ?_, fun h => ?_⟩)
  · have hD : D ⊆ T.adm := fun _ hs => (h hs).1
    exact ⟨hD, fun s hs => ((P_invChoice hD).le (h hs)).2⟩
  · exact fun s hs => (P_invChoice h.1).ge ⟨h.1 hs, h.2 s hs⟩

theorem inv_eq_L_iff : Inv T = L (invChoice T) ↔ L (invChoice T) ⊆ preAll T (L (invChoice T)) := by
  rw [← V_invChoice, Predecessor.V_eq_L_iff,
    P_invChoice (D := L (invChoice T)) (Set.iInter_subset _ 0)]

theorem defeats_invChoice_iff {U : Set S} {s : S} :
    Defeats (invChoice T) U s ↔ ∃ x, {t ∈ T.adm | T.step s x t} ⊆ U := by
  constructor
  · contrapose!
    intro h hU
    choose f hf hfU using fun x => Set.not_subset.1 (h x)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hU f fun x => (hf x).symm
    exact hfU x hx
  · exact fun ⟨x, hx⟩ f hf => ⟨f x, ⟨x, rfl⟩, hx (hf x).symm⟩

theorem fw_invChoice_iff (s : S) : FW (invChoice T) s ↔
    ∀ x, ∃ x', {t ∈ T.adm | T.step s x' t}.Finite ∧
      {t ∈ T.adm | T.step s x' t} ⊆ {t ∈ T.adm | T.step s x t} := by
  constructor
  · intro h x
    obtain ⟨F, hFU, hF⟩ := h _ ((defeats_invChoice_iff T).2 ⟨x, subset_rfl⟩)
    obtain ⟨x', hx'⟩ := (defeats_invChoice_iff T).1 hF
    exact ⟨x', F.finite_toSet.subset hx', hx'.trans hFU⟩
  · intro h U hU
    obtain ⟨x, hx⟩ := (defeats_invChoice_iff T).1 hU
    obtain ⟨x', hfin, hx'⟩ := h x
    exact ⟨hfin.toFinset, by simpa using hx'.trans hx,
      (defeats_invChoice_iff T).2 ⟨x', by simp⟩⟩

theorem P_invChoice_of_unique [Unique X] : P (invChoice T) = P (viabChoice T) := by
  ext D s
  rw [mem_P_viabChoice_iff]
  refine and_congr_right fun _ => ⟨fun ⟨f, hf, hr⟩ => ⟨_, _, (hf default).1, (hf default).2, hr ⟨_, rfl⟩⟩, ?_⟩
  rintro ⟨x, t, hst, ht, htD⟩
  exact ⟨fun _ => t, fun y => ⟨Subsingleton.elim x y ▸ hst, ht⟩, Set.range_subset_iff.2 fun _ => htD⟩

theorem inv_ne_L :
    Inv Examples.InfiniteBranching.T ≠ L (invChoice Examples.InfiniteBranching.T) := by
  have h := fun A => congrArg (· A) (P_invChoice_of_unique Examples.InfiniteBranching.T)
  rw [← V_invChoice, Predecessor.V_eq_preimage_of_comm (N := viabChoice _) id h,
    Predecessor.L_eq_preimage (M := invChoice _) (N := viabChoice _) id rfl h]
  exact Examples.InfiniteBranching.viab_ne_iInter

theorem inv_eq_adm_of_isEmpty [IsEmpty X] : Inv T = T.adm ∧ V (viabChoice T) = ∅ :=
  ⟨(inv_domain T).1.antisymm fun _ hs => ⟨T.adm, ⟨subset_rfl, fun _ _ x => isEmptyElim x⟩, hs⟩,
    Set.eq_empty_of_forall_notMem fun _ hs => isEmptyElim (exists_step_of_mem_V T hs).choose⟩

end Cascade.ChoiceSystem.Viability
