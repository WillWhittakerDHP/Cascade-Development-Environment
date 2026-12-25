import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# Choices that depend on an observation

An observation `o : S → O` restricts what the chooser may use.

* One choice for a fixed information class (`pooled`): again a choice system on the same states.
* One choice for each observation, over the states of a set `D` only: `D` is then kept by a policy
  `O → C` (`exists_follow_iff`).  Such sets are not closed under union, so there is no greatest one
  (`Examples.Hidden.not_union_closed`); the states they cover are the union over policies of the
  kernels of `follow`, each equal to its own finite-horizon limit (`V_follow_eq_L`).  With finitely
  many observations and choices, that union is also the limit of the states covered at each horizon.
* A choice that may use the whole history of observations: the kernel of the choice system `beliefs`
  on sets of possible states (`mem_V_beliefs_iff`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

section

variable {S C O : Type} (M : ChoiceSys S C) (o : S → O)

/-- At `s` the choice must be enabled at every state `r`-related to `s`, and answers for the responses
at all of them. -/
def pooled (r : S → S → Prop) : ChoiceSys S C where
  adm := M.adm
  en s c := ∀ t, r s t → M.en t c
  resp s c := ⋃ t, ⋃ _ : r s t, M.resp t c

theorem mem_P_pooled_iff (r : S → S → Prop) (D : Set S) (s : S) :
    s ∈ P (pooled M r) D ↔ s ∈ M.adm ∧ ∃ c, ∀ t, r s t → M.en t c ∧ M.resp t c ⊆ D := by
  simp only [P, pooled, OrderHom.coe_mk, Set.mem_setOf_eq, Set.iUnion_subset_iff, forall_and]

/-- The system in which the choice at `s` is the one that `π` assigns to its observation. -/
def follow (π : O → C) : ChoiceSys S C := { M with en := fun s c => c = π (o s) ∧ M.en s c }

theorem exists_follow_iff (D : Set S) : (∃ π, D ⊆ P (follow M o π) D) ↔
    D ⊆ M.adm ∧ ∀ v, ∃ c, ∀ s ∈ D, o s = v → M.en s c ∧ M.resp s c ⊆ D := by
  constructor
  · rintro ⟨π, h⟩
    refine ⟨h.trans (P_sub_adm _ D), fun v => ⟨π v, ?_⟩⟩
    rintro s hs rfl
    obtain ⟨-, _, ⟨rfl, hc⟩, hr⟩ := h hs
    exact ⟨hc, hr⟩
  · rintro ⟨ha, h⟩
    choose π hπ using h
    exact ⟨π, fun s hs => ⟨ha hs, _, ⟨rfl, (hπ _ s hs rfl).1⟩, (hπ _ s hs rfl).2⟩⟩

theorem V_follow_eq_L (π : O → C) : V (follow M o π) = L (follow M o π) :=
  V_eq_L_of_finiteBasis _ fun s hs => by
    obtain ⟨-, _, ⟨rfl, hc⟩, -⟩ := Set.mem_iInter.1 hs 1
    refine ⟨{π (o s)}, by simpa [follow], ?_⟩
    rintro _ ⟨rfl, -⟩
    exact ⟨π (o s), by simp, subset_rfl⟩

theorem iUnion_V_follow_eq [Finite O] [Finite C] :
    ⋃ π, V (follow M o π) = ⋂ n, ⋃ π, iter (follow M o π) n := by
  refine (Set.iUnion_subset fun π => Set.subset_iInter fun n =>
    (V_sub_iter _ n).trans (Set.subset_iUnion_of_subset π subset_rfl)).antisymm fun s hs => ?_
  simp only [Set.mem_iInter, Set.mem_iUnion] at hs
  choose f hf using hs
  obtain ⟨π, hπ⟩ := Finite.exists_infinite_fiber f
  refine Set.mem_iUnion.2 ⟨π, V_follow_eq_L M o π ▸ Set.mem_iInter.2 fun n => ?_⟩
  obtain ⟨m, rfl, hnm⟩ := (Set.infinite_coe_iff.1 hπ).exists_gt n
  exact iter_antitone _ hnm.le (hf m)

/-- The system on sets of possible states.  A choice must be enabled at every possible state, and
answers for every observation `v` that may follow; what is then possible is what the choice can lead
to and `v` allows. -/
def beliefs : ChoiceSys (Set S) C where
  adm := {B | B ⊆ M.adm}
  en B c := ∀ s ∈ B, M.en s c
  resp B c := Set.range fun v => {t | o t = v ∧ ∃ s ∈ B, t ∈ M.resp s c}

/-- What is possible after a history of observations (latest first), when `σ` chooses on histories. -/
def after (σ : List O → C) (B : Set S) : List O → Set S
  | [] => B
  | v :: h => {t | o t = v ∧ ∃ s ∈ after σ B h, t ∈ M.resp s (σ h)}

theorem mem_V_beliefs_iff (B : Set S) : B ∈ V (beliefs M o) ↔
    ∃ σ : List O → C, ∀ h, after M o σ B h ⊆ M.adm ∧ ∀ s ∈ after M o σ B h, M.en s (σ h) := by
  classical
  constructor
  · intro hB
    have hV : ∀ B ∈ V (beliefs M o), B ∈ P (beliefs M o) (V (beliefs M o)) :=
      fun _ h => (P _).map_gfp.ge h
    obtain ⟨-, c₀, -⟩ := hV B hB
    let κ : Set S → C := fun B => if h : B ∈ V (beliefs M o) then (hV B h).2.choose else c₀
    have hκ : ∀ B ∈ V (beliefs M o), (∀ s ∈ B, M.en s (κ B)) ∧
        (beliefs M o).resp B (κ B) ⊆ V (beliefs M o) := fun B h => by
      simp only [κ, dif_pos h]; exact (hV B h).2.choose_spec
    let b : List O → Set S :=
      List.rec B fun v _ b => {t | o t = v ∧ ∃ s ∈ b, t ∈ M.resp s (κ b)}
    have hb : ∀ h, after M o (fun h => κ (b h)) B h = b h := fun h => by
      induction h with
      | nil => rfl
      | cons v h ih => simp only [after, ih, b]
    have hbV : ∀ h, b h ∈ V (beliefs M o) := fun h => by
      induction h with
      | nil => exact hB
      | cons v h ih => exact (hκ _ ih).2 ⟨v, rfl⟩
    exact ⟨fun h => κ (b h), fun h => hb h ▸ ⟨(hV _ (hbV h)).1, (hκ _ (hbV h)).1⟩⟩
  · rintro ⟨σ, hσ⟩
    refine (P (beliefs M o)).le_gfp (a := Set.range (after M o σ B)) ?_ ⟨[], rfl⟩
    rintro _ ⟨h, rfl⟩
    exact ⟨(hσ h).1, σ h, (hσ h).2, by rintro _ ⟨v, rfl⟩; exact ⟨v :: h, rfl⟩⟩

end

namespace Examples.Hidden

/-- Two states, each kept only by the choice that names it. -/
def M : ChoiceSys Bool Bool := ⟨Set.univ, fun s c => c = s, fun s _ => {s}⟩

theorem not_union_closed : (∀ s, ∃ π, {s} ⊆ P (follow M (fun _ => ()) π) {s}) ∧
    ¬ ∃ π, Set.univ ⊆ P (follow M (fun _ => ()) π) Set.univ := by
  simp only [exists_follow_iff]
  simp [M]

end Examples.Hidden

end Cascade.ChoiceSystem.Predecessor
