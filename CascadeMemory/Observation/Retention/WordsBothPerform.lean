import CascadeMemory.Observation.Retention.PartialOperations
import CascadeMemory.Observation.Retention.MixedFixedPoints

/-!
# Comparing states on the words that both can perform

For operations that cannot always be performed, agreement after every word that both states can perform is the greatest
fixed point of one step of refinement (`agreeWhereDefined_eq_gfp`).  When some report exists, a summary answers every
word its state can perform exactly when its kernel lies below that agreement (`partial_summary_iff`).  The step for a
union of repertoires is the meet of the two steps (`partialStep_union`), so agreement for the union is agreement for
both exactly when every operation of either repertoire preserves the latter (`agreeWhereDefined_union_iff`).  One
repertoire suffices when the other commutes with it and acts through the report (`agreeWhereDefined_union_of_commute`;
for operations that can always be performed, `fut_union_of_commute`).

In the example of `agreeWhereDefined_not_trans` two exact summaries, one merging `0` with `1` and the other `1` with
`2`, update themselves wherever the operation can be performed, and no exact summary is coarser than both
(`no_coarsest_partial_summary`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Withdrawal.Ledgers.EntryLedger (Fut)

variable {S Op O : Type} (act : S → Op → Option S) (obs : S → O)

/-- One step of refinement: the reports agree, and each operation of `Ω` possible at both states leads to related
states. -/
def partialStep (Ω : Set Op) : (S → S → Prop) →o (S → S → Prop) where
  toFun R s s' := obs s = obs s' ∧ ∀ o ∈ Ω, ∀ t ∈ act s o, ∀ t' ∈ act s' o, R t t'
  monotone' _ _ h _ _ k := ⟨k.1, fun o ho t ht t' ht' => h _ _ (k.2 o ho t ht t' ht')⟩

theorem partialStep_union (Ω₁ Ω₂ : Set Op) :
    partialStep act obs (Ω₁ ∪ Ω₂) = partialStep act obs Ω₁ ⊓ partialStep act obs Ω₂ := by
  ext R s t
  change (_ ∧ ∀ o ∈ Ω₁ ∪ Ω₂, _) ↔ (_ ∧ _) ∧ _ ∧ _
  simp only [Set.mem_union, or_imp, forall_and]
  tauto

theorem agreeWhereDefined_eq_gfp (Ω : Set Op) : AgreeWhereDefined act obs Ω = (partialStep act obs Ω).gfp := by
  apply le_antisymm
  · refine (partialStep act obs Ω).le_gfp fun s s' h => ⟨h [] (by simp) s rfl s' rfl, fun o ho t ht t' ht' w hw => ?_⟩
    have := h (o :: w) (by simpa [ho] using hw)
    simpa only [List.foldlM_cons, Option.mem_def.1 ht, Option.mem_def.1 ht', Option.bind_eq_bind,
      Option.bind_some] using this
  · intro s s' h w
    have hfix := (partialStep act obs Ω).map_gfp.ge
    induction w generalizing s s' with
    | nil => rintro - _ ⟨⟩ _ ⟨⟩; exact (hfix s s' h).1
    | cons o w ih =>
      intro hw t ht t' ht'
      obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨u', hu', ht'⟩ := Option.bind_eq_some_iff.1 ht'
      exact ih u u' ((hfix s s' h).2 o (hw o (by simp)) u hu u' hu') (fun a ha => hw a (by simp [ha])) t ht t' ht'

variable {act obs}

theorem agreeWhereDefined_union_iff (Ω₁ Ω₂ : Set Op) :
    (∀ s s', AgreeWhereDefined act obs (Ω₁ ∪ Ω₂) s s' ↔
        AgreeWhereDefined act obs Ω₁ s s' ∧ AgreeWhereDefined act obs Ω₂ s s') ↔
      ∀ s s' o, o ∈ Ω₁ ∪ Ω₂ → AgreeWhereDefined act obs Ω₁ s s' → AgreeWhereDefined act obs Ω₂ s s' →
        ∀ t ∈ act s o, ∀ t' ∈ act s' o,
          AgreeWhereDefined act obs Ω₁ t t' ∧ AgreeWhereDefined act obs Ω₂ t t' := by
  have key := gfp_inf_eq_iff (partialStep act obs Ω₁) (partialStep act obs Ω₂)
  rw [← partialStep_union] at key
  simp only [← agreeWhereDefined_eq_gfp] at key
  have l : (AgreeWhereDefined act obs (Ω₁ ∪ Ω₂) =
      AgreeWhereDefined act obs Ω₁ ⊓ AgreeWhereDefined act obs Ω₂) ↔
      ∀ s s', AgreeWhereDefined act obs (Ω₁ ∪ Ω₂) s s' ↔
        AgreeWhereDefined act obs Ω₁ s s' ∧ AgreeWhereDefined act obs Ω₂ s s' := by
    simp [funext_iff, Pi.inf_apply]
  rw [← l, key]
  have obsE : ∀ Ω s s', AgreeWhereDefined act obs Ω s s' → obs s = obs s' :=
    fun Ω s s' h => h [] (by simp) s rfl s' rfl
  constructor
  · intro H s s' o ho h1 h2 t ht t' ht'
    obtain ⟨p1, p2⟩ := H s s' ⟨h1, h2⟩
    exact ho.elim (fun ho => p1.2 o ho t ht t' ht') (fun ho => p2.2 o ho t ht t' ht')
  · intro H s s' ⟨h1, h2⟩
    exact ⟨⟨obsE _ _ _ h1, fun o ho t ht t' ht' => H s s' o (.inl ho) h1 h2 t ht t' ht'⟩,
      ⟨obsE _ _ _ h1, fun o ho t ht t' ht' => H s s' o (.inr ho) h1 h2 t ht t' ht'⟩⟩

theorem partial_summary_iff {K : Type} [Nonempty O] (Ω : Set Op) (κ : S → K) :
    (∃ r : K → List Op → O, ∀ s w, (∀ o ∈ w, o ∈ Ω) → ∀ t ∈ w.foldlM act s, obs t = r (κ s) w) ↔
      ∀ s s', κ s = κ s' → AgreeWhereDefined act obs Ω s s' := by
  classical
  refine ⟨fun ⟨r, hr⟩ s s' hk w hw t ht t' ht' => by rw [hr s w hw t ht, hr s' w hw t' ht', hk], fun h => ?_⟩
  refine ⟨fun k w => if e : ∃ s t, κ s = k ∧ t ∈ w.foldlM act s then obs e.choose_spec.choose else
    Classical.arbitrary O, fun s w hw t ht => ?_⟩
  have e : ∃ s' t, κ s' = κ s ∧ t ∈ w.foldlM act s' := ⟨s, t, rfl, ht⟩
  refine Eq.trans ?_ (dif_pos e).symm
  exact h _ _ e.choose_spec.choose_spec.1.symm w hw t ht _ e.choose_spec.choose_spec.2

theorem agreeWhereDefined_union_of_commute {Ω₁ Ω₂ : Set Op}
    (hc : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂, ∀ x, ∀ y ∈ act x b, ∀ z ∈ act y a, ∃ y' ∈ act x a, z ∈ act y' b)
    (hk : ∀ b ∈ Ω₂, ∀ x y, obs x = obs y → ∀ x' ∈ act x b, ∀ y' ∈ act y b, obs x' = obs y') {s s' : S}
    (h : AgreeWhereDefined act obs Ω₁ s s') : AgreeWhereDefined act obs (Ω₁ ∪ Ω₂) s s' := by
  have move {b : Op} (hb : b ∈ Ω₂) (w : List Op) (hw : ∀ o ∈ w, o ∈ Ω₁) (x : S) :
      ∀ y ∈ act x b, ∀ z ∈ w.foldlM act y, ∃ y' ∈ w.foldlM act x, z ∈ act y' b := by
    induction w generalizing x with
    | nil => rintro y hy _ ⟨⟩; exact ⟨x, rfl, hy⟩
    | cons a w ih =>
      intro y hy z hz
      obtain ⟨u, hu, hz⟩ := Option.bind_eq_some_iff.1 hz
      obtain ⟨v, hv, hu⟩ := hc a (hw a (by simp)) b hb x y hy u hu
      obtain ⟨y', hy', hz⟩ := ih (fun o ho => hw o (by simp [ho])) v u hu z hz
      exact ⟨y', Option.bind_eq_some_iff.2 ⟨v, hv, hy'⟩, hz⟩
  rw [agreeWhereDefined_eq_gfp]
  refine (partialStep act obs (Ω₁ ∪ Ω₂)).le_gfp (a := AgreeWhereDefined act obs Ω₁) (fun x y hxy => ?_) s s' h
  have h1 := hxy
  rw [agreeWhereDefined_eq_gfp] at h1
  have h1 := (partialStep act obs Ω₁).map_gfp.ge x y h1
  rw [← agreeWhereDefined_eq_gfp] at h1
  refine ⟨h1.1, fun o ho t ht t' ht' => ho.elim (fun ho => h1.2 o ho t ht t' ht') fun ho w hw z hz z' hz' => ?_⟩
  obtain ⟨u, hu, hz⟩ := move ho w hw x t ht z hz
  obtain ⟨u', hu', hz'⟩ := move ho w hw y t' ht' z' hz'
  exact hk o ho u u' (hxy w hw u hu u' hu') z hz z' hz'

theorem fut_union_of_commute {act : S → Op → S} {Ω₁ Ω₂ : Set Op}
    (hc : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂, ∀ x, act (act x a) b = act (act x b) a)
    (hk : ∀ b ∈ Ω₂, ∀ x y, obs x = obs y → obs (act x b) = obs (act y b))
    {s s' : S} (h : Fut act obs Ω₁ s s') : Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  rw [← agreeWhereDefined_some] at h ⊢
  exact agreeWhereDefined_union_of_commute (by simpa using hc) (by simpa using hk) h

theorem no_coarsest_partial_summary :
    let act := fun (s : Fin 5) (_ : Unit) => (![some 3, none, some 4, none, none] s : Option (Fin 5))
    let obs := fun s : Fin 5 => decide (s = 3)
    let κ₁ : Fin 5 → Fin 5 := ![0, 0, 2, 3, 4]
    let κ₂ : Fin 5 → Fin 5 := ![0, 1, 1, 3, 4]
    (∀ κ ∈ ({κ₁, κ₂} : Set (Fin 5 → Fin 5)), ∀ s s', κ s = κ s' → AgreeWhereDefined act obs Set.univ s s' ∧
        ∀ o, ∀ t ∈ act s o, ∀ t' ∈ act s' o, κ t = κ t') ∧
      ¬ ∃ (K : Type) (κ : Fin 5 → K), (∀ s s', κ s = κ s' → AgreeWhereDefined act obs Set.univ s s') ∧
        (∀ s s', κ₁ s = κ₁ s' → κ s = κ s') ∧ ∀ s s', κ₂ s = κ₂ s' → κ s = κ s' := by
  intro act obs κ₁ κ₂
  refine ⟨fun κ hκ => ?_, fun ⟨K, κ, h, h₁, h₂⟩ =>
    agreeWhereDefined_not_trans.2.2 (h 0 2 ((h₁ 0 1 rfl).trans (h₂ 1 2 rfl)))⟩
  have hs : ∀ s s', κ s = κ s' → obs s = obs s' ∧ ∀ o, ∀ t ∈ act s o, ∀ t' ∈ act s' o, κ t = κ t' := by
    rcases hκ with rfl | rfl <;> decide
  refine fun s s' e => ⟨?_, (hs s s' e).2⟩
  rw [agreeWhereDefined_eq_gfp]
  exact (partialStep act obs Set.univ).le_gfp (a := fun s s' => κ s = κ s')
    (fun s s' e => ⟨(hs s s' e).1, fun o _ => (hs s s' e).2 o⟩) s s' e

end Cascade.Observation.Retention
