import COMMISSIONS.«B3-A03».identity.Identity

namespace CascadeRecovery.A03
open CascadeResearch.Identity

variable {H K S : Type} {sub : K → Bool}

def flagSetoid (F : Flags H K) (hc : Coupled sub F) : Setoid H where
  r x y := F.same x y = true
  iseqv := ⟨hc.refl, fun {x y} => hc.symm x y, fun {x y z} => hc.trans x y z⟩

/-- The Nat token budget applies to identity classes. -/
theorem realizable_iff_class_embedding (F : Flags H K) (hc : Coupled sub F) :
    (∃ c : Case H K, view sub c = F) ↔ Nonempty (Quotient (flagSetoid F hc) ↪ Nat) := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    let qcode : Quotient (flagSetoid (view sub c) hc) → Nat :=
      Quotient.lift c.σ (by intro a b hab; exact of_decide_eq_true hab)
    refine ⟨⟨qcode, ?_⟩⟩
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        apply Quotient.sound
        exact decide_eq_true h
  · rintro ⟨j⟩
    let code : H → Nat := fun h => j (Quotient.mk (flagSetoid F hc) h)
    have eqc (h h' : H) : code h = code h' ↔ F.same h h' = true := by
      constructor
      · intro e
        exact Quotient.exact (j.injective e)
      · intro e
        exact congrArg j (Quotient.sound e)
    let v : K → Nat → Bool := fun k n =>
      if p : ∃ h : H, code h = n then F.val k (Classical.choose p) else false
    let c : Case H K := ⟨code, v, F.val⟩
    refine ⟨c, ?_⟩
    cases F with
    | mk same val =>
      simp only [view, Flags.mk.injEq]
      constructor
      · funext h h'
        change decide (code h = code h') = same h h'
        cases e : same h h' <;> simp_all
      · funext k h
        change (if sub k then v k (code h) else val k h) = val k h
        cases hk : sub k
        · rfl
        · simp only [ite_true]
          have p : ∃ h' : H, code h' = code h := ⟨h,rfl⟩
          simp only [v, dite_eq_left p]
          exact hc.cong k hk _ _ ((eqc _ _).1 (Classical.choose_spec p))

theorem merged_family_preimage (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S) :
    famD sub (mergeQ ρ Q) acc = (precomp ρ) ⁻¹' famD sub Q acc := by
  ext c
  constructor
  · exact precomp_mem_of_merged
  · intro h
    apply mem_famD.2
    intro e he hs
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact (satD_rename ρ c e0.claim).2 (mem_famD.1 h e0 he0 hs)


/-- Translating the old query through precomposition keeps every handle-level answer. -/
theorem field_of_translated_merge {A : Type} (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD sub Q acc, Encodes sub ρ c) (q : Flags H K → A) :
    Cascade.Answer.Field (famD sub Q acc) (q ∘ view sub) =
      Cascade.Answer.Field (famD sub (mergeQ ρ Q) acc) ((q ∘ view sub) ∘ precomp ρ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, hc, rfl⟩
    have h := hid c hc
    have hv : view sub (precomp ρ c) = view sub c := by
      simp only [view, Flags.mk.injEq]
      constructor
      · funext x y
        simp [precomp, (h x).1, (h y).1]
      · funext k x
        cases hk : sub k
        · simpa [Case.at, precomp, hk] using (h x).2 k hk
        · simp [Case.at, precomp, hk, (h x).1]
    refine ⟨c, ?_, congrArg q hv⟩
    rw [merged_family_preimage]
    exact mem_famD.2 (fun e he hs => (satD_precomp h e.claim).2 (mem_famD.1 hc e he hs))
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨precomp ρ c, precomp_mem_of_merged hc, rfl⟩

/-- The explicit certificates in the historical proof also give a uniform length bound. -/
theorem bounded_coupling_witness (F : Flags H K) (hF : ¬ Coupled sub F) :
    ∃ (L : List (Claim H K)) (κ : Claim H K),
      L.length ≤ 2 ∧ (∃ c : Case H K, ∀ x ∈ L, satD sub c x) ∧ (∀ x ∈ L, satA F x) ∧ satA F κ ∧
      ∀ c : Case H K, (∀ x ∈ L, satD sub c x) → ¬ satD sub c κ := by
  let c₀ (f : K → Bool) : Case H K := ⟨fun _ => 0, fun k _ => f k, fun k _ => f k⟩
  have same₀ : ∀ f h h', satD sub (c₀ f) (.same h h') := fun _ _ _ => rfl
  by_cases hr : ∀ h, F.same h h = true
  · by_cases hs : ∀ h h', F.same h h' = true → F.same h' h = true
    · by_cases ht : ∀ h h' h'', F.same h h' = true → F.same h' h'' = true →
          F.same h h'' = true
      · by_cases hc : ∀ k, sub k = true → ∀ h h', F.same h h' = true → F.val k h = F.val k h'
        · exact absurd ⟨hr, hs, ht, hc⟩ hF
        · push Not at hc
          obtain ⟨k, hk, h, h', e, ne⟩ := hc
          refine ⟨[.same h h', .attr h k (F.val k h)], .attr h' k (F.val k h'),
            by simp, ⟨c₀ (fun _ => F.val k h), ?_⟩, ?_, rfl, ?_⟩
          · intro x hx; simp at hx
            rcases hx with rfl | rfl
            · exact same₀ _ _ _
            · simp [satD, Case.at, hk, c₀]
          · simp [satA, e]
          · intro c hc h3
            have e1 := hc (.same h h') (by simp)
            have e2 := hc (.attr h k (F.val k h)) (by simp)
            simp only [satD, Case.at, hk, ite_true] at e1 e2 h3
            rw [e1] at e2; exact ne (e2.symm.trans h3)
      · push Not at ht
        obtain ⟨h, h', h'', e1, e2, e3⟩ := ht
        refine ⟨[.same h h', .same h' h''], .apart h h'', by simp, ⟨c₀ (fun _ => true), ?_⟩, ?_,
          by simp [satA, e3], ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact same₀ _ _ _
        · simp [satA, e1, e2]
        · intro c hc d
          have a := hc (.same h h') (by simp)
          have b := hc (.same h' h'') (by simp)
          simp only [satD] at a b d
          exact d (a.trans b)
    · push Not at hs
      obtain ⟨h, h', e1, e2⟩ := hs
      refine ⟨[.same h h'], .apart h' h, by simp, ⟨c₀ (fun _ => true), ?_⟩, by simp [satA, e1],
        by simp [satA, e2], ?_⟩
      · intro x hx; simp at hx; subst hx; exact same₀ _ _ _
      · intro c hc d
        have a := hc (.same h h') (by simp)
        simp only [satD] at a d
        exact d a.symm
  · push Not at hr
    obtain ⟨h, e⟩ := hr
    refine ⟨[], .apart h h, by simp, ⟨c₀ (fun _ => true), by simp⟩, by simp, by simp [satA, e], ?_⟩
    intro c _ d
    exact (d rfl).elim

end CascadeRecovery.A03
