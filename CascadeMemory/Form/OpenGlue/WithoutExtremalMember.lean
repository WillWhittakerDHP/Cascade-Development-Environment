import Form.OpenGlue.Extremal

/-!
# Families of completions without an extremal member

Under the disjunctive evidence of `Alternatives` (the outside is one of two scopes), no admitted completion has every
excursion of the admitted ones (`Alternatives.no_top`).  For the unresolved presentation of `Unresolved`, no relation
between single referents at each bound gives the certain answers to the route questions between lists of referents
(`Unresolved.no_single_reading`).
-/

set_option autoImplicit false

namespace Form.Pres.Open

theorem Alternatives.no_top : ¬ ∃ G, (RA.Completes G ∨ RB.Completes G) ∧
    ∀ G', (RA.Completes G' ∨ RB.Completes G') → ∀ k a b, CAB.exc (CAB.out G') k a b → CAB.exc (CAB.out G) k a b := by
  have key : ∀ {P : Pres} {G : Comp} {a b : ℕ}, P.Completes G → (∀ o, P.isHolder o = true → P.isPoint o = true) →
      CAB.exc (CAB.out G) 1 a b → P.lic (some a) (some b) = true := by
    rintro P G a b hG hp ⟨ha, hb, -, w⟩
    have own : ∀ c, CAB.FaceLeaf (CAB.out G) c → G.owner c = some c := fun c hc => by
      obtain ⟨hl, hs⟩ := (CAB.faceLeaf_out_iff G c).1 hc
      cases h : G.owner c with
      | none => simp [Cut.cls, h] at hs
      | some o => have := hG.own c hl o h; rw [this.2 (hp o this.1)]
    cases w with
    | cons h w =>
      cases w
      have := hG.lic _ h.1
      rwa [own a ha, own b hb] at this
  have pts : ∀ {P : Pres}, (∀ o ∈ P.refs, P.isHolder o = true → P.isPoint o = true) →
      ∀ o, P.isHolder o = true → P.isPoint o = true := fun h o ho => h o (Pres.mem_refs_of_isHolder _ ho) ho
  rintro ⟨G, h, hG⟩
  have hA := hG _ (.inl (RA.top_completes (by decide) (by decide))) _ _ _ excursion_A
  have hB := hG _ (.inr (RB.top_completes (by decide) (by decide))) _ _ _ excursion_B
  rcases h with h | h
  · exact absurd (key h (pts (by decide)) hB) (by decide)
  · exact absurd (key h (pts (by decide)) hA) (by decide)

theorem Unresolved.no_single_reading : ¬ ∃ reach : ℕ → ℕ → ℕ → Prop, ∀ S T ℓ,
    (∀ G, R.Completes G → R.Ans G S T ℓ) ↔ ∃ x ∈ S, ∃ y ∈ T, reach ℓ x y := by
  rintro ⟨reach, h⟩
  obtain ⟨x, hx, y, hy, hr⟩ := (h [1] [2, 3] 4).1 determined_yes_or
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  subst hx
  rcases hy with rfl | rfl
  · exact no_to_2 ((h [1] [2] 4).2 ⟨1, by simp, 2, by simp, hr⟩ _ G2_completes)
  · exact no_to_3 ((h [1] [3] 4).2 ⟨1, by simp, 3, by simp, hr⟩ _ G1_completes)

end Form.Pres.Open
