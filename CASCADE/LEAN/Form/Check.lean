import Form.Pres

/-!
# Form.Check — an executable admissibility checker, proved equal to `Completes`

`completesB` decides whether a *given* complete structure is admitted by a presentation
(`completesB_iff`), and `ansB` decides the route question in one given complete structure
(`ansB_iff`).  They are used to check hand-built reference structures and countermodels
against partial presentations; they are never the answering procedure (which receives only the
presentation).
-/

namespace Form.Pres
variable (P : Pres)

def completesB (G : Comp) : Bool :=
  G.E.all (fun e => decide (e.1 ∈ G.leaves) && decide (e.2 ∈ G.leaves)) &&
  G.leaves.all (fun a => match G.owner a with
    | none => true
    | some o => P.isHolder o && (!P.isPoint o || a == o)) &&
  P.refs.all (fun x => decide (x ∈ P.unsettled) || G.leaves.any (fun a => P.denB G x a)) &&
  G.E.all (fun e => P.lic (G.owner e.1) (G.owner e.2)) &&
  P.known.all (fun e => G.E.any (fun f => P.denB G e.1 f.1 && P.denB G e.2 f.2))

theorem completesB_iff (G : Comp) : P.completesB G = true ↔ P.Completes G := by
  simp only [completesB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, P.denB_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨fun e he => h1 e he, fun a ha o ho => ?_, fun x hx hm => ?_, h4, fun e he => ?_⟩
    · have := h2 a ha; rw [ho] at this
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      exact ⟨this.1, fun hp => by rcases this.2 with h | h <;> simp_all⟩
    · rcases h3 x hx with h | h; exact absurd h hm; exact h
    · obtain ⟨f, hf, h⟩ := h5 e he
      exact ⟨f, hf, h⟩
  · intro hG
    refine ⟨⟨⟨⟨fun e he => hG.edges e he, fun a ha => ?_⟩, fun x hx => ?_⟩, hG.lic⟩, fun e he => ?_⟩
    · cases ho : G.owner a with
      | none => rfl
      | some o =>
        obtain ⟨h1, h2⟩ := hG.own a ha o ho
        simp only [h1, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
        by_cases hp : P.isPoint o = true
        · exact Or.inr (h2 hp)
        · exact Or.inl (by simpa using hp)
    · by_cases hm : x ∈ P.unsettled
      · exact Or.inl hm
      · exact Or.inr (hG.pres x hx hm)
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      exact ⟨f, hf, by simp [h1, h2]⟩

/-- The route question in one given complete structure. -/
def ansB (G : Comp) (S T : List Nat) (ℓ : Nat) : Bool :=
  routeB G.E (G.leaves.filter (fun a => S.any (fun x => P.denB G x a)))
    (G.leaves.filter (fun a => T.any (fun x => P.denB G x a))) ℓ

theorem ansB_iff {G : Comp} (hG : P.Completes G) (S T : List Nat) (ℓ : Nat) :
    P.ansB G S T ℓ = true ↔ P.Ans G S T ℓ := by
  rw [ansB, routeB_iff]
  unfold Ans
  apply RouteP.congr_on (L := G.leaves) hG.edges
  · intro a ha; simp [ha, P.denB_iff]
  · intro a ha; simp [ha, P.denB_iff]

end Form.Pres

