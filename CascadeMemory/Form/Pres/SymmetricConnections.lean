import Form.Witness

/-!
# Completions with symmetric or transitive connections

Let containment be sound, known connections resolved and licensing symmetric.  Among the completions whose connections
are symmetric, one lacks a route exactly when the bottom with every connection also reversed lacks it
(`symmetric_possNo_iff`), and one has it exactly when some completion has it, that is when the presentation is
consistent and the unchanged top has it (`symmetric_possYes_iff`).

The top need not have transitive connections, and then it does not decide which routes are possible among the
completions that have them (`transitive_loses_top`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P : Pres}

/-- `G` with the connections `F` added. -/
def addEdges (G : Comp) (F : List Edge) : Comp := ⟨G.leaves, G.owner, G.E ++ F⟩

theorem addEdges_completes {G : Comp} (hG : P.Completes G) {F : List Edge}
    (hF : ∀ e ∈ F, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves ∧ P.lic (G.owner e.1) (G.owner e.2) = true) :
    P.Completes (addEdges G F) where
  edges e he := (List.mem_append.1 he).elim (hG.edges e) fun h => ⟨(hF e h).1, (hF e h).2.1⟩
  own := hG.own
  pres := hG.pres
  lic e he := (List.mem_append.1 he).elim (hG.lic e) fun h => (hF e h).2.2
  kn e he := let ⟨f, hf, h⟩ := hG.kn e he; ⟨f, List.mem_append_left _ hf, h⟩

theorem lic_symm (hp : ∀ e ∈ P.possible, e.swap ∈ P.possible) (hx : ∀ e ∈ P.excluded, e.swap ∈ P.excluded)
    {oa oc : Option ℕ} (h : P.lic oa oc = true) : P.lic oc oa = true := by
  obtain ⟨h1, h2⟩ := P.lic_iff.1 h
  refine P.lic_iff.2 ⟨fun ⟨e, he, ha, hc⟩ => h1 ⟨_, hx e he, hc, ha⟩, fun x hxB => ?_⟩
  exact (h2 x hxB).imp Iff.symm fun ⟨d, hd, ha, hc, hs⟩ => ⟨_, hp d hd, hc, ha, fun h => hs h.symm⟩

theorem symmetric_possNo_iff (hs : P.struct = true) (hr : P.resolved = true)
    (hl : ∀ oa oc, P.lic oa oc = true → P.lic oc oa = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ (∀ e ∈ G.E, e.swap ∈ G.E) ∧ ¬ P.Ans G S T ℓ) ↔
      ¬ P.Ans (addEdges P.bot (P.botE.map Prod.swap)) S T ℓ := by
  have hb := P.bot_completes hr
  constructor
  · rintro ⟨G, hG, hsym, hn⟩ h
    obtain ⟨f, -, hE, hd⟩ := P.bot_hom hs hG
    refine hn (RouteP.map f (fun e he => ?_) (fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (hd a ha).2 x h⟩)
      (fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (hd a ha).2 x h⟩) ((RouteP.restrict (L := P.botLeaves) fun e he => ?_).1 h))
    all_goals obtain he | he := List.mem_append.1 he
    · exact hE e he
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 he
      exact hsym _ (hE d hd')
    · exact hb.edges e he
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 he
      exact (hb.edges d hd').symm
  · refine fun h => ⟨_, addEdges_completes hb fun e he => ?_, fun e he => ?_, h⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact ⟨(hb.edges d hd).2, (hb.edges d hd).1, hl _ _ (hb.lic d hd)⟩
    · obtain he | he := List.mem_append.1 he
      · exact List.mem_append_right _ (List.mem_map_of_mem he)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        exact List.mem_append_left _ hd

theorem symmetric_possYes_iff (hl : ∀ oa oc, P.lic oa oc = true → P.lic oc oa = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ (∀ e ∈ G.E, e.swap ∈ G.E) ∧ P.Ans G S T ℓ) ↔
      P.presOK = true ∧ P.knownOK = true ∧ P.Ans P.top S T ℓ := by
  refine ⟨fun ⟨G, hG, _, h⟩ => (P.possYes_iff S T ℓ).1 ⟨G, hG, h⟩, fun ⟨h1, h2, h⟩ =>
    ⟨_, P.top_completes h1 h2, fun e he => ?_, h⟩⟩
  obtain ⟨ha, hc, h⟩ := P.mem_topE.1 he
  exact P.mem_topE.2 ⟨hc, ha, hl _ _ h⟩

theorem transitive_loses_top :
    let P : Pres := ⟨[1, 2, 3], [], [2], [], [], [], [], [(1, 3)]⟩
    let Trans (G : Comp) := ∀ a b c, (a, b) ∈ G.E → (b, c) ∈ G.E → (a, c) ∈ G.E
    P.Completes P.top ∧ P.Ans P.top [1] [3] 2 ∧ (∃ G, P.Completes G ∧ Trans G) ∧
      ∀ G, P.Completes G → Trans G → ∀ ℓ, ¬ P.Ans G [1] [3] ℓ := by
  intro P Trans
  refine ⟨P.top_completes (by decide) (by decide), (P.ans_top_iff _ _ _).2 (by decide),
    ⟨P.bot, P.bot_completes (by decide), by simp [Trans, P, bot, botE]⟩, ?_⟩
  rintro G hG ht ℓ ⟨a, c, k, ⟨_, h1, o, ho, ha⟩, ⟨_, h3, o', ho', hc⟩, hk, -, w⟩
  have key : ∀ {k a c}, Walk G.E k a c → 1 ≤ k → (a, c) ∈ G.E := by
    intro k a c w
    induction w with
    | nil => omega
    | @cons k _ _ _ he w ih =>
      intro _
      obtain rfl | hk := Nat.eq_zero_or_pos k
      · cases w; exact he
      · exact ht _ _ _ he (ih hk)
  cases List.mem_singleton.1 h1
  cases List.mem_singleton.1 h3
  refine (P.lic_iff.1 (hG.lic _ (key w hk))).1 ⟨(1, 3), by simp [P], ?_, ?_⟩
  · simpa [ho, upsO] using ha
  · simpa [ho', upsO] using hc

end Cascade.Form.Pres
