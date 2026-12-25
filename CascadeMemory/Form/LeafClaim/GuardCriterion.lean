import CascadeMemory.Form.LeafClaim.FlagGuards

/-!
# When the flag translation is exact

`Exact P Φ` says that every compiled witness has a situation with the same answers to all formulas within `Φ`.  When the
declared containment is coherent, `Guarded` suffices for it (`exact_of_guarded`), and a condition on one same-site atom
and one open holder at a time is necessary and sufficient (`exact_iff_realizable`).  `Guarded` is not necessary
(`exact_not_guarded`).
Whenever a completion has a direct connection from the source of the atom `t` to an open holder `h` below its target,
some completion with the same routes and the same existing referents has one, between holders `o` and `o'`, from below
the source of `t` to `h` or a whole of `h` below the target, at which every atom of `Φ` that a leaf with just the
features of `t` would make true is one the flag of `t` at `h` implies.

Let the declared containment be coherent.  Two completions with the same routes and the same existing referents have a
common one with these, in which every connection of either has a counterpart between the same holders (`glue`).  New
leaves of holders that are not points, each repeating one connection, change no route and no existence (`attach`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres CodedFragment PortionFormulas

variable {P : Pres} {G H : Comp} {Φ : SF}

/-- `a` is reached in `X` from a leaf of `S` in at most `n` steps, and in at least one if `n ≠ 0`. -/
def Reach (P : Pres) (X : Comp) (S : List ℕ) (a n : ℕ) : Prop :=
  ∃ x, (∃ s ∈ S, P.den X s x) ∧ ∃ j ≤ n, (n ≠ 0 → j ≠ 0) ∧ Walk X.E j x a

theorem Reach.step {X : Comp} {S : List ℕ} {a b n : ℕ} (h : Reach P X S a n) (e : (a, b) ∈ X.E) :
    Reach P X S b (n + 1) := by
  obtain ⟨x, hx, j, hj, -, w⟩ := h
  exact ⟨x, hx, j + 1, by omega, by omega, w.snoc e⟩

theorem Reach.switch (hs : P.struct = true) {X Y : Comp} (hY : P.Completes Y)
    (hr : ∀ S T ℓ, P.Ans X S T ℓ → P.Ans Y S T ℓ) {S : List ℕ} {p n : ℕ} (hp : P.isPoint p = true)
    (hX : X.owner p = some p) (hYp : Y.owner p = some p) (h : Reach P X S p n) : Reach P Y S p n := by
  obtain ⟨x, ⟨s, hsS, hx⟩, j, hj, hn, w⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · cases w
    exact ⟨p, ⟨s, hsS, by simpa only [den, hX, hYp] using hx⟩, 0, Nat.zero_le _, hn, .nil _⟩
  · have := hr S [p] j ⟨x, p, j, ⟨s, hsS, hx⟩, ⟨p, by simp, p, hX, P.self_mem_ups p⟩, h0, le_rfl, w⟩
    unfold Pres.Ans at this
    rw [P.RouteP_leaves hY] at this
    obtain ⟨x', c, k, ⟨hx', -⟩, ⟨⟨q, hq, hd⟩, hc⟩, h1, h2, w'⟩ := this
    obtain rfl := List.mem_singleton.1 hq
    obtain ⟨rfl, -⟩ := (den_point hs hY hp hc).1 hd
    exact ⟨x', hx', k, by omega, by omega, w'⟩

theorem glue (hs : P.struct = true) (hG : P.Completes G) (w : LVal) (hH : P.Completes H)
    (hr : ∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ) (he : ∀ x, P.Exists G x ↔ P.Exists H x) :
    ∃ K w', P.Completes K ∧ (∀ χ : SF, χ.holds P G w ↔ χ.holds P K w') ∧
      ∀ X ∈ [G, H], ∀ f ∈ X.E, ∃ f' ∈ K.E, K.owner f'.1 = X.owner f.1 ∧ K.owner f'.2 = X.owner f.2 := by
  classical
  let M := G.leaves.foldr max 0 + 1
  have hM : ∀ a ∈ G.leaves, a < M := fun a ha => Nat.lt_succ_of_le (len_le_foldr_max _ _ ha)
  let pt := fun a => P.isPoint a = true ∧ H.owner a = some a
  let ρ := fun a => if pt a then a else M + a
  let K : Comp := ⟨G.leaves ++ H.leaves.map ρ, fun n => if n < M then G.owner n else H.owner (n - M),
    G.E ++ H.E.map fun e => (ρ e.1, ρ e.2)⟩
  have ptG : ∀ a ∈ H.leaves, pt a → a ∈ G.leaves ∧ G.owner a = some a := by
    intro a ha h
    obtain ⟨b, hb, hd⟩ := (he a).2 ⟨a, ha, a, h.2, P.self_mem_ups a⟩
    obtain ⟨rfl, ho⟩ := (den_point hs hG h.1 hb).1 hd
    exact ⟨hb, ho⟩
  have mK : ∀ a, a ∈ K.leaves ↔ a ∈ G.leaves ∨ ∃ b ∈ H.leaves, ρ b = a := fun a => by simp [K]
  have eK : ∀ e, e ∈ K.E ↔ e ∈ G.E ∨ ∃ f ∈ H.E, (ρ f.1, ρ f.2) = e := fun e => by
    simp only [K, List.mem_append, List.mem_map]
  have oG : ∀ a ∈ G.leaves, K.owner a = G.owner a := fun a ha => if_pos (hM a ha)
  have oH : ∀ a ∈ H.leaves, K.owner (ρ a) = H.owner a := by
    intro a ha
    by_cases h : pt a
    · obtain ⟨h1, h2⟩ := ptG a ha h
      simp only [ρ, if_pos h]; rw [oG a h1, h2, h.2]
    · simp [ρ, if_neg h, K]
  have dG : ∀ x, ∀ a ∈ G.leaves, (P.den K x a ↔ P.den G x a) := fun x a ha => by simp only [den, oG a ha]
  have dH : ∀ x, ∀ a ∈ H.leaves, (P.den K x (ρ a) ↔ P.den H x a) := fun x a ha => by simp only [den, oH a ha]
  have low : ∀ a, ρ a < M → pt a ∧ ρ a = a := by
    intro a h
    by_cases hp : pt a
    · exact ⟨hp, if_pos hp⟩
    · simp only [ρ, if_neg hp] at h; omega
  have inj : ∀ a ∈ H.leaves, ∀ b ∈ H.leaves, ρ a = ρ b → a = b := by
    intro a ha b hb e
    by_cases h : ρ a < M
    · rw [← (low a h).2, ← (low b (e ▸ h)).2, e]
    · have h' : ¬ ρ b < M := e ▸ h
      have ha' : ¬ pt a := fun hp => h (by simpa [ρ, if_pos hp] using hM a (ptG a ha hp).1)
      have hb' : ¬ pt b := fun hp => h' (by simpa [ρ, if_pos hp] using hM b (ptG b hb hp).1)
      simpa [ρ, if_neg ha', if_neg hb'] using e
  have hC : P.Completes K := by
    refine ⟨fun e h => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e h => ?_, fun e h => ?_⟩
    · rcases (eK e).1 h with h | ⟨f, hf, rfl⟩
      · exact ⟨(mK _).2 (.inl (hG.edges e h).1), (mK _).2 (.inl (hG.edges e h).2)⟩
      · exact ⟨(mK _).2 (.inr ⟨_, (hH.edges f hf).1, rfl⟩), (mK _).2 (.inr ⟨_, (hH.edges f hf).2, rfl⟩)⟩
    · rcases (mK a).1 ha with ha | ⟨b, hb, rfl⟩
      · exact hG.own a ha o (oG a ha ▸ ho)
      · rw [oH b hb] at ho
        obtain ⟨h1, h2⟩ := hH.own b hb o ho
        refine ⟨h1, fun hp => ?_⟩
        obtain rfl := h2 hp
        exact if_pos ⟨hp, ho⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
      exact ⟨a, (mK a).2 (.inl ha), (dG x a ha).2 hd⟩
    · rcases (eK e).1 h with h | ⟨f, hf, rfl⟩
      · rw [oG _ (hG.edges e h).1, oG _ (hG.edges e h).2]; exact hG.lic e h
      · rw [oH _ (hH.edges f hf).1, oH _ (hH.edges f hf).2]; exact hH.lic f hf
    · obtain ⟨g, hg, h1, h2⟩ := hG.kn e h
      exact ⟨g, (eK g).2 (.inl hg), (dG _ _ (hG.edges g hg).1).2 h1, (dG _ _ (hG.edges g hg).2).2 h2⟩
  have hR : ∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans K S T ℓ := by
    refine fun S T ℓ => ⟨fun h => ?_, fun h => ?_⟩
    · unfold Pres.Ans at h ⊢
      rw [P.RouteP_leaves hG] at h
      exact h.map id (fun e he => (eK _).2 (.inl he)) (fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (dG x a ha).2 h⟩)
        fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (dG x a ha).2 h⟩
    · -- a walk of `K` is followed in `G` or in `H`, changing only at points
      let St := fun a n => (a ∈ G.leaves ∧ Reach P G S a n) ∨ ∃ b ∈ H.leaves, ρ b = a ∧ Reach P H S b n
      have toG : ∀ b ∈ H.leaves, ρ b ∈ G.leaves → ∀ n, Reach P H S b n → Reach P G S (ρ b) n := by
        intro b hb h n hR
        obtain ⟨hp, e⟩ := low b (hM _ h)
        rw [e]
        exact hR.switch hs hG (fun S T ℓ => (hr S T ℓ).2) hp.1 hp.2 (ptG b hb hp).2
      have toH : ∀ b ∈ H.leaves, ρ b ∈ G.leaves → ∀ n, Reach P G S (ρ b) n → Reach P H S b n := by
        intro b hb h n hR
        obtain ⟨hp, e⟩ := low b (hM _ h)
        rw [e] at hR
        exact hR.switch hs hH (fun S T ℓ => (hr S T ℓ).1) hp.1 (ptG b hb hp).2 hp.2
      have step : ∀ a b n, St a n → (a, b) ∈ K.E → St b (n + 1) := by
        intro a b n h e
        rcases (eK _).1 e with e | ⟨⟨f, g⟩, hf, e⟩
        · have hl := hG.edges _ e
          refine .inl ⟨hl.2, Reach.step ?_ e⟩
          rcases h with ⟨-, h⟩ | ⟨c, hc, rfl, h⟩
          · exact h
          · exact toG c hc hl.1 n h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hl := hH.edges _ hf
          refine .inr ⟨g, hl.2, rfl, Reach.step ?_ hf⟩
          rcases h with ⟨h', h⟩ | ⟨c, hc, e, h⟩
          · exact toH f hl.1 h' n h
          · exact inj c hc f hl.1 e ▸ h
      have walk : ∀ {k a c}, Walk K.E k a c → ∀ n, St a n → St c (n + k) := by
        intro k a c W
        induction W with
        | nil => exact fun _ h => h
        | cons e _ ih => exact fun n h => by simpa [Nat.add_assoc, Nat.add_comm 1] using ih _ (step _ _ _ h e)
      unfold Pres.Ans at h
      rw [P.RouteP_leaves hC] at h
      obtain ⟨a, c, k, ⟨⟨s, hsS, ha⟩, hal⟩, ⟨⟨t, ht, hc⟩, -⟩, h1, h2, W⟩ := h
      have h0 : St a 0 := by
        rcases (mK a).1 hal with hl | ⟨b, hb, rfl⟩
        · exact .inl ⟨hl, a, ⟨s, hsS, (dG _ _ hl).1 ha⟩, 0, le_rfl, fun h => h, .nil _⟩
        · exact .inr ⟨b, hb, rfl, b, ⟨s, hsS, (dH _ _ hb).1 ha⟩, 0, le_rfl, fun h => h, .nil _⟩
      rcases walk W 0 h0 with ⟨hl, x, hx, j, hj, hn, W⟩ | ⟨b, hb, rfl, x, hx, j, hj, hn, W⟩
      · exact ⟨x, c, j, hx, ⟨t, ht, (dG _ _ hl).1 hc⟩, by omega, by omega, W⟩
      · exact (hr S T ℓ).2 ⟨x, b, j, hx, ⟨t, ht, (dH _ _ hb).1 hc⟩, by omega, by omega, W⟩
  have hX : ∀ x, P.Exists G x ↔ P.Exists K x := by
    refine fun x => ⟨fun ⟨a, ha, h⟩ => ⟨a, (mK a).2 (.inl ha), (dG x a ha).2 h⟩, fun ⟨a, ha, h⟩ => ?_⟩
    rcases (mK a).1 ha with ha | ⟨b, hb, rfl⟩
    · exact ⟨a, ha, (dG x a ha).1 h⟩
    · exact (he x).2 ⟨b, hb, (dH x b hb).1 h⟩
  let w' : LVal := fun c n => if n < M then w c n else false
  have wG : ∀ c, ∀ a ∈ G.leaves, w' c a = w c a := fun c a ha => if_pos (hM a ha)
  have wl : ∀ c b, b ∈ H.leaves → w' c (ρ b) = true → ρ b ∈ G.leaves := by
    intro c b hb h
    by_cases hl : ρ b < M
    · exact (low b hl).2.symm ▸ (ptG b hb (low b hl).1).1
    · simp [w', hl] at h
  have wK : ∀ c, ∀ a ∈ K.leaves, w' c a = true → a ∈ G.leaves := by
    intro c a ha h
    rcases (mK a).1 ha with ha | ⟨b, hb, rfl⟩
    exacts [ha, wl c b hb h]
  refine ⟨K, w', hC, fun χ => ?_, ?_⟩
  · induction χ with
    | tt | ff => exact Iff.rfl
    | route S T ℓ => exact hR S T ℓ
    | ex x => exact hX x
    | not p ih => exact not_congr ih
    | and p q ih ih' => exact and_congr ih ih'
    | or p q ih ih' => exact or_congr ih ih'
    | some a x =>
      exact ⟨fun ⟨l, hl, h1, h2⟩ => ⟨l, (mK l).2 (.inl hl), (dG x l hl).2 h1, (wG a l hl).trans h2⟩,
        fun ⟨l, hl, h1, h2⟩ => have hl := wK a l hl h2; ⟨l, hl, (dG x l hl).1 h1, (wG a l hl).symm.trans h2⟩⟩
    | co a b x =>
      exact ⟨fun ⟨l, hl, h1, h2, h3⟩ => ⟨l, (mK l).2 (.inl hl), (dG x l hl).2 h1, (wG a l hl).trans h2,
        (wG b l hl).trans h3⟩, fun ⟨l, hl, h1, h2, h3⟩ => have hl := wK a l hl h2
          ⟨l, hl, (dG x l hl).1 h1, (wG a l hl).symm.trans h2, (wG b l hl).symm.trans h3⟩⟩
    | same as s r =>
      constructor
      · rintro ⟨f, hf, h1, h2, h3⟩
        have hl := hG.edges f hf
        exact ⟨f, (eK f).2 (.inl hf), (dG _ _ hl.1).2 h1, (dG _ _ hl.2).2 h2, fun a ha => (wG a _ hl.2).trans (h3 a ha)⟩
      · intro h
        by_cases e : as = []
        · subst e
          obtain ⟨f, hf, h1, h2, -⟩ := h
          obtain ⟨g, hg, h1, h2⟩ := Cascade.Form.Pres.ans_one_iff.1 ((hR [s] [r] 1).2
            (Cascade.Form.Pres.ans_one_iff.2 ⟨f, hf, h1, h2⟩))
          exact ⟨g, hg, h1, h2, by simp⟩
        obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ e
        obtain ⟨f, hf, h1, h2, h3⟩ := h
        have hl2 := wK a₀ _ (hC.edges f hf).2 (h3 a₀ ha₀)
        rcases (eK f).1 hf with hf' | ⟨g, hg, rfl⟩
        · have hl := hG.edges f hf'
          exact ⟨f, hf', (dG _ _ hl.1).1 h1, (dG _ _ hl.2).1 h2, fun a ha => (wG a _ hl.2).symm.trans (h3 a ha)⟩
        · obtain ⟨hp, e⟩ := low g.2 (hM _ hl2)
          have hb := (ptG g.2 (hH.edges g hg).2 hp)
          obtain ⟨g', hg', h4, h5⟩ := Cascade.Form.Pres.ans_one_iff.1 ((hR [s] [g.2] 1).2
            (Cascade.Form.Pres.ans_one_iff.2 ⟨_, hf, h1, g.2, by simpa only [e, hb.2] using oG _ hl2,
              P.self_mem_ups _⟩))
          obtain ⟨e', -⟩ := (den_point hs hG hp.1 (hG.edges g' hg').2).1 h5
          refine ⟨g', hg', h4, ?_, fun a ha => ?_⟩
          · rw [e', ← e]; exact (dG _ _ hl2).1 h2
          · rw [e', ← e]; exact (wG a _ hl2).symm.trans (h3 a ha)
  · intro X hX f hf
    rcases List.mem_pair.1 hX with rfl | rfl
    · exact ⟨f, (eK f).2 (.inl hf), oG _ (hG.edges f hf).1, oG _ (hG.edges f hf).2⟩
    · exact ⟨_, (eK _).2 (.inr ⟨f, hf, rfl⟩), oH _ (hH.edges f hf).1, oH _ (hH.edges f hf).2⟩

theorem glue_list (hs : P.struct = true) (hG : P.Completes G) (w : LVal) : ∀ L : List Comp,
    (∀ X ∈ L, P.Completes X ∧ (∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans X S T ℓ) ∧ ∀ x, P.Exists G x ↔ P.Exists X x) →
    ∃ K w', P.Completes K ∧ (∀ χ : SF, χ.holds P G w ↔ χ.holds P K w') ∧
      ∀ X ∈ L, ∀ f ∈ X.E, ∃ f' ∈ K.E, K.owner f'.1 = X.owner f.1 ∧ K.owner f'.2 = X.owner f.2
  | [], _ => ⟨G, w, hG, fun _ => Iff.rfl, by simp⟩
  | X :: L, hL => by
    obtain ⟨K, w₁, hK, h1, h2⟩ := glue_list hs hG w L fun Y hY => hL Y (List.mem_cons_of_mem _ hY)
    obtain ⟨hX, h3, h4⟩ := hL X (List.mem_cons_self ..)
    obtain ⟨K', w₂, hK', h5, h6⟩ := glue hs hK w₁ hX (fun S T ℓ => (h1 (.route S T ℓ)).symm.trans (h3 S T ℓ))
      fun x => (h1 (.ex x)).symm.trans (h4 x)
    refine ⟨K', w₂, hK', fun χ => (h1 χ).trans (h5 χ), fun Y hY f hf => ?_⟩
    rcases List.mem_cons.1 hY with rfl | hY
    · exact h6 Y (by simp) f hf
    · obtain ⟨f', hf', e1, e2⟩ := h2 Y hY f hf
      obtain ⟨g, hg, e3, e4⟩ := h6 K (by simp) f' hf'
      exact ⟨g, hg, e3.trans e1, e4.trans e2⟩

theorem attach (hs : P.struct = true) (hG : P.Completes G) (w : LVal) (N : List New)
    (hN : ∀ n ∈ N, P.isPoint n.1 = false ∧ ∃ f ∈ G.E, n.2.2 = some f.1 ∧ G.owner f.2 = some n.1) :
    ∃ H w', P.Completes H ∧ (∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ) ∧ (∀ x, P.Exists G x ↔ P.Exists H x) ∧
      (∀ a b x, CoSup P H w' a b x ↔ CoSup P G w a b x ∨ ∃ n ∈ N, x ∈ P.ups n.1 ∧ a ∈ n.2.1 ∧ b ∈ n.2.1) ∧
      ∀ as s r, SameSiteL P H w' as s r ↔ SameSiteL P G w as s r ∨
        ∃ n ∈ N, r ∈ P.ups n.1 ∧ as ⊆ n.2.1 ∧ ∃ c, n.2.2 = some c ∧ P.den G s c := by
  classical
  let M := G.leaves.foldr max 0 + 1
  have hM : ∀ a ∈ G.leaves, a < M := fun a ha => Nat.lt_succ_of_le (len_le_foldr_max _ _ ha)
  obtain ⟨hH, hX, hr, he⟩ := addLeaves_spec hs hG hM (N := N) (by
    intro n hn
    obtain ⟨hp, f, hf, e, ho⟩ := hN n hn
    refine ⟨(hG.own _ (hG.edges f hf).2 _ ho).1, hp, f.2, (hG.edges f hf).2, ⟨_, ho, P.self_mem_ups _⟩, fun s hs => ?_⟩
    obtain rfl := Option.some.inj (e.symm.trans hs)
    exact ⟨hf, ho ▸ hG.lic f hf⟩)
  let w' : LVal := fun c a => if a < M then w c a else
    decide (∃ n : New, Encodable.decode (a - M) = some n ∧ c ∈ n.2.1)
  have w1 : ∀ c, ∀ a ∈ G.leaves, w' c a = w c a := fun c a ha => if_pos (hM a ha)
  have w2 : ∀ c (n : New), w' c (M + Encodable.encode n) = true ↔ c ∈ n.2.1 := by
    intro c n
    simp only [w', if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, Encodable.encodek,
      Option.some.injEq, exists_eq_left', decide_eq_true_eq]
  have d2 : ∀ x (n : New), P.den (addLeaves G M N) x (M + Encodable.encode n) ↔ x ∈ P.ups n.1 := by
    intro x n; simp only [den, addLeaves_owner_new, Option.some.injEq, exists_eq_left']
  have d1 : ∀ x, ∀ a ∈ G.leaves, (P.den (addLeaves G M N) x a ↔ P.den G x a) :=
    fun x a ha => by simp only [den, hX.owner a ha]
  refine ⟨_, w', hH, hr, he, fun a b x => ?_, fun as s r => ?_⟩
  · constructor
    · rintro ⟨l, hl, h1, h2, h3⟩
      rcases mem_addLeaves.1 hl with hl | ⟨n, hn, rfl⟩
      · exact .inl ⟨l, hl, (d1 _ _ hl).1 h1, w1 a l hl ▸ h2, w1 b l hl ▸ h3⟩
      · exact .inr ⟨n, hn, (d2 _ _).1 h1, (w2 _ _).1 h2, (w2 _ _).1 h3⟩
    · rintro (⟨l, hl, h1, h2, h3⟩ | ⟨n, hn, h1, h2, h3⟩)
      · exact ⟨l, mem_addLeaves.2 (.inl hl), (d1 _ _ hl).2 h1, (w1 a l hl).trans h2, (w1 b l hl).trans h3⟩
      · exact ⟨_, mem_addLeaves.2 (.inr ⟨n, hn, rfl⟩), (d2 _ _).2 h1, (w2 _ _).2 h2, (w2 _ _).2 h3⟩
  · constructor
    · rintro ⟨f, hf, h1, h2, h3⟩
      rcases mem_addLeaves_E.1 hf with hf | ⟨n, hn, c, hc, rfl⟩
      · have hl := hG.edges f hf
        exact .inl ⟨f, hf, (d1 _ _ hl.1).1 h1, (d1 _ _ hl.2).1 h2, fun a ha => w1 a _ hl.2 ▸ h3 a ha⟩
      · obtain ⟨-, g, hg, e, -⟩ := hN n hn
        obtain rfl := Option.some.inj (e.symm.trans hc)
        exact .inr ⟨n, hn, (d2 _ _).1 h2, fun a ha => (w2 _ _).1 (h3 a ha), _, hc, (d1 _ _ (hG.edges g hg).1).1 h1⟩
    · rintro (⟨f, hf, h1, h2, h3⟩ | ⟨n, hn, h1, h2, c, hc, h3⟩)
      · have hl := hG.edges f hf
        exact ⟨f, mem_addLeaves_E.2 (.inl hf), (d1 _ _ hl.1).2 h1, (d1 _ _ hl.2).2 h2,
          fun a ha => (w1 a _ hl.2).trans (h3 a ha)⟩
      · obtain ⟨-, f, hf, e, -⟩ := hN n hn
        obtain rfl := Option.some.inj (e.symm.trans hc)
        exact ⟨_, mem_addLeaves_E.2 (.inr ⟨n, hn, _, hc, rfl⟩), (d1 _ _ (hG.edges f hf).1).2 h3, (d2 _ _).2 h1,
          fun a ha => (w2 _ _).2 (h2 ha)⟩

theorem exact_iff_realizable (hs : P.struct = true) : Exact P Φ ↔
    ∀ t ∈ Φ.sames, t.1 ≠ [] → ∀ h ∈ opensBelow P t.2.2, ∀ G, P.Completes G → P.Ans G [t.2.1] [h] 1 →
      ∃ H, P.Completes H ∧ (∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ) ∧ (∀ x, P.Exists G x ↔ P.Exists H x) ∧
        ∃ f ∈ H.E, ∃ o o', H.owner f.1 = some o ∧ H.owner f.2 = some o' ∧
          t.2.1 ∈ P.ups o ∧ t.2.2 ∈ P.ups o' ∧ o' ∈ P.ups h ∧
          ∀ j ∈ Φ.sames, j.1 ≠ [] → j.1 ⊆ t.1 → j.2.1 ∈ P.ups o → j.2.2 ∈ P.ups o' → j.2.1 ∈ P.ups t.2.1 := by
  classical
  have wr : ∀ S T ℓ, Φ.Within (.route S T ℓ) := fun _ _ _ => by simp [SF.Within, SF.sames, SF.cos, SF.feats]
  have wx : ∀ x, Φ.Within (.ex x) := fun _ => by simp [SF.Within, SF.sames, SF.cos, SF.feats]
  have wa : ∀ a ∈ Φ.feats, ∀ x, Φ.Within (.some a x) := fun a h x => by
    simpa [SF.Within, SF.sames, SF.cos, SF.feats] using h
  have wt : ∀ t ∈ Φ.sames, Φ.Within (.same t.1 t.2.1 t.2.2) := fun t h => by
    refine ⟨by simpa [SF.sames] using h, by simp [SF.cos], SF.feats_of_same Φ t h⟩
  have wc : ∀ t ∈ Φ.cos, Φ.Within (.co t.1 t.2.1 t.2.2) := fun t h => by
    have := SF.feats_of_co Φ t h
    exact ⟨by simp [SF.sames], by simpa [SF.cos] using h, by simp [SF.feats, this]⟩
  have fl : ∀ {G : Comp} {v : Val} c x, (Lf.disj ((opensBelow P x).map fun h => .atom (.attr c h))).holds P G v ↔
      Flagged P v c x := by
    intro G v c x; simp [Lf.holds_disj, Lf.holds, AHolds, mem_opensBelow, Flagged, and_assoc]
  constructor
  · intro hE t ht hne h hh G hG hA
    obtain ⟨hh1, hh2, hh3⟩ := mem_opensBelow.1 hh
    obtain ⟨g, hg, hd1, hd2⟩ := Cascade.Form.Pres.ans_one_iff.1 hA
    have hgl := hG.edges g hg
    -- flag `t` at `h`, with what this implies
    let on := fun c => c ∈ t.1 ∨ (∃ j ∈ Φ.sames, codeS Φ j = c ∧ impS P t j = true) ∨
      ∃ j ∈ Φ.cos, codeC Φ j = c ∧ impSC t j = true
    let v : Val := { val0 with attr := fun c h' => decide (h' = h ∧ on c) }
    have hv : ∀ c h', v.attr c h' = true ↔ h' = h ∧ on c := fun c h' => decide_eq_true_iff
    have ft := SF.feats_of_same Φ t ht
    have of : ∀ a ∈ Φ.feats, on a → a ∈ t.1 := by
      rintro a ha (h | ⟨j, -, e, -⟩ | ⟨j, -, e, -⟩)
      · exact h
      all_goals have := lt_B ha; simp only [codeS, codeC] at e; omega
    have os : ∀ j ∈ Φ.sames, on (codeS Φ j) → impS P t j = true := by
      rintro j hj (h | ⟨j', h', e, h⟩ | ⟨j', -, e, -⟩)
      · have := lt_B (ft _ h); simp only [codeS] at this; omega
      · exact codeS_inj h' e ▸ h
      · exact absurd e.symm (codeS_ne_codeC hj)
    have oc : ∀ j ∈ Φ.cos, on (codeC Φ j) → impSC t j = true := by
      rintro j hj (h | ⟨j', h', e, -⟩ | ⟨j', h', e, h⟩)
      · have := lt_B (ft _ h); simp only [codeC] at this; omega
      · exact absurd e (codeS_ne_codeC h')
      · exact codeC_inj h' e ▸ h
    have is : ∀ j, impS P t j = true ↔ j.2.1 ∈ P.ups t.2.1 ∧ j.1 ⊆ t.1 := fun j => by
      simp [impS, List.subset_def]
    have ic : ∀ j, impSC t j = true ↔ j.1 ∈ t.1 ∧ j.2.1 ∈ t.1 := fun j => by simp [impSC]
    have hsrc : t.2.1 ∈ P.refs := by
      obtain ⟨o, ho, hx⟩ := hd1
      exact (P.struct_up hs (P.mem_refs_of_isHolder (hG.own _ hgl.1 o ho).1) hx).1
    have laws : (flagLaws P Φ).holds P G v := by
      refine ⟨axioms0_iff.2 fun h' hh' ho => ⟨fun j hj hf => ?_, fun j hj hf => ?_, fun k hk j hj e hf => ?_,
        fun k hk j hj e hf => ?_, fun k hk j hj e hf => ?_⟩, coupleC_iff.2 fun h' _ a _ hf => ?_⟩
      · obtain ⟨rfl, on'⟩ := (hv _ _).1 hf
        obtain ⟨h1, h2⟩ := (is j).1 (os j hj.1 on')
        exact ⟨Cascade.Form.Pres.ans_one_iff.2 ⟨g, hg, P.den_up hs hG hgl.1 hd1 h1, hd2⟩,
          fun a ha => (hv _ _).2 ⟨rfl, .inl (h2 ha)⟩⟩
      · obtain ⟨rfl, on'⟩ := (hv _ _).1 hf
        obtain ⟨h1, h2⟩ := (ic j).1 (oc j hj.1 on')
        exact ⟨(hv _ _).2 ⟨rfl, .inl h1⟩, (hv _ _).2 ⟨rfl, .inl h2⟩⟩
      · obtain ⟨rfl, on'⟩ := (hv _ _).1 hf
        obtain ⟨h1, h2⟩ := (is k).1 (os k hk.1 on')
        simp only [impS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
        exact (hv _ _).2 ⟨rfl, .inr (.inl ⟨j, hj.1, rfl, (is j).2
          ⟨(P.struct_up hs hsrc h1).2.1 _ e.1, fun a ha => h2 (e.2 a ha)⟩⟩)⟩
      · obtain ⟨rfl, on'⟩ := (hv _ _).1 hf
        obtain ⟨h1, h2⟩ := (is k).1 (os k hk.1 on')
        simp only [impSC, Bool.and_eq_true, decide_eq_true_eq] at e
        exact (hv _ _).2 ⟨rfl, .inr (.inr ⟨j, hj.1, rfl, (ic j).2 ⟨h2 e.1, h2 e.2⟩⟩)⟩
      · obtain ⟨rfl, on'⟩ := (hv _ _).1 hf
        obtain ⟨h1, h2⟩ := (ic k).1 (oc k hk.1 on')
        simp only [impC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
        refine (hv _ _).2 ⟨rfl, .inr (.inr ⟨j, hj.1, rfl, (ic j).2 ⟨?_, ?_⟩⟩)⟩
        · rcases e.1 with e | e <;> rw [e] <;> assumption
        · rcases e.2 with e | e <;> rw [e] <;> assumption
      · obtain ⟨rfl, -⟩ := (hv _ _).1 hf
        exact ⟨g.2, hgl.2, hd2⟩
    obtain ⟨H, w, hH, e⟩ := hE G v hG laws
    refine ⟨H, hH, fun S T ℓ => e _ (wr S T ℓ), fun x => e _ (wx x), ?_⟩
    have same : SameSiteL P H w t.1 t.2.1 t.2.2 := by
      refine (e _ (wt t ht)).1 ?_
      simp only [cF0, hne, if_false, Lf.holds, fl]
      exact .inr ⟨h, hh1, hh2, hh3, (hv _ _).2 ⟨rfl, .inr (.inl ⟨t, ht, rfl, (is t).2
        ⟨P.self_mem_ups _, fun _ h => h⟩⟩)⟩⟩
    obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩, h3⟩ := same
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨f, hf, o, o', ho, ho', h1, h2, ?_, fun j hj hj1 hj2 hj3 hj4 => ?_⟩
    · obtain ⟨h', -, h5, h6⟩ := supC_iff.1 ((e _ (wa a (ft a ha) o')).2
        ⟨f.2, (hH.edges f hf).2, ⟨o', ho', P.self_mem_ups _⟩, h3 a ha⟩)
      exact ((hv _ _).1 h6).1 ▸ h5
    · have := (e _ (wt j hj)).2 ⟨f, hf, ⟨o, ho, hj3⟩, ⟨o', ho', hj4⟩, fun a ha => h3 a (hj2 ha)⟩
      simp only [cF0, hj1, if_false, Lf.holds, fl] at this
      rcases this with this | ⟨h', -, -, -, h6⟩
      · obtain ⟨f', -, -, hp, -, -, h6⟩ := (siteLfL_iff hs hG).1 this
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hj1
        rw [((hv _ _).1 (h6 b hb)).1, not_point hh3] at hp
        exact absurd hp (by simp)
      · exact ((is j).1 (os j hj ((hv _ _).1 h6).2)).1
  · intro hR G v hG hv
    have hax := axioms0_iff.1 hv.1
    -- without the same-site flags there is nothing to guard
    let v' : Val := { v with attr := fun c h => v.attr c h && !decide (∃ t ∈ Φ.sames, codeS Φ t = c) }
    have vs : ∀ t ∈ Φ.sames, ∀ h, v'.attr (codeS Φ t) h = false := fun t ht h => by
      simp only [v', Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; exact .inr ⟨t, ht, rfl⟩
    have vf : ∀ a ∈ Φ.feats, ∀ h, v'.attr a h = v.attr a h := fun a ha h => by
      have : ¬ ∃ t ∈ Φ.sames, codeS Φ t = a := by
        rintro ⟨t, -, e⟩; have := lt_B ha; simp only [codeS] at e; omega
      simp [v', this]
    have vc : ∀ t h, v'.attr (codeC Φ t) h = v.attr (codeC Φ t) h := fun t h => by
      have : ¬ ∃ t' ∈ Φ.sames, codeS Φ t' = codeC Φ t := fun ⟨t', h', e⟩ => codeS_ne_codeC h' e
      simp only [v', this, decide_false, Bool.not_false, Bool.and_true]
    have hv' : (flagLaws P Φ).holds P G v' := by
      refine ⟨axioms0_iff.2 fun h hh ho => ?_, coupleC_iff.2 fun h hh a ha hf =>
        coupleC_iff.1 hv.2 h hh a ha ((vf a ha h).symm.trans hf)⟩
      obtain ⟨-, l2, -, -, l5⟩ := hax h hh ho
      refine ⟨fun t ht hf => ?_, fun t ht hf => ?_, fun k hk j hj e hf => ?_, fun k hk j hj e hf => ?_,
        fun k hk j hj e hf => ?_⟩
      · simp [vs t ht.1] at hf
      · have fc := SF.feats_of_co Φ t ht.1
        rw [vf _ fc.1, vf _ fc.2]; exact l2 t ht (vc t h ▸ hf)
      · simp [vs k hk.1] at hf
      · simp [vs k hk.1] at hf
      · rw [vc]; exact l5 k hk j hj e (vc k h ▸ hf)
    obtain ⟨H₀, w₀, hH₀, -, e₀⟩ := decode hs hG hv' fun t ht h _ hf => by simp [vs t ht] at hf
    -- a completion for each flag that is set
    let L := (Φ.sames.filter fun t => t.1 ≠ []).flatMap fun t =>
      ((opensBelow P t.2.2).filter fun h => v.attr (codeS Φ t) h).map fun h => (t, h)
    have mL : ∀ p, p ∈ L ↔ p.1 ∈ Φ.sames ∧ p.1.1 ≠ [] ∧ p.2 ∈ opensBelow P p.1.2.2 ∧
        v.attr (codeS Φ p.1) p.2 = true := by
      rintro ⟨t, h⟩
      simp only [L, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, h, ⟨h3, h4⟩, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨t, ⟨h1, h2⟩, h, ⟨h3, h4⟩, rfl, rfl⟩
    have real := fun p (hp : p ∈ L) =>
      have ⟨h1, h2, h3, h4⟩ := (mL p).1 hp
      have ⟨h5, h6, h7⟩ := mem_opensBelow.1 h3
      hR p.1 h1 h2 p.2 h3 G hG ((hax p.2 h5 h7).1 p.1 ⟨h1, h2, h6⟩ h4).1
    have : Nonempty Comp := ⟨G⟩
    choose! F hF1 hF2 hF3 f hf o o' ho ho' r1 r2 r3 r4 using real
    obtain ⟨K, w₁, hK, e₁, hE⟩ := glue_list hs hH₀ w₀ (L.map F) (by
      simp only [List.forall_mem_map]
      exact fun p hp => ⟨hF1 p hp, fun S T ℓ => (e₀ _ (wr S T ℓ)).symm.trans (hF2 p hp S T ℓ),
        fun x => (e₀ _ (wx x)).symm.trans (hF3 p hp x)⟩)
    simp only [List.forall_mem_map] at hE
    choose! g hg g1 g2 using fun p hp => hE p hp (f p) (hf p hp)
    -- one new leaf for each flag that is set
    obtain ⟨H, w, hH, hr, hx, hc, hsm⟩ := attach hs hK w₁ (L.map fun p => (o' p, p.1.1, some (g p).1)) (by
      simp only [List.forall_mem_map]
      intro p hp
      refine ⟨?_, g p, hg p hp, rfl, (g2 p hp).trans (ho' p hp)⟩
      have h3 := mem_opensBelow.1 ((mL p).1 hp).2.2.1
      by_contra hpt
      have := P.point_bottom hs (P.mem_refs_of_isHolder h3.1) (r3 p hp) (by simpa using hpt)
      rw [← this, not_point h3.2.2] at hpt
      exact hpt rfl)
    simp only [List.mem_map, exists_exists_and_eq_and, Option.some.injEq, exists_eq_left'] at hc hsm
    have up : ∀ p ∈ L, ∀ x ∈ P.ups (o' p), x ∈ P.ups p.2 := fun p hp =>
      (P.struct_up hs (P.mem_refs_of_isHolder (mem_opensBelow.1 ((mL p).1 hp).2.2.1).1) (r3 p hp)).2.1
    have dn : ∀ p ∈ L, ∀ s, P.den K s (g p).1 ↔ s ∈ P.ups (o p) := fun p hp s => by
      simp only [den, g1 p hp, ho p hp, Option.some.injEq, exists_eq_left']
    refine ⟨H, w, hH, cF0_iff (fun S T ℓ => (e₀ _ (wr S T ℓ)).trans ((e₁ (.route S T ℓ)).trans (hr S T ℓ)))
      (fun x => (e₀ _ (wx x)).trans ((e₁ (.ex x)).trans (hx x))) (fun a ha x => ?_) (fun t ht hne => ?_)
      fun t ht hne => ?_⟩
    · have h0 : (supC id P a x).holds P G v ↔ SomeSup P K w₁ a x := by
        refine Iff.trans ?_ ((e₀ _ (wa a ha x)).trans (e₁ (.some a x)))
        simp only [cF0, supC_iff, id, vf a ha]
      have h1 : SomeSup P H w a x ↔ CoSup P H w a a x := by simp [SomeSup, CoSup]
      rw [h1, hc, h0]
      refine ⟨fun h => .inl (by simpa [SomeSup, CoSup] using h), ?_⟩
      rintro (h | ⟨p, hp, h2, h3, -⟩)
      · simpa [SomeSup, CoSup] using h
      · obtain ⟨q1, q2, q3, q4⟩ := (mL p).1 hp
        obtain ⟨q5, q6, q7⟩ := mem_opensBelow.1 q3
        exact h0.1 (supC_iff.2 ⟨p.2, q5, up p hp x h2, ((hax p.2 q5 q7).1 p.1 ⟨q1, q2, q6⟩ q4).2 a h3⟩)
    · have h0 : (siteLfL id P t.1 t.2.1 t.2.2).holds P G v ↔ SameSiteL P K w₁ t.1 t.2.1 t.2.2 := by
        refine Iff.trans ?_ ((e₀ _ (wt t ht)).trans (e₁ (.same t.1 t.2.1 t.2.2)))
        simp only [cF0, hne, if_false, Lf.holds, fl]
        have : ¬ Flagged P v' (codeS Φ t) t.2.2 := by
          rintro ⟨h, -, -, -, h'⟩; simp [vs t ht] at h'
        rw [or_iff_left this, siteLfL_iff hs hG, siteLfL_iff hs hG]
        have : ∀ q, (∀ a ∈ t.1, v.attr (id a) q = true) ↔ ∀ a ∈ t.1, v'.attr (id a) q = true := fun q =>
          forall₂_congr fun a ha => by rw [id, vf a (SF.feats_of_same Φ t ht a ha)]
        simp only [this]
      rw [hsm, h0]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨h, h1, h2, h3, h4⟩
        have hp : (t, h) ∈ L := (mL _).2 ⟨ht, hne, mem_opensBelow.2 ⟨h1, h2, h3⟩, h4⟩
        exact ⟨_, hp, r2 _ hp, fun _ h => h, (dn _ hp _).2 (r1 _ hp)⟩
      · rintro ⟨p, hp, h2, h3, h4⟩
        obtain ⟨q1, q2, q3, q4⟩ := (mL p).1 hp
        obtain ⟨q5, q6, q7⟩ := mem_opensBelow.1 q3
        refine ⟨p.2, q5, up p hp _ h2, q7, (hax p.2 q5 q7).2.2.1 p.1 ⟨q1, q2, q6⟩ t ⟨ht, hne, up p hp _ h2⟩ ?_ q4⟩
        simp only [impS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨r4 p hp t ht hne h3 ((dn p hp _).1 h4) h2, fun a ha => h3 ha⟩
    · have h0 : (coLf id P t.1 t.2.1 t.2.2).holds P G v ∨ Flagged P v (codeC Φ t) t.2.2 ↔
          CoSup P K w₁ t.1 t.2.1 t.2.2 := by
        refine Iff.trans ?_ ((e₀ _ (wc t ht)).trans (e₁ (.co t.1 t.2.1 t.2.2)))
        have fc := SF.feats_of_co Φ t ht
        simp only [cF0, hne, if_false, Lf.holds, fl, coLf_iff hs hG, id, vf _ fc.1, vf _ fc.2, Flagged, vc]
      rw [hc, h0]
      refine ⟨.inl, ?_⟩
      rintro (h | ⟨p, hp, h2, h3, h4⟩)
      · exact h
      · obtain ⟨q1, q2, q3, q4⟩ := (mL p).1 hp
        obtain ⟨q5, q6, q7⟩ := mem_opensBelow.1 q3
        refine h0.1 (.inr ⟨p.2, q5, up p hp _ h2, q7, (hax p.2 q5 q7).2.2.2.1 p.1 ⟨q1, q2, q6⟩ t
          ⟨ht, hne, up p hp _ h2⟩ ?_ q4⟩)
        simp only [impSC, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h3, h4⟩

theorem exact_not_guarded : Exact Guards.P₂ (.same [0] 1 4) ∧ ¬ Guarded Guards.P₂ (.same [0] 1 4) := by
  refine ⟨(exact_iff_realizable (by decide)).2 ?_, fun h => absurd (h ([0], 1, 4) (by simp [SF.sames])).1 (by decide)⟩
  simp only [SF.sames, List.mem_singleton, forall_eq]
  intro _ h hh G hG hA
  obtain rfl : h = 4 := (by decide : ∀ h ∈ opensBelow Guards.P₂ 4, h = 4) h hh
  obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩⟩ := Cascade.Form.Pres.ans_one_iff.1 hA
  have h3 := (by decide : ∀ o ∈ Guards.P₂.refs, 4 ∈ Guards.P₂.ups o → o ∈ Guards.P₂.ups 4) o'
    (Guards.P₂.mem_refs_of_isHolder (hG.own _ (hG.edges f hf).2 o' ho').1) h2
  exact ⟨G, hG, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, f, hf, o, o', ho, ho', h1, h2, h3,
    fun _ _ _ _ => Guards.P₂.self_mem_ups _⟩

end Cascade.Form.LeafClaim.FlagTranslation
