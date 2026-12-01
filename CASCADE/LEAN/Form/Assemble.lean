import Form.Graph

/-!
# Form.Assemble — interface summaries, exact gluing of local pieces, and reuse after change

Local pieces are glued along an explicit **interface** `I` (a list of leaves).  Shared leaves
outside `I` are not permitted (`Separated`): sharing a name is not, by itself, an identification,
and an identification must be declared by putting the leaf on the interface.

* `HWalk E I k a b` — a walk whose intermediate leaves avoid the interface;
* `summ E I ℓ` — the interface summary: `(p, q, k)` for interface leaves `p, q` joined by such a
  walk of length `k ≤ ℓ`.  A summary entry is a summarized passage, **not** adjacency;
* `route_iff_summary` — for interface endpoints, a bounded route exists iff a summary walk of
  total length `≤ ℓ` exists (projection cuts the walk at interface leaves; lifting re-expands);
* `hwalk_glue` / `summ_glue` — for separated pieces the summary of the union is the union of the
  summaries (no hidden passage switches pieces without crossing the interface);
* `glue_exact` — **interface questions over the glued graph are answered from the local
  summaries alone**;
* `reuse_of_summary` — **incremental contract**: replacing a piece by one with the same summary
  (as a set) leaves every interface answer of the glued graph unchanged; otherwise the changed
  piece's summary must be recomputed and the summary query re-run (`Form.Demo` measures this);
* `sRouteB` — executable bounded route over a summary (`sRouteB_iff`).

The adverse cases are exhibited in `Form.Demo`: an added connection at an open boundary that
completes a distant route changes a summary; a shared premise changes several summaries; and
two pieces whose separate summaries allow passages that need incompatible shared conditions are
outside this (ungated, condition-free) contract.
-/

namespace Form

/-- A walk of `k ≥ 1` connections whose intermediate leaves avoid `I`. -/
inductive HWalk (E : List Edge) (I : List Nat) : Nat → Nat → Nat → Prop
  | edge {a b : Nat} : (a, b) ∈ E → HWalk E I 1 a b
  | step {k a m b : Nat} : (a, m) ∈ E → m ∉ I → HWalk E I k m b → HWalk E I (k + 1) a b

namespace HWalk
variable {E E' : List Edge} {I : List Nat}

theorem pos {k a b : Nat} (h : HWalk E I k a b) : 1 ≤ k := by cases h <;> omega

theorem toWalk {k a b : Nat} (h : HWalk E I k a b) : Walk E k a b := by
  induction h with
  | edge he => exact .cons he (.nil _)
  | step he _ _ ih => exact .cons he ih

theorem mono (hE : ∀ e ∈ E, e ∈ E') {k a b : Nat} (h : HWalk E I k a b) : HWalk E' I k a b := by
  induction h with
  | edge he => exact .edge (hE _ he)
  | step he hm _ ih => exact .step (hE _ he) hm ih

theorem snoc {k a m b : Nat} (h : HWalk E I k a m) (hm : m ∉ I) (he : (m, b) ∈ E) :
    HWalk E I (k + 1) a b := by
  induction h with
  | edge h1 => exact .step h1 hm (.edge he)
  | step h1 h2 _ ih => exact .step h1 h2 (ih hm he)

theorem first {k a b : Nat} (h : HWalk E I k a b) : ∃ m, (a, m) ∈ E := by
  cases h with
  | edge he => exact ⟨_, he⟩
  | step he _ _ => exact ⟨_, he⟩

end HWalk

/-- Cut a walk ending on the interface at its first interface leaf. -/
theorem Walk.cut {E : List Edge} {I : List Nat} :
    ∀ {k a t : Nat}, Walk E k a t → 1 ≤ k → t ∈ I →
      ∃ j m, 1 ≤ j ∧ j ≤ k ∧ m ∈ I ∧ HWalk E I j a m ∧ Walk E (k - j) m t
  | _, _, _, .nil _, hk, _ => by omega
  | k + 1, a, t, .cons (m := m') he w, _, ht => by
    by_cases hm : m' ∈ I
    · exact ⟨1, m', le_refl _, by omega, hm, .edge he, by simpa using w⟩
    · have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · cases w; exact absurd ht hm
        · exact hk
      obtain ⟨j, m, h1, h2, hmI, hw, rest⟩ := Walk.cut w hk ht
      exact ⟨j + 1, m, by omega, by omega, hmI, .step he hm hw, by
        rwa [show k + 1 - (j + 1) = k - j by omega]⟩

/-! ## Summaries -/

/-- Leaves reached from `p` by a hidden-intermediate walk of exactly `k + 1` connections. -/
def hl (E : List Edge) (I : List Nat) (p : Nat) : Nat → List Nat
  | 0 => succs E [p]
  | k + 1 => succs E ((hl E I p k).filter (fun v => !decide (v ∈ I)))

theorem mem_hl {E : List Edge} {I : List Nat} {p : Nat} :
    ∀ (k b : Nat), b ∈ hl E I p k ↔ HWalk E I (k + 1) p b
  | 0, b => by
    simp only [hl, mem_succs, List.mem_singleton]
    constructor
    · rintro ⟨a, rfl, he⟩; exact .edge he
    · intro h; cases h with
      | edge he => exact ⟨p, rfl, he⟩
      | step _ _ h' => exact absurd h'.pos (by omega)
  | k + 1, b => by
    simp only [hl, mem_succs, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      mem_hl k]
    constructor
    · rintro ⟨m, ⟨hw, hm⟩, he⟩
      exact hw.snoc hm he
    · intro h
      clear mem_hl
      -- split off the last connection
      have key : ∀ {j a c : Nat}, HWalk E I (j + 2) a c →
          ∃ m, HWalk E I (j + 1) a m ∧ m ∉ I ∧ (m, c) ∈ E := by
        intro j
        induction j with
        | zero =>
          intro a c h
          cases h with
          | step h1 h2 h3 =>
            cases h3 with
            | edge h4 => exact ⟨_, .edge h1, h2, h4⟩
            | step _ _ h5 => exact absurd h5.pos (by omega)
        | succ j ih =>
          intro a c h
          cases h with
          | step h1 h2 h3 =>
            obtain ⟨m, hw, hm, he⟩ := ih h3
            exact ⟨m, .step h1 h2 hw, hm, he⟩
      obtain ⟨m, hw, hm, he⟩ := key h
      exact ⟨m, ⟨hw, hm⟩, he⟩

/-- The hidden layers `0 … k` from `p`, each computed once. -/
def hlTab (E : List Edge) (I : List Nat) (p : Nat) : Nat → List (List Nat)
  | 0 => [succs E [p]]
  | k + 1 => let ls := hlTab E I p k
    ls ++ [succs E ((ls.getD k []).filter (fun v => !decide (v ∈ I)))]

theorem hlTab_length (E : List Edge) (I : List Nat) (p : Nat) : ∀ k, (hlTab E I p k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [hlTab, hlTab_length E I p k]

theorem hlTab_getD (E : List Edge) (I : List Nat) (p : Nat) :
    ∀ k j, j ≤ k → (hlTab E I p k).getD j [] = hl E I p j
  | 0, j, hj => by obtain rfl : j = 0 := by omega
                   rfl
  | k + 1, j, hj => by
    have hlen := hlTab_length E I p k
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · simp only [hlTab]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hlTab_getD E I p k j (by omega)
    · obtain rfl : j = k + 1 := by omega
      simp only [hlTab]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hl]
      rw [hlTab_getD E I p k k le_rfl]

/-- **The interface summary** with bound `ℓ` (hidden layers computed once per port). -/
def summ (E : List Edge) (I : List Nat) (ℓ : Nat) : List (Nat × Nat × Nat) :=
  I.flatMap (fun p => let tab := hlTab E I p ℓ
    (List.range ℓ).flatMap (fun k =>
      ((tab.getD k []).filter (fun q => decide (q ∈ I))).map (fun q => (p, q, k + 1))))

theorem mem_summ {E : List Edge} {I : List Nat} {ℓ p q w : Nat} :
    (p, q, w) ∈ summ E I ℓ ↔ p ∈ I ∧ q ∈ I ∧ 1 ≤ w ∧ w ≤ ℓ ∧ HWalk E I w p q := by
  simp only [summ, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp, k, hk, q', ⟨hq, hqI⟩, rfl, rfl, rfl⟩
    rw [hlTab_getD E I p' ℓ k (by omega)] at hq
    exact ⟨hp, hqI, by omega, by omega, (mem_hl k q').1 hq⟩
  · rintro ⟨hp, hq, h1, h2, hw⟩
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    exact ⟨p, hp, k, by omega, q, ⟨by rw [hlTab_getD E I p ℓ k (by omega)]; exact (mem_hl k q).2 hw,
      hq⟩, rfl, rfl, rfl⟩

/-- A walk through summary entries, with total length. -/
inductive SWalk (L : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Prop
  | nil (p : Nat) : SWalk L 0 p p
  | cons {p q r k w : Nat} : (p, q, w) ∈ L → 1 ≤ w → SWalk L k q r → SWalk L (w + k) p r

theorem SWalk.zero {L : List (Nat × Nat × Nat)} {k p t : Nat} (sw : SWalk L k p t) (hk : k = 0) :
    p = t := by
  cases sw with
  | nil => rfl
  | cons _ hw _ => omega

theorem SWalk.uncons {L : List (Nat × Nat × Nat)} {k p t : Nat} (sw : SWalk L k p t) (hk : 1 ≤ k) :
    ∃ q w k', (p, q, w) ∈ L ∧ 1 ≤ w ∧ SWalk L k' q t ∧ k = w + k' := by
  cases sw with
  | nil => omega
  | cons hx hw rest => exact ⟨_, _, _, hx, hw, rest, rfl⟩

theorem SWalk.mono {L L' : List (Nat × Nat × Nat)} (h : ∀ x ∈ L, x ∈ L') {k p r : Nat}
    (s : SWalk L k p r) : SWalk L' k p r := by
  induction s with
  | nil p => exact .nil p
  | cons hx hw _ ih => exact .cons (h _ hx) hw ih

/-- Summary route between interface lists. -/
def SRoute (L : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Prop :=
  ∃ s ∈ S, ∃ t ∈ T, ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ SWalk L k s t

theorem SRoute.mono {L L' : List (Nat × Nat × Nat)} (h : ∀ x ∈ L, x ∈ L') {S T : List Nat}
    {ℓ : Nat} : SRoute L S T ℓ → SRoute L' S T ℓ := by
  rintro ⟨s, hs, t, ht, k, h1, h2, w⟩; exact ⟨s, hs, t, ht, k, h1, h2, w.mono h⟩

/-- **Projection and lifting**: for interface endpoints, routes and summary routes coincide. -/
theorem route_iff_summary {E : List Edge} {I S T : List Nat} {ℓ : Nat}
    (hS : ∀ s ∈ S, s ∈ I) (hT : ∀ t ∈ T, t ∈ I) :
    RouteP E (· ∈ S) (· ∈ T) ℓ ↔ SRoute (summ E I ℓ) S T ℓ := by
  constructor
  · rintro ⟨s, t, k, hs, ht, h1, h2, w⟩
    -- strong induction on the walk length
    have main : ∀ n, ∀ {k a}, k ≤ n → a ∈ I → Walk E k a t → k ≤ ℓ → SWalk (summ E I ℓ) k a t := by
      intro n
      induction n with
      | zero => intro k a hk _ w _; obtain rfl : k = 0 := by omega
                cases w; exact .nil _
      | succ n ih =>
        intro k a hk ha w hkl
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · cases w; exact .nil _
        · obtain ⟨j, m, hj1, hjk, hmI, hw, rest⟩ := w.cut hpos (hT t ht)
          have hsum : (a, m, j) ∈ summ E I ℓ := mem_summ.2 ⟨ha, hmI, hj1, by omega, hw⟩
          have := SWalk.cons hsum hj1 (ih (k := k - j) (by omega) hmI rest (by omega))
          rwa [show j + (k - j) = k by omega] at this
    exact ⟨s, hs, t, ht, k, h1, h2, main k le_rfl (hS s hs) w h2⟩
  · rintro ⟨s, hs, t, ht, k, h1, h2, sw⟩
    have lift : ∀ {k p r}, SWalk (summ E I ℓ) k p r → Walk E k p r := by
      intro k p r sw
      induction sw with
      | nil p => exact .nil p
      | cons hx _ _ ih =>
        obtain ⟨_, _, _, _, hw⟩ := mem_summ.1 hx
        exact hw.toWalk.append ih
    exact ⟨s, t, k, hs, ht, h1, h2, lift sw⟩

/-! ## Gluing separated pieces -/

/-- Leaves occurring in a connection list. -/
def Occ (E : List Edge) (v : Nat) : Prop := ∃ e ∈ E, e.1 = v ∨ e.2 = v

/-- The pieces share no leaf outside the interface. -/
def Separated (E₁ E₂ : List Edge) (I : List Nat) : Prop := ∀ v, Occ E₁ v → Occ E₂ v → v ∈ I

/-- A hidden passage in the union stays inside one piece. -/
theorem hwalk_glue {E₁ E₂ : List Edge} {I : List Nat} (hsep : Separated E₁ E₂ I) :
    ∀ {k a b : Nat}, HWalk (E₁ ++ E₂) I k a b → HWalk E₁ I k a b ∨ HWalk E₂ I k a b := by
  intro k a b h
  induction h with
  | edge he =>
    rcases List.mem_append.1 he with he | he
    · exact Or.inl (.edge he)
    · exact Or.inr (.edge he)
  | @step k a m b he hm rest ih =>
    rcases List.mem_append.1 he with he | he <;> rcases ih with ih | ih
    · exact Or.inl (.step he hm ih)
    · obtain ⟨m', hm'⟩ := ih.first
      exact absurd (hsep m ⟨_, he, Or.inr rfl⟩ ⟨_, hm', Or.inl rfl⟩) hm
    · obtain ⟨m', hm'⟩ := ih.first
      exact absurd (hsep m ⟨_, hm', Or.inl rfl⟩ ⟨_, he, Or.inr rfl⟩) hm
    · exact Or.inr (.step he hm ih)

theorem summ_glue {E₁ E₂ : List Edge} {I : List Nat} (hsep : Separated E₁ E₂ I) (ℓ : Nat) :
    ∀ x, x ∈ summ (E₁ ++ E₂) I ℓ ↔ x ∈ summ E₁ I ℓ ++ summ E₂ I ℓ := by
  rintro ⟨p, q, w⟩
  rw [List.mem_append, mem_summ, mem_summ, mem_summ]
  constructor
  · rintro ⟨hp, hq, h1, h2, hw⟩
    rcases hwalk_glue hsep hw with hw | hw
    · exact Or.inl ⟨hp, hq, h1, h2, hw⟩
    · exact Or.inr ⟨hp, hq, h1, h2, hw⟩
  · rintro (⟨hp, hq, h1, h2, hw⟩ | ⟨hp, hq, h1, h2, hw⟩)
    · exact ⟨hp, hq, h1, h2, hw.mono (fun e he => List.mem_append_left _ he)⟩
    · exact ⟨hp, hq, h1, h2, hw.mono (fun e he => List.mem_append_right _ he)⟩

/-- **Exact gluing**: interface questions over separated pieces are answered from their
summaries alone. -/
theorem glue_exact {E₁ E₂ : List Edge} {I S T : List Nat} {ℓ : Nat} (hsep : Separated E₁ E₂ I)
    (hS : ∀ s ∈ S, s ∈ I) (hT : ∀ t ∈ T, t ∈ I) :
    RouteP (E₁ ++ E₂) (· ∈ S) (· ∈ T) ℓ ↔ SRoute (summ E₁ I ℓ ++ summ E₂ I ℓ) S T ℓ := by
  rw [route_iff_summary hS hT]
  constructor
  · exact SRoute.mono (fun x hx => (summ_glue hsep ℓ x).1 hx)
  · exact SRoute.mono (fun x hx => (summ_glue hsep ℓ x).2 hx)

/-- **Reuse after an internal change**: if a piece is replaced by one with the same summary
(as a set of entries), every interface answer of the glued graph is unchanged. -/
theorem reuse_of_summary {E₁ E₁' E₂ : List Edge} {I S T : List Nat} {ℓ : Nat}
    (hsep : Separated E₁ E₂ I) (hsep' : Separated E₁' E₂ I)
    (hS : ∀ s ∈ S, s ∈ I) (hT : ∀ t ∈ T, t ∈ I)
    (hsame : ∀ x, x ∈ summ E₁' I ℓ ↔ x ∈ summ E₁ I ℓ) :
    RouteP (E₁' ++ E₂) (· ∈ S) (· ∈ T) ℓ ↔ RouteP (E₁ ++ E₂) (· ∈ S) (· ∈ T) ℓ := by
  rw [glue_exact hsep' hS hT, glue_exact hsep hS hT]
  constructor
  · exact SRoute.mono (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_left _ ((hsame x).1 h)
      · exact List.mem_append_right _ h)
  · exact SRoute.mono (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_left _ ((hsame x).2 h)
      · exact List.mem_append_right _ h)

/-! ## Executable summary query -/

/-- The next backward layer (total `d + 1`) from the table of layers `0 … d`. -/
def bwNext (L : List (Nat × Nat × Nat)) (tab : List (List Nat)) (d : Nat) : List Nat :=
  ((List.range (d + 1)).flatMap (fun j =>
    (L.filter (fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ tab.getD j []))).map
      (fun x => x.1))).dedup

/-- Table of backward layers `0 … d` (each layer computed once). -/
def bwTab (L : List (Nat × Nat × Nat)) (T : List Nat) : Nat → List (List Nat)
  | 0 => [T]
  | d + 1 => bwTab L T d ++ [bwNext L (bwTab L T d) d]

theorem bwTab_length (L : List (Nat × Nat × Nat)) (T : List Nat) :
    ∀ d, (bwTab L T d).length = d + 1
  | 0 => rfl
  | d + 1 => by simp [bwTab, bwTab_length L T d]

theorem mem_bwTab (L : List (Nat × Nat × Nat)) (T : List Nat) :
    ∀ d j, j ≤ d → ∀ p, p ∈ (bwTab L T d).getD j [] ↔ ∃ t ∈ T, SWalk L j p t := by
  intro d
  induction d with
  | zero =>
    intro j hj p
    obtain rfl : j = 0 := by omega
    simp only [bwTab, List.getD_cons_zero]
    constructor
    · intro h; exact ⟨p, h, .nil p⟩
    · rintro ⟨t, ht, sw⟩; rw [sw.zero rfl]; exact ht
  | succ d ih =>
    intro j hj p
    have hlen := bwTab_length L T d
    rcases Nat.lt_or_ge j (d + 1) with hjd | hjd
    · rw [bwTab, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih j (by omega) p
    · obtain rfl : j = d + 1 := by omega
      rw [bwTab, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      simp only [bwNext, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, ⟨p', q, w⟩, ⟨hx, hsum, hq⟩, rfl⟩
        obtain ⟨t, ht, sw⟩ := (ih j (by omega) q).1 hq
        refine ⟨t, ht, ?_⟩
        simp only at hsum
        have := SWalk.cons hx (by omega) sw
        rwa [hsum] at this
      · rintro ⟨t, ht, sw⟩
        obtain ⟨q, w, k, hx, hw, rest, hkw⟩ := sw.uncons (by omega)
        exact ⟨k, by omega, (p, q, w), ⟨hx, by simp; omega, (ih k (by omega) q).2 ⟨t, ht, rest⟩⟩, rfl⟩

/-- **Executable bounded route over a summary.** -/
def sRouteB (L : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Bool :=
  let tab := bwTab L T ℓ
  (List.range ℓ).any (fun i => (tab.getD (i + 1) []).any (fun p => decide (p ∈ S)))

theorem sRouteB_iff {L : List (Nat × Nat × Nat)} {S T : List Nat} {ℓ : Nat} :
    sRouteB L S T ℓ = true ↔ SRoute L S T ℓ := by
  simp only [sRouteB, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, p, hp, hpS⟩
    obtain ⟨t, ht, sw⟩ := (mem_bwTab L T ℓ (i + 1) (by omega) p).1 hp
    exact ⟨p, hpS, t, ht, i + 1, by omega, by omega, sw⟩
  · rintro ⟨s, hs, t, ht, k, h1, h2, sw⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    exact ⟨i, by omega, s, (mem_bwTab L T ℓ (i + 1) (by omega) s).2 ⟨t, ht, sw⟩, hs⟩

/-- **Incremental answer**: interface routes of the glued graph, computed from the two
summaries. -/
def glueAsk (L₁ L₂ : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Bool :=
  sRouteB (L₁ ++ L₂) S T ℓ

theorem glueAsk_iff {E₁ E₂ : List Edge} {I S T : List Nat} {ℓ : Nat} (hsep : Separated E₁ E₂ I)
    (hS : ∀ s ∈ S, s ∈ I) (hT : ∀ t ∈ T, t ∈ I) :
    glueAsk (summ E₁ I ℓ) (summ E₂ I ℓ) S T ℓ = true ↔ RouteP (E₁ ++ E₂) (· ∈ S) (· ∈ T) ℓ := by
  rw [glueAsk, sRouteB_iff, glue_exact hsep hS hT]

/-- Executable separation check. -/
def occs (E : List Edge) : List Nat := E.flatMap (fun e => [e.1, e.2])

def separatedB (E₁ E₂ : List Edge) (I : List Nat) : Bool :=
  (occs E₁).all (fun v => decide (v ∈ I) || !decide (v ∈ occs E₂))

theorem separatedB_sound {E₁ E₂ : List Edge} {I : List Nat} (h : separatedB E₁ E₂ I = true) :
    Separated E₁ E₂ I := by
  rintro v ⟨e, he, hv⟩ ⟨e', he', hv'⟩
  simp only [separatedB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  have hocc : ∀ (E : List Edge) (e : Edge), e ∈ E → (e.1 = v ∨ e.2 = v) → v ∈ occs E := by
    intro E e he hv
    simp only [occs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨e, he, by rcases hv with h | h <;> simp [h]⟩
  rcases h v (hocc _ e he hv) with h | h
  · exact h
  · exact absurd (hocc _ e' he' hv') h

end Form
