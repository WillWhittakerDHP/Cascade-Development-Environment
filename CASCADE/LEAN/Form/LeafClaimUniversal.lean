import Form.LeafClaim

/-!
# Form.LeafClaimUniversal — possible yes of a universal claim at one restricted top

"Every leaf of `x` satisfies `ψ`", with `ψ` positive existential, is decided by neither the top nor
the bottom (`Form.LeafClaimCases`).  Its possible `yes` is decided at **one** restricted top: the top
restricted to the **largest self-consistent** set of holders.

A set `H` of holders is *self-consistent* (`Consistent`) when, in the top restricted to `H`, `ψ` holds
of every holder of `H` below `x` — that is, when the universal claim holds there
(`holds_all_topOn`).  Enlarging the set of holders only adds connections, so a positive existential
`ψ` true of a holder stays true (`leafMap_incl`); hence every self-consistent set survives the pruning
round that removes, from a set containing it, the holders below `x` at which `ψ` fails
(`subset_prune`).  Pruning all holders for as many rounds as there are holders reaches a fixed point
(`prune_pruneIter`), which is self-consistent (`largest_consistent`) and contains every
self-consistent set (`subset_largest`).  The conditions for a restricted top to be a completion are
monotone in the set of holders (`presOn_mono`, `knownOn_mono`), so:

**Theorem** (`possYes_all`).  The universal claim holds in some completion iff the top restricted to
the largest self-consistent set of holders is a completion.

With the bottoms carrying one idle leaf (`Form.LeafClaim.Claim.possNo_all`), this is the pair that
decides the class: possible yes at one restricted top found by at most `n` pruning rounds over `n`
holders, possible no at one idle-leaf bottom per holder below `x` (per resolved alternative).
-/

namespace Form
namespace LeafClaim
open RestrictedTop

/-- The environment binding `i` to the leaf `h`. -/
def atLeaf (i h : Nat) : Env := Function.update Env.empty i (some h)

theorem Env.map_id (ρ : Env) : Env.map id ρ = ρ := by
  funext j; simp [Env.map]

section Universal
variable (P : Pres) (i x : Nat) (ψ : Claim)

/-- `H` is **self-consistent** for "every leaf of `x` satisfies `ψ`": in the top restricted to `H`,
`ψ` holds of every holder of `H` below `x`. -/
def Consistent (H : List Nat) : Prop :=
  ∀ h ∈ H, x ∈ P.ups h → Claim.holds P (P.topOn H) (atLeaf i h) ψ

/-- One pruning round: remove the holders below `x` at which `ψ` fails in the current restricted top. -/
def prune (H : List Nat) : List Nat :=
  H.filter (fun h => !decide (x ∈ P.ups h) || Claim.eval P (P.topOn H) (atLeaf i h) ψ)

/-- `k` pruning rounds. -/
def pruneIter : Nat → List Nat → List Nat
  | 0, H => H
  | k + 1, H => pruneIter k (prune P i x ψ H)

/-- **The largest self-consistent set of holders.** -/
def largest : List Nat := pruneIter P i x ψ P.holders.length P.holders

/-- Possible yes of the universal claim, executed: one restricted top. -/
def possYesAllB : Bool :=
  presOn P (largest P i x ψ) && knownOn P (largest P i x ψ)

theorem prune_subset (H : List Nat) : prune P i x ψ H ⊆ H := (List.filter_sublist).subset

theorem pruneIter_subset : ∀ (k : Nat) (H : List Nat), pruneIter P i x ψ k H ⊆ H
  | 0, _ => fun _ h => h
  | k + 1, H => fun _ ha => prune_subset P i x ψ H (pruneIter_subset k _ ha)

/-- The universal claim in a restricted top is self-consistency. -/
theorem holds_all_topOn {H : List Nat} :
    Claim.holds P (P.topOn H) Env.empty (.all i x ψ) ↔ Consistent P i x ψ H := by
  simp only [Claim.holds, PF.holds, leafOf, Consistent, atLeaf]
  constructor
  · intro h a ha hx
    exact h a ⟨List.mem_append_left _ ha, x, rfl, a, by simp [Pres.topOn, owner, ha], hx⟩
  · rintro h a ⟨-, y, hy, o, ho, hyo⟩
    cases hy
    change owner H a = some o at ho
    simp only [owner] at ho
    split at ho
    · rename_i ha
      simp only [Option.some.injEq] at ho; subst ho
      exact h a ha hyo
    · cases ho

/-- **Enlarging the set of holders is a map of completions** (the identity on leaves). -/
theorem leafMap_incl {H K : List Nat} (hHK : H ⊆ K) (hK : ∀ h ∈ K, P.isHolder h = true) :
    LeafMap P (P.topOn H) (P.topOn K) id := by
  have hown : ∀ a ∈ leaves P H, owner K a = owner H a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · simp [owner, ha, hHK ha]
    · simp only [List.mem_singleton] at ha; subst ha
      have hK' := hub_not_mem P hK
      have hH' : P.hub ∉ H := fun h => hK' (hHK h)
      simp [owner, hK', hH']
  have hleaf : ∀ a ∈ leaves P H, a ∈ leaves P K := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (hHK ha)
    · exact List.mem_append_right _ ha
  refine ⟨fun e he => ?_, fun a ha => hleaf a ha, fun a ha y hy => ?_⟩
  · obtain ⟨h1, h2, hl⟩ := (mem_edges P).1 he
    exact (mem_edges P).2 ⟨hleaf _ h1, hleaf _ h2, by
      show P.lic (owner K e.1) (owner K e.2) = true
      rw [hown _ h1, hown _ h2]; exact hl⟩
  · obtain ⟨o, ho, hyo⟩ := hy
    refine ⟨o, ?_, hyo⟩
    change owner K a = some o
    rw [hown a ha]; exact ho

/-- **Every self-consistent set survives a pruning round** of any set of holders containing it. -/
theorem subset_prune (hψ : ψ.PosEx) {H K : List Nat} (hc : Consistent P i x ψ H) (hHK : H ⊆ K)
    (hK : ∀ h ∈ K, P.isHolder h = true) : H ⊆ prune P i x ψ K := by
  intro h hh
  refine List.mem_filter.2 ⟨hHK hh, ?_⟩
  by_cases hx : x ∈ P.ups h
  · have h1 := hc h hh hx
    have h2 := holds_map_posEx (B := noBase) (B' := noBase) (leafMap_incl P hHK hK) (topOn_edges P H)
      (fun b _ => b.elim) ψ _ hψ h1
    rw [Env.map_id] at h2
    simp [(Claim.eval_iff P _ (topOn_edges P K) ψ _).2 h2]
  · simp [hx]

theorem subset_pruneIter (hψ : ψ.PosEx) {H : List Nat} (hc : Consistent P i x ψ H) :
    ∀ (k : Nat) (K : List Nat), H ⊆ K → (∀ h ∈ K, P.isHolder h = true) → H ⊆ pruneIter P i x ψ k K
  | 0, _, hHK, _ => hHK
  | k + 1, K, hHK, hK => subset_pruneIter hψ hc k _ (subset_prune P i x ψ hψ hc hHK hK)
      (fun h hh => hK h (prune_subset P i x ψ K hh))

theorem pruneIter_of_fixed {H : List Nat} (h : prune P i x ψ H = H) : ∀ k, pruneIter P i x ψ k H = H
  | 0 => rfl
  | k + 1 => by simp only [pruneIter, h]; exact pruneIter_of_fixed h k

/-- **Pruning reaches a fixed point** within as many rounds as there are holders. -/
theorem prune_pruneIter : ∀ (k : Nat) (H : List Nat), H.length ≤ k →
    prune P i x ψ (pruneIter P i x ψ k H) = pruneIter P i x ψ k H
  | 0, H, hl => by
    obtain rfl : H = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | k + 1, H, hl => by
    by_cases hf : prune P i x ψ H = H
    · simp only [pruneIter, hf, pruneIter_of_fixed P i x ψ hf k]
    · have hlt : (prune P i x ψ H).length < H.length := by
        unfold prune
        rw [List.length_filter_lt_length_iff_exists]
        by_contra hn
        push Not at hn
        exact hf (List.filter_eq_self.2 hn)
      exact prune_pruneIter k _ (by omega)

/-- **The fixed point is self-consistent.** -/
theorem largest_consistent : Consistent P i x ψ (largest P i x ψ) := by
  have hfix := prune_pruneIter P i x ψ P.holders.length P.holders le_rfl
  intro h hh hx
  have := (List.filter_eq_self.1 hfix) h hh
  simp only [hx, decide_true, Bool.not_true, Bool.false_or] at this
  exact (Claim.eval_iff P _ (topOn_edges P _) ψ _).1 this

theorem largest_holders : ∀ h ∈ largest P i x ψ, P.isHolder h = true :=
  fun _ hh => (P.mem_holders).1 (pruneIter_subset P i x ψ _ _ hh)

/-- **The fixed point contains every self-consistent set of holders.** -/
theorem subset_largest (hψ : ψ.PosEx) {H : List Nat} (hc : Consistent P i x ψ H)
    (hH : ∀ h ∈ H, P.isHolder h = true) : H ⊆ largest P i x ψ :=
  subset_pruneIter P i x ψ hψ hc _ _ (fun h hh => (P.mem_holders).2 (hH h hh))
    (fun _ hh => (P.mem_holders).1 hh)

theorem presOn_mono {H K : List Nat} (hHK : H ⊆ K) (h : presOn P H = true) : presOn P K = true := by
  simp only [presOn, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
  intro y hy
  rcases h y hy with h | ⟨g, hg, hyg⟩
  · exact Or.inl h
  · exact Or.inr ⟨g, hHK hg, hyg⟩

theorem knownOn_mono {H K : List Nat} (hHK : H ⊆ K) (h : knownOn P H = true) : knownOn P K = true := by
  simp only [knownOn, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  intro e he
  obtain ⟨g, hg, g', hg', hx, hl⟩ := h e he
  exact ⟨g, hHK hg, g', hHK hg', hx, hl⟩

/-- A restricted top over holders is a completion exactly when it meets the existence and
realization conditions. -/
theorem completes_topOn_iff {H : List Nat} (hH : ∀ h ∈ H, P.isHolder h = true) :
    P.Completes (P.topOn H) ↔ presOn P H = true ∧ knownOn P H = true := by
  constructor
  · intro hc
    have hown : ∀ a o, (P.topOn H).owner a = some o → a ∈ H ∧ o = a := by
      intro a o ho
      change owner H a = some o at ho
      simp only [owner] at ho
      split at ho
      · rename_i ha; simp only [Option.some.injEq] at ho; exact ⟨ha, ho.symm⟩
      · cases ho
    refine ⟨?_, ?_⟩
    · simp only [presOn, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      intro y hy
      by_cases hu : y ∈ P.unsettled
      · exact Or.inl hu
      · obtain ⟨a, -, o, ho, hyo⟩ := hc.pres y hy hu
        obtain ⟨ha, hoa⟩ := hown a o ho
        exact Or.inr ⟨a, ha, hoa ▸ hyo⟩
    · simp only [knownOn, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      intro e he
      obtain ⟨f, hf, ⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩ := hc.kn e he
      obtain ⟨m1, rfl⟩ := hown _ _ ho1
      obtain ⟨m2, rfl⟩ := hown _ _ ho2
      have hl := hc.lic f hf
      rw [ho1, ho2] at hl
      exact ⟨f.1, m1, f.2, m2, ⟨h1, h2⟩, hl⟩
  · rintro ⟨h1, h2⟩; exact topOn_completes P hH h1 h2

/-- **Possible yes of a universal claim at one restricted top**: "every leaf of `x` satisfies
`ψ`", with `ψ` positive existential, holds in some completion iff the top restricted to the largest
self-consistent set of holders is a completion. -/
theorem possYes_all (hψ : ψ.PosEx) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty (.all i x ψ)) ↔
      presOn P (largest P i x ψ) = true ∧ knownOn P (largest P i x ψ) = true := by
  rw [possYes_positive P (φ := .all i x ψ) hψ.positive]
  constructor
  · rintro ⟨H, hH, hc, h⟩
    have hHh : ∀ h ∈ H, P.isHolder h = true :=
      fun h hh => (P.mem_holders).1 ((List.mem_sublists.1 hH).subset hh)
    have hcons := (holds_all_topOn P i x ψ).1 h
    have hsub := subset_largest P i x ψ hψ hcons hHh
    obtain ⟨h1, h2⟩ := (completes_topOn_iff P hHh).1 hc
    exact ⟨presOn_mono P hsub h1, knownOn_mono P hsub h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨largest P i x ψ, List.mem_sublists.2 ?_, topOn_completes P (largest_holders P i x ψ) h1 h2,
      (holds_all_topOn P i x ψ).2 (largest_consistent P i x ψ)⟩
    unfold largest
    -- the iterate is a filtered sublist of the holders
    suffices h : ∀ k (H : List Nat), (pruneIter P i x ψ k H).Sublist H from h _ _
    intro k
    induction k with
    | zero => intro H; exact List.Sublist.refl H
    | succ k ih => intro H; exact (ih _).trans List.filter_sublist

theorem possYesAllB_iff (hψ : ψ.PosEx) :
    possYesAllB P i x ψ = true ↔ ∃ G, P.Completes G ∧ Claim.holds P G Env.empty (.all i x ψ) := by
  rw [possYes_all P i x ψ hψ, possYesAllB, Bool.and_eq_true]

end Universal

end LeafClaim
end Form
