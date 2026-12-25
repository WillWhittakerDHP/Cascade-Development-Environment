import CascadeMemory.Inquiry.DisturbingTests.CellCovers
import CascadeMemory.Choice.Transversal.Compactness
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Traps for inquiries that end in a chosen cell

`FindsCells` makes every locally certified target answerable.  If some law is admitted, it fails exactly when, for
some choice of finitely many readings at each law, a family of sets of admitted laws keeps every inquiry from
finishing (`findsCells_iff_no_trap`).  With countably many readings allowed, `FindsCells` is also necessary for every
locally certified target to be answerable (`findsCells_iff_forall_answers`).  With uncountably many it is not: when the
laws are the countable subsets of an uncountable set and the readings ask for membership, each locally certified target
is answerable (`CountableSets.answers_of_locallyCertified`) and `FindsCells` fails (`CountableSets.not_findsCells`).  A
closed record with countably many readings, though it gives an inquiry for each such target, bounds no number of
readings (`LengthFirst`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree

universe u v x
variable {Θ : Type x} {D : Type u} {Ω : Type v} {r : Θ → D → Ω} {F : Set Θ} {A : Set D}

theorem findsCells_iff_no_trap (hF : F.Nonempty) :
    FindsCells r F A ↔ ∀ S : Θ → Finset D, (∀ c ∈ F, ↑(S c) ⊆ A) → ¬ ∃ 𝒲 : Set (Set Θ), F ∈ 𝒲 ∧ ∀ W ∈ 𝒲,
      (∀ c ∈ F, ∃ θ ∈ W, ∃ d ∈ S c, r θ d ≠ r c d) ∧ ∀ d ∈ A, ∃ o, {θ ∈ W | r θ d = o} ∈ 𝒲 := by
  refine forall₂_congr fun S _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨T, hT, h⟩ ⟨𝒲, hF𝒲, h𝒲⟩
    suffices ∀ (T : Tree D Ω Θ), UsesOnly A T → ∀ W ∈ 𝒲,
        ¬ ∀ θ ∈ W, run r T θ ∈ F ∧ ∀ d ∈ S (run r T θ), r θ d = r (run r T θ) d from this T hT F hF𝒲 h
    intro T hT W hW h
    induction T generalizing W with
    | done c =>
      obtain ⟨θ, hθ, -⟩ := (h𝒲 W hW).1 _ hF.some_mem
      obtain ⟨θ', hθ', d, hd, hne⟩ := (h𝒲 W hW).1 c (h θ hθ).1
      exact hne ((h θ' hθ').2 d hd)
    | ask d k ih =>
      obtain ⟨o, ho⟩ := (h𝒲 W hW).2 d hT.1
      refine ih o (hT.2 o) _ ho ?_
      rintro θ ⟨hθ, rfl⟩
      exact h θ hθ
  · by_contra hn
    refine h ⟨{W | ¬ ∃ T : Tree D Ω Θ, UsesOnly A T ∧ ∀ θ ∈ W, run r T θ ∈ F ∧ ∀ d ∈ S (run r T θ),
      r θ d = r (run r T θ) d}, hn, fun W hW => ⟨fun c hc => ?_, fun d hd => ?_⟩⟩
    · by_contra! h
      exact hW ⟨done c, trivial, fun θ hθ => ⟨hc, h θ hθ⟩⟩
    · by_contra h
      choose T hT h using fun o => not_not.1 (not_exists.1 h o)
      exact hW ⟨ask d T, ⟨hd, hT⟩, fun θ hθ => h _ θ ⟨hθ, rfl⟩⟩

theorem findsCells_iff_forall_answers [Nonempty Θ] (hA : A.Countable) :
    FindsCells r F A ↔ ∀ q : Θ → Θ, LocallyCertified r F A q → ∃ T : Tree D Ω Θ, UsesOnly A T ∧ Answers r F q T := by
  classical
  refine ⟨fun h _ hq => h.exists_answers hq, fun h S hS => ?_⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hA
  have hB (n : ℕ) : {d ∈ A | f d < n}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_lt_nat n).subset (by rintro _ ⟨d, hd, rfl⟩; exact hd.2))
      (hf.mono (Set.sep_subset ..))
  -- the laws not told from `θ` by the first `n` readings, and the first stage at which they lie in a chosen cell
  let C (n : ℕ) (θ : Θ) : Set Θ := {θ' ∈ F | ∀ d ∈ A, f d < n → r θ' d = r θ d}
  let Good (W : Set Θ) : Prop := ∃ c ∈ F, ∀ θ ∈ W, ∀ d ∈ S c, r θ d = r c d
  let N (θ : Θ) : ℕ := sInf {n | Good (C n θ)}
  choose! g hgF hg using fun (W : Set Θ) (h : Good W) => h
  have hN : ∀ θ ∈ F, Good (C (N θ) θ) := fun θ hθ => Nat.sInf_mem (s := {n | Good (C n θ)})
    ⟨(S θ).sup f + 1, θ, hθ, fun θ' h d hd => h.2 d (hS θ hθ hd) (Nat.lt_succ_of_le (Finset.le_sup hd))⟩
  obtain ⟨T, hT, h⟩ := h (fun θ => g (C (N θ) θ)) fun θ hθ => by
    refine ⟨(hB (N θ)).toFinset, fun d hd => ((hB _).mem_toFinset.1 hd).1, g (C (N θ) θ), fun θ' hθ' hag => ?_⟩
    have hC : ∀ n ≤ N θ, C n θ' = C n θ := fun n hn => Set.ext fun θ'' => and_congr_right fun _ =>
      forall₃_congr fun d hd hdn => by rw [hag d (by simpa using ⟨hd, hdn.trans_le hn⟩)]
    have h1 : N θ' ≤ N θ := Nat.sInf_le (show Good (C (N θ) θ') from hC _ le_rfl ▸ hN θ hθ)
    have h2 : N θ ≤ N θ' := Nat.sInf_le (show Good (C (N θ') θ) from hC _ h1 ▸ hN θ' hθ')
    simp only [h1.antisymm h2, hC _ le_rfl]
  refine ⟨T, hT, fun θ hθ => ?_⟩
  rw [h θ hθ]
  exact ⟨hgF _ (hN θ hθ), hg _ (hN θ hθ) θ ⟨hθ, fun _ _ _ => rfl⟩⟩

namespace Examples

namespace CountableSets

theorem answers_of_locallyCertified {D : Type u} {Ans : Type v} {q : (D → Bool) → Ans}
    (h : LocallyCertified (fun θ d => θ d) {θ | {d | θ d}.Countable} Set.univ q) :
    ∃ T : Tree D Bool Ans, UsesOnly Set.univ T ∧ Answers (fun θ d => θ d) {θ | {d | θ d}.Countable} q T := by
  classical
  have : Nonempty Ans := ⟨q fun _ => false⟩
  suffices ∃ K : Finset D, ∀ x ∈ {θ : D → Bool | {d | θ d}.Countable}, ∀ y ∈ {θ : D → Bool | {d | θ d}.Countable},
      (∀ d ∈ K, y d = x d) → q y = q x by
    obtain ⟨K, hK⟩ := this
    exact answers_of_uniform_certificate K.toList (by simp) (by simpa using hK)
  by_contra! hn
  choose x hx y hy hxy hne using hn
  choose! S _ a hS using h
  let K (n : ℕ) : Finset D := (fun K => K ∪ (S (x K) ∪ S (y K)))^[n] ∅
  have hK (n : ℕ) : K (n + 1) = K n ∪ (S (x (K n)) ∪ S (y (K n))) := Function.iterate_succ_apply' ..
  have hmono : Monotone K := monotone_nat_of_le_succ fun n => hK n ▸ Finset.subset_union_left
  -- cutting the two laws to the next stage keeps their values
  let cut (z : D → Bool) (n : ℕ) (d : D) : Bool := z d && decide (d ∈ K (n + 1))
  have hcut {z : D → Bool} (hz : {d | z d}.Countable) {n : ℕ} (h : S z ⊆ K (n + 1)) : q (cut z n) = q z := by
    rw [hS z hz z hz fun _ _ => rfl]
    refine hS z hz _ (hz.mono fun d hd => ?_) fun d hd => by simp [cut, h hd]
    simp only [cut, Set.mem_setOf_eq, Bool.and_eq_true] at hd
    exact hd.1
  let U := Filter.hyperfilter ℕ
  let l (d : D) : Bool := decide (∀ᶠ n in U, cut (x (K n)) n d = true)
  have hl (d : D) : ∀ᶠ n in U, cut (x (K n)) n d = l d := by
    by_cases h : ∀ᶠ n in U, cut (x (K n)) n d = true
    · simp [l, h]
    · simpa [l, h] using Ultrafilter.eventually_not.2 h
  have hl' (d : D) : ∀ᶠ n in U, cut (y (K n)) n d = l d := by
    refine (hl d).mp ?_
    by_cases hd : ∃ m, d ∈ K m
    · obtain ⟨m, hm⟩ := hd
      filter_upwards [Filter.Eventually.filter_mono (Nat.hyperfilter_le_atTop) (Filter.eventually_ge_atTop m)]
        with n hn h
      rw [← h]
      simp only [cut, hxy (K n) d (hmono hn hm)]
    · push Not at hd
      exact .of_forall fun n h => by rw [← h]; simp [cut, hd]
  have hlF : {d | l d}.Countable := by
    refine (Set.countable_iUnion fun n => (K n).countable_toSet).mono fun d hd => ?_
    by_contra hc
    simp only [Set.mem_iUnion, not_exists, Finset.mem_coe] at hc
    have : ∀ᶠ n in U, cut (x (K n)) n d = true := by simpa [l] using hd
    obtain ⟨n, hn⟩ := this.exists
    simp [cut, hc] at hn
  obtain ⟨n, h1, h2⟩ := (((S l).eventually_all.2 fun d _ => hl d).and
    ((S l).eventually_all.2 fun d _ => hl' d)).exists
  have hc (z : D → Bool) : {d | cut z n d}.Countable :=
    (K (n + 1)).countable_toSet.mono fun d hd => by simp_all [cut]
  refine hne (K n) ?_
  rw [← hcut (hx _) (n := n) (hK n ▸ by grind), ← hcut (hy _) (n := n) (hK n ▸ by grind), hS l hlF _ (hc _) h1,
    hS l hlF _ (hc _) h2]

theorem not_findsCells {D : Type u} [Uncountable D] :
    ¬ FindsCells (fun (θ : D → Bool) d => θ d) {θ | {d | θ d}.Countable} Set.univ := by
  classical
  intro h
  have hout : ∀ c : D → Bool, {d | c d}.Countable → ∃ d, c d = false := fun c hc => by
    by_contra! h
    exact not_countable (Set.countable_univ_iff.1 (hc.mono fun d _ => by simpa using h d))
  choose! e he using hout
  obtain ⟨T, -, hT⟩ := h (fun c => {e c}) (by simp)
  have path : ∀ T : Tree D Bool (D → Bool), ∃ (L : Finset D) (c : D → Bool),
      ∀ θ : D → Bool, (∀ d ∈ L, θ d = true) → run (fun θ d => θ d) T θ = c := fun T => by
    induction T with
    | done c => exact ⟨∅, c, fun _ _ => rfl⟩
    | ask d k ih =>
      obtain ⟨L, c, h⟩ := ih true
      refine ⟨insert d L, c, fun θ hθ => ?_⟩
      rw [run, hθ d (by simp)]
      exact h θ fun d hd => hθ d (by simp [hd])
  obtain ⟨L, c, hc⟩ := path T
  have := hT (fun d => decide (d ∈ insert (e c) L)) ((insert (e c) L).countable_toSet.mono (by simp [Set.subset_def]))
  rw [hc _ fun d hd => by simp [hd]] at this
  simpa [he c this.1] using this.2 (e c) (by simp)

end CountableSets

namespace LengthFirst

open Choice.Transversal

/-- `none` reports the length of the word, and `some k` its letter at `k`, if there is one. -/
def read (w : List Bool) : Option ℕ → ℕ ⊕ Option Bool
  | none => .inl w.length
  | some k => .inr w[k]?

theorem recordClosed : RecordClosed read Set.univ Set.univ := by
  classical
  intro p hp
  obtain ⟨w₀, -, h₀⟩ := hp {none} (by simp)
  obtain ⟨w, -, hw⟩ := hp (insert none ((Finset.range w₀.length).image some)) (by simp)
  have hlen : w.length = w₀.length := by
    simpa [read] using (hw none (by simp)).trans (h₀ none (by simp)).symm
  refine ⟨w, trivial, fun d _ => ?_⟩
  rcases d with _ | k
  · exact hw none (by simp)
  by_cases hk : k < w₀.length
  · exact hw _ (by simp [hk])
  · obtain ⟨w', -, h'⟩ := hp {none, some k} (by simp)
    have hlen' : w'.length = w₀.length := by
      simpa [read] using (h' none (by simp)).trans (h₀ none (by simp)).symm
    rw [← h' (some k) (by simp)]
    simp [read, List.getElem?_eq_none (show w.length ≤ k by omega), List.getElem?_eq_none (show w'.length ≤ k by omega)]

theorem locallyCertified : LocallyCertified read Set.univ Set.univ id := by
  classical
  intro w _
  refine ⟨insert none ((Finset.range w.length).image some), by simp, w, fun w' _ h => List.ext_getElem? fun k => ?_⟩
  have hlen : w'.length = w.length := by simpa [read] using h none (by simp)
  by_cases hk : k < w.length
  · simpa [read] using h (some k) (by simp [hk])
  · rw [id, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem not_pointSettleable (n : ℕ) :
    ¬ Settling.PointSettleable (fun w v : List Bool => w = v) (fun d w => read w d) Set.univ n Set.univ := by
  classical
  intro h
  obtain ⟨σ, hw, hs⟩ := h (List.replicate (n + 1) false) trivial
  obtain ⟨S, -, hS, y, hy⟩ := Settling.FreeAccess.certificate_of_settlesAt_card _ _ _ σ n _ _ hw hs
  obtain ⟨j, hj, hjS⟩ : ∃ j < n + 1, some j ∉ S := by
    by_contra! h
    have := Finset.card_le_card (s := (Finset.range (n + 1)).image some) (t := S) (by simpa [Finset.subset_iff] using h)
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_range] at this
    omega
  have e := (hy ((List.replicate (n + 1) false).set j true) trivial fun d hd => ?_).trans
    (hy _ trivial fun _ _ => rfl).symm
  · simpa [hj] using congrArg (·[j]?) e
  · rcases d with _ | k
    · simp [read]
    · have : j ≠ k := fun e => hjS (e ▸ hd)
      simp [read, this]

end LengthFirst

end Examples

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree
