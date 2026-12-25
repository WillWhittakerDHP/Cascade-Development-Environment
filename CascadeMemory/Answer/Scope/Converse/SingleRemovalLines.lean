import CascadeMemory.Answer.Scope.Converse.SingleRemoval

/-!
# Reading a scope report line by line

For a premise-family catalogue and an answered question.  When the run without premise `i` alone is not refused, the
line for a premise that is not warranted says `dispensable` exactly when some support of the reply's exclusion avoids
`i`, and `needed` exactly when `i` is essential, that is, lies in every support (`ablation_iff`).  A refused run gives
the line `notRun`.  When no premise is unclassified and no comparison run is refused, the scope label compares the
warranted premises only (`label_iff_of_classified`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.Converse
open Cascade.Answer Cascade.Support

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S}

theorem ablation_iff (F : FamCat S C) {p : S.Policy} {q : S.Q} {tags : List Status} {a : S.A} {r : S.Id} {i : ℕ}
    (h : S.askWith p q = .answered a r) (hi : i < C.size q) (hw : (statusAt tags i).warranted = false)
    (hrun : ∀ w, S.askWith p (C.keep q (allBut i)) ≠ .refused w) :
    ((i, .dispensable) ∈ (Setting.askScoped C p q tags).ablations ↔ F.SuppIn q (allBut i)) ∧
    ((∃ b, (i, .needed b) ∈ (Setting.askScoped C p q tags).ablations) ↔
      Essential (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ ↑(Finset.range (C.size q)) i) := by
  have ha := Setting.askWith_sound h
  have hline (x) : (i, x) ∈ (Setting.askScoped C p q tags).ablations ↔ Setting.ablate C p q a i = x := by
    simp [Setting.askScoped_ablations_of_answered h, Setting.ablations, hi, hw]
  cases hb : S.askWith p (C.keep q (allBut i)) with
  | refused w => exact absurd hb (hrun w)
  | answered b r' =>
    have hc := Setting.askWith_sound hb
    simp only [hline, Setting.ablate, hb, ← run_eq_iff F ha hc, ← removal_ne_iff_essential F hi ha hc]
    by_cases e : b = a <;> simp [e]

theorem label_iff_of_classified (F : FamCat S C) {p : S.Policy} {q : S.Q} {tags : List Status} {a : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) (hu : ∀ i < C.size q, statusAt tags i ≠ .unknown)
    (hna : ∀ w, (Setting.askScoped C p q tags).scope ≠ .notAnalysed w) :
    (((Setting.askScoped C p q tags).scope = .onlyWarranted ∨ (Setting.askScoped C p q tags).scope = .warranted) ↔
      F.SuppIn q (warrantedSet tags)) ∧
    ((∃ b, (Setting.askScoped C p q tags).scope = .restsOnAdded b) ↔ ¬ F.SuppIn q (warrantedSet tags)) ∧
    ∀ b, (Setting.askScoped C p q tags).scope ≠ .dependsOnUnclassified b := by
  have hd (b) : (Setting.askScoped C p q tags).scope ≠ .dependsOnUnclassified b := fun e =>
    have ⟨i, hi, hx⟩ := (Setting.scope_dependsOnUnclassified h e).2.2.2.2
    hu i hi hx
  obtain ⟨h1, h2, h3⟩ := label_iff F h hna
  refine ⟨h1, h2.trans (not_congr ⟨fun hs => ?_, suppIn_mono F⟩), hd⟩
  by_contra hn
  exact (h3.2 ⟨hn, hs⟩).elim hd

end Cascade.Answer.Scope.Converse
