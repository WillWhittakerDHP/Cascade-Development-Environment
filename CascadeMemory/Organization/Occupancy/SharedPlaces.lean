import Cascade.Org
import CascadeMemory.Organization.Occupancy.Replacement

/-!
# Occupancy of roles compared with placement at atomic blobs

An occupancy says which constituent fills a role, a model `μ` which bearers stand at a blob.  A relation between places
and bearers puts each bearer at one place at most exactly when it is a partial function from bearers to places
(`exists_place_iff`).  Atomic disjointness says this of the atomic blobs of an organization (`atomicPairs_iff`), and the
field `inj` of `Replacement.Evicting.ECfg` says it of evicting occupancy, which also allows at most one bearer at a
place. Total occupancy (`Replacement.Config`) satisfies it only when `occ` is injective: a constituent filling two
roles is no placement at atomic blobs of a well-formed organization.

The result for evicting occupancy carries over to places that hold several bearers.  With two places or more and
finitely many bearers placed, two placements that show the same conditions after every sequence of moves are equal
(`moves_future_equiv_iff`, beside `Replacement.Evicting.installs_future_equiv_iff`).  Under total occupancy
installations forget all of the occupancy that the role state does not show (`Replacement.installs_future_equiv_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.SharedPlaces

theorem exists_place_iff {R K : Type*} {At : R → K → Prop} :
    (∃ place : K → Option R, ∀ r k, At r k ↔ place k = some r) ↔ ∀ r r' k, At r k → At r' k → r = r' := by
  classical
  refine ⟨fun ⟨p, h⟩ r r' k hr hr' => Option.some_inj.1 (((h r k).1 hr).symm.trans ((h r' k).1 hr')), fun h =>
    ⟨fun k => if e : ∃ r, At r k then some e.choose else none, fun r k => ?_⟩⟩
  by_cases e : ∃ r, At r k <;> simp only [e, dite_true, dite_false]
  · exact ⟨fun hr => congrArg some (h _ _ k e.choose_spec hr), fun hr => Option.some_inj.1 hr ▸ e.choose_spec⟩
  · simpa using fun hr => e ⟨r, hr⟩

theorem atomicPairs_iff {O : Org} : O.atomicPairs = true ↔
    ∃ place : ℕ → Option (Fin O.n), ∀ x b, (O.H.sub x = [] ∧ b ∈ O.μ x) ↔ place b = some x := by
  rw [exists_place_iff]
  simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
  exact forall₂_congr fun x y => ⟨by grind, by grind⟩

/-- Each constituent stands at one place or at none, and a place may hold several. -/
structure Placement (R K V : Type*) where
  place : K → Option R
  cond : K → V

namespace Placement
variable {R K V : Type*} [DecidableEq K]

/-- The conditions found at a place. -/
def shown (σ : Placement R K V) (r : R) : Set V := σ.cond '' {k | σ.place k = some r}

/-- Move each listed constituent in turn to the place listed with it.  Nothing else moves. -/
def moves (σ : Placement R K V) (w : List (R × K)) : Placement R K V :=
  w.foldl (fun σ m => { σ with place := Function.update σ.place m.2 (some m.1) }) σ

theorem moves_future_equiv_iff [Nontrivial R] {σ σ' : Placement R K V} (hσ : {k | σ.place k ≠ none}.Finite)
    (hσ' : {k | σ'.place k ≠ none}.Finite) : (∀ w, (σ.moves w).shown = (σ'.moves w).shown) ↔ σ = σ' := by
  refine ⟨fun h => ?_, fun h _ => h ▸ rfl⟩
  have cond (σ : Placement R K V) w : (σ.moves w).cond = σ.cond := by
    induction w generalizing σ with
    | nil => rfl
    | cons m w ih => exact ih _
  have away (σ : Placement R K V) (r : R) (l : List K) (k : K) :
      (σ.moves (l.map (r, ·))).place k = if k ∈ l then some r else σ.place k := by
    induction l generalizing σ with
    | nil => simp [moves]
    | cons j l ih =>
      refine (ih _).trans ?_
      by_cases hk : k ∈ l <;> by_cases hj : k = j <;> simp [hk, hj]
  have shown_only {τ : Placement R K V} {s : R} {k : K} (h : ∀ j ≠ k, τ.place j ≠ some s) :
      τ.shown s = {v | τ.place k = some s ∧ τ.cond k = v} := by
    ext v
    exact ⟨fun ⟨j, hj, e⟩ => by obtain rfl : j = k := not_not.1 (h j · hj); exact ⟨hj, e⟩, fun ⟨hk, e⟩ => ⟨k, hk, e⟩⟩
  -- with every other placed constituent moved to `r`, another place shows `k` alone
  have key (k : K) {r s : R} (hrs : r ≠ s) : ∃ l : List K, k ∉ l ∧ ∀ τ ∈ ({σ, σ'} : Set (Placement R K V)),
      ∀ j ≠ k, (τ.moves (l.map (r, ·))).place j ≠ some s := by
    refine ⟨((hσ.toFinset ∪ hσ'.toFinset).erase k).toList, by simp, ?_⟩
    rintro τ (rfl | rfl) j hj <;> rw [away] <;> split_ifs with hl <;> simp_all
  have hc k : σ.cond k = σ'.cond k := by
    obtain ⟨r, s, hrs⟩ := exists_pair_ne R
    obtain ⟨l, -, hl⟩ := key k hrs
    have e := congrFun (h (l.map (r, ·) ++ [(s, k)])) s
    have app (τ : Placement R K V) (hτ : τ ∈ ({σ, σ'} : Set (Placement R K V))) :
        (τ.moves (l.map (r, ·) ++ [(s, k)])).shown s = {τ.cond k} := by
      rw [shown_only (k := k) fun j hj => ?_, cond]
      · ext; simp [moves, eq_comm]
      · simpa [moves, hj] using hl τ hτ j hj
    simpa [app] using e
  have hp k s : σ.place k = some s ↔ σ'.place k = some s := by
    obtain ⟨r, hrs⟩ := exists_ne s
    obtain ⟨l, hk, hl⟩ := key k hrs
    have e := congrFun (h (l.map (r, ·))) s
    rw [shown_only (hl σ (by simp)), shown_only (hl σ' (by simp))] at e
    simpa [away, hk, cond, hc] using Set.ext_iff.1 e (σ.cond k)
  obtain ⟨p, c⟩ := σ
  obtain ⟨p', c'⟩ := σ'
  congr
  exacts [funext fun k => Option.ext (hp k), funext hc]

end Placement
end Cascade.Organization.Occupancy.SharedPlaces
