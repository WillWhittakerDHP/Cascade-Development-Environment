import CascadeMemory.Organization.CellScope.ListingStability

/-!
# Unsatisfiability as listing stability

A conjunctive normal form with variables below `K` becomes a question about one description with a single,
unlisted candidate, over one perspective of `K + 1` classes, with no constraint, report, law or
quantifier; the question is listing-stable exactly when the form is unsatisfiable
(`listingStable_iff_unsat`).  The question reads only class blobs (`question_classBlobs`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing.Unsatisfiability
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

/-- A clause as a formula: the literal `(k, true)` says that description `0` is in class `k`, and `(k, false)`
that it is not. -/
def clause (c : List (ℕ × Bool)) : Fml :=
  c.foldr (fun l p => .or (if l.2 then .constituent (2 + l.1) (.d 0) else .not (.constituent (2 + l.1) (.d 0))) p) .ff

/-- "Description `0` is in class `K`, and satisfies `f`."  The additional class `K` makes the body false of an
unlisted bearer whatever `f` is. -/
def question (K : ℕ) (f : List (List (ℕ × Bool))) : Question :=
  ⟨.denotes (.d 0), .and (.constituent (2 + K) (.d 0)) (f.foldr (fun c p => .and (clause c) p) .tt)⟩

/-- One perspective with `K + 1` classes and nothing listed. -/
def spec (K : ℕ) : Spec := ⟨1, List.replicate (K + 1) 0, [], fun _ _ => false⟩

/-- One description, with the unlisted candidate `0`. -/
def input (K : ℕ) : Input := ⟨1, [[some 0]], (spec K).org, [], [], [], []⟩

theorem body_iff {A : Atoms} {W : World} (hW : W.ref 0 = some 0) (K : ℕ) (f : List (List (ℕ × Bool))) :
    fsemA A 1 W [] [] (question K f).body ↔
      A.constituent (2 + K) 0 ∧ ∀ c ∈ f, ∃ l ∈ c, (A.constituent (2 + l.1) 0 ↔ l.2 = true) := by
  have hc (c : List (ℕ × Bool)) :
      fsemA A 1 W [] [] (clause c) ↔ ∃ l ∈ c, (A.constituent (2 + l.1) 0 ↔ l.2 = true) := by
    induction c with
    | nil => simp [clause, fsemA]
    | cons l c ih =>
      rw [clause, List.foldr_cons, fsemA, ← clause, ih]
      rcases l with ⟨k, _ | _⟩ <;> simp [fsemA, Tm.eval, hW]
  have hf : fsemA A 1 W [] [] (f.foldr (fun c p => .and (clause c) p) .tt) ↔
      ∀ c ∈ f, ∃ l ∈ c, (A.constituent (2 + l.1) 0 ↔ l.2 = true) := by
    induction f with
    | nil => simp [fsemA]
    | cons c f ih => rw [List.foldr_cons, fsemA, ih, hc]; simp
  rw [question, fsemA, hf]
  simp [fsemA, Tm.eval, hW]

theorem question_classBlobs {K : ℕ} {f : List (List (ℕ × Bool))} (hK : ∀ c ∈ f, ∀ l ∈ c, l.1 < K) :
    ∀ k ∈ relevantKeysC (input K).toA (question K f), k.whole < (spec K).classBlobBound := by
  have hB : (spec K).classBlobBound = K + 3 := by simp [Spec.classBlobBound, Spec.K, spec]; omega
  have hc (c : List (ℕ × Bool)) (h : ∀ l ∈ c, l.1 < K) : ∀ k ∈ ckeys [] (clause c), k.whole < K + 3 := by
    induction c with
    | nil => simp [clause, ckeys]
    | cons l c ih =>
      have := h l List.mem_cons_self
      have := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
      rcases l with ⟨n, _ | _⟩ <;> simp_all [clause, ckeys, Key.whole] <;> omega
  have hf : ∀ k ∈ ckeys [] (f.foldr (fun c p => .and (clause c) p) .tt), k.whole < K + 3 := by
    induction f with
    | nil => simp [ckeys]
    | cons c f ih =>
      have := hc c (hK c List.mem_cons_self)
      have := ih fun c hc => hK c (List.mem_cons_of_mem _ hc)
      simp only [List.foldr_cons, ckeys, List.mem_append]
      rintro k (h | h) <;> simp_all
  intro k hk
  rw [hB]
  simp only [relevantKeysC, question, input, Input.toA, ckeys, List.flatMap_nil, List.append_nil, List.nil_append,
    List.mem_append, List.mem_singleton] at hk
  rcases hk with rfl | hk
  · simp [Key.whole]; omega
  · exact hf k hk

theorem listingStable_iff_unsat {K : ℕ} {f : List (List (ℕ × Bool))} (hK : ∀ c ∈ f, ∀ l ∈ c, l.1 < K) :
    ListingStable (spec K) (input K) (question K f) ↔
      ¬ ∃ v : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, v l.1 = l.2 := by
  classical
  have hex (A : Atoms) : ∃ W, AdmissibleA A (input K).toA W :=
    ⟨world [some 0], world_admissible rfl rfl _ rfl (by simp [input, Input.toA])⟩
  have href {A : Atoms} {W : World} (hW : AdmissibleA A (input K).toA W) : W.ref 0 = some 0 :=
    ref0 hW Nat.one_pos rfl
  have hno (S' : Spec) (h : ¬ (S'.org.atoms.constituent (2 + K) 0 ∧
      ∀ c ∈ f, ∃ l ∈ c, (S'.org.atoms.constituent (2 + l.1) 0 ↔ l.2 = true))) :
      semanticAnswer { input K with org := S'.org } (question K f) = .determined .no := by
    rw [Organization.Atoms.semanticAnswer_eq]
    exact verdict_no (hex _) fun W hW =>
      ⟨by simp [question, fsemA, Tm.eval, href hW], fun hb => h ((body_iff (href hW) K f).1 hb)⟩
  have hS := hno (spec K) fun h => (spec K).unlisted_holds_nowhere (by simp [spec]) (.constituent _) h.1
  constructor
  · rintro h ⟨v, hv⟩
    let S' : Spec := { spec K with bs := [0], cls := fun k _ => k == K || v k }
    have hat {k : ℕ} (hk : k < K + 1) : S'.org.atoms.constituent (2 + k) 0 ↔ (k == K || v k) = true := by
      rw [S'.constituent_classBlob_iff (by simp [Spec.classBlobBound, Spec.K, S', spec]; omega)]
      simp [Spec.ClassPred, S', spec, show ¬ 2 + k ≤ 1 by omega]
    have hyes : semanticAnswerA S'.org.atoms (input K).toA (question K f) = .determined .yes := by
      refine verdict_yes (hex _) fun W hW => ⟨by simp [question, fsemA, Tm.eval, href hW],
        (body_iff (href hW) K f).2 ⟨(hat K.lt_succ_self).2 (by simp), fun c hc => ?_⟩⟩
      obtain ⟨l, hl, hvl⟩ := hv c hc
      have hlK := hK c hc l hl
      exact ⟨l, hl, by rw [hat (by omega), ← hvl]; simp [hlK.ne]⟩
    have hv := h S' ⟨rfl, rfl, by simp [spec], by simp [spec]⟩
    rw [hS, Organization.Atoms.semanticAnswer_eq] at hv
    cases hyes.symm.trans hv
  · intro h S' _
    rw [hS, hno S' fun hs => h ⟨fun k => decide (S'.org.atoms.constituent (2 + k) 0), fun c hc => ?_⟩]
    obtain ⟨l, hl, hi⟩ := hs.2 c hc
    exact ⟨l, hl, by rw [Bool.eq_iff_iff]; simpa using hi⟩

end Cascade.Organization.CellScope.Listing.Unsatisfiability
