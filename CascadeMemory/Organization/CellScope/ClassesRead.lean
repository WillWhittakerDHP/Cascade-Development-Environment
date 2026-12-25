import CascadeMemory.Organization.CellScope.Completion
import CascadeMemory.Organization.CellScope.ExactMarker

/-!
# Stability on the class-blob fragment, by the classes read

When every call-closed key names a class blob, a verdict over a classification depends only on which
candidates are listed and on their entries in the classes those keys read (`semanticAnswer_congr_read`).
So listing stability is decided by the `(1 + 2 ^ |R|) ^ |U|` assignments of "unlisted", or a vector over the classes
read `R`, to the unlisted candidates `U` (`stable_iff_read`); `length_assigns` counts those of `stable_iff_finite`.
A classification with the same classes and listing gives the verdict obtained by keeping only its changes at candidates
and classes read (`semanticAnswer_changeEntries`), so stability under changing the entries of any set `O` is decided by
the changes within `O` at candidates and classes read (`entries_stable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

instance (S : Spec) (X j : ℕ) : Decidable (ReadsClass S X j) := by
  unfold ReadsClass; infer_instance

/-- The classes read by the blobs of the call-closed keys. -/
def readClasses (S : Spec) (I : Input) (q : Question) : Finset ℕ :=
  (Finset.range S.K).filter fun j => ∃ k ∈ relevantKeysC I.toA q, ReadsClass S k.whole j

theorem semanticAnswer_congr_read {S S' : Spec} {I : Input} {q : Question} (hnp : S'.np = S.np)
    (hks : S'.ks = S.ks) (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound)
    (hbs : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs ↔ b ∈ S.bs)
    (hcls : ∀ b ∈ I.toA.candBearers, b ∈ S.bs → ∀ j ∈ readClasses S I q, S'.cls j b = S.cls j b) :
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q := by
  refine semanticAnswer_congr_constituent fun k hk' b hb => ?_
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  have hX' : k.whole < S'.classBlobBound := by rw [Spec.classBlobBound, hnp, hK]; exact hk k hk'
  rw [constituent_iff_readsClass hX', constituent_iff_readsClass (hk k hk'), hbs b hb]
  refine and_congr_right fun hbS => exists_congr fun j => ?_
  simp only [ReadsClass, hK, hnp, hks]
  refine and_congr_right fun hj => ?_
  rw [hcls b hb hbS j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj.1, k, hk', hj⟩)]

/-- The assignment that lists `b ∈ U` when `α b` is a vector over `R`, in the classes of `R` it marks. -/
def assignOn {U R : Finset ℕ} (α : U → Option (R → Bool)) : Assign := fun b =>
  if h : b ∈ U then (α ⟨b, h⟩).map fun v j => if h : j ∈ R then v ⟨j, h⟩ else false else none

theorem stable_iff_read (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ α : (unlistedCands S I).toFinset → Option (readClasses S I q → Bool),
      semanticAnswer { I with org := (extend S (unlistedCands S I) (assignOn α)).org } q =
        semanticAnswer { I with org := S.org } q := by
  refine ⟨fun h α => h _ (extend_ext S _ _), fun h S' hS' => ?_⟩
  rw [← h fun b => if (b : ℕ) ∈ S'.bs then some fun j => S'.cls j b else none]
  refine semanticAnswer_congr_read hS'.np_eq hS'.ks_eq hk (fun b hb => ?_) fun b hb hbE j hj => ?_
  · by_cases hbS : b ∈ S.bs
    · simp [extend, hbS, hS'.listed b hbS]
    · by_cases hb' : b ∈ S'.bs <;> simp [extend, hbS, assignOn, mem_unlistedCands, hb, hb']
  · by_cases hbS : b ∈ S.bs
    · simp [extend, hbS, hS'.cls_eq j b hbS]
    · have hj' : j ∈ readClasses S I q := hj
      by_cases hb' : b ∈ S'.bs <;>
        simp_all [extend, assignOn, mem_unlistedCands]

theorem length_vecs : ∀ K, (vecs K).length = 2 ^ K
  | 0 => rfl
  | K + 1 => by simp [vecs, length_vecs K, pow_succ, List.length_flatMap]

theorem length_assigns (K : ℕ) : ∀ U, (assigns U K).length = (1 + 2 ^ K) ^ U.length
  | [] => rfl
  | b :: U => by
    simp [assigns, opts, length_assigns K U, length_vecs, pow_succ, List.length_flatMap, Nat.add_comm]

/-- `S` with the entries (class, bearer) in `T` changed. -/
def changeEntries (S : Spec) (T : Finset (ℕ × ℕ)) : Spec :=
  { S with cls := fun j b => S.cls j b ^^ decide ((j, b) ∈ T) }

theorem semanticAnswer_changeEntries {S S' : Spec} {I : Input} {q : Question} (hnp : S'.np = S.np)
    (hks : S'.ks = S.ks) (hbs : S'.bs = S.bs)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := (changeEntries S
      ((readClasses S I q ×ˢ I.toA.candBearers.toFinset).filter
        fun e => S'.cls e.1 e.2 ≠ S.cls e.1 e.2)).org } q := by
  refine semanticAnswer_congr_read hnp hks hk (fun b _ => by rw [hbs]; rfl) fun b hb _ j hj => ?_
  have hj' : j ∈ readClasses S I q := hj
  cases h : S'.cls j b <;> cases h' : S.cls j b <;> simp [changeEntries, hj', hb, h, h']

theorem entries_stable_iff (S : Spec) (I : Input) (q : Question) (O : Set (ℕ × ℕ))
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    (∀ S' : Spec, S'.np = S.np → S'.ks = S.ks → S'.bs = S.bs →
      (∀ j b, (j, b) ∉ O → S'.cls j b = S.cls j b) →
        semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ↔
    ∀ T ⊆ readClasses S I q ×ˢ I.toA.candBearers.toFinset, ↑T ⊆ O →
      semanticAnswer { I with org := (changeEntries S T).org } q =
        semanticAnswer { I with org := S.org } q := by
  refine ⟨fun h T _ hT => h _ rfl rfl rfl fun j b hb => ?_, fun h S' hnp hks hbs hO => ?_⟩
  · have : (j, b) ∉ T := fun hm => hb (hT hm)
    simp [changeEntries, this]
  · rw [semanticAnswer_changeEntries hnp hks hbs hk]
    refine h _ (Finset.filter_subset _ _) fun e he => ?_
    by_contra hn
    exact (Finset.mem_filter.1 he).2 (hO _ _ hn)

end Cascade.Organization.CellScope.Listing
