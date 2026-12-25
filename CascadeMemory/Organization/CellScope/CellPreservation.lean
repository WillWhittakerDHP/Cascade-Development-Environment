import CascadeMemory.Organization.CellGen.FirstOccurrence
import CascadeMemory.Organization.CellScope.CellBlobCriterion
import CascadeMemory.Organization.CellScope.UnlistedMembership

/-!
# Which listing extensions keep the cells

A listing extension is cell-preserving exactly when every blob number of `S` keeps its bearers among those `S` lists
(`cellPreserving_iff_constituent`); then the atoms at these bearers agree at every key (`CellPreserving.holds_iff`),
and a question whose candidates are all listed keeps its verdict whatever it reads (`cpStable_of_listed`), though it may
not be stable over all listing extensions (`cell_cpStable`).  With an unlisted candidate the canonical extensions need
not decide stability at keys from `S.n` on (`canonical_misses_new_cells`).

Appending bearers moves the signatures they realize to the end (`sigs_append`), so it preserves the cells exactly when
these begin by repeating a final segment of `S.sigs` and are otherwise new (`cellPreserving_append_iff`).  With the
cells numbered by first occurrence, every appending extension preserves them (`firstSigs_prefix`,
`firstSigs_cellPreserving`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen Cascade.Organization.CellGen.CellNumbering

variable {S S' : Spec}

theorem CellPreserving.holds_iff (h : CellPreserving S S') {b : ℕ} (hb : b ∈ S.bs) (k : Key) :
    S'.org.atoms.holds k b ↔ S.org.atoms.holds k b := by
  by_cases hk : k.whole < S.n
  · exact holds_congr_cp (.refl S) h hk (iff_of_true (h.1.listed b hb) hb) fun _ j _ => h.1.cls_eq j b hb
  refine iff_of_false (fun hh => ?_) (not_holds_of_n_le S (Nat.not_lt.1 hk) b)
  have hn : k.whole < S'.n := by by_contra hn; exact not_holds_of_n_le S' (Nat.not_lt.1 hn) b hh
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, Spec.K, h.1.np_eq, h.1.ks_eq]
  have hnS : S.n = S.classBlobBound + S.sigs.length := rfl
  have hnS' : S'.n = S'.classBlobBound + S'.sigs.length := rfl
  have hs := ((holds_cell_iff S' (by omega) hn b).1 hh)
  have hs : S'.sigOf b = S'.sigs.getD (k.whole - S'.classBlobBound) [] := by
    cases k <;> first | exact hs.2 | exact hs.elim
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (S.mem_sigs_iff.2 ⟨b, hb, rfl⟩)
  have hi' := hi.trans_le h.2.length_le
  rw [sigOf_of_ext h.1 hb, ← e, h.2.getElem hi, getD_eq' (by omega)] at hs
  have := (S'.sigs_nodup.getElem_inj_iff).1 hs
  omega

theorem cellPreserving_iff_constituent (h : Spec.ListingExtension S S') : CellPreserving S S' ↔
    ∀ X < S.n, ∀ b ∈ S.bs, S'.org.atoms.constituent X b ↔ S.org.atoms.constituent X b := by
  refine ⟨fun hc X _ b hb => hc.holds_iff hb (.constituent X), fun hc => ⟨h, ?_⟩⟩
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, Spec.K, h.np_eq, h.ks_eq]
  have hnS : S.n = S.classBlobBound + S.sigs.length := rfl
  have hnS' : S'.n = S'.classBlobBound + S'.sigs.length := rfl
  have key (j : ℕ) (hj : j < S.sigs.length) : ∃ hj' : j < S'.sigs.length, S.sigs[j] = S'.sigs[j] := by
    obtain ⟨b, hb, e⟩ := S.mem_sigs_iff.1 (List.getElem_mem hj)
    have hx := (hc (S.classBlobBound + j) (by omega) b hb).2 ((constituent_cell_iff S hj b).2
      ⟨hb, by rw [e, getD_eq' hj]⟩)
    have hj' : j < S'.sigs.length := by have := hx.1; change _ < S'.n at this; omega
    rw [← hB, constituent_cell_iff S' hj', sigOf_of_ext h hb, e, getD_eq' hj'] at hx
    exact ⟨hj', hx.2⟩
  refine List.prefix_iff_getElem.2 ⟨?_, fun j hj => (key j hj).2⟩
  by_contra hl
  have := (key S'.sigs.length (by omega)).1
  omega

theorem cpStable_of_listed (S : Spec) (I : Input) (q : Question) (h : ∀ b ∈ I.toA.candBearers, b ∈ S.bs) :
    CPStable S I q := fun S' hS => by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congrC fun k _ b hb => hS.holds_iff (h b hb) k

theorem cell_cpStable : CPStable Counterexamples.S Counterexamples.Ic Counterexamples.qCell ∧
    ¬ ListingStable Counterexamples.S Counterexamples.Ic Counterexamples.qCell :=
  ⟨cpStable_of_listed _ _ _ (by decide), Counterexamples.cell_unstable⟩

theorem canonical_misses_new_cells : ∃ (S : Spec) (b X : ℕ), S.n ≤ X ∧
    let I := single S b
    let q : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩
    (∀ α, semanticAnswer { I with org := (extendCP S (unlistedCands S I) α).org } q =
      semanticAnswer { I with org := S.org } q) ∧ ¬ CPStable S I q := by
  let S : Spec := ⟨1, [0, 0], [10], fun k b => k == 0 && b == 10⟩
  let S' : Spec := ⟨1, [0, 0], [10, 12, 13], fun k b => k == 0 && b == 10 || k == 1 && b == 13⟩
  have no : ¬ S.org.atoms.constituent 6 13 := not_holds_of_n_le S (k := .constituent 6) (by decide) 13
  refine ⟨S, 13, 6, by decide, fun α => ?_, fun h => ?_⟩
  · refine (semanticAnswer_single _).trans (.trans (congrArg _ ((if_neg
      (not_holds_of_n_le _ (k := .constituent 6) ?_ 13)).trans (if_neg no).symm)) (semanticAnswer_single _).symm)
    have hU : unlistedCands S (single S 13) = [13] := by decide
    have : (extendCP S [13] α).sigs.length ≤ 2 := by
      refine (List.dedup_sublist _).length_le.trans ?_
      cases h : α 13 <;> cases h' : isOld S α 13 <;> simp [extendCP, assigned, S, h, h']
    rw [hU]
    change 1 + 1 + 2 + (extendCP S [13] α).sigs.length ≤ 6
    omega
  · have hS : CellPreserving S S' :=
      ⟨⟨rfl, rfl, by decide, fun k b hb => by simp_all [S, S']⟩, by decide⟩
    have e := (semanticAnswer_single S').symm.trans ((h S' hS).trans (semanticAnswer_single S))
    have yes : S'.org.atoms.constituent 6 13 := (constituent_cell_iff S' (j := 2) (by decide) 13).2 (by decide)
    simp [no, yes] at e

theorem dedup_append_filter {α : Type*} [DecidableEq α] (l m : List α) :
    (l ++ m).dedup = l.dedup.filter (· ∉ m.dedup) ++ m.dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a ∈ l <;> by_cases h' : a ∈ m <;> simp [h, h', ih]

theorem sigs_append (h : Spec.ListingExtension S S') {new : List ℕ} (hbs : S'.bs = S.bs ++ new) :
    S'.sigs = S.sigs.filter (· ∉ (new.map S'.sigOf).dedup) ++ (new.map S'.sigOf).dedup := by
  rw [Spec.sigs, hbs, List.map_append, List.map_congr_left fun b hb => sigOf_of_ext h hb, dedup_append_filter]
  congr!

theorem cellPreserving_append_iff (h : Spec.ListingExtension S S') {new : List ℕ} (hbs : S'.bs = S.bs ++ new) :
    CellPreserving S S' ↔ ∃ P T, S.sigs = P ++ T ∧ T <+: (new.map S'.sigOf).dedup ∧
      ∀ s ∈ P, s ∉ (new.map S'.sigOf).dedup := by
  rw [CellPreserving, and_iff_right h, sigs_append h hbs]
  generalize (new.map S'.sigOf).dedup = B
  constructor
  · intro hp
    obtain ⟨T, hT⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ B) hp (List.length_filter_le ..)
    exact ⟨_, T, hT.symm, (List.prefix_append_right_inj _).1 (by rwa [hT]),
      fun s hs => by simpa using (List.mem_filter.1 hs).2⟩
  · rintro ⟨P, T, e, hT, hP⟩
    have h₁ : P.filter (· ∉ B) = P := List.filter_eq_self.2 fun s hs => by simpa using hP s hs
    have h₂ : T.filter (· ∉ B) = [] := List.filter_eq_nil_iff.2 fun s hs => by simpa using hT.subset hs
    rw [e, List.filter_append, h₁, h₂, List.append_nil]
    exact (List.prefix_append_right_inj P).2 hT

theorem firstSigs_prefix (h : PrefixExtension S S') : firstSigs S <+: firstSigs S' := by
  obtain ⟨h, new, hbs⟩ := h
  rw [firstSigs, firstSigs, hbs, List.map_append, List.map_congr_left fun b hb => sigOf_of_ext h hb,
    List.eraseDups_append]
  exact List.prefix_append _ _

theorem firstSigs_cellPreserving (h : PrefixExtension S S') {N N' : Spec} (hN : Spec.ListingExtension N S)
    (hN' : Spec.ListingExtension S' N') (e : N.sigs = firstSigs S) (e' : N'.sigs = firstSigs S') :
    CellPreserving N N' :=
  ⟨⟨by rw [hN'.np_eq, h.1.np_eq, hN.np_eq], by rw [hN'.ks_eq, h.1.ks_eq, hN.ks_eq],
    fun b hb => hN'.listed b (h.1.listed b (hN.listed b hb)), fun k b hb => by
      rw [hN'.cls_eq k b (h.1.listed b (hN.listed b hb)), h.1.cls_eq k b (hN.listed b hb), hN.cls_eq k b hb]⟩,
    e ▸ e' ▸ firstSigs_prefix h⟩

end Cascade.Organization.CellScope.Listing
