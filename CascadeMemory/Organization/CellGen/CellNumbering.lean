import CascadeMemory.Organization.CellScope.PrefixExtensions
import Organization.CellIso
import Mathlib.Data.List.Rotate

/-!
# What depends on the order in which cells are numbered

Two specifications that are listing extensions of each other have the same perspectives, classes and listed
bearers, with the same classification of these; only the order of listing and repetition in it can differ.  Their
realized signatures are permutations of each other (`sigs_perm`), and every permutation arises from reordering the
listing alone (`exists_listing_sigs`).  The generated organizations are isomorphic, with the blobs below
`classBlobBound` fixed (`exists_iso`), and the marker `cellScope` is the same (`cellScope_eq`).  Which bearers a cell's
number names depends on the order: when there are at least two cells, every cell number loses a bearer under some
reordering of the listing (`exists_cell_moves`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellGen.CellNumbering
open Cascade _root_.Organization.CellGen _root_.Organization.CellIso
open Cascade.Organization.CellScope.Listing (sigOf_of_ext constituent_cell_iff)

variable {S S' : Spec}

theorem sigs_perm (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) : S.sigs.Perm S'.sigs := by
  refine (List.perm_ext_iff_of_nodup S.sigs_nodup S'.sigs_nodup).2 fun s => ?_
  rw [S.mem_sigs_iff, S'.mem_sigs_iff]
  exact ⟨fun ⟨b, hb, e⟩ => ⟨b, h.listed b hb, (sigOf_of_ext h hb).trans e⟩,
    fun ⟨b, hb, e⟩ => ⟨b, h'.listed b hb, (sigOf_of_ext h' hb).trans e⟩⟩

theorem exists_perm_dedup_map {α β : Type*} [DecidableEq β] (f : α → β) {l : List β} (hl : l.Nodup) :
    ∀ m : List α, (∀ s, s ∈ l ↔ ∃ a ∈ m, f a = s) → ∃ m' : List α, m'.Perm m ∧ (m'.map f).dedup = l := by
  induction l with
  | nil =>
    intro m h
    obtain rfl : m = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (h (f a)).2 ⟨a, ha, rfl⟩
    exact ⟨[], .refl _, rfl⟩
  | cons s l ih =>
    intro m h
    obtain ⟨hs, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨m', hp, e⟩ := ih hl (m.filter fun a => !decide (f a = s)) fun t => by
      have := h t
      simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at this ⊢
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := this.1 (.inr ht)
        exact ⟨a, ⟨ha, fun he => hs (he ▸ ht)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
        exact (this.2 ⟨a, ha, rfl⟩).resolve_left hn
    refine ⟨m.filter (fun a => decide (f a = s)) ++ m',
      (hp.append_left _).trans (List.filter_append_perm _ m), ?_⟩
    have hr : (m.filter fun a => decide (f a = s)).map f =
        List.replicate (m.filter fun a => decide (f a = s)).length s :=
      List.eq_replicate_iff.2 ⟨by simp, by simp +contextual [eq_comm]⟩
    obtain ⟨a, ha, has⟩ := (h s).1 List.mem_cons_self
    have hf : a ∈ m.filter fun a => decide (f a = s) := by simp [ha, has]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hf).ne'
    have hm : s ∉ m'.map f := fun hm => hs (e ▸ List.mem_dedup.2 hm)
    rw [List.map_append, hr, hk]
    clear hk hr
    induction k with
    | zero => simp [List.dedup_cons_of_notMem hm, e]
    | succ k ihk =>
      rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem (by simp [List.replicate_succ]), ihk]

theorem exists_listing_sigs (S : Spec) {l : List (List Bool)} (hl : l.Perm S.sigs) :
    ∃ S', Spec.ListingExtension S S' ∧ Spec.ListingExtension S' S ∧ S'.bs.Perm S.bs ∧ S'.sigs = l := by
  obtain ⟨bs, hp, e⟩ := exists_perm_dedup_map S.sigOf (hl.nodup_iff.2 S.sigs_nodup) S.bs
    fun s => hl.mem_iff.trans S.mem_sigs_iff
  exact ⟨{ S with bs := bs }, ⟨rfl, rfl, fun _ h => hp.mem_iff.2 h, fun _ _ _ => rfl⟩,
    ⟨rfl, rfl, fun _ h => hp.mem_iff.1 h, fun _ _ _ => rfl⟩, hp, e⟩

theorem mem_subN {x y : Nat} : y ∈ S.subN x ↔
    (x = 0 ∧ 0 < y ∧ y ≤ S.np) ∨
    (0 < x ∧ x ≤ S.np ∧ S.np < y ∧ y < S.classBlobBound ∧ S.ks.getD (y - 1 - S.np) 0 = x - 1) ∨
    (S.np < x ∧ x < S.classBlobBound ∧ S.classBlobBound ≤ y ∧ y < S.n ∧
      (S.sigs.getD (y - S.classBlobBound) []).getD (x - 1 - S.np) false = true) := by
  unfold Spec.subN Spec.n Spec.classBlobBound Spec.perspB Spec.clsB Spec.cellB
  split_ifs with h0 h1 h2 <;> simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq, List.not_mem_nil]
  · exact ⟨fun ⟨p, hp, e⟩ => .inl (by omega), fun h => ⟨y - 1, by omega, by omega⟩⟩
  · constructor
    · rintro ⟨k, ⟨hk, e⟩, rfl⟩
      exact .inr (.inl ⟨by omega, h1, by omega, by omega, by rwa [show 1 + S.np + k - 1 - S.np = k by omega]⟩)
    · rintro (h | h | h)
      · omega
      · exact ⟨y - 1 - S.np, ⟨by omega, h.2.2.2.2⟩, by omega⟩
      · omega
  · constructor
    · rintro ⟨j, ⟨hj, e⟩, rfl⟩
      exact .inr (.inr ⟨by omega, by omega, by omega, by omega, by
        rwa [show 1 + S.np + S.K + j - (1 + S.np + S.K) = j by omega]⟩)
    · rintro (h | h | h)
      · omega
      · omega
      · exact ⟨y - (1 + S.np + S.K), ⟨by omega, h.2.2.2.2⟩, by omega⟩
  · constructor
    · exact False.elim
    · omega

/-- The number, over `S'`, of the blob numbered `x` over `S`: a cell keeps its signature. -/
def renumber (S S' : Spec) (x : Nat) : Nat :=
  if x < S.classBlobBound then x else S.classBlobBound + S'.sigs.idxOf (S.sigs.getD (x - S.classBlobBound) [])

theorem renumber_cell (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) {x : Nat}
    (hx : S.classBlobBound ≤ x) (hn : x < S.n) : S.classBlobBound ≤ renumber S S' x ∧ renumber S S' x < S'.n ∧
      S'.sigs.getD (renumber S S' x - S.classBlobBound) [] = S.sigs.getD (x - S.classBlobBound) [] := by
  have hj : x - S.classBlobBound < S.nS := by unfold Spec.classBlobBound Spec.n at *; omega
  have hi := List.idxOf_lt_length_iff.2 ((sigs_perm h h').subset (S.getD_mem_sigs hj))
  have hK : S'.K = S.K := by simp [Spec.K, h.ks_eq]
  rw [renumber, if_neg (by omega)]
  refine ⟨by omega, ?_, ?_⟩
  · unfold Spec.n Spec.nS Spec.classBlobBound at *; rw [h.np_eq, hK]; omega
  · rw [Nat.add_sub_cancel_left, getD_eq' hi, List.getElem_idxOf hi]

theorem renumber_renumber (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) {x : Nat}
    (hn : x < S.n) : renumber S' S (renumber S S' x) = x := by
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, Spec.K, h.ks_eq, h.np_eq]
  by_cases hx : x < S.classBlobBound
  · simp [renumber, hB, hx]
  · obtain ⟨h1, -, h3⟩ := renumber_cell h h' (Nat.not_lt.1 hx) hn
    have hj : x - S.classBlobBound < S.sigs.length := by
      unfold Spec.classBlobBound Spec.n Spec.nS at *; omega
    rw [renumber, hB, if_neg (by omega), h3, getD_eq' hj, S.sigs_nodup.idxOf_getElem _ hj]
    omega

theorem renumber_lt (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) {x : Nat}
    (hn : x < S.n) : renumber S S' x < S'.n := by
  by_cases hx : x < S.classBlobBound
  · have := S'.classBlobBound_le
    have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, Spec.K, h.ks_eq, h.np_eq]
    rw [renumber, if_pos hx]; omega
  · exact (renumber_cell h h' (Nat.not_lt.1 hx) hn).2.1

theorem exists_iso (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) :
    ∃ e : HigraphIso (Correspondence.Harel.toSource S.H) (Correspondence.Harel.toSource S'.H),
      (∀ x, x.val < S.classBlobBound → (e.blob x).val = x) ∧
      ∀ x b, b ∈ S.org.μ x ↔ b ∈ S'.org.μ (e.blob x) := by
  have hK : S'.K = S.K := by simp [Spec.K, h.ks_eq]
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, hK, h.np_eq]
  let e : Fin S.n ≃ Fin S'.n :=
    ⟨fun x => ⟨renumber S S' x, renumber_lt h h' x.2⟩, fun x => ⟨renumber S' S x, renumber_lt h' h x.2⟩,
      fun x => Fin.ext (renumber_renumber h h' x.2), fun x => Fin.ext (renumber_renumber h' h x.2)⟩
  have hlow : ∀ x : Fin S.n, x.val < S.classBlobBound → (e x).val = x := fun x hx => if_pos hx
  have hcell : ∀ x : Fin S.n, S.classBlobBound ≤ x.val → _ := fun x hx => renumber_cell h h' hx x.2
  have hsub : ∀ x y : Fin S.n, y ∈ S.H.sub x ↔ e y ∈ S'.H.sub (e x) := by
    intro x y
    rw [S.mem_sub, S'.mem_sub, mem_subN, mem_subN, hB, h.np_eq, h.ks_eq]
    have hb : S.np < S.classBlobBound := by unfold Spec.classBlobBound; omega
    have hx := hlow x; have hy := hlow y
    have hx' := hcell x; have hy' := hcell y
    have := (e y).2; have := y.2
    change _ → S.classBlobBound ≤ (e x).val ∧ _ at hx'
    change _ → S.classBlobBound ≤ (e y).val ∧ _ ∧ S'.sigs.getD ((e y).val - S.classBlobBound) [] = _ at hy'
    by_cases hx0 : x.val < S.classBlobBound <;> by_cases hy0 : y.val < S.classBlobBound
    · rw [hx hx0, hy hy0]
      constructor <;> rintro (h | h | h) <;> first | exact .inl h | exact .inr (.inl h) | omega
    · have := hy' (by omega)
      rw [hx hx0, this.2.2]
      constructor <;> rintro (h | h | h) <;>
        first | omega | exact .inr (.inr ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2⟩)
    all_goals
      have := hx' (by omega)
      constructor <;> rintro (h | h | h) <;> omega
  refine ⟨⟨e, hsub, fun x y z => ?_, fun x y => by simp [Correspondence.Harel.toSource, Spec.H]⟩, hlow, fun x b => ?_⟩
  · simp only [Correspondence.Harel.sameComponent_iff, FinHigraph.piRel]
    rw [← hsub, ← hsub]; rfl
  · change b ∈ S.μN x ↔ b ∈ S'.μN (e x)
    unfold Spec.μN
    have hb : S.classBlobBound = 1 + S.np + S.K := rfl
    by_cases hx : x.val < S.classBlobBound
    · rw [hlow x hx, h.np_eq, hK, if_neg (by omega), if_neg (by omega)]
    · have hc := hcell x (by omega)
      change S.classBlobBound ≤ (e x).val ∧ _ ∧ S'.sigs.getD ((e x).val - S.classBlobBound) [] = _ at hc
      have e1 : ∀ m, m - 1 - S.np - S.K = m - S.classBlobBound := fun m => by omega
      rw [h.np_eq, hK, if_pos (by omega), if_pos (by omega), e1, e1, hc.2.2]
      simp only [List.mem_filter, beq_iff_eq]
      exact ⟨fun ⟨hb, he⟩ => ⟨h.listed b hb, (sigOf_of_ext h hb).trans he⟩,
        fun ⟨hb, he⟩ => ⟨h'.listed b hb, (sigOf_of_ext h' hb).trans he⟩⟩

theorem cellScope_eq (h : Spec.ListingExtension S S') (h' : Spec.ListingExtension S' S) (I : Input)
    (q : Question) : S'.cellScope I q = S.cellScope I q := by
  have hK : S'.K = S.K := by simp [Spec.K, h.ks_eq]
  have hb : ∀ b, S'.bs.contains b = S.bs.contains b := fun b =>
    Bool.eq_iff_iff.2 (by simpa only [List.contains_iff_mem] using ⟨h'.listed b, h.listed b⟩)
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, hK, h.np_eq]
  have hr : S'.readPersps I q = S.readPersps I q := by unfold Spec.readPersps; rw [hB, h.np_eq, h.ks_eq]
  have hg : (∀ b ∈ I.toA.candBearers, b ∈ S.bs) → S'.gaps I q = S.gaps I q := fun hl => by
    unfold Spec.gaps
    rw [hr]
    congr 2; funext p; congr 2
    refine List.filter_congr fun b hm => ?_
    unfold Spec.inPersp
    simp only [hK, h.ks_eq, h.cls_eq _ b (hl b hm)]
  unfold Spec.cellScope
  simp only [hb, hB]
  split_ifs with hu
  · rfl
  · rfl
  all_goals
    have hl : ∀ b ∈ I.toA.candBearers, b ∈ S.bs := fun b hm => by
      by_contra hn
      exact hu (List.ne_nil_of_mem (List.mem_dedup.2 (List.mem_filter.2 ⟨hm, by simpa using hn⟩)))
    simp_all

theorem exists_cell_moves (S : Spec) (h2 : 2 ≤ S.nS) {j : Nat} (hj : j < S.nS) :
    ∃ S', Spec.ListingExtension S S' ∧ Spec.ListingExtension S' S ∧ S'.bs.Perm S.bs ∧ ∃ b ∈ S.bs,
      S.org.atoms.constituent (S.classBlobBound + j) b ∧ ¬ S'.org.atoms.constituent (S.classBlobBound + j) b := by
  obtain ⟨S', h, h', hp, e⟩ := exists_listing_sigs S (List.rotate_perm S.sigs 1)
  obtain ⟨b, hb, hs⟩ := S.mem_sigs_iff.1 (S.getD_mem_sigs hj)
  have hB : S'.classBlobBound = S.classBlobBound := by simp [Spec.classBlobBound, Spec.K, h.ks_eq, h.np_eq]
  have hj' : j < S'.nS := by unfold Spec.nS; rw [e, List.length_rotate]; exact hj
  refine ⟨S', h, h', hp, b, hb, (constituent_cell_iff S hj b).2 ⟨hb, hs⟩, fun hc => ?_⟩
  have h1 := ((constituent_cell_iff S' hj' b).1 (hB ▸ hc)).2
  rw [sigOf_of_ext h hb, hs, getD_eq' hj, getD_eq' hj'] at h1
  simp only [e, List.getElem_rotate] at h1
  have h3 := (List.Nodup.getElem_inj S.sigs_nodup).1 h1
  change j = (j + 1) % S.nS at h3
  rcases Nat.lt_or_ge (j + 1) S.nS with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · rw [show j + 1 = S.nS by omega, Nat.mod_self] at h3; omega

end Cascade.Organization.CellGen.CellNumbering
