import CascadeMemory.Standin.Representatives.WitnessFamilies

/-!
# The size of a reusable witness family

A subfamily of a finite carrier serves finitely many histories exactly when it meets the inclusion-minimal answer sets
(`serves_iff_minimal`).  Along histories that grow with their index it need only meet the answer sets of each question
where that question first becomes possible (`serves_iff_entering`), which bounds its size (`reuse_le_sum_entering`).

`reuse` equals the largest `fresh` for every question class exactly when all nonempty traces of the histories on the
carrier coincide (`forall_reuse_eq_sup_fresh_iff`); for up-set questions it does so whenever the histories are up-sets
and the carrier has a greatest member (`reuse_eq_sup_fresh_of_top`).  With one question that is always true, `fresh` can
be at most 1 at every history while `reuse` is `p.choose k` (`reuse_subset_histories`).

If the questions are up-sets and each history is an up-set intersected with one of the sets `D k`, a subfamily of the
carrier serves every history if each member of the carrier in `D k` lies below a member of the subfamily that is also in
`D k` (`serves_of_upper_inter`).  If "at least `x`" is a question and `x` is a maximal survivor of a history, every
serving family contains `x` (`maximal_mem_of_serves`).
-/

set_option autoImplicit false

namespace Cascade.Standin.Representatives.WitnessFamilies

open Set
open Cascade.Representatives (Poss)
open scoped Classical

section
variable {M Q ι : Type*} (sat : M → Q → Prop) (Qs : Set Q) (E : ι → Set M)

/-- The members of `G` that survive history `j` and answer `q`. -/
noncomputable def answers (G : Finset M) (j : ι) (q : Q) : Finset M := {x ∈ G | x ∈ E j ∧ sat x q}

/-- The nonempty answer sets of the histories in `J`. By `serves_iff_minimal`, `reuse` is the least size of a
subfamily of `G` meeting its minimal members. -/
def answerSets (G : Finset M) (J : Finset ι) : Set (Finset M) :=
  {A | A.Nonempty ∧ ∃ j ∈ J, ∃ q ∈ Qs, A = answers sat E G j q}

/-- The nonempty answer sets at `j` of the questions with no answer at an earlier history of `J`. -/
noncomputable def entering [Preorder ι] (G : Finset M) (J : Finset ι) (j : ι) : Finset (Finset M) :=
  {A ∈ G.powerset | A.Nonempty ∧ ∃ q ∈ Qs, A = answers sat E G j q ∧ ∀ i ∈ J, i < j → answers sat E G i q = ∅}

variable {sat Qs E} {G W : Finset M} {J : Finset ι}

theorem serves_iff_of_coinitial {F : Set (Finset M)} (hF : F ⊆ answerSets sat Qs E G J)
    (h : ∀ A ∈ answerSets sat Qs E G J, ∃ B ∈ F, B ⊆ A) :
    Serves sat Qs E G J W ↔ W ⊆ G ∧ ∀ A ∈ F, ∃ x ∈ W, x ∈ A := by
  constructor
  · refine fun hW => ⟨hW.1, fun A hA => ?_⟩
    obtain ⟨⟨x, hx⟩, j, hj, q, hq, rfl⟩ := hF hA
    obtain ⟨y, hy, hyq⟩ := (serves_iff hW.1).1 hW j hj q hq ⟨x, by simpa [answers] using hx⟩
    exact ⟨y, hy, by simpa [answers] using ⟨hW.1 hy, hyq⟩⟩
  · refine fun ⟨hW, hm⟩ => (serves_iff hW).2 fun j hj q hq ⟨x, hx⟩ => ?_
    obtain ⟨B, hB, hBA⟩ := h (answers sat E G j q) ⟨⟨x, by simpa [answers] using hx⟩, j, hj, q, hq, rfl⟩
    obtain ⟨y, hy, hyB⟩ := hm B hB
    exact ⟨y, hy, (Finset.mem_filter.1 (hBA hyB)).2⟩

theorem serves_iff_minimal :
    Serves sat Qs E G J W ↔ W ⊆ G ∧ ∀ A, Minimal (· ∈ answerSets sat Qs E G J) A → ∃ x ∈ W, x ∈ A :=
  serves_iff_of_coinitial (F := {A | Minimal (· ∈ answerSets sat Qs E G J) A}) (fun _ hA => hA.1)
    fun A hA => (exists_minimal_le_of_wellFoundedLT _ A hA).imp fun _ h => ⟨h.2, h.1⟩

theorem serves_iff_entering [Preorder ι] (hE : MonotoneOn E J) :
    Serves sat Qs E G J W ↔ W ⊆ G ∧ ∀ A ∈ J.biUnion (entering sat Qs E G J), ∃ x ∈ W, x ∈ A := by
  refine serves_iff_of_coinitial (F := ((J.biUnion (entering sat Qs E G J) : Finset _) : Set (Finset M)))
    (fun A hA => ?_) ?_
  · obtain ⟨j, hj, hA⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨-, hne, q, hq, h, -⟩ := Finset.mem_filter.1 hA
    exact ⟨hne, j, hj, q, hq, h⟩
  · rintro _ ⟨hne, j, hj, q, hq, rfl⟩
    obtain ⟨i, hij, hi⟩ := (J.filter fun i => (answers sat E G i q).Nonempty).exists_le_minimal
      (Finset.mem_filter.2 ⟨hj, hne⟩)
    obtain ⟨hiJ, hine⟩ := Finset.mem_filter.1 hi.1
    refine ⟨answers sat E G i q, Finset.mem_biUnion.2 ⟨i, hiJ, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hine, q, hq, rfl, fun k hk hki => ?_⟩⟩,
      Finset.monotone_filter_right _ fun x _ hx => ⟨hE hiJ hj hij hx.1, hx.2⟩⟩
    by_contra h
    exact hki.not_ge (hi.2 (Finset.mem_filter.2 ⟨hk, Finset.nonempty_iff_ne_empty.2 h⟩) hki.le)

theorem reuse_le_card (hW : Serves sat Qs E G J W) : reuse sat Qs E G J ≤ W.card :=
  Nat.sInf_le ⟨W, hW, rfl⟩

theorem reuse_le_card_carrier (G : Finset M) (J : Finset ι) : reuse sat Qs E G J ≤ G.card :=
  reuse_le_card ⟨subset_rfl, fun _ _ _ _ => Iff.rfl⟩

theorem reuse_le_sum_entering [Preorder ι] (hE : MonotoneOn E J) :
    reuse sat Qs E G J ≤ ∑ j ∈ J, (entering sat Qs E G J j).card := by
  have hA : ∀ A ∈ J.biUnion (entering sat Qs E G J), ∃ x ∈ G, x ∈ A := fun A hA => by
    obtain ⟨j, -, hA⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨hAG, ⟨x, hx⟩, -⟩ := Finset.mem_filter.1 hA
    exact ⟨x, Finset.mem_powerset.1 hAG hx, hx⟩
  choose f hfG hfA using hA
  refine (reuse_le_card (W := (J.biUnion _).attach.image fun A => f A.1 A.2)
    ((serves_iff_entering hE).2 ⟨?_, fun A hA =>
    ⟨f A hA, Finset.mem_image.2 ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩, hfA A hA⟩⟩)).trans
    (Finset.card_image_le.trans (Finset.card_attach.trans_le Finset.card_biUnion_le))
  exact Finset.image_subset_iff.2 fun A _ => hfG A.1 A.2

theorem forall_reuse_eq_sup_fresh_iff :
    (∀ Qs : Set (Set M), reuse (· ∈ ·) Qs E G J = J.sup (fresh (· ∈ ·) Qs E G)) ↔
      ∀ i ∈ J, ∀ j ∈ J, ((G : Set M) ∩ E i).Nonempty → ((G : Set M) ∩ E j).Nonempty →
        (G : Set M) ∩ E i ⊆ E j := by
  constructor
  · intro h i hi j hj ⟨w, hwG, hw⟩ ⟨u, huG, hu⟩ x ⟨hxG, hx⟩
    by_contra hxj
    -- `j` forces `u` into a serving family, `i` forces `x`, and one of them alone serves each history.
    let Qs : Set (Set M) := {{u, x}, {x}}
    have hf : J.sup (fresh (· ∈ ·) Qs E G) ≤ 1 := Finset.sup_le fun k _ => by
      have key : ∀ V : Finset M, V.card ≤ 1 → (V : Set M) ⊆ (G : Set M) ∩ E k →
          (∀ q ∈ Qs, Poss (· ∈ ·) ((G : Set M) ∩ E k) q → Poss (· ∈ ·) (V : Set M) q) →
          fresh (· ∈ ·) Qs E G k ≤ 1 := fun V hV hs hq =>
        (Nat.sInf_le ⟨V, (witness_iff hs).2 hq, rfl⟩ : fresh (· ∈ ·) Qs E G k ≤ V.card).trans hV
      by_cases hxk : x ∈ E k
      · refine key {x} (by simp) (by simp [hxG, hxk]) ?_
        rintro q (rfl | rfl) - <;> exact ⟨x, by simp, by simp⟩
      by_cases huk : u ∈ E k
      · refine key {u} (by simp) (by simp [huG, huk]) ?_
        rintro q (rfl | rfl) ⟨y, hy, hyq⟩
        · exact ⟨u, by simp, by simp⟩
        · exact absurd (hyq ▸ hy.2) hxk
      · refine key ∅ (by simp) (by simp) ?_
        rintro q (rfl | rfl) ⟨y, hy, hyq⟩
        · rcases hyq with rfl | rfl
          exacts [absurd hy.2 huk, absurd hy.2 hxk]
        · exact absurd (hyq ▸ hy.2) hxk
    obtain ⟨W, hW, hc⟩ := Nat.sInf_mem (reuse_nonempty (sat := (· ∈ ·)) (Qs := Qs) (E := E) G J)
    have hW' := (serves_iff hW.1).1 hW
    obtain ⟨y, hyW, hyj, rfl | rfl⟩ := hW' j hj {u, x} (by simp [Qs]) ⟨u, huG, hu, by simp⟩
    · obtain ⟨z, hzW, -, rfl⟩ := hW' i hi {x} (by simp [Qs]) ⟨x, hxG, hx, rfl⟩
      have h2 : 1 < W.card := Finset.one_lt_card.2 ⟨y, hyW, z, hzW, fun h => hxj (h ▸ hyj)⟩
      have := h Qs
      change W.card = reuse (· ∈ ·) Qs E G J at hc
      omega
    · exact hxj hyj
  · refine fun h Qs => le_antisymm ?_ (sup_fresh_le_reuse G J)
    by_cases hne : ∃ i ∈ J, ((G : Set M) ∩ E i).Nonempty
    · obtain ⟨i, hi, hne⟩ := hne
      obtain ⟨V, hV, hc⟩ := Nat.sInf_mem (fresh_nonempty (sat := (· ∈ ·)) (Qs := Qs) (E := E) G i)
      refine (reuse_le_card ((serves_iff fun x hx => (hV.1 hx).1).2 fun j hj q hq ⟨x, hxG, hx, hxq⟩ => ?_)).trans
        (hc.trans_le (Finset.le_sup (f := fresh (· ∈ ·) Qs E G) hi))
      obtain ⟨y, hy, hyq⟩ := (hV.2 q hq).2 ⟨x, ⟨hxG, h j hj i hi ⟨x, hxG, hx⟩ hne ⟨hxG, hx⟩⟩, hxq⟩
      exact ⟨y, hy, h i hi j hj hne ⟨x, hxG, hx⟩ (hV.1 hy), hyq⟩
    · refine (reuse_le_card (W := ∅) ((serves_iff (by simp)).2 fun j hj q _ ⟨x, hxG, hx, _⟩ => ?_)).trans (by simp)
      exact (hne ⟨j, hj, x, hxG, hx⟩).elim

end

section Upper
variable {M Q ι κ : Type*} [Preorder M] {sat : M → Q → Prop} {Qs : Set Q} {E : ι → Set M} {G W : Finset M}
  {J : Finset ι}

theorem serves_of_upper_inter (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) (D : κ → Set M) (K : Set κ)
    (hE : ∀ j ∈ J, ∃ k ∈ K, ∃ U, IsUpperSet U ∧ E j = U ∩ D k) (hW : W ⊆ G)
    (hD : ∀ k ∈ K, ∀ x ∈ G, x ∈ D k → ∃ y ∈ W, y ∈ D k ∧ x ≤ y) : Serves sat Qs E G J W := by
  refine (serves_iff hW).2 fun j hj q hq ⟨x, hxG, hx, hxq⟩ => ?_
  obtain ⟨k, hk, U, hU, h⟩ := hE j hj
  rw [h] at hx ⊢
  obtain ⟨y, hy, hyD, hxy⟩ := hD k hk x hxG hx.2
  exact ⟨y, hy, ⟨hU hxy hx.1, hyD⟩, hup q hq hxy hxq⟩

theorem maximal_mem_of_serves {M : Type*} [PartialOrder M] {sat : M → Q → Prop} {E : ι → Set M} {G W : Finset M}
    (hW : Serves sat Qs E G J W) {j : ι} (hj : j ∈ J) {x : M} (hx : Maximal (· ∈ (G : Set M) ∩ E j) x)
    {q : Q} (hq : q ∈ Qs) (hxq : ∀ y, sat y q ↔ x ≤ y) : x ∈ W := by
  obtain ⟨y, hy, hyE, hyq⟩ := (serves_iff hW.1).1 hW j hj q hq ⟨x, hx.1.1, hx.1.2, (hxq x).2 le_rfl⟩
  exact hx.eq_of_le ⟨hW.1 hy, hyE⟩ ((hxq y).1 hyq) ▸ hy

theorem reuse_eq_sup_fresh_of_top (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) {t : M}
    (ht : IsGreatest (G : Set M) t) (hE : ∀ j ∈ J, IsUpperSet (E j)) :
    Serves sat Qs E G J {t} ∧ reuse sat Qs E G J = J.sup (fresh sat Qs E G) := by
  have hs : Serves sat Qs E G J {t} := serves_of_upper_inter hup (fun _ : Unit => univ) univ
    (fun j hj => ⟨(), trivial, E j, hE j hj, by simp⟩) (by simpa using ht.1)
    fun _ _ x hx _ => ⟨t, by simp, trivial, ht.2 hx⟩
  refine ⟨hs, le_antisymm ?_ (sup_fresh_le_reuse G J)⟩
  rcases Nat.eq_zero_or_pos (J.sup (fresh sat Qs E G)) with h | h
  · refine (reuse_le_sum_fresh G J).trans ((Finset.sum_eq_zero fun j hj => ?_).trans_le (Nat.zero_le _))
    exact Nat.le_zero.1 (h ▸ Finset.le_sup (f := fresh sat Qs E G) hj)
  · exact (reuse_le_card hs).trans h

end Upper

/- Members are the `k`-subsets of `p` premises, premise `i` holds of `A` when `i ∉ A`, the histories assert every
set of premises, and the one question is always true. -/
theorem reuse_subset_histories (p k : ℕ) :
    let sat := fun (_ : Finset (Fin p)) (_ : Unit) => True
    let E := hist fun (A : Finset (Fin p)) i => i ∉ A
    let G := (Finset.univ : Finset (Fin p)).powersetCard k
    (∀ S, fresh sat univ E G S ≤ 1) ∧ reuse sat univ E G Finset.univ = p.choose k := by
  intro sat E G
  have hG : G.card = p.choose k := by simp [G]
  refine ⟨fresh_le_one_of_trivial (fun _ _ => trivial) G, le_antisymm (hG ▸ reuse_le_card_carrier G _) ?_⟩
  refine le_csInf (reuse_nonempty G _) ?_
  rintro n ⟨W, hW, rfl⟩
  refine hG ▸ Finset.card_le_card fun A hA => ?_
  obtain ⟨B, hB, hBA, -⟩ := (serves_iff hW.1).1 hW Aᶜ (Finset.mem_univ _) () trivial
    ⟨A, hA, fun i hi => Finset.mem_compl.1 hi, trivial⟩
  have hsub : B ⊆ A := fun i hi => by_contra fun h => hBA i (Finset.mem_compl.2 h) hi
  exact Finset.eq_of_subset_of_card_le hsub
    ((Finset.mem_powersetCard.1 hA).2.trans (Finset.mem_powersetCard.1 (hW.1 hB)).2.symm).le ▸ hB

end Cascade.Standin.Representatives.WitnessFamilies
