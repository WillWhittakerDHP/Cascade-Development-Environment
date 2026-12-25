import Cascade.AskScoped
import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Resolution

/-!
# Relational questions with one report whose families are not an interval class

The families of premise sets warranting an answer, over the relational questions with `n` premises and one scope report,
lie in one interval class (`Cascade.Support.Comparisons.exists_warranting_mem_reported`).  They need not fill an
interval class (`not_forall_exists_interval`).  Under the default policy a report names the enumeration route only when
at most sixteen tuples are open, so the question has at most `2 ^ 16` situations (`encard_denote_le`), and a family of
sets warranting `yes` has at most that many maximal non-members.  With twenty premises, all recorded, and the reply
`yes` by this route, the families `{K | i ∈ K}` all occur, and an interval class that holds them holds the family of all
sets of at least eleven premises.  That family has `184756` maximal non-members, so it does not occur.

Listed families have no
allowance, and their questions fill an interval class (`Cascade.AskScoped.ScopeReport.ListedFamilies.exists_interval`).
-/

set_option autoImplicit false

namespace Cascade.AskScoped.ScopeReport.EnumeratedFamilies
open Cascade.Answer Cascade.Language
open Family.UpperSets.Boundary (Interval)
open Withdrawal (Warranting)

/-- The families of sets warranting `x`, for the relational questions with `n` premises and the report `r`. -/
def families (n : ℕ) (tags : List Status) (r : ScopeReport RelationalRoute Verdict) (x : Ans) :
    Set (Set (Set (Fin n))) :=
  {V | ∃ a : RelationalAsk, a.family.constraints.length = n ∧ askRelationalScoped a tags = r ∧
    Warranting (fun J y => a.q.answer J = y) (a.family.keepConstraints fun _ => false).denote
      (fun (i : Fin n) J => ∀ h : i < a.family.constraints.length, sat J Assign.empty a.family.constraints[i]) x = V}

theorem encard_denote_le {a : RelationalAsk} {v : Verdict}
    (h : Setting.relational.askWith .default a = .answered v .enumerated) (K : ℕ → Bool) :
    (a.family.keepConstraints K).denote.encard ≤ 2 ^ 16 := by
  have h' : tryRoutes a (relationalRoutes 16) [] = .answered v .enumerated := by
    simp only [Setting.askWith, dispatch] at h
    split at h
    · cases h
    · exact h
  obtain ⟨r, hr, hid, -, he⟩ := tryRoutes_inherits _ _ h'
  simp only [relationalRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cases hid
  obtain ⟨ar, cs, _ | V, q⟩ := a
  · cases he
  have hV : V.openTuples.length ≤ 16 := by
    by_contra hn
    simp [relationalEnumeratedRoute, relationalEnumeratedExec, IntervalSpec.enumVerdict, hn] at he
  change (IntervalSpec.family ⟨V.known, V.openTuples, _⟩).encard ≤ _
  rw [IntervalSpec.family_eq]
  let ts := (subsets V.openTuples).map (IntervalSpec.withOpen ⟨V.known, V.openTuples, keepFrom K 0 V.constraints⟩)
  classical
  calc _ ≤ (((ts.map Table.toInterp).toFinset : Finset _) : Set (Interp (codedSig ar) ℕ)).encard :=
        Set.encard_le_encard <| by
          rintro _ ⟨T, hT, -, rfl⟩
          exact List.mem_toFinset.2 (List.mem_map_of_mem hT)
    _ ≤ (2 ^ V.openTuples.length : ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (List.toFinset_card_le _).trans (by simp [ts, length_subsets])
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hV

/-- One open nullary tuple, which is the question; premise `i` says that it holds, and the others say nothing. -/
def single (i : Fin 20) : RelationalAsk :=
  ⟨fun _ => [], fun _ => none, .interval ⟨⟨fun _ => [], fun _ => none, fun _ => []⟩, [((0 : ℕ), [])],
    (List.finRange 20).map fun j => if j = i then .rel (0 : ℕ) [] else .tt⟩, ⟨.tt, .rel (0 : ℕ) []⟩⟩

theorem single_report (i : Fin 20) : askRelationalScoped (single i) (List.replicate 20 .recorded) =
    ⟨.answered (.determined .yes) .enumerated, .onlyWarranted, []⟩ := by
  revert i; decide

theorem single_constraint (i j : Fin 20) (h : j < (single i).family.constraints.length) :
    (single i).family.constraints[j] = if j = i then .rel (0 : ℕ) [] else .tt :=
  (List.getElem_map _).trans (by simp; rfl)

theorem mem_families (i : Fin 20) : {K | i ∈ K} ∈ families 20 (List.replicate 20 .recorded)
    ⟨.answered (.determined .yes) .enumerated, .onlyWarranted, []⟩ .yes := by
  refine ⟨single i, by simp [single, RelationalFamily.constraints], single_report i,
    Set.ext fun K => ⟨fun h => ?_, fun h J hJ => ?_⟩⟩
  · by_contra hi
    have := h (Table.toInterp ⟨fun _ => [], fun _ => none, fun _ => []⟩) ⟨?_, fun j hj hl => ?_⟩
    · simp [single, Question.answer, sat, Term.evalList, Table.toInterp] at this
    · exact ⟨⟨rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h⟩, fun c hc => by
        obtain ⟨_, _, h, _⟩ := (mem_keepFrom _ _).1 hc
        cases h⟩
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [single_constraint, if_neg hji]
      trivial
  · have := hJ.2 i h (by simp [single, RelationalFamily.constraints])
    rw [single_constraint, if_pos rfl] at this
    exact (if_pos trivial).trans (if_pos this)

theorem not_forall_exists_interval : ¬ ∀ (n : ℕ) (tags : List Status)
    (r : ScopeReport RelationalRoute Verdict) (x : Ans),
    ∃ L H, families n tags r x = Interval L H := by
  intro h
  obtain ⟨L, H, h⟩ := h 20 (List.replicate 20 .recorded)
    ⟨.answered (.determined .yes) .enumerated, .onlyWarranted, []⟩ .yes
  have hi i := (h ▸ mem_families i : _ ∈ Interval L H)
  have hmid : {K : Set (Fin 20) | 11 ≤ K.ncard} ∈ Interval L H := by
    refine ⟨fun K K' hle hK => le_trans hK (Set.ncard_le_ncard hle), fun K hK => ?_, fun K hK => ?_⟩
    · have : K = Set.univ := Set.eq_univ_of_forall fun i => (hi i).2.1 hK
      simp [this, Set.ncard_univ]
    · obtain ⟨i, hK⟩ := Set.nonempty_of_ncard_ne_zero (s := K) (by have : 11 ≤ K.ncard := hK; omega)
      exact (hi i).2.2 hK
  rw [← h] at hmid
  obtain ⟨a, -, hr, hV⟩ := hmid
  have hrep : Setting.relational.askWith .default a = .answered (.determined .yes) .enumerated := by
    rw [← Setting.askScoped_reply (C := relationalCatalogue) (tags := List.replicate 20 .recorded)]
    exact congrArg ScopeReport.reply hr
  have hV' (K : Set (Fin 20)) := Set.ext_iff.1 hV K
  have key (K : {K : Finset (Fin 20) // K.card = 10}) := not_forall₂.1
    (mt (hV' K.1).1 (by simp [Set.ncard_coe_finset, K.2]))
  choose J hJ hne using key
  have hinj : Function.Injective J := fun K K' e => by
    by_contra hK
    refine hne K ((hV' (K.1 ∪ K'.1 : Set (Fin 20))).2 ?_ (J K) ⟨(hJ K).1, ?_⟩)
    · change 11 ≤ Set.ncard _
      rw [← Finset.coe_union, Set.ncard_coe_finset]
      refine K.2.symm.trans_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_union_left, fun h => hK (Subtype.ext ?_)⟩))
      exact (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right) (K.2.trans K'.2.symm).le).symm
    · rintro p (hp | hp)
      exacts [(hJ K).2 p hp, e ▸ (hJ K').2 p hp]
  have hle := (Set.encard_le_encard (Set.range_subset_iff.2 fun K => (hJ K).1)).trans
    (encard_denote_le hrep fun _ => false)
  rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin] at hle
  exact absurd (by exact_mod_cast hle : Nat.choose 20 10 ≤ 2 ^ 16) (by decide)

end Cascade.AskScoped.ScopeReport.EnumeratedFamilies
