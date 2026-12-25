import CascadeMemory.Histories.Records.PastLocality
import Mathlib.Data.List.NodupEquivFin

/-!
# What a report that lists dated occurrences says about the log

A report gives each entry of the list `l` a name, and says that an occurrence with this name has the date and the
operation of the entry (`listed`).  It may add that different names denote different occurrences (`separate`), that the
names are in the order of the log (`ordered`), and that no occurrence is without a name (`exhaustive`).  On the log
`h.log` these reports say:

* each entry of `l` is in the log (`sat_listed_iff`);
* with `separate`: the log contains `l` with its multiplicities (`sat_separate_iff`);
* with `ordered`: `l` is a sublist of the log (`sat_ordered_iff`);
* with `exhaustive` and `separate`: the log is a rearrangement of `l` (`sat_separate_exhaustive_iff`);
* with `exhaustive` and `ordered`: the log is `l` (`sat_ordered_exhaustive_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {T Op V : Type}

/-- Each name denotes an occurrence with the date and the operation of its entry. -/
def listed (l : List (T × Op)) : Clause (Timed T Op V) (Fin l.length) ℕ := fun h w => ∀ i, h.log[w i]? = some (l.get i)

/-- Different names denote different occurrences. -/
def separate (H N O : Type) : Clause H N O := fun _ w => w.Injective

/-- The names denote occurrences in the order of the log. -/
def ordered (H : Type) (n : ℕ) : Clause H (Fin n) ℕ := fun _ w => StrictMono w

/-- Each occurrence of the log has a name. -/
def exhaustive (T Op V N : Type) : Clause (Timed T Op V) N ℕ := fun h w => ∀ k < h.log.length, ∃ i, w i = k

variable {l : List (T × Op)} {h : Timed T Op V}

theorem sat_listed_iff : Sat [listed l] h ↔ ∀ e ∈ l, e ∈ h.log := by
  simp only [Sat, List.mem_singleton, forall_eq, listed,
    ← Classical.skolem (p := fun i k => h.log[k]? = some (l.get i)), ← List.mem_iff_getElem?]
  exact List.forall_mem_iff_get.symm

theorem sat_ordered_iff : Sat [listed l, ordered _ _] h ↔ l.Sublist h.log := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  simp only [Sat, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, listed, ordered]
  constructor
  · rintro ⟨w, h1, h2⟩
    have hw i : w i < h.log.length := (List.getElem?_eq_some_iff.1 (h1 i)).1
    refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨w i, hw i⟩) h2, fun i => ?_⟩
    exact (List.getElem?_eq_some_iff.1 (h1 i)).2.symm
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun i => List.getElem?_eq_some_iff.2 ⟨(f i).2, (hf i).symm⟩, fun i j hij => f.strictMono hij⟩

private theorem length_eq {n : ℕ} {w : Fin n → ℕ} {m : ℕ} (hi : w.Injective) (hb : ∀ i, w i < m)
    (he : ∀ k < m, ∃ i, w i = k) : n = m := by
  have : Function.Bijective fun i => (⟨w i, hb i⟩ : Fin m) :=
    ⟨fun i j e => hi (Fin.val_eq_of_eq e), fun k => (he k k.2).imp fun _ => Fin.ext⟩
  simpa using Fintype.card_of_bijective this

theorem sat_ordered_exhaustive_iff : Sat [listed l, ordered _ _, exhaustive _ _ _ _] h ↔ h.log = l := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    have hs : l.Sublist h.log := sat_ordered_iff.1 ⟨w, by simp [h1, h2]⟩
    exact (hs.eq_of_length (length_eq h2.injective (fun i => (List.getElem?_eq_some_iff.1 (h1 i)).1) h3)).symm
  · rintro rfl
    refine ⟨fun i => i, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun i => by simp, fun _ _ h => h, fun k hk => ⟨⟨k, hk⟩, rfl⟩⟩

theorem sat_separate_iff : Sat [listed l, separate _ _ _] h ↔ l.Subperm h.log := by
  classical
  have count (m : List (T × Op)) (e : T × Op) : m.count e = Fintype.card {i : Fin m.length // m.get i = e} := by
    conv_lhs => rw [← List.ofFn_get m, List.ofFn_eq_map, List.count, List.countP_map]
    rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter, Fin.univ_def,
      Multiset.coe_countP]
    simp [Function.comp_def, beq_eq_decide]
  rw [List.subperm_iff_count]
  simp only [Sat, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, listed, separate]
  constructor
  · rintro ⟨w, h1, h2⟩ e
    rw [count, count]
    refine Fintype.card_le_of_injective (fun i => ⟨⟨w i, (List.getElem?_eq_some_iff.1 (h1 i)).1⟩,
      (List.getElem?_eq_some_iff.1 (h1 i)).2.trans i.2⟩) fun i j hij => ?_
    exact Subtype.ext (h2 (congrArg (fun k => (k.1 : ℕ)) hij))
  · intro H
    have F e : {i // l.get i = e} ↪ {j // h.log.get j = e} := Classical.choice <|
      Function.Embedding.nonempty_of_card_le ((count l e).symm.le.trans ((H e).trans (count h.log e).le))
    have move j e (he : l.get j = e) : (F e ⟨j, he⟩).1 = (F _ ⟨j, rfl⟩).1 := by subst he; rfl
    refine ⟨fun i => (F _ ⟨i, rfl⟩).1, fun i => ?_, fun i j hij => ?_⟩
    · exact List.getElem?_eq_some_iff.2 ⟨(F _ ⟨i, rfl⟩).1.2, (F _ ⟨i, rfl⟩).2⟩
    · have hij' : (F _ ⟨i, rfl⟩).1 = (F _ ⟨j, rfl⟩).1 := Fin.ext hij
      have e : l.get j = l.get i := (F _ ⟨j, rfl⟩).2.symm.trans ((congrArg h.log.get hij').symm.trans (F _ ⟨i, rfl⟩).2)
      rw [← move j _ e] at hij'
      exact congrArg Subtype.val ((F _).injective (Subtype.ext hij'))

theorem sat_separate_exhaustive_iff : Sat [listed l, separate _ _ _, exhaustive _ _ _ _] h ↔ h.log.Perm l := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    have hs : l.Subperm h.log := sat_separate_iff.1 ⟨w, by simp [h1, h2]⟩
    exact (hs.perm_of_length_le (length_eq h2 (fun i => (List.getElem?_eq_some_iff.1 (h1 i)).1) h3).ge).symm
  · intro hp
    obtain ⟨w, hw⟩ := sat_separate_iff.2 hp.symm.subperm
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hw
    obtain ⟨h1, h2⟩ := hw
    refine ⟨w, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨h1, h2, fun k hk => ?_⟩
    have hb i : w i < l.length := (List.getElem?_eq_some_iff.1 (h1 i)).1.trans_eq hp.length_eq
    have hs := Finite.surjective_of_injective (f := fun i => (⟨w i, hb i⟩ : Fin l.length))
      fun i j e => h2 (Fin.val_eq_of_eq e)
    exact (hs ⟨k, hk.trans_eq hp.length_eq⟩).imp fun _ => Fin.val_eq_of_eq

end Cascade.Histories.Records
