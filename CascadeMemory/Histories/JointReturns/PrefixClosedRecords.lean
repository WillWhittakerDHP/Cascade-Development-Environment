import CascadeMemory.Histories.JointReturns.PossibleRecords

/-!
# Possible records closed under beginnings

For finitely many observers, possible records that agree in pairs always combine exactly when they do under the further
assumption that every beginning of a possible record is itself possible (`possiblePairsSuffice_iff_prefixClosed`), even
for finite nonempty sets of records in which no kind occurs twice.  With this assumption, if everybody has a possible
record, the empty history is compatible with all.  When possible records do not always combine, it can be the only
one, up to kinds nobody watches, though somebody has a nonempty possible record (`exists_prefixClosed_only_nil`).

If no order has running intersection there is a ring of kinds `c k` with an observer `o k` of each (`Ring`,
`exists_ring`).  In the counterexample, whoever watches of the ring what `o k` watches never sees `c k` first there.
Records with this property agree in pairs, while in a history some kind of the ring comes first.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.PossibleRecords

open CommonHistory OrderedCuts
open Form.Glue.Windows.JoinDependency (RunningIntersection)

variable {L ι : Type} {A : ι → L → Prop}

/-- Observer `i` watches every kind of `c` that observer `j` watches. -/
def Covers {K : Type} (A : ι → L → Prop) (c : K → L) (j i : ι) : Prop := ∀ r, A j (c r) → A i (c r)

/-- Finitely many kinds `c k`, each with an observer `o k` who watches it.  Of these kinds nobody watches more than
`o k` does, and different `o k` do not watch the same ones.  A set of kinds containing with each `c r` another one that
`o r` watches never meets those watched by `o s` in `c t` alone. -/
structure Ring {K : Type} (A : ι → L → Prop) (c : K → L) (o : K → ι) (s t : K) : Prop where
  finite : Finite K
  injective : Function.Injective c
  sees : ∀ k, A (o k) (c k)
  maximal : ∀ {k i}, Covers A c (o k) i → Covers A c i (o k)
  distinct : ∀ {k l}, Covers A c (o k) (o l) → k = l
  ne : t ≠ s
  watched : A (o s) (c t)
  stuck : ∀ T : Set K, (∀ r ∈ T, ∃ r' ∈ T, r' ≠ r ∧ A (o r) (c r')) → ¬ ∀ r, A (o s) (c r) → (r ∈ T ↔ r = t)

theorem Ring.unique {K : Type} {c : K → L} {o : K → ι} {s t k l : K} (h : Ring A c o s t) {i : ι}
    (hk : Covers A c (o k) i) (hl : Covers A c (o l) i) : k = l :=
  h.distinct fun r hr => h.maximal hl r (hk r hr)

-- If `c k` must not come first for `j` but may for `i`, then `j` watches another kind of the ring that `i` does not.
theorem Ring.exists_extra {K : Type} {c : K → L} {o : K → ι} {s t k : K} (h : Ring A c o s t) {i j : ι}
    (hj : Covers A c (o k) j) (hk : A i (c k)) (hi : ¬ Covers A c (o k) i) :
    ∃ r, A j (c r) ∧ ¬ A i (c r) ∧ r ≠ k ∧ ¬ Covers A c (o r) j := by
  unfold Covers at hi
  push Not at hi
  obtain ⟨r, hr, hir⟩ := hi
  have hne : r ≠ k := fun e => hir (e ▸ hk)
  exact ⟨r, hj r hr, hir, hne, fun h' => hne (h.unique h' hj)⟩

theorem Ring.of_circuit {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → L} (h : Circuit A n c) :
    ∃ o, Ring A c o 0 (-1) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 (by simpa using h)); omega
  choose o ho ho' using fun k => h.linked (k - 1)
  simp only [sub_add_cancel] at ho'
  -- whoever watches two neighbours watches nothing else
  have key : ∀ {k i t}, A i (c (k - 1)) → A i (c k) → A i (c t) → t = k ∨ t = k - 1 := fun {k i t} h1 h2' h3 => by
    obtain ⟨e, he⟩ := h.narrow i
    obtain rfl : k = e + 1 := by
      rcases he _ h2' with rfl | rfl
      · rcases he _ h1 with h | h
        · simp at h
        · exact absurd (by linear_combination -h : (2 : ZMod n) = 0) h2
      · rfl
    simpa [or_comm] using he t h3
  refine ⟨o, inferInstance, h.injective, ho', fun {k i} hi t ht => ?_, fun {k l} hkl => ?_, by simp,
    by simpa using ho 0,
    fun T hT hs => ?_⟩
  · rcases key (hi _ (ho k)) (hi _ (ho' k)) ht with rfl | rfl
    exacts [ho' _, ho _]
  · rcases key (ho l) (ho' l) (hkl _ (ho' k)) with rfl | rfl
    · rfl
    · rcases key (ho l) (ho' l) (hkl _ (ho _)) with h | h
      · exact absurd (by linear_combination -h : (2 : ZMod n) = 0) h2
      · simp at h
  · have back : ∀ m : ℕ, (-1 - m : ZMod n) ∈ T := fun m => by
      induction m with
      | zero => simpa using (hs (-1) (by simpa using ho 0)).2 rfl
      | succ m ih =>
        obtain ⟨r, hr, hne, hor⟩ := hT _ ih
        rcases key (ho _) (ho' _) hor with rfl | rfl
        · exact absurd rfl hne
        · convert hr using 1; push_cast; ring
    have := back (-1 : ZMod n).val
    simp only [ZMod.natCast_val, ZMod.cast_id', id, sub_self] at this
    simpa using (hs 0 (ho' 0)).1 this

theorem Ring.of_missing_one {W : Finset L} (hc : 3 ≤ W.card) (hW : ∀ i, ∃ x ∈ W, ¬ A i x)
    (hmiss : ∀ x ∈ W, ∃ i, ∀ y ∈ W, y ≠ x → A i y) :
    ∃ (c : ZMod W.card → L) (o : ZMod W.card → ι), Ring A c o 0 2 := by
  classical
  have : NeZero W.card := ⟨by omega⟩
  have : Fact (1 < W.card) := ⟨by omega⟩
  have h2 : (2 : ZMod W.card) ≠ 0 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 _).1 (by simpa using h)); omega
  let e : ZMod W.card ≃ W := Fintype.equivOfCardEq (by simp [ZMod.card])
  -- `o k` misses the kind after `c k`
  choose o ho using fun k => hmiss (e (k + 1)) (e (k + 1)).2
  have see : ∀ k r, A (o k) (e r) ↔ r ≠ k + 1 := fun k r => by
    refine ⟨?_, fun h => ho k _ (e r).2 fun h' => h (e.injective (Subtype.ext h'))⟩
    rintro h rfl
    obtain ⟨x, hx, hix⟩ := hW (o k)
    exact hix (by_cases (fun h' : x = e (k + 1) => h' ▸ h) (ho k x hx))
  refine ⟨fun k => e k, o, inferInstance, Subtype.val_injective.comp e.injective, by simp [see],
    fun {k i} hi r hr => ?_,
    fun {k l} hkl => ?_, h2, (see _ _).2 fun h => by simpa using (by linear_combination h : (1 : ZMod W.card) = 0),
    fun T hT hs => ?_⟩
  · rw [see]
    rintro rfl
    obtain ⟨x, hx, hix⟩ := hW i
    obtain ⟨r, hr'⟩ := e.surjective ⟨x, hx⟩
    obtain rfl : (e r : L) = x := congrArg Subtype.val hr'
    exact hix (by_cases (fun h' : r = k + 1 => h' ▸ hr) fun h' => hi r ((see _ _).2 h'))
  · by_contra h
    exact (see l (l + 1)).1 (hkl _ ((see _ _).2 (by simpa using Ne.symm h))) rfl
  · simp only [see] at hT hs
    have only : ∀ r ∈ T, r = 1 ∨ r = 2 := fun r hr => or_iff_not_imp_left.2 fun h => (hs r (by simpa using h)).1 hr
    obtain ⟨r, hr, hr2, -⟩ := hT 2 ((hs 2 (by
      intro h; simpa using (by linear_combination h : (1 : ZMod W.card) = 0))).2 rfl)
    obtain rfl := (only r hr).resolve_right hr2
    obtain ⟨r, hr, hr1, h⟩ := hT 1 hr
    exact h (((only r hr).resolve_left hr1).trans (by norm_num))

theorem exists_ring [Finite ι] (h : ¬ ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k)) :
    ∃ (K : Type) (c : K → L) (o : K → ι) (s t : K), Ring A c o s t := by
  rw [exists_order_iff_cliques, not_and_or] at h
  rcases h with h | h <;> push Not at h
  · obtain ⟨n, hn, h⟩ := h
    obtain ⟨c, hc⟩ := (circuit_iff_induced_cycle A hn).2 h
    obtain ⟨o, ho⟩ := Ring.of_circuit (by omega) hc
    exact ⟨_, c, o, _, _, ho⟩
  · obtain ⟨K, hK, hcl, hno⟩ := h
    obtain ⟨W, -, hc, hW, hmiss⟩ := exists_minimal_unwatched hK hcl
      fun ⟨i, hi⟩ => let ⟨x, hx, hix⟩ := hno i; hix (hi x hx)
    obtain ⟨c, o, ho⟩ := Ring.of_missing_one hc hW hmiss
    exact ⟨_, c, o, _, _, ho⟩

theorem exists_prefixClosed_only_nil [Finite ι] [∀ i, DecidablePred (A i)] (hno : ¬ PossiblePairsSuffice A) :
    ∃ R : ι → Set (List L),
      (∀ i, (R i).Finite ∧ (R i).Nonempty ∧ ∀ u ∈ R i, u.Nodup ∧ ∀ v, v <+: u → v ∈ R i) ∧
      PossibleWithin A R ∧ PossiblePairwise A R ∧ (∃ i, ∃ u ∈ R i, u ≠ []) ∧
      ∀ w, (∀ i, proj (A i) w ∈ R i) → ∀ i, proj (A i) w = [] := by
  rw [possiblePairsSuffice_iff_exists_order] at hno
  obtain ⟨K, c, o, s, t, hr⟩ := exists_ring hno
  have := hr.finite
  have := Fintype.ofFinite K
  let R : ι → Set (List L) := fun i =>
    {u | (∀ x ∈ u, A i x ∧ x ∈ Set.range c) ∧ (∀ k, Covers A c (o k) i → u.head? ≠ some (c k)) ∧ u.Nodup}
  have hfin : ∀ i, (R i).Finite := fun i =>
    ((List.finite_length_le K (Fintype.card K)).image (List.map c)).subset fun u hu => by
      obtain ⟨l, rfl⟩ := (Set.range_list_map c).ge fun x hx => (hu.1 x hx).2
      exact ⟨l, (List.Nodup.of_map c hu.2.2).length_le_card, rfl⟩
  have hp : PossiblePairwise A R := fun i j u hu => by
    have hz : ∀ x ∈ proj (A j) u, A j x ∧ A i x ∧ x ∈ Set.range c := fun x hx =>
      ⟨((mem_proj _).1 hx).2, hu.1 x ((mem_proj _).1 hx).1⟩
    have hzi := proj_of_all (A i) fun x hx => (hz x hx).2.1
    by_cases hb : ∃ k, Covers A c (o k) j ∧ (proj (A j) u).head? = some (c k)
    · obtain ⟨k, hk, hhead⟩ := hb
      have hkz := hz _ (List.mem_of_mem_head? hhead)
      by_cases hi : Covers A c (o k) i
      · -- `i` and `j` watch the same of the ring, and `u` does not begin with `c k`
        refine absurd ?_ (hu.2.1 k hi)
        rwa [proj_of_all (A j) fun x hx => ?_] at hhead
        obtain ⟨hix, r, rfl⟩ := hu.1 x hx
        exact hk r (hr.maximal hi r hix)
      · obtain ⟨r, hjr, hir, -, hrj⟩ := hr.exists_extra hk hkz.2.1 hi
        refine ⟨c r :: proj (A j) u, ⟨fun x hx => ?_, fun l hl e => hrj ?_,
          List.nodup_cons.2 ⟨fun h => hir (hz _ h).2.1, hu.2.2.filter _⟩⟩, by rw [proj_cons_neg _ hir, hzi]⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [⟨hjr, r, rfl⟩, ⟨(hz x hx).1, (hz x hx).2.2⟩]
        · obtain rfl := hr.injective (Option.some.inj e)
          exact hl
    · push Not at hb
      exact ⟨_, ⟨fun x hx => ⟨(hz x hx).1, (hz x hx).2.2⟩, hb, hu.2.2.filter _⟩, hzi.symm⟩
  refine ⟨R, fun i => ⟨hfin i, ⟨[], by simp [R]⟩, fun u hu => ⟨hu.2.2, fun v hv =>
      ⟨fun x hx => hu.1 x (hv.subset hx), fun k hk h => hu.2.1 k hk (List.singleton_prefix_iff_head?_eq_some.1
        ((List.singleton_prefix_iff_head?_eq_some.2 h).trans hv)), hu.2.2.sublist hv.sublist⟩⟩⟩,
    fun i u hu x hx => (hu.1 x hx).1, hp, ⟨o s, [c t], ⟨by simpa using hr.watched, fun k hk => by
      simpa using fun e => hr.ne ((hr.injective e).trans (hr.distinct hk)), by simp⟩, by simp⟩, fun w hR => ?_⟩
  -- the first kind of the ring to occur would be first for its observer
  induction w with
  | nil => simp
  | cons x w ih =>
    by_cases hx : ∃ k, c k = x
    · obtain ⟨k, rfl⟩ := hx
      exact ((hR (o k)).2.1 k (fun _ h => h) (by rw [proj_cons_pos _ (hr.sees k)]; rfl)).elim
    · have hn : ∀ j, ¬ A j x := fun j hj =>
        hx ((hR j).1 x (by rw [proj_cons_pos _ hj]; exact List.mem_cons_self)).2
      simp only [proj_cons_neg _ (hn _)] at hR ⊢
      exact ih hR

theorem possiblePairsSuffice_iff_prefixClosed [Finite ι] [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A ↔ ∀ R, (∀ i, (R i).Finite ∧ (R i).Nonempty ∧ ∀ u ∈ R i, u.Nodup ∧ ∀ v, v <+: u → v ∈ R i) →
      PossibleWithin A R → PossiblePairwise A R → PossibleCombine A R := by
  refine ⟨fun h R _ => h R, fun h => by_contra fun hno => ?_⟩
  obtain ⟨R, hR, hA, hp, ⟨i, u, hu, hne⟩, hw⟩ := exists_prefixClosed_only_nil hno
  obtain ⟨w, rfl, hc⟩ := h R hR hA hp i u hu
  exact hne (hw w hc i)

end Cascade.Histories.JointReturns.PossibleRecords
