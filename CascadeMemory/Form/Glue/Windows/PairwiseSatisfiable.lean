import CascadeMemory.Agreement.Rejoining.RealizationCriteria

/-!
# Local sets satisfiable in pairs

Any two local sets are met by some common condition; when is there one condition that meets them all? Unlike in
`PairwiseCompatible`, a given member of one local set need not agree with any member of another. The answer, for all
local sets at once, depends only on how the windows overlap.
For arbitrary values, and at least one window, it is that no window overlaps two others (`whole_iff_overlaps`); for
Boolean values, that no window overlaps two others at two different constituents (`bool_whole_iff_overlaps`), which
always holds with one constituent (`bool_whole_of_subsingleton`). Nothing is assumed finite. The case `i = j` of the
hypothesis makes each local set nonempty.

These conditions suffice because complete conditions, one for each window, that agree on the overlaps of their windows
have a common extension: one condition that agrees with each of them on its window (`exists_whole_of_agree`). Members of
the local sets can be chosen so that two windows overlapping only each other receive the same one
(`exists_common_on_partners`); and, for Boolean values, at each constituent some Boolean is taken by a member of every
local set whose window contains it (`exists_common_bool`). They are needed because three windows sharing a constituent
can each exclude a different one of three values there (`exists_no_whole_of_shared`), and because, when a window
overlaps two others at different constituents, the others can demand `false` there and it can refuse `false` at both
(`exists_no_whole_of_path`).

With one or two windows the hypothesis already gives the common condition. With more, a failure needs three complete
conditions (`whole_of_two_states`), and three values at one constituent or two values at each of two suffice. For
nonempty local sets on covering windows that are `PairwiseCompatible` it needs three constituents
(`exactlyRealized_of_two`), and the triangle with two values suffices
(`JoinDependency.Examples.NoRunningIntersection.differ_no_whole`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.PairwiseSatisfiable

open JoinDependency ExactRealization
open Agreement.Rejoining.Factorization (realized_univ_iff_exactlyRealized)
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {U : ι → Set P}

theorem exists_whole_of_agree {V : P → Type} [Nonempty ι] (w : ι → ∀ p, V p)
    (h : ∀ i l, i ≠ l → ∀ p ∈ U i ∩ U l, w i p = w l p) :
    ∃ g : ∀ p, V p, ∀ i, res (U i) g = res (U i) (w i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun p => if hp : ∃ i, p ∈ U i then w hp.choose p else w i₀ p, fun i => ?_⟩
  funext ⟨p, hp⟩
  have hex : ∃ i, p ∈ U i := ⟨i, hp⟩
  simp only [res, dite_eq_left hex]
  by_cases hi : hex.choose = i
  · rw [hi]
  · exact h _ _ hi p ⟨hex.choose_spec, hp⟩

private theorem exists_common_on_partners {V : P → Type} {e : ∀ i, Set (∀ p : U i, V p)}
    (h : ∀ i j, ∃ g, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) :
    ∃ w : ι → ∀ p, V p, (∀ i, res (U i) (w i) ∈ e i) ∧ ∀ i l, i ≠ l → (U i ∩ U l).Nonempty →
      (∀ m, m ≠ i → (U i ∩ U m).Nonempty → m = l) → (∀ m, m ≠ l → (U l ∩ U m).Nonempty → m = i) → w i = w l := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  choose G hG using h
  let n : ι → ι := fun i => if hi : ∃ m, m ≠ i ∧ (U i ∩ U m).Nonempty then hi.choose else i
  have hn : ∀ i l, i ≠ l → (U i ∩ U l).Nonempty → (∀ m, m ≠ i → (U i ∩ U m).Nonempty → m = l) → n i = l := by
    intro i l hil ho hu
    have hi : ∃ m, m ≠ i ∧ (U i ∩ U m).Nonempty := ⟨l, hil.symm, ho⟩
    simp only [n, dite_eq_left hi]
    exact hu _ hi.choose_spec.1 hi.choose_spec.2
  refine ⟨fun i => G (min i (n i)) (max i (n i)), fun i => ?_, fun i l hil ho hi hl => ?_⟩
  · rcases le_total i (n i) with hle | hle
    · simpa only [min_eq_left hle, max_eq_right hle] using (hG i (n i)).1
    · simpa only [min_eq_right hle, max_eq_left hle] using (hG (n i) i).2
  · simp only [hn i l hil ho hi, hn l i hil.symm (Set.inter_comm _ _ ▸ ho) hl, min_comm, max_comm]

theorem exists_no_whole_of_shared {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {p : P}
    (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k) :
    ∃ e : ∀ i, Set (U i → Fin 3), (∀ i j, ∃ g : P → Fin 3, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) ∧
      ¬ ∃ g : P → Fin 3, ∀ i, res (U i) g ∈ e i := by
  refine ⟨fun l => {x | ∀ h : p ∈ U l, (l = i → x ⟨p, h⟩ ≠ 2) ∧ (l = j → x ⟨p, h⟩ ≠ 0) ∧ (l = k → x ⟨p, h⟩ ≠ 1)},
    fun l m => ?_, ?_⟩
  · have : (l ≠ i ∧ m ≠ i) ∨ (l ≠ j ∧ m ≠ j) ∨ (l ≠ k ∧ m ≠ k) := by grind
    rcases this with h | h | h
    · exact ⟨fun _ => 2, by simp [res, h], by simp [res, h]⟩
    · exact ⟨fun _ => 0, by simp [res, h], by simp [res, h]⟩
    · exact ⟨fun _ => 1, by simp [res, h], by simp [res, h]⟩
  · rintro ⟨g, hg⟩
    have h1 := (hg i hi).1 rfl
    have h2 := (hg j hj).2.1 rfl
    have h3 := (hg k hk).2.2 rfl
    simp only [res] at h1 h2 h3
    omega

theorem exists_no_whole_of_path {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {p q : P} (hpq : p ≠ q)
    (hp : p ∈ U i ∩ U j) (hq : q ∈ U j ∩ U k) :
    ∃ e : ∀ i, Set (U i → Bool), (∀ i j, ∃ g : P → Bool, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) ∧
      ¬ ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i := by
  classical
  refine ⟨fun l => {x | (l = i → ∀ h, x ⟨p, h⟩ = false) ∧ (l = k → ∀ h, x ⟨q, h⟩ = false) ∧
    (l = j → ∀ h h', x ⟨p, h⟩ = true ∨ x ⟨q, h'⟩ = true)}, fun l m => ?_, ?_⟩
  · have : (l ≠ i ∧ m ≠ i) ∨ (l ≠ j ∧ m ≠ j) ∨ (l ≠ k ∧ m ≠ k) := by grind
    rcases this with h | h | h
    · exact ⟨fun r => decide (r = p), by simp [res, h, hpq.symm], by simp [res, h, hpq.symm]⟩
    · exact ⟨fun _ => false, by simp [res, h], by simp [res, h]⟩
    · exact ⟨fun r => decide (r = q), by simp [res, h, hpq], by simp [res, h, hpq]⟩
  · rintro ⟨g, hg⟩
    have h1 := (hg i).1 rfl hp.1
    have h2 := (hg k).2.1 rfl hq.2
    have h3 := (hg j).2.2 rfl hp.2 hq.1
    simp only [res] at h1 h2 h3
    simp [h1, h2] at h3

theorem whole_iff_overlaps [Nonempty ι] :
    (∀ (V : P → Type) (e : ∀ i, Set (∀ p : U i, V p)),
      (∀ i j, ∃ g : ∀ p, V p, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) → ∃ g : ∀ p, V p, ∀ i, res (U i) g ∈ e i) ↔
    ¬ ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (U i ∩ U j).Nonempty ∧ (U j ∩ U k).Nonempty := by
  constructor
  · rintro h ⟨i, j, k, hij, hjk, hik, ⟨p, hp⟩, ⟨q, hq⟩⟩
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨e, he, hno⟩ := exists_no_whole_of_shared hij hjk hik hp.1 hp.2 hq.2
      exact hno (h (fun _ => Fin 3) e he)
    · obtain ⟨e, he, hno⟩ := exists_no_whole_of_path hij hjk hik hpq hp hq
      exact hno (h (fun _ => Bool) e he)
  · intro h V e he
    have only : ∀ i l, i ≠ l → (U i ∩ U l).Nonempty → ∀ m, m ≠ i → (U i ∩ U m).Nonempty → m = l := by
      intro i l hil ho m hmi hm
      by_contra hml
      exact h ⟨l, i, m, hil.symm, hmi.symm, Ne.symm hml, Set.inter_comm _ _ ▸ ho, hm⟩
    obtain ⟨w, hw, hag⟩ := exists_common_on_partners he
    obtain ⟨g, hg⟩ := exists_whole_of_agree (U := U) w fun i l hil p hp =>
      congrFun (hag i l hil ⟨p, hp⟩ (only i l hil ⟨p, hp⟩) (only l i hil.symm ⟨p, hp.symm⟩)) p
    exact ⟨g, fun i => by rw [hg i]; exact hw i⟩

private theorem exists_common_bool {e : ∀ i, Set (U i → Bool)}
    (h : ∀ i j, ∃ g : P → Bool, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) (p : P) :
    ∃ b, ∀ i, p ∈ U i → ∃ g : P → Bool, res (U i) g ∈ e i ∧ g p = b := by
  by_contra hno
  push Not at hno
  obtain ⟨i, -, hi⟩ := hno true
  obtain ⟨j, -, hj⟩ := hno false
  obtain ⟨g, hgi, hgj⟩ := h i j
  have h1 := hi g hgi
  have h2 := hj g hgj
  cases hg : g p <;> simp_all

theorem bool_whole_iff_overlaps :
    (∀ e : ∀ i, Set (U i → Bool),
      (∀ i j, ∃ g : P → Bool, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) → ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i) ↔
    ¬ ∃ i j k p q, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ p ≠ q ∧ p ∈ U i ∩ U j ∧ q ∈ U j ∩ U k := by
  classical
  constructor
  · rintro h ⟨i, j, k, p, q, hij, hjk, hik, hpq, hp, hq⟩
    obtain ⟨e, he, hno⟩ := exists_no_whole_of_path hij hjk hik hpq hp hq
    exact hno (h e he)
  · intro h e he
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨fun _ => false, fun i => (hι.false i).elim⟩
    -- either all overlaps of `i` are at one constituent, or `i` overlaps one window only
    let At : ι → P → Prop := fun i p => (∃ l, l ≠ i ∧ p ∈ U i ∩ U l) ∧ ∀ l, l ≠ i → ∀ q ∈ U i ∩ U l, q = p
    have only : ∀ i l p, i ≠ l → p ∈ U i ∩ U l → (¬ ∃ p, At i p) →
        (∀ m, m ≠ i → (U i ∩ U m).Nonempty → m = l) ∧ ¬ ∃ p, At l p := by
      intro i l p hil hp hi
      obtain ⟨l', hl', q, hq, hqp⟩ : ∃ l', l' ≠ i ∧ ∃ q ∈ U i ∩ U l', q ≠ p := by
        by_contra hc
        push Not at hc
        exact hi ⟨p, ⟨l, hil.symm, hp⟩, hc⟩
      have key : ∀ m r, m ≠ i → r ∈ U i ∩ U m → r ≠ p → m = l := fun m r hm hr hrp => by
        by_contra hml
        exact h ⟨l, i, m, p, r, hil.symm, hm.symm, Ne.symm hml, hrp.symm, hp.symm, hr⟩
      obtain rfl := key l' q hl' hq hqp
      refine ⟨fun m hm ⟨r, hr⟩ => ?_, ?_⟩
      · by_cases hrp : r = p
        · by_contra hml
          exact h ⟨l', i, m, q, r, hil.symm, hm.symm, Ne.symm hml, hrp ▸ hqp, hq.symm, hr⟩
        · exact key m r hm hr hrp
      · rintro ⟨s, -, hs⟩
        exact hqp ((hs i hil q hq.symm).trans (hs i hil p hp.symm).symm)
    obtain ⟨w, hw, hag⟩ := exists_common_on_partners (V := fun _ => Bool) he
    choose b hb using exists_common_bool he
    have hv : ∀ i, ∃ v : P → Bool, res (U i) v ∈ e i ∧ (∀ p, At i p → v p = b p) ∧ ((¬ ∃ p, At i p) → v = w i) := by
      intro i
      by_cases hi : ∃ p, At i p
      · obtain ⟨r, ⟨l, hl, hr⟩, -⟩ := id hi
        obtain ⟨g, hg, hgb⟩ := hb r i hr.1
        exact ⟨g, hg, fun p hp => hp.2 l hl r hr ▸ hgb, fun hn => absurd hi hn⟩
      · exact ⟨w i, hw i, fun p hp => absurd ⟨p, hp⟩ hi, fun _ => rfl⟩
    choose v hve hvb hvw using hv
    suffices hv : ∀ i l, i ≠ l → ∀ p ∈ U i ∩ U l, v i p = v l p by
      obtain ⟨g, hg⟩ := exists_whole_of_agree (V := fun _ => Bool) v hv
      exact ⟨g, fun i => by rw [hg i]; exact hve i⟩
    intro i l hil p hp
    by_cases hi : ∃ r, At i r
    · by_cases hl : ∃ s, At l s
      · obtain ⟨r, hr⟩ := hi
        obtain ⟨s, hs⟩ := hl
        obtain rfl := hr.2 l hil.symm p hp
        obtain rfl := hs.2 i hil p hp.symm
        rw [hvb i p hr, hvb l p hs]
      · exact absurd hi (only l i p hil.symm hp.symm hl).2
    · obtain ⟨hi', hl⟩ := only i l p hil hp hi
      rw [hvw i hi, hvw l hl, hag i l hil ⟨p, hp⟩ hi' (only l i p hil.symm hp.symm hl).1]

theorem whole_of_two_states [Nonempty ι] {V : P → Type} {e : ∀ i, Set (∀ p : U i, V p)}
    (hV : ∀ a b c : ∀ p, V p, a = b ∨ b = c ∨ a = c)
    (h : ∀ i j, ∃ g : ∀ p, V p, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) :
    ∃ g : ∀ p, V p, ∀ i, res (U i) g ∈ e i := by
  by_contra hno
  push Not at hno
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, -, -⟩ := h i₀ i₀
  obtain ⟨i, hi⟩ := hno a
  obtain ⟨b, hb, -⟩ := h i i
  obtain ⟨j, hj⟩ := hno b
  obtain ⟨c, hc, hc'⟩ := h i j
  rcases hV a b c with h | h | h
  · exact hi (h ▸ hb)
  · exact hj (h ▸ hc')
  · exact hi (h ▸ hc)

theorem bool_whole_of_subsingleton [Subsingleton P] {e : ∀ i, Set (U i → Bool)}
    (h : ∀ i j, ∃ g : P → Bool, res (U i) g ∈ e i ∧ res (U j) g ∈ e j) : ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i :=
  bool_whole_iff_overlaps.2 (fun ⟨_, _, _, p, q, _, _, _, hpq, _⟩ => hpq (Subsingleton.elim p q)) e h

theorem exactlyRealized_of_two {V : P → Type} {e : ∀ i, Set (∀ p : U i, V p)}
    (hP : ∀ p q r : P, p = q ∨ q = r ∨ p = r) (hv : ∀ p, ∃ i, p ∈ U i)
    (hc : PairwiseCompatible U e) : ExactlyRealized U e := by
  classical
  intro K z hz
  by_cases hfull : ∃ m, ∀ p, p ∈ U m
  · obtain ⟨m, hm⟩ := hfull
    exact realized_univ_iff_exactlyRealized.1 ⟨_, realized_of_univ (Set.eq_univ_of_forall hm)
      (fun x _ => ⟨fun p => x ⟨p, hm p⟩, trivial, rfl⟩) hc⟩ K z hz
  · have hs : ∀ i p q, p ∈ U i → q ∈ U i → p = q := by
      intro i p q hp hq
      by_contra hpq
      refine hfull ⟨i, fun r => ?_⟩
      rcases hP p q r with h | h | h
      · exact absurd h hpq
      · exact h ▸ hq
      · exact h ▸ hp
    have hg : ∀ p, ∃ v : V p, ∀ i (h : p ∈ U i),
        (∃ x ∈ e i, x ⟨p, h⟩ = v) ∧ (∀ h' : p ∈ U K, z ⟨p, h'⟩ = v) := by
      intro p
      by_cases hK : p ∈ U K
      · refine ⟨z ⟨p, hK⟩, fun i h => ⟨?_, fun _ => rfl⟩⟩
        obtain ⟨x, hx, hh⟩ := exists_agree hc i K hz
        exact ⟨x, hx, hh p h hK⟩
      · obtain ⟨m, hm⟩ := hv p
        obtain ⟨y, hy, -⟩ := exists_agree hc m K hz
        refine ⟨y ⟨p, hm⟩, fun i h => ⟨?_, fun h' => absurd h' hK⟩⟩
        obtain ⟨x, hx, hh⟩ := exists_agree hc i m hy
        exact ⟨x, hx, hh p h hm⟩
    choose g hg using hg
    refine ⟨g, fun i => ?_, funext fun p => ((hg p K p.2).2 p.2).symm⟩
    by_cases hi : ∃ p, p ∈ U i
    · obtain ⟨p, hp⟩ := hi
      obtain ⟨x, hx, hh⟩ := (hg p i hp).1
      convert hx using 1
      funext ⟨q, hq⟩
      obtain rfl := hs i p q hp hq
      exact hh.symm
    · obtain ⟨x, hx, -⟩ := exists_agree hc i K hz
      convert hx using 1
      exact funext fun p => absurd ⟨p.1, p.2⟩ hi

end Cascade.Form.Glue.Windows.PairwiseSatisfiable
