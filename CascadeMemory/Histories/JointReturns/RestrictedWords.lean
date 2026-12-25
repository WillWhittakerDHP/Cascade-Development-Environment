import CascadeMemory.Histories.JointReturns.BlockReturns
import CascadeMemory.Histories.JointReturns.SimultaneousLetters

/-!
# Joint returns for a restricted set of joint words

Of the four grades of a joint return relative to a set `W` of joint words of `u` and `v` (`PossibleIn`, `CertainIn`,
`CertainStateIn`, `IdentifiedIn`), possible return passes to larger sets and the three certain grades to smaller ones
(`grades_mono`).

If `W` consists of the joint words whose cuts all lie in a set `K` of consistent cuts, and one can pass within `K`,
letter by letter, between any two comparable members (`Passable`), then `K` takes the place of the consistent cuts:
the words of `W` pass through each member of `K` (`exists_wordsWithin_through`), all of them pass through a cut
exactly when it lies in `K` and is comparable with every member (`forall_wordsWithin_passes_iff`), and possible
return and return at fixed cuts are decided accordingly (`possibleIn_iff`, `identifiedIn_iff`).

If each occurrence has a date, not decreasing along either word and the same for the two copies of a shared occurrence,
the consistent cuts with nothing before the cut dated later than anything after it are such a `K` (`Dated`,
`passable_dated`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts BlockReturns

variable {L X Y : Type} {A B : L → Prop} [DecidablePred A] [DecidablePred B] {u v : List L} {sA : ℕ → X} {sB : ℕ → Y}

theorem grades_mono {W W' : Set (List L)} (h : W ⊆ W') :
    (PossibleIn A B W sA sB → PossibleIn A B W' sA sB) ∧ (CertainIn A B W' sA sB → CertainIn A B W sA sB) ∧
      (CertainStateIn A B W' sA sB → CertainStateIn A B W sA sB) ∧
      (IdentifiedIn A B W' u v sA sB → IdentifiedIn A B W u v sA sB) :=
  ⟨fun ⟨w, hw, r⟩ => ⟨w, h hw, r⟩, fun H w hw => H w (h hw), fun ⟨p, H⟩ => ⟨p, fun w hw => H w (h hw)⟩,
    fun ⟨c₁, c₂, a, b, c, d, e, H⟩ => ⟨c₁, c₂, a, b, c, d, e, fun w hw => H w (h hw)⟩⟩

variable (A B u v)

/-- The joint words whose cuts all lie in `K`. -/
def wordsWithin (K : Set (ℕ × ℕ)) : Set (List L) :=
  {w | Realizes A B w u v ∧ ∀ k ≤ w.length, cutAt A B w k ∈ K}

/-- Consistent cuts, the first and last among them, such that a single letter leads from each member to another on the
way to any later one. -/
structure Passable (K : Set (ℕ × ℕ)) : Prop where
  first : (0, 0) ∈ K
  last : (u.length, v.length) ∈ K
  consistent : ∀ c ∈ K, ConsistentCut A B u v c
  next : ∀ c ∈ K, ∀ d ∈ K, c < d → ∃ e ∈ K, LetterStep A B u v c e ∧ e ≤ d

variable {A B u v} {K : Set (ℕ × ℕ)}

theorem Passable.exists_course (hK : Passable A B u v K) {d : ℕ × ℕ} (hd : d ∈ K) {l : List (ℕ × ℕ)}
    (hl : l.head? = some d) (hc : l.IsChain (LetterStep A B u v)) (hm : ∀ x ∈ l, x ∈ K) :
    ∀ (n : ℕ) (c : ℕ × ℕ), c ∈ K → c ≤ d → d.1 + d.2 - (c.1 + c.2) ≤ n → ∃ l' : List (ℕ × ℕ), l'.head? = some c ∧
      l'.getLast? = l.getLast? ∧ l'.IsChain (LetterStep A B u v) ∧ (∀ x ∈ l', x ∈ K) ∧ ∀ x ∈ l, x ∈ l' := by
  intro n
  induction n with
  | zero =>
    intro c _ hcd hn
    obtain rfl : c = d := Prod.ext (by have := hcd.1; have := hcd.2; omega) (by have := hcd.1; have := hcd.2; omega)
    exact ⟨l, hl, rfl, hc, hm, fun _ h => h⟩
  | succ n ih =>
    intro c hcK hcd hn
    obtain rfl | hlt := hcd.eq_or_lt
    · exact ⟨l, hl, rfl, hc, hm, fun _ h => h⟩
    obtain ⟨e, he, hs, hed⟩ := hK.next c hcK d hd hlt
    have : c.1 + c.2 < e.1 + e.2 := by have := Prod.lt_iff.1 hs.1.1; omega
    obtain ⟨l', h1, h2, h3, h4, h5⟩ := ih e he hed (by have := hed.1; have := hed.2; omega)
    obtain _ | ⟨x, l'⟩ := l'
    · simp at h1
    obtain rfl : x = e := by simpa using h1
    exact ⟨c :: x :: l', rfl, by simpa using h2, .cons_cons hs h3,
      by simpa [hcK] using h4, fun y hy => .tail _ (h5 y hy)⟩

variable (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) (hK : Passable A B u v K)
include hu hv hK

theorem exists_wordsWithin_through {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ K) (h₂ : c₂ ∈ K) (h : c₁ ≤ c₂) :
    ∃ w ∈ wordsWithin A B u v K, PassesThrough A B w u v c₁ ∧ PassesThrough A B w u v c₂ := by
  have hcut := fun c hc => (hK.consistent c hc).1
  obtain ⟨l₂, a1, a2, a3, a4, -⟩ := hK.exists_course hK.last (l := [(u.length, v.length)]) rfl (by simp)
    (by simpa using hK.last) _ c₂ h₂ (hcut c₂ h₂) le_rfl
  obtain ⟨l₁, b1, b2, b3, b4, b5⟩ := hK.exists_course h₂ a1 a3 a4 _ c₁ h₁ h le_rfl
  obtain ⟨l, d1, d2, d3, d4, d5⟩ := hK.exists_course h₁ b1 b3 b4 _ (0, 0) hK.first ⟨Nat.zero_le _, Nat.zero_le _⟩ le_rfl
  obtain ⟨w, hw, -, -, e⟩ := exists_word_of_course (A := A) (B := B) hu hv id id
    ⟨d1, by rw [d2, b2, a2]; rfl, d3.imp fun _ _ h => h.1, fun c hc => hK.consistent c (d4 c hc)⟩ (0, 0)
  have e := e d3
  refine ⟨w, ⟨hw, fun k hk => d4 _ ?_⟩, ?_, ?_⟩
  · rw [← e, mem_cutsFrom_iff A B hw (isCut_cutAt A B hw k)]; exact passes_cutAt A B hw hk
  · rw [← mem_cutsFrom_iff A B hw (hcut _ h₁), e]; exact d5 _ (List.mem_of_mem_head? (by rw [b1]; rfl))
  · rw [← mem_cutsFrom_iff A B hw (hcut _ h₂), e]; exact d5 _ (b5 _ (List.mem_of_mem_head? (by rw [a1]; rfl)))

theorem forall_wordsWithin_passes_iff {c : ℕ × ℕ} (hc : IsCut u v c) :
    (∀ w ∈ wordsWithin A B u v K, PassesThrough A B w u v c) ↔ c ∈ K ∧ ∀ d ∈ K, c ≤ d ∨ d ≤ c := by
  constructor
  · intro h
    have through : ∀ d ∈ K, ∃ w ∈ wordsWithin A B u v K, PassesThrough A B w u v d := fun d hd =>
      let ⟨w, hw, h, _⟩ := exists_wordsWithin_through hu hv hK hd hd le_rfl
      ⟨w, hw, h⟩
    refine ⟨?_, fun d hd => ?_⟩
    · obtain ⟨w, hw, -⟩ := through _ hK.first
      have := (mem_cutsFrom_iff A B hw.1 hc).2 (h w hw)
      simp only [cutsFrom_eq, List.mem_map, List.mem_range, zero_add, Nat.lt_succ_iff] at this
      obtain ⟨k, hk, rfl⟩ := this
      exact hw.2 k hk
    · obtain ⟨w, hw, hp⟩ := through d hd
      exact comparable_of_passes A B hc (hK.consistent d hd).1 (h w hw) hp
  · exact fun ⟨hcK, hcomp⟩ w hw => passes_of_comparable A B hw.1 (hK.consistent c hcK) fun k hk =>
      hcomp _ (hw.2 k hk)

theorem possibleIn_iff : PossibleIn A B (wordsWithin A B u v K) sA sB ↔
    ∃ c₁ ∈ K, ∃ c₂ ∈ K, c₁ < c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 := by
  constructor
  · rintro ⟨w, hw, k₁, k₂, hlt, hk, e⟩
    exact ⟨_, hw.2 k₁ (by omega), _, hw.2 k₂ hk, cutAt_lt A B hw.1.1 hlt hk, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨c₁, h₁, c₂, h₂, hlt, eA, eB⟩
    obtain ⟨w, hw, p₁, p₂⟩ := exists_wordsWithin_through hu hv hK h₁ h₂ hlt.le
    obtain ⟨k₁, k₂, h, hk, rfl, rfl⟩ :=
      exists_cutAt_lt A B (hK.consistent _ h₁).1 (hK.consistent _ h₂).1 hlt p₁ p₂
    exact ⟨w, hw, k₁, k₂, h, hk, Prod.ext eA eB⟩

theorem identifiedIn_iff : IdentifiedIn A B (wordsWithin A B u v K) u v sA sB ↔
    ∃ c₁ ∈ K, ∃ c₂ ∈ K, c₁ < c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 ∧
      ∀ d ∈ K, (c₁ ≤ d ∨ d ≤ c₁) ∧ (c₂ ≤ d ∨ d ≤ c₂) := by
  constructor
  · rintro ⟨c₁, c₂, hlt, h₁, h₂, eA, eB, h⟩
    obtain ⟨k₁, m₁⟩ := (forall_wordsWithin_passes_iff hu hv hK h₁).1 fun w hw => (h w hw).1
    obtain ⟨k₂, m₂⟩ := (forall_wordsWithin_passes_iff hu hv hK h₂).1 fun w hw => (h w hw).2
    exact ⟨c₁, k₁, c₂, k₂, hlt, eA, eB, fun d hd => ⟨m₁ d hd, m₂ d hd⟩⟩
  · rintro ⟨c₁, k₁, c₂, k₂, hlt, eA, eB, h⟩
    have h₁ := (hK.consistent _ k₁).1
    have h₂ := (hK.consistent _ k₂).1
    exact ⟨c₁, c₂, hlt, h₁, h₂, eA, eB, fun w hw =>
      ⟨(forall_wordsWithin_passes_iff hu hv hK h₁).2 ⟨k₁, fun d hd => (h d hd).1⟩ w hw,
        (forall_wordsWithin_passes_iff hu hv hK h₂).2 ⟨k₂, fun d hd => (h d hd).2⟩ w hw⟩⟩

omit hu hv hK

/-- The consistent cuts with no occurrence before the cut dated later than one after it, the `i`-th occurrence of `u`
having the date `α i` and the `j`-th of `v` the date `β j`. -/
def Dated {D : Type} [LinearOrder D] (A B : L → Prop) [DecidablePred A] [DecidablePred B] (u v : List L)
    (α β : ℕ → D) : Set (ℕ × ℕ) :=
  {c | ConsistentCut A B u v c ∧ (∀ i < c.1, ∀ j, c.2 ≤ j → j < v.length → α i ≤ β j) ∧
    ∀ j < c.2, ∀ i, c.1 ≤ i → i < u.length → β j ≤ α i}

theorem block_succ (x : List L) {i : ℕ} (h : i < x.length) :
    block A B x (i + 1) = block A B x i + if A x[i] ∧ B x[i] then 1 else 0 := by
  unfold block
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, proj_append]
  by_cases hs : A x[i] ∧ B x[i]
  · simp [proj_cons_pos (fun a => A a ∧ B a) hs, hs]
  · simp [proj_cons_neg (fun a => A a ∧ B a) hs, hs]

theorem exists_shared_between (x : List L) {j : ℕ} : ∀ {j' : ℕ}, j' ≤ x.length → block A B x j < block A B x j' →
    ∃ m, ∃ h : m < x.length, j ≤ m ∧ m < j' ∧ block A B x m = block A B x j ∧ A x[m] ∧ B x[m]
  | 0, _, h => by simp [block] at h
  | j' + 1, hj, h => by
    have hj' : j ≤ j' := by by_contra hn; have := block_mono A B x (show j' + 1 ≤ j by omega); omega
    by_cases h' : block A B x j < block A B x j'
    · obtain ⟨m, hm, h1, h2, h3⟩ := exists_shared_between x (by omega) h'
      exact ⟨m, hm, h1, by omega, h3⟩
    · have e := block_succ (A := A) (B := B) x (i := j') hj
      have := block_mono A B x hj'
      split_ifs at e with hs
      · exact ⟨j', hj, hj', by omega, by omega, hs⟩
      · omega

theorem passable_dated {D : Type} [LinearOrder D] {α β : ℕ → D} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v)
    (hα : MonotoneOn α (Set.Iio u.length)) (hβ : MonotoneOn β (Set.Iio v.length))
    (hαβ : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < v.length), B u[i] → A v[j] → ConsistentCut A B u v (i, j) →
      α i = β j) : Passable A B u v (Dated A B u v α β) where
  first := ⟨⟨by simp [IsCut], by simp⟩, by simp, by simp⟩
  last := ⟨⟨by simp [IsCut], by simpa using hj⟩, fun _ _ _ h h' => by simp at h; omega,
    fun _ _ _ h h' => by simp at h; omega⟩
  consistent _ h := h.1
  next := by
    have bl := consistentCut_iff_block A B hj
    rintro ⟨i, j⟩ ⟨hc, c1, c2⟩ ⟨i', j'⟩ ⟨hd, d1, d2⟩ hlt
    have hb := ((bl _).1 hc).2
    have hb' := ((bl _).1 hd).2
    have hi' : i' ≤ u.length := hd.1.1
    have hj' : j' ≤ v.length := hd.1.2
    have hle : i ≤ i' ∧ j ≤ j' := hlt.le
    simp only at hb hb' c1 c2 d1 d2
    -- a shared letter next in one word has its copy ahead in the other
    have su : ∀ h : i < i', B (u[i]'(by omega)) → j < j' ∧ β j ≤ α i := fun h hs => by
      have e := block_succ (A := A) (B := B) u (i := i) (by omega)
      rw [if_pos ⟨hu _ (List.getElem_mem _), hs⟩] at e
      have := block_mono A B u (show i + 1 ≤ i' by omega)
      obtain ⟨m, hm, h1, h2, h3, h4, -⟩ := exists_shared_between (A := A) (B := B) v (j := j) hj' (by omega)
      refine ⟨by omega, ?_⟩
      rw [hαβ i m (by omega) hm hs h4 ((bl _).2 ⟨⟨by simp; omega, hm.le⟩, by simp; omega⟩)]
      exact hβ (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hm) h1
    have sv : ∀ h : j < j', A (v[j]'(by omega)) → i < i' ∧ α i ≤ β j := fun h hs => by
      have e := block_succ (A := A) (B := B) v (i := j) (by omega)
      rw [if_pos ⟨hs, hv _ (List.getElem_mem _)⟩] at e
      have := block_mono A B v (show j + 1 ≤ j' by omega)
      obtain ⟨m, hm, h1, h2, h3, -, h4⟩ := exists_shared_between (A := A) (B := B) u (j := i) hi' (by omega)
      refine ⟨by omega, ?_⟩
      rw [← hαβ m j hm (by omega) h4 hs ((bl _).2 ⟨⟨hm.le, by simp; omega⟩, by simp; omega⟩)]
      exact hα (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hm) h1
    have goA : ∀ h : i < i', ¬ B (u[i]'(by omega)) → (j < j' → α i ≤ β j) →
        ∃ e ∈ Dated A B u v α β, LetterStep A B u v (i, j) e ∧ e ≤ (i', j') := fun h hs hd => by
      have e := block_succ (A := A) (B := B) u (i := i) (by omega)
      rw [if_neg fun h => hs h.2] at e
      refine ⟨(i + 1, j), ⟨(bl _).2 ⟨⟨by simp; omega, by simp; omega⟩, by simp; omega⟩, fun x hx y hy hy' => ?_,
        fun y hy x hx hx' => c2 y hy x (by simp at hx; omega) hx'⟩,
        ⟨⟨by simp [Prod.lt_iff], by simp, by simp⟩, fun _ h => by simp at h⟩, ⟨h, hle.2⟩⟩
      simp only at hx hy
      obtain hx | rfl : x < i ∨ x = i := by omega
      · exact c1 x hx y hy hy'
      · by_cases q : j < j'
        · exact (hd q).trans (hβ (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hy') hy)
        · exact d1 x h y (by omega) hy'
    have goB : ∀ h : j < j', ¬ A (v[j]'(by omega)) → (i < i' → β j ≤ α i) →
        ∃ e ∈ Dated A B u v α β, LetterStep A B u v (i, j) e ∧ e ≤ (i', j') := fun h hs hd => by
      have e := block_succ (A := A) (B := B) v (i := j) (by omega)
      rw [if_neg fun h => hs h.1] at e
      refine ⟨(i, j + 1), ⟨(bl _).2 ⟨⟨by simp; omega, by simp; omega⟩, by simp; omega⟩,
        fun x hx y hy hy' => c1 x hx y (by simp at hy; omega) hy', fun y hy x hx hx' => ?_⟩,
        ⟨⟨by simp [Prod.lt_iff], by simp, by simp⟩, fun h => by simp at h⟩, ⟨hle.1, h⟩⟩
      simp only at hx hy
      obtain hy | rfl : y < j ∨ y = j := by omega
      · exact c2 y hy x hx hx'
      · by_cases q : i < i'
        · exact (hd q).trans (hα (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hx') hx)
        · exact d2 y h x (by omega) hx'
    by_cases hi : i < i'
    · by_cases hBi : B (u[i]'(by omega))
      · obtain ⟨hjj, hd⟩ := su hi hBi
        by_cases hAj : A (v[j]'(by omega))
        · have hd' := (sv hjj hAj).2
          have e := block_succ (A := A) (B := B) u (i := i) (by omega)
          have e' := block_succ (A := A) (B := B) v (i := j) (by omega)
          rw [if_pos ⟨hu _ (List.getElem_mem _), hBi⟩] at e
          rw [if_pos ⟨hAj, hv _ (List.getElem_mem _)⟩] at e'
          refine ⟨(i + 1, j + 1), ⟨(bl _).2 ⟨⟨by simp; omega, by simp; omega⟩, by simp; omega⟩,
            fun x hx y hy hy' => ?_, fun y hy x hx hx' => ?_⟩,
            ⟨⟨by simp [Prod.lt_iff], by simp, by simp⟩, fun _ _ h => ?_⟩, ⟨hi, hjj⟩⟩
          · simp only at hx hy
            obtain hx | rfl : x < i ∨ x = i := by omega
            · exact c1 x hx y (by omega) hy'
            · exact hd'.trans (hβ (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hy') (by omega))
          · simp only at hx hy
            obtain hy | rfl : y < j ∨ y = j := by omega
            · exact c2 y hy x (by omega) hx'
            · exact hd.trans (hα (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hx') (by omega))
          · have := ((bl _).1 h).2
            simp only at this; omega
        · exact goB hjj hAj fun _ => hd
      · by_cases q : j < j' → α i ≤ β j
        · exact goA hi hBi q
        · push Not at q
          exact goB q.1 (fun h => absurd (sv q.1 h).2 (not_le.2 q.2)) fun _ => q.2.le
    · have hjj : j < j' := by have := Prod.lt_iff.1 hlt; simp only at this; omega
      exact goB hjj (fun h => hi (sv hjj h).1) fun h => absurd h hi

end Cascade.Histories.JointReturns.UnavoidableCuts
