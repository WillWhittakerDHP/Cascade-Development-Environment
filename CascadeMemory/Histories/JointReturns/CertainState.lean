import CascadeMemory.Histories.JointReturns.UnavoidableCuts

/-!
# A joint state certain to recur

If every letter of a part changes its state, one fixed joint state recurs in every joint word exactly when it does so
at two fixed cuts, which every joint word passes (`certainState_iff_identifiedReturn`); `identifiedReturn_iff` gives
these as a condition on cuts.  Without the condition on letters this fails: `Examples.ReturnGrades.ex2_not_identified`.

Under that condition some joint word meets a given state at unavoidable cuts only (`exists_realizes_unavoidable`).
Between two shared letters the consistent cuts form a rectangle, whose corners are unavoidable.  A state of one part
does not hold at two successive places, so one of the first two columns and one of the last two rows are free of the
given state, and a path can follow these from corner to corner.  `avoiding_step` is one step of such a path, for counts
`a` and `b` of the shared letters in the prefixes of two words; `exists_realizes_within` turns the steps into a word.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

theorem avoiding_step {a b : ℕ → ℕ} {m n : ℕ} {I J : ℕ → Prop} (ha : Monotone a) (hb : Monotone b)
    (ha1 : ∀ i < m, a (i + 1) = a i ∨ a (i + 1) = a i + 1) (hb1 : ∀ j < n, b (j + 1) = b j ∨ b (j + 1) = b j + 1)
    (hab : a m = b n) (hI : ∀ i < m, I i → ¬ I (i + 1)) (hJ : ∀ j < n, J j → ¬ J (j + 1))
    {U G : ℕ → ℕ → Prop}
    (hU : ∀ i j, U i j ↔ ∀ k ≤ m, ∀ l ≤ n, a k = b l → i ≤ k ∧ j ≤ l ∨ k ≤ i ∧ l ≤ j)
    (hG : ∀ i j, G i j ↔ a i = b j ∧ (U i j ∨ (¬ I i ∧ j < n ∧ b (j + 1) = b j) ∨
      ¬ J j ∧ (¬ (j < n ∧ b (j + 1) = b j) ∨ ¬ (j + 1 < n ∧ b (j + 1 + 1) = b (j + 1)))))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) (hne : ¬ (i = m ∧ j = n)) (h : G i j) :
    (i < m ∧ a (i + 1) = a i ∧ G (i + 1) j) ∨ (j < n ∧ b (j + 1) = b j ∧ G i (j + 1)) ∨
      (i < m ∧ j < n ∧ a (i + 1) = a i + 1 ∧ b (j + 1) = b j + 1 ∧ G (i + 1) (j + 1)) := by
  obtain ⟨hc, h⟩ := (hG i j).1 h
  -- where neither part can go on alone, every consistent cut is comparable
  have corner : ∀ i ≤ m, ∀ j ≤ n, a i = b j → ¬ (i < m ∧ a (i + 1) = a i) → ¬ (j < n ∧ b (j + 1) = b j) →
      U i j := fun i hi j hj hc h1 h2 => (hU i j).2 fun k hk l hl e => by
    rcases lt_or_ge i k with p | p <;> rcases lt_or_ge j l with q | q
    · omega
    · have := ha p; have := hb q; have := ha1 i (by omega); simp only [Nat.succ_eq_add_one] at *; omega
    · have := hb q; have := ha p; have := hb1 j (by omega); simp only [Nat.succ_eq_add_one] at *; omega
    · omega
  by_cases pu : i < m ∧ a (i + 1) = a i
  · by_cases row : ¬ J j ∧ (¬ (j < n ∧ b (j + 1) = b j) ∨ ¬ (j + 1 < n ∧ b (j + 1 + 1) = b (j + 1)))
    · exact Or.inl ⟨pu.1, pu.2, (hG _ _).2 ⟨by omega, Or.inr (Or.inr row)⟩⟩
    by_cases pv : j < n ∧ b (j + 1) = b j
    · by_cases hIi : I i
      · exact Or.inl ⟨pu.1, pu.2, (hG _ _).2 ⟨by omega, Or.inr (Or.inl ⟨hI i pu.1 hIi, pv⟩)⟩⟩
      · refine Or.inr (Or.inl ⟨pv.1, pv.2, (hG _ _).2 ⟨by omega, Or.inr ?_⟩⟩)
        by_cases pv' : j + 1 < n ∧ b (j + 1 + 1) = b (j + 1)
        · exact Or.inl ⟨hIi, pv'⟩
        · exact Or.inr ⟨hJ j pv.1 (by tauto), Or.inl pv'⟩
    · have h : U i j := by tauto
      refine Or.inl ⟨pu.1, pu.2, (hG _ _).2 ⟨by omega, Or.inl ((hU _ _).2 fun k hk l hl e => ?_)⟩⟩
      rw [hU] at h
      have h1 := h k hk l hl e
      have h2 : j = 0 ∨ b j ≠ b (j - 1) := or_iff_not_imp_left.2 fun h0 he => by
        have := h (i + 1) pu.1 (j - 1) (by omega) (by omega); omega
      rcases lt_or_ge j l with q | q
      · have := hb q; have := hb1 j (by omega); simp only [Nat.succ_eq_add_one] at *
        rcases lt_or_ge i k with p | p
        · omega
        · have := ha p; omega
      · omega
  · by_cases pv : j < n ∧ b (j + 1) = b j
    · refine Or.inr (Or.inl ⟨pv.1, pv.2, (hG _ _).2 ⟨by omega, ?_⟩⟩)
      by_cases pv' : j + 1 < n ∧ b (j + 1 + 1) = b (j + 1)
      · by_cases hIi : I i
        · -- the part that cannot go on has just come to `i`, or the cut is comparable with the next one
          have h : U i j := by tauto
          refine Or.inl ((hU _ _).2 fun k hk l hl e => ?_)
          rw [hU] at h
          have h1 := h k hk l hl e
          have h2 : i = 0 ∨ a i ≠ a (i - 1) := or_iff_not_imp_left.2 fun h0 he => by
            have := h (i - 1) (by omega) (j + 1) pv.1 (by omega); omega
          rcases lt_or_ge i k with p | p
          · have := ha p; have := ha1 i (by omega); simp only [Nat.succ_eq_add_one] at *
            rcases lt_or_ge j l with q | q
            · omega
            · have := hb q; omega
          · omega
        · exact Or.inr (Or.inl ⟨hIi, pv'⟩)
      · exact Or.inl (corner _ hi _ pv.1 (by omega) pu pv')
    · have him : i < m := by
        by_contra hm
        obtain rfl : i = m := by omega
        have := hb (show j + 1 ≤ n by omega); have := hb1 j (by omega); omega
      have hjn : j < n := by
        by_contra hn
        obtain rfl : j = n := by omega
        have := ha (show i + 1 ≤ m by omega); have := ha1 i (by omega); omega
      have h1 := ha1 i him
      have h2 := hb1 j hjn
      refine Or.inr (Or.inr ⟨him, hjn, by omega, by omega, (hG _ _).2 ⟨by omega, Or.inl ((hU _ _).2
        fun k hk l hl e => ?_)⟩⟩)
      rcases lt_or_ge i k with p | p <;> rcases lt_or_ge j l with q | q
      · omega
      · have := ha p; have := hb q; simp only [Nat.succ_eq_add_one] at *; omega
      · have := ha p; have := hb q; simp only [Nat.succ_eq_add_one] at *; omega
      · omega

variable {X Y L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

theorem exists_realizes_within {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) (G : ℕ → ℕ → Prop)
    (hG : ∀ i ≤ u.length, ∀ j ≤ v.length, ¬ (i = u.length ∧ j = v.length) → G i j →
      (∃ h : i < u.length, ¬ B u[i] ∧ G (i + 1) j) ∨ (∃ h : j < v.length, ¬ A v[j] ∧ G i (j + 1)) ∨
      ∃ (h : i < u.length) (h' : j < v.length), u[i] = v[j] ∧ G (i + 1) (j + 1)) :
    ∀ (n i j : ℕ), i ≤ u.length → j ≤ v.length → u.length - i + (v.length - j) ≤ n → G i j →
      ∃ w, Realizes A B w (u.drop i) (v.drop j) ∧
        ∀ k ≤ w.length, G (i + (cutAt A B w k).1) (j + (cutAt A B w k).2) := by
  intro n
  induction n with
  | zero =>
    intro i j hi hj hn h
    exact ⟨[], (realizes_nil A B).2 (by simp; omega), fun k hk => by simpa [cutAt] using h⟩
  | succ n ih =>
    intro i j hi hj hn h
    by_cases hend : i = u.length ∧ j = v.length
    · exact ⟨[], (realizes_nil A B).2 (by simp; omega), fun k hk => by simpa [cutAt] using h⟩
    have hd : ∀ (l : List L) i (h : i < l.length), (l.drop i).head? = some l[i] ∧ (l.drop i).tail = l.drop (i + 1) :=
      fun l i h => ⟨by simp [List.head?_drop, h], by simp⟩
    rcases hG i hi j hj hend h with ⟨h1, hB, h'⟩ | ⟨h1, hA, h'⟩ | ⟨h1, h2, e, h'⟩
    · have hA := hu _ (List.getElem_mem h1)
      obtain ⟨w, hw, hk⟩ := ih (i + 1) j h1 hj (by omega) h'
      refine ⟨u[i] :: w, (realizes_cons A B).2 ⟨Or.inl hA, fun _ => (hd u i h1).1, fun h => absurd h hB, ?_⟩,
        fun k hk' => ?_⟩
      · rwa [if_pos hA, if_neg hB, (hd u i h1).2]
      · cases k with
        | zero => simpa [cutAt] using h
        | succ k =>
          have := hk k (by simpa using hk')
          simpa [cutAt, proj_cons_pos A hA, proj_cons_neg B hB, add_assoc, add_comm 1] using this
    · have hB := hv _ (List.getElem_mem h1)
      obtain ⟨w, hw, hk⟩ := ih i (j + 1) hi h1 (by omega) h'
      refine ⟨v[j] :: w, (realizes_cons A B).2 ⟨Or.inr hB, fun h => absurd h hA, fun _ => (hd v j h1).1, ?_⟩,
        fun k hk' => ?_⟩
      · rwa [if_neg hA, if_pos hB, (hd v j h1).2]
      · cases k with
        | zero => simpa [cutAt] using h
        | succ k =>
          have := hk k (by simpa using hk')
          simpa [cutAt, proj_cons_pos B hB, proj_cons_neg A hA, add_assoc, add_comm 1] using this
    · have hA := hu _ (List.getElem_mem h1)
      have hB := e ▸ hv _ (List.getElem_mem h2)
      obtain ⟨w, hw, hk⟩ := ih (i + 1) (j + 1) h1 h2 (by omega) h'
      refine ⟨u[i] :: w, (realizes_cons A B).2 ⟨Or.inl hA, fun _ => (hd u i h1).1,
        fun _ => e ▸ (hd v j h2).1, ?_⟩, fun k hk' => ?_⟩
      · rwa [if_pos hA, if_pos hB, (hd u i h1).2, (hd v j h2).2]
      · cases k with
        | zero => simpa [cutAt] using h
        | succ k =>
          have := hk k (by simpa using hk')
          simpa [cutAt, proj_cons_pos A hA, proj_cons_pos B hB, add_assoc, add_comm 1] using this

theorem exists_realizes_unavoidable {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj B u = proj A v) {sA : ℕ → X} {sB : ℕ → Y} (hsA : ∀ i < u.length, sA i ≠ sA (i + 1))
    (hsB : ∀ j < v.length, sB j ≠ sB (j + 1)) (p : X × Y) :
    ∃ w, Realizes A B w u v ∧
      ∀ k ≤ w.length, jointState A B sA sB w k = p → Unavoidable A B u v (cutAt A B w k) := by
  have hj' : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v := by
    rwa [shared_eq_proj_right A B hu, shared_eq_proj_left A B hv]
  let c : List L → ℕ → ℕ := fun l i => (proj (fun a => A a ∧ B a) (l.take i)).length
  have mono : ∀ l, Monotone (c l) := fun l i j h => (proj_take_prefix _ l h).length_le
  have next : ∀ (l : List L) i (h : i < l.length), l.take (i + 1) = l.take i ++ [l[i]] := fun l i h => by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  have pos : ∀ (l : List L) i (h : i < l.length), A l[i] ∧ B l[i] → c l (i + 1) = c l i + 1 := fun l i h hs => by
    simp only [c, next l i h, proj_append, proj_cons_pos (fun a => A a ∧ B a) hs, proj_nil]; simp
  have neg : ∀ (l : List L) i (h : i < l.length), ¬ (A l[i] ∧ B l[i]) → c l (i + 1) = c l i := fun l i h hs => by
    simp only [c, next l i h, proj_append, proj_cons_neg (fun a => A a ∧ B a) hs, proj_nil]; simp
  have pre : ∀ (l : List L) i, proj (fun a => A a ∧ B a) (l.take i) <+: proj (fun a => A a ∧ B a) l :=
    fun l i => (List.take_prefix i l).filter _
  have cons : ∀ {i j}, c u i = c v j →
      proj (fun a => A a ∧ B a) (u.take i) = proj (fun a => A a ∧ B a) (v.take j) := fun {i j} h =>
    (List.prefix_of_prefix_length_le (pre u i) (hj' ▸ pre v j) h.le).eq_of_length h
  let U : ℕ → ℕ → Prop := fun i j => ∀ k ≤ u.length, ∀ l ≤ v.length, c u k = c v l → i ≤ k ∧ j ≤ l ∨ k ≤ i ∧ l ≤ j
  let G : ℕ → ℕ → Prop := fun i j => c u i = c v j ∧ (U i j ∨ (¬ sA i = p.1 ∧ j < v.length ∧ c v (j + 1) = c v j) ∨
      ¬ sB j = p.2 ∧ (¬ (j < v.length ∧ c v (j + 1) = c v j) ∨
        ¬ (j + 1 < v.length ∧ c v (j + 1 + 1) = c v (j + 1))))
  have step1 : ∀ (l : List L), ∀ i < l.length, c l (i + 1) = c l i ∨ c l (i + 1) = c l i + 1 := fun l i h => by
    by_cases hs : A l[i] ∧ B l[i]
    exacts [Or.inr (pos l i h hs), Or.inl (neg l i h hs)]
  obtain ⟨w, hw, hG⟩ := exists_realizes_within A B hu hv G (fun i hi j hj hne h => by
    rcases avoiding_step (mono u) (mono v) (step1 u) (step1 v) (by simp [c, hj']) (I := fun i => sA i = p.1)
      (J := fun j => sB j = p.2) (fun i hi h h' => hsA i hi (h.trans h'.symm))
      (fun j hj h h' => hsB j hj (h.trans h'.symm)) (U := U) (G := G) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      hi hj hne h with ⟨h1, h2, h'⟩ | ⟨h1, h2, h'⟩ | ⟨h1, h2, h3, h4, h'⟩
    · exact Or.inl ⟨h1, fun hB => by have := pos u i h1 ⟨hu _ (List.getElem_mem h1), hB⟩; omega, h'⟩
    · exact Or.inr (Or.inl ⟨h1, fun hA => by have := pos v j h1 ⟨hA, hv _ (List.getElem_mem h1)⟩; omega, h'⟩)
    · have hsu : A u[i] ∧ B u[i] := by_contra fun hs => by have := neg u i h1 hs; omega
      have hsv : A v[j] ∧ B v[j] := by_contra fun hs => by have := neg v j h2 hs; omega
      have e := cons h'.1
      rw [next u i h1, next v j h2, proj_append, proj_append, cons h.1,
        proj_cons_pos (fun a => A a ∧ B a) hsu, proj_cons_pos (fun a => A a ∧ B a) hsv] at e
      exact Or.inr (Or.inr ⟨h1, h2, by simpa using e, h'⟩))
    _ 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl
    ⟨by simp [c], Or.inl fun k _ l _ _ => Or.inl ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  simp only [List.drop_zero, zero_add] at hw hG
  refine ⟨w, hw, fun k hk hp => ?_⟩
  have hcut := isCut_cutAt A B hw k
  have hs1 : sA (cutAt A B w k).1 = p.1 := congrArg Prod.fst hp
  have hs2 : sB (cutAt A B w k).2 = p.2 := congrArg Prod.snd hp
  have h := (hG k hk).2.resolve_right (by tauto)
  exact (unavoidable_iff A B hu hv hj' hcut).2 ⟨consistent_of_passes A B hcut (passes_cutAt A B hw hk),
    fun d hd => h d.1 hd.1.1 d.2 hd.1.2 (congrArg List.length hd.2)⟩

theorem certainState_iff_identifiedReturn {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj B u = proj A v) {sA : ℕ → X} {sB : ℕ → Y} (hsA : ∀ i < u.length, sA i ≠ sA (i + 1))
    (hsB : ∀ j < v.length, sB j ≠ sB (j + 1)) :
    CertainState A B u v sA sB ↔ IdentifiedReturn A B u v sA sB := by
  refine ⟨fun ⟨p, hp⟩ => ?_, certainState_of_identified A B⟩
  obtain ⟨w, hw, h⟩ := exists_realizes_unavoidable A B hu hv hj hsA hsB p
  obtain ⟨k₁, k₂, ⟨hlt, hk, he⟩, h1⟩ := hp w hw
  have hj' : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v := by
    rwa [shared_eq_proj_right A B hu, shared_eq_proj_left A B hv]
  exact (identifiedReturn_iff A B hu hv hj' sA sB).2 ⟨_, _, h k₁ (by omega) h1, h k₂ hk (he ▸ h1),
    cut_ne_of_lt A B hw.1 hlt hk, congrArg Prod.fst he, congrArg Prod.snd he⟩

end Cascade.Histories.JointReturns.UnavoidableCuts
