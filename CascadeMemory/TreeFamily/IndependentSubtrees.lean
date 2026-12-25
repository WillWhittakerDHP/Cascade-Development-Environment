import CascadeMemory.TreeFamily.PairFields

/-!
# Subtrees are independent given the nodes they hang from

Fix the values of an admissible assignment on a set of nodes that contains the root and every ancestor of its members.
Each subtree hanging from the set can then be labelled by anything that fits it and is compatible with the value at the
node it hangs from, for all subtrees independently (`Tree.exists_fits_of_hanging`, where `K` is the set and `x` the
labels chosen), and an admissible assignment labels them in no other way (`Tree.fits_hanging`).  In particular each
subtree can be taken from either of two admissible assignments that agree on the set (`Tree.exists_fits_mix`, where `S`
says which to follow).  -/

set_option autoImplicit false

namespace Cascade.TreeFamily

open Assembly.Reroot

variable {α : Type}

theorem Tree.fits_hanging : ∀ (q : List ℕ) (T : Tree α) {w t : Tree α} {j : ℕ} {c : α → α → Bool}
    {s : α × Labels α}, T.Fits s → T.sub q = some w → w.kids.nth j = some (c, t) →
    ∃ a x, valAt s q = some a ∧ asgAt s (q ++ [j]) = some x ∧ t.Fits x ∧ c a x.1 = true
  | [], T, w, t, j, c, s, hs, hq, hj => by
    cases hq
    obtain ⟨b, kb, hn, hc, hb, -⟩ := Forest.fits_nth _ j c t s.1 s.2 hj hs.2
    exact ⟨s.1, (b, kb), rfl, by simp [asgAt, hn], hb, hc⟩
  | i :: q, T, w, t, j, c, s, hs, hq, hj => by
    obtain ⟨d, u, hi, hu⟩ := Tree.sub_cons_eq hq
    obtain ⟨b, kb, hn, -, hb, -⟩ := Forest.fits_nth _ i d u s.1 s.2 hi hs.2
    obtain ⟨a, x, h₁, h₂, h⟩ := Tree.fits_hanging q u hb hu hj
    exact ⟨a, x, by simpa [valAt, hn] using h₁, by simpa [asgAt, hn] using h₂, h⟩

/-- The path in a forest with one more tree in front. -/
private def shift : List ℕ → List ℕ
  | [] => []
  | i :: r => (i + 1) :: r

private theorem Forest.exists_fits_of_hanging : ∀ (F : Forest α) (vs : List α) (a : α) (l : Labels α)
    (K : List ℕ → Prop) (x : List ℕ → α × Labels α), F.Fits a l → K [] → (∀ r r', r <+: r' → K r' → K r) →
    (∀ q j w c t b, K q → ¬ K (q ++ [j]) → (⟨vs, F⟩ : Tree α).sub q = some w → w.kids.nth j = some (c, t) →
      valAt (a, l) q = some b → t.Fits (x (q ++ [j])) ∧ c b (x (q ++ [j])).1 = true) →
    ∃ m, F.Fits a m ∧ (∀ r, K r → valAt (a, m) r = valAt (a, l) r) ∧
      ∀ q j, K q → ¬ K (q ++ [j]) → ((⟨vs, F⟩ : Tree α).sub (q ++ [j])).isSome →
        asgAt (a, m) (q ++ [j]) = some (x (q ++ [j]))
  | .nil, vs, a, .nil, K, x, _, _, _, _ => by
    refine ⟨.nil, trivial, fun _ _ => rfl, fun q j _ _ h => ?_⟩
    cases q <;> simp [Tree.sub, Forest.nth] at h
  | .cons c v k R, vs, a, .cons b kb rb, K, x, ⟨hb, hc, hk, hr⟩, h0, hK, hx => by
    obtain ⟨mr, h₁, h₂, h₃⟩ := Forest.exists_fits_of_hanging R vs a rb (K ∘ shift) (x ∘ shift) hr h0
      (by
        rintro (_ | ⟨i, r⟩) (_ | ⟨i', r'⟩) h h'
        · exact h0
        · exact h0
        · simp at h
        · obtain ⟨rfl, hr⟩ := List.cons_prefix_cons.1 h
          exact hK _ _ (List.cons_prefix_cons.2 ⟨rfl, hr⟩) h')
      (by
        rintro (_ | ⟨i, q⟩) j w d t e hq hj hw ht he
        · cases hw
          exact hx [] (j + 1) _ d t e hq hj rfl ht he
        · exact hx ((i + 1) :: q) j w d t e hq hj hw ht he)
    by_cases h : K [0]
    · obtain ⟨mk, g₁, g₂, g₃⟩ := Forest.exists_fits_of_hanging k v b kb (fun r => K (0 :: r)) (fun r => x (0 :: r))
        hk h (fun r r' h => hK _ _ (List.cons_prefix_cons.2 ⟨rfl, h⟩)) (fun q => hx (0 :: q))
      refine ⟨.cons b mk mr, ⟨hb, hc, g₁, h₁⟩, ?_, ?_⟩
      · rintro (_ | ⟨_ | i, r⟩) hr
        exacts [rfl, g₂ r hr, h₂ (i :: r) hr]
      · rintro (_ | ⟨_ | i, q⟩) j hq hj hs
        · obtain _ | j := j
          exacts [absurd h hj, h₃ [] j hq hj hs]
        · exact g₃ q j hq hj hs
        · exact h₃ (i :: q) j hq hj hs
    · obtain ⟨hf, hcx⟩ := hx [] 0 _ c ⟨v, k⟩ a h0 h rfl rfl rfl
      have no (r) : ¬ K (0 :: r) := fun h' => h (hK [0] _ (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) h')
      refine ⟨.cons (x [0]).1 (x [0]).2 mr, ⟨hf.1, hcx, hf.2, h₁⟩, ?_, ?_⟩
      · rintro (_ | ⟨_ | i, r⟩) hr
        exacts [rfl, absurd hr (no r), h₂ (i :: r) hr]
      · rintro (_ | ⟨_ | i, q⟩) j hq hj hs
        · obtain _ | j := j
          exacts [rfl, h₃ [] j hq hj hs]
        · exact absurd hq (no q)
        · exact h₃ (i :: q) j hq hj hs

theorem Tree.exists_fits_of_hanging (T : Tree α) {s : α × Labels α} (hs : T.Fits s) (K : List ℕ → Prop) (h0 : K [])
    (hK : ∀ r r', r <+: r' → K r' → K r) (x : List ℕ → α × Labels α)
    (hx : ∀ q j w c t a, K q → ¬ K (q ++ [j]) → T.sub q = some w → w.kids.nth j = some (c, t) →
      valAt s q = some a → t.Fits (x (q ++ [j])) ∧ c a (x (q ++ [j])).1 = true) :
    ∃ m, T.Fits m ∧ (∀ r, K r → valAt m r = valAt s r) ∧
      ∀ q j, K q → ¬ K (q ++ [j]) → (T.sub (q ++ [j])).isSome → asgAt m (q ++ [j]) = some (x (q ++ [j])) := by
  obtain ⟨m, h₁, h⟩ := Forest.exists_fits_of_hanging T.kids T.vals s.1 s.2 K x hs.2 h0 hK hx
  exact ⟨(s.1, m), ⟨hs.1, h₁⟩, h⟩

theorem Tree.asgAt_eq_none : ∀ (r : List ℕ) (T : Tree α) {s : α × Labels α}, T.Fits s → T.sub r = none →
    asgAt s r = none
  | [], _, _, _, h => by simp [Tree.sub] at h
  | i :: r, T, s, hs, h => by
    cases hi : T.kids.nth i with
    | none =>
      have := Forest.nth_isSome_of_fits _ s.1 s.2 i hs.2
      rw [hi, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
      simp [asgAt, this]
    | some e =>
      obtain ⟨b, kb, hn, -, hb, -⟩ := Forest.fits_nth _ i e.1 e.2 s.1 s.2 hi hs.2
      simp only [asgAt, hn]
      exact Tree.asgAt_eq_none r e.2 hb (by simpa [Tree.sub, hi] using h)

theorem Tree.exists_fits_mix (T : Tree α) {s s' : α × Labels α} (hs : T.Fits s) (hs' : T.Fits s') (K S : List ℕ → Prop)
    [DecidablePred S] (h0 : K []) (hK : ∀ r r', r <+: r' → K r' → K r) (he : ∀ r, K r → valAt s r = valAt s' r) :
    ∃ m, T.Fits m ∧ (∀ r, K r → valAt m r = valAt s r) ∧
      ∀ r, ¬ K r → (∀ r', r' <+: r → r' ≠ r → K r') → asgAt m r = if S r then asgAt s r else asgAt s' r := by
  obtain ⟨m, h₁, h₂, h₃⟩ := T.exists_fits_of_hanging hs K h0 hK
    (fun r => (if S r then asgAt s r else asgAt s' r).getD s) fun q j w c t a hq _ hw hj ha => by
      obtain ⟨b, x, e, hx, h⟩ := Tree.fits_hanging q T hs hw hj
      obtain ⟨b', x', e', hx', h'⟩ := Tree.fits_hanging q T hs' hw hj
      obtain rfl := Option.some.inj (e.symm.trans ha)
      obtain rfl := Option.some.inj (e'.symm.trans ((he q hq).symm.trans e))
      split_ifs <;> simpa [hx, hx']
  refine ⟨m, h₁, h₂, fun r hr hp => ?_⟩
  obtain rfl | ⟨q, j, rfl⟩ := r.eq_nil_or_concat'
  · exact absurd h0 hr
  cases hT : T.sub (q ++ [j]) with
  | none => simp [Tree.asgAt_eq_none _ T h₁ hT, Tree.asgAt_eq_none _ T hs hT, Tree.asgAt_eq_none _ T hs' hT]
  | some t =>
    have some' {s : α × Labels α} (hs : T.Fits s) : (asgAt s (q ++ [j])).isSome := by
      have := valAt_isSome _ T s hs (by simp [hT] : (T.sub (q ++ [j])).isSome)
      rwa [valAt_eq_map_asgAt, Option.isSome_map] at this
    rw [h₃ q j (hp q (List.prefix_append _ _) (by simp)) hr (by simp [hT])]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (some' hs)
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (some' hs')
    split_ifs <;> simp [hx, hx']

end Cascade.TreeFamily
